module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rppmpmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(73253/250000)), ((105659/1000000),(282237/500000)), ((105763/250000),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(628737/1000000)), ((415943/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((77917/500000),(723317/1000000)), ((129479/500000),(170863/200000)), ((14261/62500),(907/1000)), ((508943/1000000),(907/1000)), ((601801/1000000),(1)), ((119813/1000000),(745807/1000000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) false, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false,
   Bracket.fact (0,3,8) true, Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (0,7,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(824219507/1000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(584057/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(864823451/1000000000)⟩, ⟨areaIndex (1,5,9),false,(973142221813/1000000000000)⟩, ⟨areaIndex (1,4,9),false,(894341/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (0,5,9),false,(880189/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩, ⟨areaIndex (0,3,5),false,(880189/1000000)⟩, ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(415943/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(15318139679/62500000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(37775002747/250000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (824219507/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (584057/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (864823451/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (973142221813/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990173713/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880189/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (440094394341/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880189/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (212224997253/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (415943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (15318139679/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (37775002747/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 7 1 3 4 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 7 0 3 4 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 5 7 0 3 4 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 9 0 3 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,2,4,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,5,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,3,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,4,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,4,8,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def terms23 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,1,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,2,8) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,3,5) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,3,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,2,4) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (1,4,8) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (1,4,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (2,3,4) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,4,5) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,5,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (3,4,5) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (3,4,9) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨0,2,3,7,8⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨3,0,4,8,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨4,1,3,5,8⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 0 7 1 3 4 9

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 1 7 0 3 4 5

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 1 7 2 3 5 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 2 7 0 3 4 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 4 7 2 3 5 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 4 8 2 3 5 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (0,2,7,8)

def clause50 : Clause := [(relation50.index facts false).getD []]

def terms51 : SignedPoly := [((1),[(0,1,8),(0,3,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,3)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms52 : SignedPoly := [((-1),[(2,5,9),(2,4,5)]), ((1156/625),[(2,5,9)]), ((-1156/625),[(2,4,9)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation53 : Relation := .fan (0,2,4) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (2,3,5,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 0 4 3 5 7 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 4 9 0 3 7 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (0,3,7,8)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 0 7 1 2 3 4

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (0,4,7,9)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,5,7,9)

def clause61 : Clause := [(relation61.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   clause51_holds S hs,
   clause52_holds S hs,
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 47, 20],⟨areaIndex (0,4,8),false,(4769/10000)⟩⟩, .regular ⟨.polynomial 1,[8, 37, 21],⟨areaIndex (1,3,8),false,(522341/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[43, 40, 42, 41, 7],⟨areaIndex (1,2,3),true,(101179/1000000)⟩⟩, .regular ⟨.polynomial 3,[60, 23, 50, 42, 14],⟨areaIndex (1,3,8),true,(61161/250000)⟩⟩,
   .regular ⟨.polynomial 4,[55, 24, 51, 35, 15],⟨areaIndex (2,3,8),true,(59273/500000)⟩⟩, .regular ⟨.polynomial 5,[56, 24, 54, 34, 8],⟨areaIndex (0,3,9),true,(76849/500000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 25, 45, 35, 9],⟨areaIndex (1,3,9),true,(107271/1000000)⟩⟩, .regular ⟨.polynomial 7,[63, 29, 53, 46, 18],⟨areaIndex (1,4,5),true,(27689/250000)⟩⟩,
   .regular ⟨.polynomial 8,[64, 28, 57, 44, 15],⟨areaIndex (0,4,8),true,(7109/31250)⟩⟩, .regular ⟨.polynomial 9,[56, 23, 51, 29, 8],⟨areaIndex (3,8,9),true,(21763/200000)⟩⟩,
   .regular ⟨.polynomial 10,[46, 28, 44, 30, 8],⟨areaIndex (4,5,8),true,(24837/250000)⟩⟩, .regular ⟨.polynomial 11,[50, 55, 31, 65, 47, 59, 9],⟨areaIndex (0,4,7),true,(37959/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(37959/200000)⟩, ⟨areaIndex (4,5,8),true,(24837/250000)⟩, ⟨areaIndex (3,8,9),true,(21763/200000)⟩,
   ⟨areaIndex (0,4,8),true,(7109/31250)⟩, ⟨areaIndex (1,4,5),true,(27689/250000)⟩, ⟨areaIndex (1,3,9),true,(107271/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(76849/500000)⟩, ⟨areaIndex (2,3,8),true,(59273/500000)⟩, ⟨areaIndex (1,3,8),true,(61161/250000)⟩,
   ⟨areaIndex (1,2,3),true,(101179/1000000)⟩, ⟨areaIndex (1,3,8),false,(522341/1000000)⟩, ⟨areaIndex (0,4,8),false,(4769/10000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[61, 45, 32, 66, 59, 49, 11],⟨areaIndex (1,3,7),true,(5197/25000)⟩⟩, .regular ⟨.polynomial 13,[62, 25, 32, 58, 7, 28, 22],⟨areaIndex (3,5,7),true,(23809/200000)⟩⟩,
   .regular ⟨.polynomial 14,[63, 26, 36, 57, 60, 30, 24],⟨areaIndex (4,7,9),true,(14079/125000)⟩⟩, .regular ⟨.polynomial 15,[65, 3, 42],⟨areaIndex (0,2,4),true,(75159/200000)⟩⟩,
   .regular ⟨.polynomial 16,[27, 7, 36],⟨areaIndex (0,3,8),false,(132103/250000)⟩⟩, .regular ⟨.polynomial 17,[65, 62, 3],⟨areaIndex (0,3,5),true,(61009/200000)⟩⟩,
   .regular ⟨.polynomial 18,[25, 14, 38],⟨areaIndex (1,4,8),false,(556697/1000000)⟩⟩, .regular ⟨.polynomial 19,[56, 51, 4],⟨areaIndex (1,4,9),true,(37329/125000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 46, 40],⟨areaIndex (2,3,4),true,(152273/500000)⟩⟩, .regular ⟨.polynomial 21,[41, 39, 10],⟨areaIndex (3,4,5),true,(71337/250000)⟩⟩,
   .regular ⟨.polynomial 22,[42, 12, 36],⟨areaIndex (3,4,9),true,(58963/200000)⟩⟩, .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [76, 4] ⟨areaIndex (0,1,4),true,(127173/1000000)⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(127173/1000000)⟩, ⟨areaIndex (3,4,9),true,(58963/200000)⟩, ⟨areaIndex (3,4,5),true,(71337/250000)⟩,
   ⟨areaIndex (2,3,4),true,(152273/500000)⟩, ⟨areaIndex (1,4,9),true,(37329/125000)⟩, ⟨areaIndex (1,4,8),false,(556697/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(61009/200000)⟩, ⟨areaIndex (0,3,8),false,(132103/250000)⟩, ⟨areaIndex (0,2,4),true,(75159/200000)⟩,
   ⟨areaIndex (4,7,9),true,(14079/125000)⟩, ⟨areaIndex (3,5,7),true,(23809/200000)⟩, ⟨areaIndex (1,3,7),true,(5197/25000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,5),false,(178663/250000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(347727/500000)⟩⟩,
   .regular ⟨.polynomial 25,[54],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,2, false⟩,[38, 48, 15, 75, 78, 11],⟨areaIndex (0,2,7),true,(47983/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[39, 49, 16, 76, 86, 25, 69],⟨areaIndex (1,2,7),true,(23041/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[40, 50, 17, 77, 81, 22, 9],⟨areaIndex (1,7,9),true,(59359/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[41, 50, 21, 77, 6, 37],⟨areaIndex (1,4,8),false,(30531/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[42, 51, 22, 78, 82, 10],⟨areaIndex (2,3,8),true,(63471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[43, 52, 23, 79, 26, 9],⟨areaIndex (3,8,9),true,(28433/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[16, 50, 77, 81, 79, 11, 22],⟨areaIndex (4,5,7),true,(12797/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[42, 46, 77, 79, 83, 12, 11],⟨areaIndex (3,4,7),true,(164763/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[43, 47, 78, 80, 82, 53, 2],⟨areaIndex (3,7,8),true,(114843/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(114843/1000000)⟩, ⟨areaIndex (3,4,7),true,(164763/500000)⟩, ⟨areaIndex (4,5,7),true,(12797/100000)⟩,
   ⟨areaIndex (3,8,9),true,(28433/250000)⟩, ⟨areaIndex (2,3,8),true,(63471/500000)⟩, ⟨areaIndex (1,4,8),false,(30531/62500)⟩,
   ⟨areaIndex (1,7,9),true,(59359/500000)⟩, ⟨areaIndex (1,2,7),true,(23041/200000)⟩, ⟨areaIndex (0,2,7),true,(47983/500000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(347727/500000)⟩, ⟨areaIndex (2,3,5),false,(178663/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[44, 48, 79, 81, 27, 25, 50],⟨areaIndex (4,7,8),true,(2697/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[44, 2, 74, 24, 92, 19, 83],⟨areaIndex (0,5,7),true,(115049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[45, 58, 74, 34, 95, 49],⟨areaIndex (0,3,8),false,(480089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[46, 59, 75, 35, 31, 17],⟨areaIndex (4,5,8),true,(50267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[46, 26, 75, 27, 80, 69, 64],⟨areaIndex (2,7,9),true,(132049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[10, 4, 74, 78, 38, 20, 9],⟨areaIndex (2,3,7),true,(181/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[46, 54, 12, 77, 78, 2, 56],⟨areaIndex (4,7,8),true,(55847/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[16, 63, 69, 11, 18, 17],⟨areaIndex (2,5,8),false,(619091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 57, 67, 69, 102, 99, 97],⟨areaIndex (0,1,7),true,(6047/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[47, 5, 63, 65, 20, 19],⟨areaIndex (2,5,8),false,(597801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[47, 60, 13, 66, 4, 73, 5],⟨areaIndex (2,7,8),true,(52587/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[48, 61, 14, 67, 33, 13, 59],⟨areaIndex (5,7,8),true,(102221/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(102221/1000000)⟩, ⟨areaIndex (2,7,8),true,(52587/500000)⟩, ⟨areaIndex (2,5,8),false,(597801/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(6047/50000)⟩, ⟨areaIndex (2,5,8),false,(619091/1000000)⟩, ⟨areaIndex (4,7,8),true,(55847/500000)⟩,
   ⟨areaIndex (2,3,7),true,(181/1250)⟩, ⟨areaIndex (2,7,9),true,(132049/1000000)⟩, ⟨areaIndex (4,5,8),true,(50267/500000)⟩,
   ⟨areaIndex (0,3,8),false,(480089/1000000)⟩, ⟨areaIndex (0,5,7),true,(115049/1000000)⟩, ⟨areaIndex (4,7,8),true,(2697/25000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[92, 5],⟨areaIndex (0,3,4),true,(88943/125000)⟩⟩, .regular ⟨.polynomial 27,[82, 13],⟨areaIndex (1,3,4),true,(714693/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 94, 83],⟨areaIndex (0,1,8),true,(15347/50000)⟩⟩, .regular ⟨.polynomial 29,[23, 95, 4],⟨areaIndex (0,2,8),true,(14707/50000)⟩⟩,
   .regular ⟨.polynomial 30,[100, 14, 38],⟨areaIndex (0,3,5),true,(163547/500000)⟩⟩, .regular ⟨.polynomial 31,[101, 97, 17],⟨areaIndex (0,3,8),true,(300843/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[25, 91, 81],⟨areaIndex (1,2,4),true,(60241/200000)⟩⟩, .regular ⟨.polynomial 33,[92, 88, 12],⟨areaIndex (1,4,8),true,(148847/500000)⟩⟩,
   .regular ⟨.polynomial 34,[93, 26, 41],⟨areaIndex (1,4,9),true,(6487/20000)⟩⟩, .regular ⟨.polynomial 35,[25, 83, 77],⟨areaIndex (2,3,4),true,(156471/500000)⟩⟩,
   .regular ⟨.polynomial 36,[85, 83, 24],⟨areaIndex (2,4,5),true,(31397/100000)⟩⟩, .regular ⟨.polynomial 37,[84, 18, 71],⟨areaIndex (2,5,9),true,(318049/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(318049/1000000)⟩, ⟨areaIndex (2,4,5),true,(31397/100000)⟩, ⟨areaIndex (2,3,4),true,(156471/500000)⟩,
   ⟨areaIndex (1,4,9),true,(6487/20000)⟩, ⟨areaIndex (1,4,8),true,(148847/500000)⟩, ⟨areaIndex (1,2,4),true,(60241/200000)⟩,
   ⟨areaIndex (0,3,8),true,(300843/1000000)⟩, ⟨areaIndex (0,3,5),true,(163547/500000)⟩, ⟨areaIndex (0,2,8),true,(14707/50000)⟩,
   ⟨areaIndex (0,1,8),true,(15347/50000)⟩, ⟨areaIndex (1,3,4),true,(714693/1000000)⟩, ⟨areaIndex (0,3,4),true,(88943/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[80, 78, 20],⟨areaIndex (3,4,5),true,(143267/500000)⟩⟩, .regular ⟨.polynomial 39,[81, 28, 75],⟨areaIndex (3,4,9),true,(74933/250000)⟩⟩,
   .regular ⟨.polynomial 40,[113, 106, 10, 110, 23],⟨areaIndex (0,2,7),true,(13057/125000)⟩⟩, .regular ⟨.polynomial 2,[8, 56, 103, 13, 68],⟨areaIndex (1,2,3),true,(55223/500000)⟩⟩,
   .regular ⟨.polynomial 4,[115, 84, 10, 6, 75],⟨areaIndex (2,3,8),true,(68877/500000)⟩⟩, .regular ⟨.polynomial 5,[116, 3, 16, 94, 38],⟨areaIndex (0,3,9),true,(48417/250000)⟩⟩,
   .regular ⟨.polynomial 41,[12, 4, 0, 86, 77],⟨areaIndex (3,8,9),true,(127439/1000000)⟩⟩, .regular ⟨.polynomial 6,[3, 5, 17, 96, 40],⟨areaIndex (1,3,9),true,(1381/10000)⟩⟩,
   .regular ⟨.polynomial 42,[98, 6, 97, 7, 41],⟨areaIndex (3,5,9),true,(209873/1000000)⟩⟩, .regular ⟨.polynomial 7,[45, 8, 115, 19, 80],⟨areaIndex (1,4,5),true,(60611/500000)⟩⟩,
   .regular ⟨.polynomial 8,[46, 90, 21, 14, 77],⟨areaIndex (0,4,8),true,(250071/1000000)⟩⟩, .regular ⟨.polynomial 43,[1, 91, 15, 10, 78],⟨areaIndex (4,5,8),true,(53991/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(53991/500000)⟩, ⟨areaIndex (0,4,8),true,(250071/1000000)⟩, ⟨areaIndex (1,4,5),true,(60611/500000)⟩,
   ⟨areaIndex (3,5,9),true,(209873/1000000)⟩, ⟨areaIndex (1,3,9),true,(1381/10000)⟩, ⟨areaIndex (3,8,9),true,(127439/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(48417/250000)⟩, ⟨areaIndex (2,3,8),true,(68877/500000)⟩, ⟨areaIndex (1,2,3),true,(55223/500000)⟩,
   ⟨areaIndex (0,2,7),true,(13057/125000)⟩, ⟨areaIndex (3,4,9),true,(74933/250000)⟩, ⟨areaIndex (3,4,5),true,(143267/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 11,[22, 116, 92, 27, 16, 120, 70],⟨areaIndex (0,4,7),true,(100891/500000)⟩⟩, .regular ⟨.polynomial 44,[11, 28, 16, 121, 5, 0, 80],⟨areaIndex (0,7,9),true,(52709/500000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 29, 120, 61, 21, 111, 85],⟨areaIndex (1,5,7),true,(99429/1000000)⟩⟩, .regular ⟨.polynomial 12,[26, 108, 95, 30, 21, 112, 74],⟨areaIndex (1,3,7),true,(221009/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[7, 47, 16, 0, 105, 1, 51],⟨areaIndex (1,7,9),true,(145129/1000000)⟩⟩, .regular ⟨.polynomial 47,[28, 36, 15, 14, 11, 104, 86],⟨areaIndex (2,3,7),true,(162781/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 105, 18, 43, 107, 44, 53],⟨areaIndex (4,7,9),true,(23827/125000)⟩⟩, .regular ⟨.polynomial 49,[109, 93, 19, 99, 108, 7, 79],⟨areaIndex (2,4,8),true,(95003/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[31, 92, 18, 42, 14, 46, 89],⟨areaIndex (3,5,7),true,(35629/250000)⟩⟩, .regular ⟨.polynomial 15,[18, 8, 108],⟨areaIndex (0,2,4),true,(199619/500000)⟩⟩,
   .regular ⟨.polynomial 50,[19, 126, 35],⟨areaIndex (0,2,8),true,(30263/100000)⟩⟩, .regular ⟨.polynomial 16,[94, 29, 103],⟨areaIndex (0,4,8),false,(455057/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(455057/1000000)⟩, ⟨areaIndex (0,2,8),true,(30263/100000)⟩, ⟨areaIndex (0,2,4),true,(199619/500000)⟩,
   ⟨areaIndex (3,5,7),true,(35629/250000)⟩, ⟨areaIndex (2,4,8),true,(95003/1000000)⟩, ⟨areaIndex (4,7,9),true,(23827/125000)⟩,
   ⟨areaIndex (2,3,7),true,(162781/1000000)⟩, ⟨areaIndex (1,7,9),true,(145129/1000000)⟩, ⟨areaIndex (1,3,7),true,(221009/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(99429/1000000)⟩, ⟨areaIndex (0,7,9),true,(52709/500000)⟩, ⟨areaIndex (0,4,7),true,(100891/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 17,[132, 46, 3],⟨areaIndex (0,3,5),true,(70113/200000)⟩⟩, .regular ⟨.polynomial 18,[92, 29, 105],⟨areaIndex (1,3,8),false,(503647/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[123, 9, 7],⟨areaIndex (1,4,9),true,(85749/200000)⟩⟩, .regular ⟨.polynomial 20,[22, 7, 107],⟨areaIndex (2,3,4),true,(325757/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[108, 106, 16],⟨areaIndex (3,4,5),true,(146991/500000)⟩⟩, .regular ⟨.polynomial 22,[109, 22, 103],⟨areaIndex (3,4,9),true,(313439/1000000)⟩⟩,
   .support 51 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [39, 51] ⟨areaIndex (0,1,3),true,(81447/500000)⟩, .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [40, 60] ⟨areaIndex (0,1,4),true,(40093/250000)⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,5),false,(353009/500000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,4,5),false,(674243/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[35],⟨areaIndex (2,3,4),false,(68603/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[106, 60, 22, 143, 153, 31, 40],⟨areaIndex (1,2,7),true,(29989/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(29989/250000)⟩, ⟨areaIndex (2,3,4),false,(68603/100000)⟩, ⟨areaIndex (2,4,5),false,(674243/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(353009/500000)⟩, ⟨areaIndex (0,1,4),true,(40093/250000)⟩, ⟨areaIndex (0,1,3),true,(81447/500000)⟩,
   ⟨areaIndex (3,4,9),true,(313439/1000000)⟩, ⟨areaIndex (3,4,5),true,(146991/500000)⟩, ⟨areaIndex (2,3,4),true,(325757/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(85749/200000)⟩, ⟨areaIndex (1,3,8),false,(503647/1000000)⟩, ⟨areaIndex (0,3,5),true,(70113/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[107, 116, 25, 42, 5, 46],⟨areaIndex (1,3,8),true,(135563/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[108, 117, 26, 43, 5, 104],⟨areaIndex (1,4,8),false,(461847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[109, 118, 27, 44, 149, 10],⟨areaIndex (2,3,8),true,(17787/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[110, 119, 28, 45, 17, 4],⟨areaIndex (2,4,8),false,(81003/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[111, 120, 29, 46, 34, 10],⟨areaIndex (3,8,9),true,(132297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, false⟩,[62, 65, 145, 149, 152, 18],⟨areaIndex (0,2,7),true,(106101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[63, 66, 146, 150, 148, 13, 30],⟨areaIndex (4,5,7),true,(26967/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[111, 115, 29, 65, 54, 14, 13],⟨areaIndex (3,4,7),true,(85161/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[112, 116, 30, 66, 50, 122, 3],⟨areaIndex (3,7,8),true,(3753/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[112, 1, 142, 29, 160, 20, 151],⟨areaIndex (0,5,7),true,(119783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[113, 126, 50, 9, 15, 117],⟨areaIndex (0,3,8),false,(461119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[114, 127, 51, 10, 37, 18],⟨areaIndex (4,5,8),true,(110461/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(110461/1000000)⟩, ⟨areaIndex (0,3,8),false,(461119/1000000)⟩, ⟨areaIndex (0,5,7),true,(119783/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(3753/31250)⟩, ⟨areaIndex (3,4,7),true,(85161/250000)⟩, ⟨areaIndex (4,5,7),true,(26967/200000)⟩,
   ⟨areaIndex (0,2,7),true,(106101/1000000)⟩, ⟨areaIndex (3,8,9),true,(132297/1000000)⟩, ⟨areaIndex (2,4,8),false,(81003/250000)⟩,
   ⟨areaIndex (2,3,8),true,(17787/125000)⟩, ⟨areaIndex (1,4,8),false,(461847/1000000)⟩, ⟨areaIndex (1,3,8),true,(135563/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[114, 27, 33, 32, 148, 137, 48],⟨areaIndex (2,7,9),true,(143231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[113, 121, 32, 34, 53, 1, 123],⟨areaIndex (4,7,8),true,(23033/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[64, 62, 63, 135, 168, 165, 59],⟨areaIndex (0,1,7),true,(63141/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[113, 3, 129, 131, 18, 17],⟨areaIndex (2,5,8),false,(588539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[113, 126, 11, 132, 34, 139, 3],⟨areaIndex (2,7,8),true,(54541/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[114, 127, 12, 133, 32, 10, 125],⟨areaIndex (5,7,8),true,(10761/100000)⟩⟩,
   .support 52 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [54, 20] ⟨areaIndex (2,4,9),true,(202109/1000000)⟩, .regular ⟨.polynomial 26,[159, 5],⟨areaIndex (0,3,4),true,(143003/200000)⟩⟩,
   .regular ⟨.polynomial 27,[149, 11],⟨areaIndex (1,3,4),true,(359973/500000)⟩⟩, .regular ⟨.polynomial 28,[6, 161, 150],⟨areaIndex (0,1,8),true,(156141/500000)⟩⟩,
   .regular ⟨.polynomial 53,[16, 45, 145],⟨areaIndex (0,2,4),true,(400883/1000000)⟩⟩, .regular ⟨.polynomial 29,[17, 163, 6],⟨areaIndex (0,2,8),true,(308183/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(308183/1000000)⟩, ⟨areaIndex (0,2,4),true,(400883/1000000)⟩, ⟨areaIndex (0,1,8),true,(156141/500000)⟩,
   ⟨areaIndex (1,3,4),true,(359973/500000)⟩, ⟨areaIndex (0,3,4),true,(143003/200000)⟩, ⟨areaIndex (2,4,9),true,(202109/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(10761/100000)⟩, ⟨areaIndex (2,7,8),true,(54541/500000)⟩, ⟨areaIndex (2,5,8),false,(588539/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(63141/500000)⟩, ⟨areaIndex (4,7,8),true,(23033/200000)⟩, ⟨areaIndex (2,7,9),true,(143231/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 30,[168, 14, 39],⟨areaIndex (0,3,5),true,(355299/1000000)⟩⟩, .regular ⟨.polynomial 31,[169, 165, 16],⟨areaIndex (0,3,8),true,(19131/62500)⟩⟩,
   .regular ⟨.polynomial 32,[26, 159, 149],⟨areaIndex (1,2,4),true,(76489/250000)⟩⟩, .regular ⟨.polynomial 33,[160, 156, 13],⟨areaIndex (1,4,8),true,(60233/200000)⟩⟩,
   .regular ⟨.polynomial 35,[25, 44, 144],⟨areaIndex (2,3,4),true,(330299/1000000)⟩⟩, .regular ⟨.polynomial 36,[152, 150, 22],⟨areaIndex (2,4,5),true,(64167/200000)⟩⟩,
   .regular ⟨.polynomial 37,[151, 17, 138],⟨areaIndex (2,5,9),true,(329231/1000000)⟩⟩, .regular ⟨.polynomial 38,[147, 145, 19],⟨areaIndex (3,4,5),true,(296461/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[148, 27, 142],⟨areaIndex (3,4,9),true,(318297/1000000)⟩⟩, .regular ⟨.polynomial 40,[180, 173, 9, 177, 22],⟨areaIndex (0,2,7),true,(22317/200000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 62, 170, 13, 135],⟨areaIndex (1,2,3),true,(122109/1000000)⟩⟩, .regular ⟨.polynomial 4,[182, 151, 9, 6, 142],⟨areaIndex (2,3,8),true,(145949/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(145949/1000000)⟩, ⟨areaIndex (1,2,3),true,(122109/1000000)⟩, ⟨areaIndex (0,2,7),true,(22317/200000)⟩,
   ⟨areaIndex (3,4,9),true,(318297/1000000)⟩, ⟨areaIndex (3,4,5),true,(296461/1000000)⟩, ⟨areaIndex (2,5,9),true,(329231/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(64167/200000)⟩, ⟨areaIndex (2,3,4),true,(330299/1000000)⟩, ⟨areaIndex (1,4,8),true,(60233/200000)⟩,
   ⟨areaIndex (1,2,4),true,(76489/250000)⟩, ⟨areaIndex (0,3,8),true,(19131/62500)⟩, ⟨areaIndex (0,3,5),true,(355299/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 5,[183, 3, 16, 161, 37],⟨areaIndex (0,3,9),true,(210643/1000000)⟩⟩, .regular ⟨.polynomial 41,[11, 4, 0, 153, 144],⟨areaIndex (3,8,9),true,(17231/125000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 5, 17, 163, 39],⟨areaIndex (1,3,9),true,(38563/250000)⟩⟩, .regular ⟨.polynomial 42,[165, 6, 164, 7, 40],⟨areaIndex (3,5,9),true,(233173/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[44, 8, 182, 19, 147],⟨areaIndex (1,4,5),true,(134879/1000000)⟩⟩, .regular ⟨.polynomial 8,[45, 157, 21, 13, 144],⟨areaIndex (0,4,8),true,(128727/500000)⟩⟩,
   .regular ⟨.polynomial 54,[19, 152, 0, 23, 147],⟨areaIndex (2,4,8),true,(101473/1000000)⟩⟩, .regular ⟨.polynomial 43,[2, 159, 15, 11, 146],⟨areaIndex (4,5,8),true,(113857/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[23, 184, 160, 29, 16, 188, 54],⟨areaIndex (0,4,7),true,(211869/1000000)⟩⟩, .regular ⟨.polynomial 44,[12, 30, 54, 189, 6, 0, 148],⟨areaIndex (0,7,9),true,(12607/100000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 31, 188, 66, 21, 179, 153],⟨areaIndex (1,5,7),true,(107237/1000000)⟩⟩, .regular ⟨.polynomial 12,[27, 176, 163, 32, 21, 180, 59],⟨areaIndex (1,3,7),true,(58623/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(58623/250000)⟩, ⟨areaIndex (1,5,7),true,(107237/1000000)⟩, ⟨areaIndex (0,7,9),true,(12607/100000)⟩,
   ⟨areaIndex (0,4,7),true,(211869/1000000)⟩, ⟨areaIndex (4,5,8),true,(113857/1000000)⟩, ⟨areaIndex (2,4,8),true,(101473/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(128727/500000)⟩, ⟨areaIndex (1,4,5),true,(134879/1000000)⟩, ⟨areaIndex (3,5,9),true,(233173/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(38563/250000)⟩, ⟨areaIndex (3,8,9),true,(17231/125000)⟩, ⟨areaIndex (0,3,9),true,(210643/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 46,[8, 48, 17, 0, 173, 1, 51],⟨areaIndex (1,7,9),true,(163091/1000000)⟩⟩, .regular ⟨.polynomial 47,[29, 36, 16, 15, 12, 172, 154],⟨areaIndex (2,3,7),true,(2237/12500)⟩⟩,
   .regular ⟨.polynomial 48,[10, 173, 19, 42, 175, 43, 53],⟨areaIndex (4,7,9),true,(8293/40000)⟩⟩, .regular ⟨.polynomial 49,[177, 161, 20, 167, 176, 7, 47],⟨areaIndex (3,5,9),true,(61641/250000)⟩⟩,
   .regular ⟨.polynomial 13,[32, 160, 19, 42, 15, 45, 157],⟨areaIndex (3,5,7),true,(37783/250000)⟩⟩, .regular ⟨.polynomial 15,[19, 8, 176],⟨areaIndex (0,2,4),true,(208227/500000)⟩⟩,
   .regular ⟨.polynomial 50,[20, 194, 37],⟨areaIndex (0,2,8),true,(313667/1000000)⟩⟩, .regular ⟨.polynomial 16,[162, 29, 171],⟨areaIndex (0,4,8),false,(112451/250000)⟩⟩,
   .regular ⟨.polynomial 17,[200, 46, 3],⟨areaIndex (0,3,5),true,(72783/200000)⟩⟩, .regular ⟨.polynomial 18,[160, 29, 173],⟨areaIndex (1,3,8),false,(31261/62500)⟩⟩,
   .regular ⟨.polynomial 19,[191, 9, 7],⟨areaIndex (1,4,9),true,(57927/125000)⟩⟩, .regular ⟨.polynomial 20,[23, 16, 175],⟨areaIndex (2,3,4),true,(170211/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(170211/500000)⟩, ⟨areaIndex (1,4,9),true,(57927/125000)⟩, ⟨areaIndex (1,3,8),false,(31261/62500)⟩,
   ⟨areaIndex (0,3,5),true,(72783/200000)⟩, ⟨areaIndex (0,4,8),false,(112451/250000)⟩, ⟨areaIndex (0,2,8),true,(313667/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(208227/500000)⟩, ⟨areaIndex (3,5,7),true,(37783/250000)⟩, ⟨areaIndex (3,5,9),true,(61641/250000)⟩,
   ⟨areaIndex (4,7,9),true,(8293/40000)⟩, ⟨areaIndex (2,3,7),true,(2237/12500)⟩, ⟨areaIndex (1,7,9),true,(163091/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 55,[10, 181, 7],⟨areaIndex (2,3,5),true,(105773/250000)⟩⟩, .regular ⟨.polynomial 21,[177, 175, 17],⟨areaIndex (3,4,5),true,(299857/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[178, 24, 172],⟨areaIndex (3,4,9),true,(40481/125000)⟩⟩, .support 51 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [41, 52] ⟨areaIndex (0,1,3),true,(536/3125)⟩,
   .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [42, 62] ⟨areaIndex (0,1,4),true,(85649/500000)⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,5),false,(700143/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[5],⟨areaIndex (3,4,5),false,(144227/250000)⟩⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (2,4,5),false,(329789/500000)⟩⟩,
   .regular ⟨.polynomial 25,[38],⟨areaIndex (2,3,4),false,(135833/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[176, 61, 24, 213, 223, 34, 42],⟨areaIndex (1,2,7),true,(24719/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[177, 186, 28, 44, 6, 49],⟨areaIndex (1,3,8),true,(69597/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[178, 187, 29, 45, 6, 174],⟨areaIndex (1,4,8),false,(113779/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(113779/250000)⟩, ⟨areaIndex (1,3,8),true,(69597/250000)⟩, ⟨areaIndex (1,2,7),true,(24719/200000)⟩,
   ⟨areaIndex (2,3,4),false,(135833/200000)⟩, ⟨areaIndex (2,4,5),false,(329789/500000)⟩, ⟨areaIndex (3,4,5),false,(144227/250000)⟩,
   ⟨areaIndex (2,3,5),false,(700143/1000000)⟩, ⟨areaIndex (0,1,4),true,(85649/500000)⟩, ⟨areaIndex (0,1,3),true,(536/3125)⟩,
   ⟨areaIndex (3,4,9),true,(40481/125000)⟩, ⟨areaIndex (3,4,5),true,(299857/1000000)⟩, ⟨areaIndex (2,3,5),true,(105773/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[179, 188, 30, 46, 219, 12],⟨areaIndex (2,3,8),true,(149599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[180, 189, 31, 47, 19, 4],⟨areaIndex (2,4,8),false,(78561/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[181, 190, 32, 48, 37, 11],⟨areaIndex (3,8,9),true,(139849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, false⟩,[64, 66, 215, 219, 222, 20],⟨areaIndex (0,2,7),true,(28173/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[65, 67, 216, 220, 218, 14, 32],⟨areaIndex (4,5,7),true,(69463/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[181, 185, 31, 67, 57, 15, 14],⟨areaIndex (3,4,7),true,(346987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[182, 186, 32, 68, 52, 192, 3],⟨areaIndex (3,7,8),true,(121891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[182, 1, 212, 31, 230, 22, 221],⟨areaIndex (0,5,7),true,(121171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[183, 196, 52, 9, 16, 187],⟨areaIndex (0,3,8),false,(456927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[184, 197, 53, 10, 40, 19],⟨areaIndex (4,5,8),true,(115001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[184, 29, 35, 34, 218, 207, 51],⟨areaIndex (2,7,9),true,(9309/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[183, 191, 34, 36, 55, 1, 193],⟨areaIndex (4,7,8),true,(5829/50000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(5829/50000)⟩, ⟨areaIndex (2,7,9),true,(9309/62500)⟩, ⟨areaIndex (4,5,8),true,(115001/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(456927/1000000)⟩, ⟨areaIndex (0,5,7),true,(121171/1000000)⟩, ⟨areaIndex (3,7,8),true,(121891/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(346987/1000000)⟩, ⟨areaIndex (4,5,7),true,(69463/500000)⟩, ⟨areaIndex (0,2,7),true,(28173/250000)⟩,
   ⟨areaIndex (3,8,9),true,(139849/1000000)⟩, ⟨areaIndex (2,4,8),false,(78561/250000)⟩, ⟨areaIndex (2,3,8),true,(149599/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[68, 66, 67, 205, 238, 235, 62],⟨areaIndex (0,1,7),true,(2553/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[18, 3, 199, 201, 19, 17],⟨areaIndex (2,5,8),false,(290369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[183, 196, 11, 202, 36, 209, 3],⟨areaIndex (2,7,8),true,(22403/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[184, 197, 12, 203, 34, 10, 195],⟨areaIndex (5,7,8),true,(27511/250000)⟩⟩,
   .support 52 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [57, 20] ⟨areaIndex (2,4,9),true,(8473/40000)⟩, .regular ⟨.polynomial 26,[229, 5],⟨areaIndex (0,3,4),true,(71643/100000)⟩⟩,
   .regular ⟨.polynomial 27,[219, 11],⟨areaIndex (1,3,4),true,(721741/1000000)⟩⟩, .regular ⟨.polynomial 28,[6, 231, 220],⟨areaIndex (0,1,8),true,(6273/20000)⟩⟩,
   .regular ⟨.polynomial 53,[16, 47, 215],⟨areaIndex (0,2,4),true,(417561/1000000)⟩⟩, .regular ⟨.polynomial 29,[17, 233, 6],⟨areaIndex (0,2,8),true,(317707/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[238, 14, 41],⟨areaIndex (0,3,5),true,(365303/1000000)⟩⟩, .regular ⟨.polynomial 31,[239, 235, 16],⟨areaIndex (0,3,8),true,(307891/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(307891/1000000)⟩, ⟨areaIndex (0,3,5),true,(365303/1000000)⟩, ⟨areaIndex (0,2,8),true,(317707/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(417561/1000000)⟩, ⟨areaIndex (0,1,8),true,(6273/20000)⟩, ⟨areaIndex (1,3,4),true,(721741/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(71643/100000)⟩, ⟨areaIndex (2,4,9),true,(8473/40000)⟩, ⟨areaIndex (5,7,8),true,(27511/250000)⟩,
   ⟨areaIndex (2,7,8),true,(22403/200000)⟩, ⟨areaIndex (2,5,8),false,(290369/500000)⟩, ⟨areaIndex (0,1,7),true,(2553/20000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 32,[26, 229, 219],⟨areaIndex (1,2,4),true,(61919/200000)⟩⟩, .regular ⟨.polynomial 33,[230, 226, 13],⟨areaIndex (1,4,8),true,(15129/50000)⟩⟩,
   .regular ⟨.polynomial 35,[25, 55, 214],⟨areaIndex (2,3,4),true,(43009/125000)⟩⟩, .regular ⟨.polynomial 36,[222, 220, 22],⟨areaIndex (2,4,5),true,(162463/500000)⟩⟩,
   .regular ⟨.polynomial 37,[221, 17, 208],⟨areaIndex (2,5,9),true,(10467/31250)⟩⟩, .regular ⟨.polynomial 38,[217, 215, 19],⟨areaIndex (3,4,5),true,(301001/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[218, 27, 212],⟨areaIndex (3,4,9),true,(325849/1000000)⟩⟩, .regular ⟨.polynomial 40,[250, 243, 9, 247, 22],⟨areaIndex (0,2,7),true,(28637/250000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 65, 240, 13, 205],⟨areaIndex (1,2,3),true,(128449/1000000)⟩⟩, .regular ⟨.polynomial 4,[252, 221, 9, 6, 212],⟨areaIndex (2,3,8),true,(151643/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[253, 3, 16, 231, 37],⟨areaIndex (0,3,9),true,(215691/1000000)⟩⟩, .regular ⟨.polynomial 41,[11, 4, 0, 223, 214],⟨areaIndex (3,8,9),true,(141813/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(141813/1000000)⟩, ⟨areaIndex (0,3,9),true,(215691/1000000)⟩, ⟨areaIndex (2,3,8),true,(151643/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(128449/1000000)⟩, ⟨areaIndex (0,2,7),true,(28637/250000)⟩, ⟨areaIndex (3,4,9),true,(325849/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(301001/1000000)⟩, ⟨areaIndex (2,5,9),true,(10467/31250)⟩, ⟨areaIndex (2,4,5),true,(162463/500000)⟩,
   ⟨areaIndex (2,3,4),true,(43009/125000)⟩, ⟨areaIndex (1,4,8),true,(15129/50000)⟩, ⟨areaIndex (1,2,4),true,(61919/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 6,[3, 5, 17, 233, 39],⟨areaIndex (1,3,9),true,(160457/1000000)⟩⟩, .regular ⟨.polynomial 7,[44, 7, 251, 18, 216],⟨areaIndex (1,4,5),true,(139807/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[45, 226, 20, 12, 213],⟨areaIndex (0,4,8),true,(1301/5000)⟩⟩, .regular ⟨.polynomial 54,[18, 221, 0, 22, 216],⟨areaIndex (2,4,8),true,(53369/500000)⟩⟩,
   .regular ⟨.polynomial 43,[2, 228, 14, 10, 215],⟨areaIndex (4,5,8),true,(58187/500000)⟩⟩, .regular ⟨.polynomial 11,[22, 253, 229, 28, 15, 257, 55],⟨areaIndex (0,4,7),true,(214191/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 29, 55, 258, 5, 0, 217],⟨areaIndex (0,7,9),true,(66563/500000)⟩⟩, .regular ⟨.polynomial 45,[13, 30, 257, 67, 20, 248, 222],⟨areaIndex (1,5,7),true,(110971/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[26, 245, 232, 31, 20, 249, 60],⟨areaIndex (1,3,7),true,(238177/1000000)⟩⟩, .regular ⟨.polynomial 46,[65, 47, 16, 0, 242, 1, 51],⟨areaIndex (1,7,9),true,(10763/62500)⟩⟩,
   .regular ⟨.polynomial 47,[28, 35, 15, 14, 11, 241, 223],⟨areaIndex (2,3,7),true,(46607/250000)⟩⟩, .regular ⟨.polynomial 48,[67, 242, 18, 41, 244, 42, 53],⟨areaIndex (4,7,9),true,(217201/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(217201/1000000)⟩, ⟨areaIndex (2,3,7),true,(46607/250000)⟩, ⟨areaIndex (1,7,9),true,(10763/62500)⟩,
   ⟨areaIndex (1,3,7),true,(238177/1000000)⟩, ⟨areaIndex (1,5,7),true,(110971/1000000)⟩, ⟨areaIndex (0,7,9),true,(66563/500000)⟩,
   ⟨areaIndex (0,4,7),true,(214191/1000000)⟩, ⟨areaIndex (4,5,8),true,(58187/500000)⟩, ⟨areaIndex (2,4,8),true,(53369/500000)⟩,
   ⟨areaIndex (0,4,8),true,(1301/5000)⟩, ⟨areaIndex (1,4,5),true,(139807/1000000)⟩, ⟨areaIndex (1,3,9),true,(160457/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 49,[59, 230, 19, 236, 245, 7, 46],⟨areaIndex (3,5,9),true,(12939/50000)⟩⟩, .regular ⟨.polynomial 13,[31, 229, 18, 41, 14, 44, 226],⟨areaIndex (3,5,7),true,(154599/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[18, 8, 245],⟨areaIndex (0,2,4),true,(421739/1000000)⟩⟩, .regular ⟨.polynomial 50,[19, 263, 36],⟨areaIndex (0,2,8),true,(319563/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[231, 28, 240],⟨areaIndex (0,4,8),false,(448009/1000000)⟩⟩, .regular ⟨.polynomial 17,[269, 45, 3],⟨areaIndex (0,3,5),true,(36877/100000)⟩⟩,
   .regular ⟨.polynomial 18,[229, 28, 242],⟨areaIndex (1,3,8),false,(498761/1000000)⟩⟩, .regular ⟨.polynomial 19,[260, 9, 7],⟨areaIndex (1,4,9),true,(482409/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[22, 16, 244],⟨areaIndex (2,3,4),true,(351381/1000000)⟩⟩, .regular ⟨.polynomial 55,[10, 250, 7],⟨areaIndex (2,3,5),true,(434027/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[246, 244, 17],⟨areaIndex (3,4,5),true,(151187/500000)⟩⟩, .regular ⟨.polynomial 22,[247, 23, 241],⟨areaIndex (3,4,9),true,(327813/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(327813/1000000)⟩, ⟨areaIndex (3,4,5),true,(151187/500000)⟩, ⟨areaIndex (2,3,5),true,(434027/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(351381/1000000)⟩, ⟨areaIndex (1,4,9),true,(482409/1000000)⟩, ⟨areaIndex (1,3,8),false,(498761/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(36877/100000)⟩, ⟨areaIndex (0,4,8),false,(448009/1000000)⟩, ⟨areaIndex (0,2,8),true,(319563/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(421739/1000000)⟩, ⟨areaIndex (3,5,7),true,(154599/1000000)⟩, ⟨areaIndex (3,5,9),true,(12939/50000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.support 51 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [40, 51] ⟨areaIndex (0,1,3),true,(43389/250000)⟩, .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [41, 61] ⟨areaIndex (0,1,4),true,(5441/31250)⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,5),false,(348813/500000)⟩⟩, .regular ⟨.polynomial 24,[5],⟨areaIndex (3,4,5),false,(565973/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[7],⟨areaIndex (2,4,5),false,(648619/1000000)⟩⟩, .regular ⟨.polynomial 25,[37],⟨areaIndex (2,3,4),false,(337537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[245, 254, 27, 42, 5, 47],⟨areaIndex (1,3,8),true,(17549/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[246, 255, 28, 43, 5, 242],⟨areaIndex (1,4,8),false,(452917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[247, 256, 29, 44, 287, 11],⟨areaIndex (2,3,8),true,(77147/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[248, 257, 30, 45, 18, 3],⟨areaIndex (2,4,8),false,(310069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[249, 258, 31, 46, 35, 10],⟨areaIndex (3,8,9),true,(5701/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, false⟩,[62, 64, 283, 287, 290, 19],⟨areaIndex (0,2,7),true,(4597/40000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(4597/40000)⟩, ⟨areaIndex (3,8,9),true,(5701/40000)⟩, ⟨areaIndex (2,4,8),false,(310069/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(77147/500000)⟩, ⟨areaIndex (1,4,8),false,(452917/1000000)⟩, ⟨areaIndex (1,3,8),true,(17549/62500)⟩,
   ⟨areaIndex (2,3,4),false,(337537/500000)⟩, ⟨areaIndex (2,4,5),false,(648619/1000000)⟩, ⟨areaIndex (3,4,5),false,(565973/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(348813/500000)⟩, ⟨areaIndex (0,1,4),true,(5441/31250)⟩, ⟨areaIndex (0,1,3),true,(43389/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[63, 65, 284, 288, 286, 13, 31],⟨areaIndex (4,5,7),true,(35093/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[250, 25, 30, 31, 299, 48, 281],⟨areaIndex (1,2,7),true,(125759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[250, 254, 31, 66, 56, 15, 14],⟨areaIndex (3,4,7),true,(43703/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[251, 255, 32, 67, 51, 261, 4],⟨areaIndex (3,7,8),true,(122523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[251, 1, 281, 31, 299, 22, 290],⟨areaIndex (0,5,7),true,(30419/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[252, 265, 51, 10, 16, 256],⟨areaIndex (0,3,8),false,(113843/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[253, 266, 52, 11, 40, 19],⟨areaIndex (4,5,8),true,(116839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[253, 29, 35, 34, 287, 276, 50],⟨areaIndex (2,7,9),true,(151197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,3,9, true⟩,[12, 68, 281, 285, 43, 20, 9],⟨areaIndex (3,7,9),true,(92593/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[253, 261, 35, 37, 55, 2, 263],⟨areaIndex (4,7,8),true,(117247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[68, 66, 67, 275, 308, 305, 62],⟨areaIndex (0,1,7),true,(25667/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[19, 4, 269, 271, 20, 18],⟨areaIndex (2,5,8),false,(574941/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(574941/1000000)⟩, ⟨areaIndex (0,1,7),true,(25667/200000)⟩, ⟨areaIndex (4,7,8),true,(117247/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(92593/500000)⟩, ⟨areaIndex (2,7,9),true,(151197/1000000)⟩, ⟨areaIndex (4,5,8),true,(116839/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(113843/250000)⟩, ⟨areaIndex (0,5,7),true,(30419/250000)⟩, ⟨areaIndex (3,7,8),true,(122523/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(43703/125000)⟩, ⟨areaIndex (1,2,7),true,(125759/1000000)⟩, ⟨areaIndex (4,5,7),true,(35093/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[253, 266, 13, 272, 37, 279, 4],⟨areaIndex (2,7,8),true,(56659/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[254, 267, 14, 273, 35, 12, 265],⟨areaIndex (5,7,8),true,(110983/1000000)⟩⟩,
   .support 52 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [57, 21] ⟨areaIndex (2,4,9),true,(43497/200000)⟩, .regular ⟨.polynomial 26,[299, 5],⟨areaIndex (0,3,4),true,(717097/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[289, 12],⟨areaIndex (1,3,4),true,(722373/1000000)⟩⟩, .regular ⟨.polynomial 28,[6, 301, 290],⟨areaIndex (0,1,8),true,(62867/200000)⟩⟩,
   .regular ⟨.polynomial 53,[18, 48, 285],⟨areaIndex (0,2,4),true,(105529/250000)⟩⟩, .regular ⟨.polynomial 29,[19, 303, 6],⟨areaIndex (0,2,8),true,(321243/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[308, 15, 42],⟨areaIndex (0,3,5),true,(14771/40000)⟩⟩, .regular ⟨.polynomial 31,[309, 305, 17],⟨areaIndex (0,3,8),true,(308523/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[20, 299, 289],⟨areaIndex (1,2,4),true,(311759/1000000)⟩⟩, .regular ⟨.polynomial 33,[300, 296, 13],⟨areaIndex (1,4,8),true,(303247/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(303247/1000000)⟩, ⟨areaIndex (1,2,4),true,(311759/1000000)⟩, ⟨areaIndex (0,3,8),true,(308523/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(14771/40000)⟩, ⟨areaIndex (0,2,8),true,(321243/1000000)⟩, ⟨areaIndex (0,2,4),true,(105529/250000)⟩,
   ⟨areaIndex (0,1,8),true,(62867/200000)⟩, ⟨areaIndex (1,3,4),true,(722373/1000000)⟩, ⟨areaIndex (0,3,4),true,(717097/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(43497/200000)⟩, ⟨areaIndex (5,7,8),true,(110983/1000000)⟩, ⟨areaIndex (2,7,8),true,(56659/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 35,[27, 56, 284],⟨areaIndex (2,3,4),true,(22127/62500)⟩⟩, .regular ⟨.polynomial 36,[292, 290, 24],⟨areaIndex (2,4,5),true,(81593/250000)⟩⟩,
   .regular ⟨.polynomial 37,[291, 18, 278],⟨areaIndex (2,5,9),true,(337197/1000000)⟩⟩, .regular ⟨.polynomial 38,[287, 285, 20],⟨areaIndex (3,4,5),true,(302839/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[288, 29, 282],⟨areaIndex (3,4,9),true,(13141/40000)⟩⟩, .regular ⟨.polynomial 40,[320, 313, 9, 317, 23],⟨areaIndex (0,2,7),true,(115661/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 65, 310, 13, 275],⟨areaIndex (1,2,3),true,(131051/1000000)⟩⟩, .regular ⟨.polynomial 4,[322, 291, 9, 6, 282],⟨areaIndex (2,3,8),true,(155519/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[323, 3, 16, 301, 38],⟨areaIndex (0,3,9),true,(109031/500000)⟩⟩, .regular ⟨.polynomial 41,[11, 4, 0, 293, 284],⟨areaIndex (3,8,9),true,(17911/125000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 5, 17, 303, 40],⟨areaIndex (1,3,9),true,(40823/250000)⟩⟩, .regular ⟨.polynomial 7,[45, 7, 321, 18, 286],⟨areaIndex (1,4,5),true,(141251/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(141251/1000000)⟩, ⟨areaIndex (1,3,9),true,(40823/250000)⟩, ⟨areaIndex (3,8,9),true,(17911/125000)⟩,
   ⟨areaIndex (0,3,9),true,(109031/500000)⟩, ⟨areaIndex (2,3,8),true,(155519/1000000)⟩, ⟨areaIndex (1,2,3),true,(131051/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(115661/1000000)⟩, ⟨areaIndex (3,4,9),true,(13141/40000)⟩, ⟨areaIndex (3,4,5),true,(302839/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(337197/1000000)⟩, ⟨areaIndex (2,4,5),true,(81593/250000)⟩, ⟨areaIndex (2,3,4),true,(22127/62500)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 8,[46, 296, 20, 12, 283],⟨areaIndex (0,4,8),true,(261253/1000000)⟩⟩, .regular ⟨.polynomial 54,[18, 291, 0, 22, 286],⟨areaIndex (2,4,8),true,(109153/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[2, 298, 14, 10, 285],⟨areaIndex (4,5,8),true,(29343/250000)⟩⟩, .regular ⟨.polynomial 56,[291, 23, 30, 325, 62, 69, 288],⟨areaIndex (3,5,7),true,(158307/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[23, 324, 300, 29, 16, 328, 57],⟨areaIndex (0,4,7),true,(3362/15625)⟩⟩, .regular ⟨.polynomial 44,[12, 30, 57, 329, 6, 0, 288],⟨areaIndex (0,7,9),true,(8537/62500)⟩⟩,
   .regular ⟨.polynomial 45,[14, 31, 328, 69, 21, 319, 293],⟨areaIndex (1,5,7),true,(112331/1000000)⟩⟩, .regular ⟨.polynomial 12,[27, 316, 303, 32, 21, 320, 62],⟨areaIndex (1,3,7),true,(239543/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[67, 42, 17, 0, 313, 1, 53],⟨areaIndex (1,7,9),true,(177407/1000000)⟩⟩, .regular ⟨.polynomial 47,[29, 37, 16, 15, 12, 312, 294],⟨areaIndex (2,3,7),true,(189391/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[69, 313, 19, 43, 315, 45, 55],⟨areaIndex (4,7,9),true,(222201/1000000)⟩⟩, .regular ⟨.polynomial 49,[61, 301, 20, 307, 316, 8, 49],⟨areaIndex (3,5,9),true,(266519/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(266519/1000000)⟩, ⟨areaIndex (4,7,9),true,(222201/1000000)⟩, ⟨areaIndex (2,3,7),true,(189391/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(177407/1000000)⟩, ⟨areaIndex (1,3,7),true,(239543/1000000)⟩, ⟨areaIndex (1,5,7),true,(112331/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(8537/62500)⟩, ⟨areaIndex (0,4,7),true,(3362/15625)⟩, ⟨areaIndex (3,5,7),true,(158307/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(29343/250000)⟩, ⟨areaIndex (2,4,8),true,(109153/1000000)⟩, ⟨areaIndex (0,4,8),true,(261253/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 15,[18, 7, 315],⟨areaIndex (0,2,4),true,(423829/1000000)⟩⟩, .regular ⟨.polynomial 50,[19, 333, 36],⟨areaIndex (0,2,8),true,(321979/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[301, 28, 310],⟨areaIndex (0,4,8),false,(447377/1000000)⟩⟩, .regular ⟨.polynomial 17,[339, 46, 11],⟨areaIndex (0,3,5),true,(372983/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[299, 28, 312],⟨areaIndex (1,3,8),false,(249047/500000)⟩⟩, .regular ⟨.polynomial 19,[330, 8, 6],⟨areaIndex (1,4,9),true,(7697/15625)⟩⟩,
   .regular ⟨.polynomial 20,[22, 16, 314],⟨areaIndex (2,3,4),true,(44709/125000)⟩⟩, .regular ⟨.polynomial 55,[9, 320, 15],⟨areaIndex (2,3,5),true,(220349/500000)⟩⟩,
   .regular ⟨.polynomial 21,[316, 314, 17],⟨areaIndex (3,4,5),true,(75843/250000)⟩⟩, .regular ⟨.polynomial 22,[317, 23, 311],⟨areaIndex (3,4,9),true,(41161/125000)⟩⟩,
   .support 51 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [40, 52] ⟨areaIndex (0,1,3),true,(174413/1000000)⟩, .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [41, 63] ⟨areaIndex (0,1,4),true,(2737/15625)⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(2737/15625)⟩, ⟨areaIndex (0,1,3),true,(174413/1000000)⟩, ⟨areaIndex (3,4,9),true,(41161/125000)⟩,
   ⟨areaIndex (3,4,5),true,(75843/250000)⟩, ⟨areaIndex (2,3,5),true,(220349/500000)⟩, ⟨areaIndex (2,3,4),true,(44709/125000)⟩,
   ⟨areaIndex (1,4,9),true,(7697/15625)⟩, ⟨areaIndex (1,3,8),false,(249047/500000)⟩, ⟨areaIndex (0,3,5),true,(372983/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(447377/1000000)⟩, ⟨areaIndex (0,2,8),true,(321979/1000000)⟩, ⟨areaIndex (0,2,4),true,(423829/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,5),false,(174157/250000)⟩⟩, .regular ⟨.polynomial 24,[5],⟨areaIndex (3,4,5),false,(279651/500000)⟩⟩,
   .regular ⟨.polynomial 25,[7],⟨areaIndex (2,4,5),false,(80291/125000)⟩⟩, .regular ⟨.polynomial 25,[37],⟨areaIndex (2,3,4),false,(168407/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[315, 324, 27, 42, 5, 47],⟨areaIndex (1,3,8),true,(56329/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[316, 325, 28, 43, 5, 312],⟨areaIndex (1,4,8),false,(90427/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[317, 326, 29, 44, 357, 11],⟨areaIndex (2,3,8),true,(78421/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[318, 327, 30, 45, 18, 3],⟨areaIndex (2,4,8),false,(9643/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[319, 328, 31, 46, 35, 10],⟨areaIndex (3,8,9),true,(28713/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, false⟩,[63, 65, 353, 357, 360, 19],⟨areaIndex (0,2,7),true,(115811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[64, 66, 354, 358, 356, 13, 31],⟨areaIndex (4,5,7),true,(140941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[320, 24, 29, 30, 369, 48, 351],⟨areaIndex (1,2,7),true,(31737/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(31737/250000)⟩, ⟨areaIndex (4,5,7),true,(140941/1000000)⟩, ⟨areaIndex (0,2,7),true,(115811/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(28713/200000)⟩, ⟨areaIndex (2,4,8),false,(9643/31250)⟩, ⟨areaIndex (2,3,8),true,(78421/500000)⟩,
   ⟨areaIndex (1,4,8),false,(90427/200000)⟩, ⟨areaIndex (1,3,8),true,(56329/200000)⟩, ⟨areaIndex (2,3,4),false,(168407/250000)⟩,
   ⟨areaIndex (2,4,5),false,(80291/125000)⟩, ⟨areaIndex (3,4,5),false,(279651/500000)⟩, ⟨areaIndex (2,3,5),false,(174157/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[320, 324, 30, 67, 56, 15, 14],⟨areaIndex (3,4,7),true,(87667/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[321, 325, 31, 68, 51, 331, 4],⟨areaIndex (3,7,8),true,(61381/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[321, 1, 351, 30, 369, 22, 360],⟨areaIndex (0,5,7),true,(61057/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[322, 335, 51, 10, 16, 326],⟨areaIndex (0,3,8),false,(9093/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[323, 336, 52, 11, 40, 19],⟨areaIndex (4,5,8),true,(117553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[323, 37, 34, 33, 357, 346, 50],⟨areaIndex (2,7,9),true,(38019/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,3,9, true⟩,[12, 68, 351, 355, 43, 20, 9],⟨areaIndex (3,7,9),true,(93441/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[323, 331, 34, 36, 55, 2, 333],⟨areaIndex (4,7,8),true,(1837/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[68, 66, 67, 345, 378, 375, 62],⟨areaIndex (0,1,7),true,(64401/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[19, 4, 339, 341, 20, 18],⟨areaIndex (2,5,8),false,(114353/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[323, 336, 13, 342, 36, 349, 4],⟨areaIndex (2,7,8),true,(113833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[324, 337, 14, 343, 43, 12, 335],⟨areaIndex (5,7,8),true,(27917/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(27917/250000)⟩, ⟨areaIndex (2,7,8),true,(113833/1000000)⟩, ⟨areaIndex (2,5,8),false,(114353/200000)⟩,
   ⟨areaIndex (0,1,7),true,(64401/500000)⟩, ⟨areaIndex (4,7,8),true,(1837/15625)⟩, ⟨areaIndex (3,7,9),true,(93441/500000)⟩,
   ⟨areaIndex (2,7,9),true,(38019/250000)⟩, ⟨areaIndex (4,5,8),true,(117553/1000000)⟩, ⟨areaIndex (0,3,8),false,(9093/20000)⟩,
   ⟨areaIndex (0,5,7),true,(61057/500000)⟩, ⟨areaIndex (3,7,8),true,(61381/500000)⟩, ⟨areaIndex (3,4,7),true,(87667/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.support 52 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [57, 21] ⟨areaIndex (2,4,9),true,(44019/200000)⟩, .regular ⟨.polynomial 26,[369, 5],⟨areaIndex (0,3,4),true,(358709/500000)⟩⟩,
   .regular ⟨.polynomial 27,[359, 12],⟨areaIndex (1,3,4),true,(180653/250000)⟩⟩, .regular ⟨.polynomial 28,[6, 371, 360],⟨areaIndex (0,1,8),true,(157401/500000)⟩⟩,
   .regular ⟨.polynomial 53,[18, 47, 355],⟨areaIndex (0,2,4),true,(423979/1000000)⟩⟩, .regular ⟨.polynomial 29,[19, 373, 6],⟨areaIndex (0,2,8),true,(80661/250000)⟩⟩,
   .regular ⟨.polynomial 30,[378, 15, 50],⟨areaIndex (0,3,5),true,(373421/1000000)⟩⟩, .regular ⟨.polynomial 31,[379, 375, 17],⟨areaIndex (0,3,8),true,(154381/500000)⟩⟩,
   .regular ⟨.polynomial 32,[20, 369, 359],⟨areaIndex (1,2,4),true,(78237/250000)⟩⟩, .regular ⟨.polynomial 33,[370, 366, 13],⟨areaIndex (1,4,8),true,(18973/62500)⟩⟩,
   .regular ⟨.polynomial 35,[27, 56, 354],⟨areaIndex (2,3,4),true,(71799/200000)⟩⟩, .regular ⟨.polynomial 36,[362, 360, 24],⟨areaIndex (2,4,5),true,(326941/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(326941/1000000)⟩, ⟨areaIndex (2,3,4),true,(71799/200000)⟩, ⟨areaIndex (1,4,8),true,(18973/62500)⟩,
   ⟨areaIndex (1,2,4),true,(78237/250000)⟩, ⟨areaIndex (0,3,8),true,(154381/500000)⟩, ⟨areaIndex (0,3,5),true,(373421/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(80661/250000)⟩, ⟨areaIndex (0,2,4),true,(423979/1000000)⟩, ⟨areaIndex (0,1,8),true,(157401/500000)⟩,
   ⟨areaIndex (1,3,4),true,(180653/250000)⟩, ⟨areaIndex (0,3,4),true,(358709/500000)⟩, ⟨areaIndex (2,4,9),true,(44019/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 37,[361, 18, 348],⟨areaIndex (2,5,9),true,(84519/250000)⟩⟩, .regular ⟨.polynomial 38,[357, 355, 20],⟨areaIndex (3,4,5),true,(303553/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[358, 29, 352],⟨areaIndex (3,4,9),true,(65913/200000)⟩⟩, .regular ⟨.polynomial 40,[390, 383, 9, 387, 23],⟨areaIndex (0,2,7),true,(116131/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 65, 380, 13, 345],⟨areaIndex (1,2,3),true,(132281/1000000)⟩⟩, .regular ⟨.polynomial 4,[392, 361, 9, 6, 352],⟨areaIndex (2,3,8),true,(9839/62500)⟩⟩,
   .regular ⟨.polynomial 5,[393, 3, 16, 371, 38],⟨areaIndex (0,3,9),true,(218953/1000000)⟩⟩, .regular ⟨.polynomial 41,[11, 4, 0, 363, 354],⟨areaIndex (3,8,9),true,(8991/62500)⟩⟩,
   .regular ⟨.polynomial 6,[3, 5, 17, 373, 40],⟨areaIndex (1,3,9),true,(164479/1000000)⟩⟩, .regular ⟨.polynomial 7,[45, 7, 391, 18, 356],⟨areaIndex (1,4,5),true,(141801/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[46, 366, 20, 12, 353],⟨areaIndex (0,4,8),true,(261729/1000000)⟩⟩, .regular ⟨.polynomial 54,[18, 361, 0, 22, 356],⟨areaIndex (2,4,8),true,(110243/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(110243/1000000)⟩, ⟨areaIndex (0,4,8),true,(261729/1000000)⟩, ⟨areaIndex (1,4,5),true,(141801/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(164479/1000000)⟩, ⟨areaIndex (3,8,9),true,(8991/62500)⟩, ⟨areaIndex (0,3,9),true,(218953/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(9839/62500)⟩, ⟨areaIndex (1,2,3),true,(132281/1000000)⟩, ⟨areaIndex (0,2,7),true,(116131/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(65913/200000)⟩, ⟨areaIndex (3,4,5),true,(303553/1000000)⟩, ⟨areaIndex (2,5,9),true,(84519/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 43,[2, 368, 14, 10, 355],⟨areaIndex (4,5,8),true,(117781/1000000)⟩⟩, .regular ⟨.polynomial 56,[361, 23, 30, 395, 61, 68, 358],⟨areaIndex (3,5,7),true,(160699/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[23, 394, 370, 29, 16, 398, 57],⟨areaIndex (0,4,7),true,(6739/31250)⟩⟩, .regular ⟨.polynomial 44,[12, 30, 57, 399, 6, 0, 358],⟨areaIndex (0,7,9),true,(34587/250000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 31, 398, 68, 21, 389, 363],⟨areaIndex (1,5,7),true,(113209/1000000)⟩⟩, .regular ⟨.polynomial 12,[27, 386, 373, 32, 21, 390, 62],⟨areaIndex (1,3,7),true,(48019/200000)⟩⟩,
   .regular ⟨.polynomial 46,[66, 42, 17, 0, 383, 1, 53],⟨areaIndex (1,7,9),true,(901/5000)⟩⟩, .regular ⟨.polynomial 47,[29, 37, 16, 15, 12, 382, 364],⟨areaIndex (2,3,7),true,(190569/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[68, 383, 19, 43, 385, 45, 55],⟨areaIndex (4,7,9),true,(3509/15625)⟩⟩, .regular ⟨.polynomial 49,[61, 371, 20, 377, 386, 8, 49],⟨areaIndex (3,5,9),true,(270207/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[406, 372, 402, 19, 26, 1, 367],⟨areaIndex (3,7,8),true,(123427/1000000)⟩⟩, .regular ⟨.polynomial 15,[19, 8, 386],⟨areaIndex (0,2,4),true,(424779/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(424779/1000000)⟩, ⟨areaIndex (3,7,8),true,(123427/1000000)⟩, ⟨areaIndex (3,5,9),true,(270207/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(3509/15625)⟩, ⟨areaIndex (2,3,7),true,(190569/1000000)⟩, ⟨areaIndex (1,7,9),true,(901/5000)⟩,
   ⟨areaIndex (1,3,7),true,(48019/200000)⟩, ⟨areaIndex (1,5,7),true,(113209/1000000)⟩, ⟨areaIndex (0,7,9),true,(34587/250000)⟩,
   ⟨areaIndex (0,4,7),true,(6739/31250)⟩, ⟨areaIndex (3,5,7),true,(160699/1000000)⟩, ⟨areaIndex (4,5,8),true,(117781/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 50,[20, 404, 37],⟨areaIndex (0,2,8),true,(80741/250000)⟩⟩, .regular ⟨.polynomial 17,[409, 46, 11],⟨areaIndex (0,3,5),true,(375813/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[410, 406, 3],⟨areaIndex (0,3,8),true,(309427/1000000)⟩⟩, .regular ⟨.polynomial 18,[370, 29, 383],⟨areaIndex (1,3,8),false,(497773/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[401, 9, 7],⟨areaIndex (1,4,9),true,(31111/62500)⟩⟩, .regular ⟨.polynomial 20,[23, 17, 385],⟨areaIndex (2,3,4),true,(360667/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[10, 391, 16],⟨areaIndex (2,3,5),true,(111067/250000)⟩⟩, .regular ⟨.polynomial 21,[387, 385, 18],⟨areaIndex (3,4,5),true,(303781/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[388, 24, 382],⟨areaIndex (3,4,9),true,(5154/15625)⟩⟩, .support 51 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [41, 53] ⟨areaIndex (0,1,3),true,(34979/200000)⟩,
   .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [42, 64] ⟨areaIndex (0,1,4),true,(175669/1000000)⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,5),false,(696219/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(696219/1000000)⟩, ⟨areaIndex (0,1,4),true,(175669/1000000)⟩, ⟨areaIndex (0,1,3),true,(34979/200000)⟩,
   ⟨areaIndex (3,4,9),true,(5154/15625)⟩, ⟨areaIndex (3,4,5),true,(303781/1000000)⟩, ⟨areaIndex (2,3,5),true,(111067/250000)⟩,
   ⟨areaIndex (2,3,4),true,(360667/1000000)⟩, ⟨areaIndex (1,4,9),true,(31111/62500)⟩, ⟨areaIndex (1,3,8),false,(497773/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(309427/1000000)⟩, ⟨areaIndex (0,3,5),true,(375813/1000000)⟩, ⟨areaIndex (0,2,8),true,(80741/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 24,[5],⟨areaIndex (3,4,5),false,(138933/250000)⟩⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (2,4,5),false,(639333/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[38],⟨areaIndex (2,3,4),false,(673059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[386, 395, 28, 12, 386],⟨areaIndex (0,4,8),false,(446473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[387, 396, 29, 13, 6, 49],⟨areaIndex (1,3,8),true,(141277/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[388, 397, 30, 14, 6, 384],⟨areaIndex (1,4,8),false,(56391/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[389, 398, 31, 15, 429, 12],⟨areaIndex (2,3,8),true,(79157/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[390, 399, 32, 16, 19, 4],⟨areaIndex (2,4,8),false,(61491/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[391, 400, 33, 17, 37, 11],⟨areaIndex (3,8,9),true,(7211/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, false⟩,[65, 22, 425, 429, 432, 20],⟨areaIndex (0,2,7),true,(116197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[66, 23, 426, 430, 428, 14, 33],⟨areaIndex (4,5,7),true,(2206/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[392, 26, 31, 32, 441, 50, 423],⟨areaIndex (1,2,7),true,(127571/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(127571/1000000)⟩, ⟨areaIndex (4,5,7),true,(2206/15625)⟩, ⟨areaIndex (0,2,7),true,(116197/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(7211/50000)⟩, ⟨areaIndex (2,4,8),false,(61491/200000)⟩, ⟨areaIndex (2,3,8),true,(79157/500000)⟩,
   ⟨areaIndex (1,4,8),false,(56391/125000)⟩, ⟨areaIndex (1,3,8),true,(141277/500000)⟩, ⟨areaIndex (0,4,8),false,(446473/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(673059/1000000)⟩, ⟨areaIndex (2,4,5),false,(639333/1000000)⟩, ⟨areaIndex (3,4,5),false,(138933/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[392, 396, 32, 69, 58, 16, 15],⟨areaIndex (3,4,7),true,(351103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[392, 0, 422, 31, 440, 23, 431],⟨areaIndex (0,5,7),true,(15301/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[393, 406, 52, 9, 16, 397],⟨areaIndex (0,3,8),false,(90859/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[394, 407, 53, 10, 41, 19],⟨areaIndex (4,5,8),true,(58929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[394, 38, 35, 34, 428, 417, 51],⟨areaIndex (2,7,9),true,(6097/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,3,9, true⟩,[11, 69, 422, 426, 44, 20, 8],⟨areaIndex (3,7,9),true,(23471/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[394, 402, 35, 37, 56, 2, 404],⟨areaIndex (4,7,8),true,(58863/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[69, 67, 68, 416, 449, 446, 63],⟨areaIndex (0,1,7),true,(129077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[19, 4, 410, 412, 20, 18],⟨areaIndex (2,5,8),false,(57019/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[394, 407, 12, 413, 37, 420, 4],⟨areaIndex (2,7,8),true,(57019/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[395, 408, 13, 414, 44, 11, 406],⟨areaIndex (5,7,8),true,(22417/200000)⟩⟩, .support 52 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [58, 21] ⟨areaIndex (2,4,9),true,(6913/31250)⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(6913/31250)⟩, ⟨areaIndex (5,7,8),true,(22417/200000)⟩, ⟨areaIndex (2,7,8),true,(57019/500000)⟩,
   ⟨areaIndex (2,5,8),false,(57019/100000)⟩, ⟨areaIndex (0,1,7),true,(129077/1000000)⟩, ⟨areaIndex (4,7,8),true,(58863/500000)⟩,
   ⟨areaIndex (3,7,9),true,(23471/125000)⟩, ⟨areaIndex (2,7,9),true,(6097/40000)⟩, ⟨areaIndex (4,5,8),true,(58929/500000)⟩,
   ⟨areaIndex (0,3,8),false,(90859/200000)⟩, ⟨areaIndex (0,5,7),true,(15301/125000)⟩, ⟨areaIndex (3,4,7),true,(351103/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 26,[440, 5],⟨areaIndex (0,3,4),true,(89697/125000)⟩⟩, .regular ⟨.polynomial 27,[430, 38],⟨areaIndex (1,3,4),true,(723277/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 442, 431],⟨areaIndex (0,1,8),true,(315077/1000000)⟩⟩, .regular ⟨.polynomial 53,[17, 48, 426],⟨areaIndex (0,2,4),true,(84969/200000)⟩⟩,
   .regular ⟨.polynomial 30,[448, 14, 50],⟨areaIndex (0,3,5),true,(376107/1000000)⟩⟩, .regular ⟨.polynomial 32,[17, 438, 428],⟨areaIndex (1,2,4),true,(313571/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[439, 435, 11],⟨areaIndex (1,4,8),true,(151863/500000)⟩⟩, .regular ⟨.polynomial 35,[24, 55, 423],⟨areaIndex (2,3,4),true,(361557/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[431, 429, 21],⟨areaIndex (2,4,5),true,(20449/62500)⟩⟩, .regular ⟨.polynomial 37,[430, 16, 417],⟨areaIndex (2,5,9),true,(13537/40000)⟩⟩,
   .regular ⟨.polynomial 38,[426, 424, 18],⟨areaIndex (3,4,5),true,(151929/500000)⟩⟩, .regular ⟨.polynomial 39,[427, 26, 421],⟨areaIndex (3,4,9),true,(16511/50000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(16511/50000)⟩, ⟨areaIndex (3,4,5),true,(151929/500000)⟩, ⟨areaIndex (2,5,9),true,(13537/40000)⟩,
   ⟨areaIndex (2,4,5),true,(20449/62500)⟩, ⟨areaIndex (2,3,4),true,(361557/1000000)⟩, ⟨areaIndex (1,4,8),true,(151863/500000)⟩,
   ⟨areaIndex (1,2,4),true,(313571/1000000)⟩, ⟨areaIndex (0,3,5),true,(376107/1000000)⟩, ⟨areaIndex (0,2,4),true,(84969/200000)⟩,
   ⟨areaIndex (0,1,8),true,(315077/1000000)⟩, ⟨areaIndex (1,3,4),true,(723277/1000000)⟩, ⟨areaIndex (0,3,4),true,(89697/125000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 2,[6, 63, 448, 10, 413],⟨areaIndex (1,2,3),true,(1661/12500)⟩⟩, .regular ⟨.polynomial 4,[460, 429, 46, 5, 420],⟨areaIndex (2,3,8),true,(158639/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[461, 2, 13, 439, 35],⟨areaIndex (0,3,9),true,(109699/500000)⟩⟩, .regular ⟨.polynomial 41,[48, 3, 0, 431, 422],⟨areaIndex (3,8,9),true,(72201/500000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 4, 14, 441, 37],⟨areaIndex (1,3,9),true,(165133/1000000)⟩⟩, .regular ⟨.polynomial 7,[42, 6, 459, 15, 424],⟨areaIndex (1,4,5),true,(142117/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[43, 434, 17, 11, 421],⟨areaIndex (0,4,8),true,(130981/500000)⟩⟩, .regular ⟨.polynomial 54,[15, 429, 0, 19, 424],⟨areaIndex (2,4,8),true,(110727/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[2, 436, 13, 9, 423],⟨areaIndex (4,5,8),true,(117971/1000000)⟩⟩, .regular ⟨.polynomial 56,[429, 20, 27, 463, 59, 66, 426],⟨areaIndex (3,5,7),true,(161859/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[9, 67, 14, 26, 16, 466, 425],⟨areaIndex (0,2,7),true,(11683/100000)⟩⟩, .regular ⟨.polynomial 11,[21, 463, 439, 27, 16, 467, 55],⟨areaIndex (0,4,7),true,(26999/125000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(26999/125000)⟩, ⟨areaIndex (0,2,7),true,(11683/100000)⟩, ⟨areaIndex (3,5,7),true,(161859/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(117971/1000000)⟩, ⟨areaIndex (2,4,8),true,(110727/1000000)⟩, ⟨areaIndex (0,4,8),true,(130981/500000)⟩,
   ⟨areaIndex (1,4,5),true,(142117/1000000)⟩, ⟨areaIndex (1,3,9),true,(165133/1000000)⟩, ⟨areaIndex (3,8,9),true,(72201/500000)⟩,
   ⟨areaIndex (0,3,9),true,(109699/500000)⟩, ⟨areaIndex (2,3,8),true,(158639/1000000)⟩, ⟨areaIndex (1,2,3),true,(1661/12500)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 44,[12, 28, 55, 468, 7, 0, 427],⟨areaIndex (0,7,9),true,(69651/500000)⟩⟩, .regular ⟨.polynomial 45,[14, 29, 467, 67, 20, 458, 432],⟨areaIndex (1,5,7),true,(113709/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[25, 455, 442, 30, 59, 459, 46],⟨areaIndex (1,3,7),true,(24081/100000)⟩⟩, .regular ⟨.polynomial 46,[65, 39, 17, 0, 452, 1, 51],⟨areaIndex (1,7,9),true,(36351/200000)⟩⟩,
   .regular ⟨.polynomial 47,[27, 35, 16, 5, 13, 451, 433],⟨areaIndex (2,3,7),true,(191277/1000000)⟩⟩, .regular ⟨.polynomial 48,[67, 452, 19, 40, 454, 42, 53],⟨areaIndex (4,7,9),true,(11281/50000)⟩⟩,
   .regular ⟨.polynomial 49,[59, 440, 20, 446, 455, 9, 46],⟨areaIndex (3,5,9),true,(54487/200000)⟩⟩, .regular ⟨.polynomial 57,[475, 441, 471, 19, 64, 1, 436],⟨areaIndex (3,7,8),true,(1938/15625)⟩⟩,
   .regular ⟨.polynomial 15,[9, 8, 455],⟨areaIndex (0,2,4),true,(212911/500000)⟩⟩, .regular ⟨.polynomial 17,[477, 43, 11],⟨areaIndex (0,3,5),true,(377267/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[478, 474, 2],⟨areaIndex (0,3,8),true,(19377/62500)⟩⟩, .regular ⟨.polynomial 18,[438, 28, 451],⟨areaIndex (1,3,8),false,(99523/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(99523/200000)⟩, ⟨areaIndex (0,3,8),true,(19377/62500)⟩, ⟨areaIndex (0,3,5),true,(377267/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(212911/500000)⟩, ⟨areaIndex (3,7,8),true,(1938/15625)⟩, ⟨areaIndex (3,5,9),true,(54487/200000)⟩,
   ⟨areaIndex (4,7,9),true,(11281/50000)⟩, ⟨areaIndex (2,3,7),true,(191277/1000000)⟩, ⟨areaIndex (1,7,9),true,(36351/200000)⟩,
   ⟨areaIndex (1,3,7),true,(24081/100000)⟩, ⟨areaIndex (1,5,7),true,(113709/1000000)⟩, ⟨areaIndex (0,7,9),true,(69651/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 19,[469, 8, 6],⟨areaIndex (1,4,9),true,(4003/8000)⟩⟩, .regular ⟨.polynomial 20,[23, 17, 453],⟨areaIndex (2,3,4),true,(181183/500000)⟩⟩,
   .regular ⟨.polynomial 55,[9, 459, 16],⟨areaIndex (2,3,5),true,(55767/125000)⟩⟩, .regular ⟨.polynomial 21,[455, 453, 18],⟨areaIndex (3,4,5),true,(303971/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[456, 24, 450],⟨areaIndex (3,4,9),true,(165201/500000)⟩⟩, .support 51 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [38, 50] ⟨areaIndex (0,1,3),true,(175157/1000000)⟩,
   .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [39, 60] ⟨areaIndex (0,1,4),true,(44033/250000)⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,5),false,(696029/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[5],⟨areaIndex (3,4,5),false,(69233/125000)⟩⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (2,4,5),false,(318817/500000)⟩⟩,
   .regular ⟨.polynomial 25,[37],⟨areaIndex (2,3,4),false,(42051/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[454, 463, 28, 12, 454],⟨areaIndex (0,4,8),false,(111467/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(111467/250000)⟩, ⟨areaIndex (2,3,4),false,(42051/62500)⟩, ⟨areaIndex (2,4,5),false,(318817/500000)⟩,
   ⟨areaIndex (3,4,5),false,(69233/125000)⟩, ⟨areaIndex (2,3,5),false,(696029/1000000)⟩, ⟨areaIndex (0,1,4),true,(44033/250000)⟩,
   ⟨areaIndex (0,1,3),true,(175157/1000000)⟩, ⟨areaIndex (3,4,9),true,(165201/500000)⟩, ⟨areaIndex (3,4,5),true,(303971/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(55767/125000)⟩, ⟨areaIndex (2,3,4),true,(181183/500000)⟩, ⟨areaIndex (1,4,9),true,(4003/8000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[455, 464, 29, 13, 6, 46],⟨areaIndex (1,3,8),true,(283341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[456, 465, 30, 14, 6, 452],⟨areaIndex (1,4,8),false,(11261/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[457, 466, 31, 15, 497, 12],⟨areaIndex (2,3,8),true,(19899/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[458, 467, 32, 16, 18, 4],⟨areaIndex (2,4,8),false,(153367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[459, 468, 33, 17, 37, 11],⟨areaIndex (3,8,9),true,(144703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[62, 21, 493, 497, 495, 13, 32],⟨areaIndex (4,5,7),true,(1413/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[459, 24, 29, 30, 508, 48, 490],⟨areaIndex (1,2,7),true,(31977/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[459, 463, 30, 65, 54, 15, 14],⟨areaIndex (3,4,7),true,(351347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[459, 0, 489, 29, 507, 22, 498],⟨areaIndex (0,5,7),true,(383/3125)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[460, 473, 50, 8, 15, 464],⟨areaIndex (0,3,8),false,(227059/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[461, 474, 51, 9, 40, 18],⟨areaIndex (4,5,8),true,(118009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[461, 37, 33, 32, 495, 484, 49],⟨areaIndex (2,7,9),true,(152687/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(152687/1000000)⟩, ⟨areaIndex (4,5,8),true,(118009/1000000)⟩, ⟨areaIndex (0,3,8),false,(227059/500000)⟩,
   ⟨areaIndex (0,5,7),true,(383/3125)⟩, ⟨areaIndex (3,4,7),true,(351347/1000000)⟩, ⟨areaIndex (1,2,7),true,(31977/250000)⟩,
   ⟨areaIndex (4,5,7),true,(1413/10000)⟩, ⟨areaIndex (3,8,9),true,(144703/1000000)⟩, ⟨areaIndex (2,4,8),false,(153367/500000)⟩,
   ⟨areaIndex (2,3,8),true,(19899/125000)⟩, ⟨areaIndex (1,4,8),false,(11261/25000)⟩, ⟨areaIndex (1,3,8),true,(283341/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,3,9, true⟩,[10, 65, 489, 493, 43, 19, 7],⟨areaIndex (3,7,9),true,(94191/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[461, 469, 33, 35, 54, 2, 471],⟨areaIndex (4,7,8),true,(117809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[65, 63, 64, 483, 516, 513, 59],⟨areaIndex (0,1,7),true,(129221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[18, 4, 477, 479, 19, 17],⟨areaIndex (2,5,8),false,(569353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[461, 474, 11, 480, 35, 487, 4],⟨areaIndex (2,7,8),true,(14271/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[462, 475, 12, 481, 43, 11, 473],⟨areaIndex (5,7,8),true,(56149/500000)⟩⟩,
   .support 52 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [56, 20] ⟨areaIndex (2,4,9),true,(44351/200000)⟩, .regular ⟨.polynomial 26,[507, 5],⟨areaIndex (0,3,4),true,(717659/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[497, 36],⟨areaIndex (1,3,4),true,(361941/500000)⟩⟩, .regular ⟨.polynomial 28,[6, 509, 498],⟨areaIndex (0,1,8),true,(315221/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[514, 13, 48],⟨areaIndex (0,3,5),true,(377419/1000000)⟩⟩, .regular ⟨.polynomial 32,[16, 504, 494],⟨areaIndex (1,2,4),true,(78477/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(78477/250000)⟩, ⟨areaIndex (0,3,5),true,(377419/1000000)⟩, ⟨areaIndex (0,1,8),true,(315221/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(361941/500000)⟩, ⟨areaIndex (0,3,4),true,(717659/1000000)⟩, ⟨areaIndex (2,4,9),true,(44351/200000)⟩,
   ⟨areaIndex (5,7,8),true,(56149/500000)⟩, ⟨areaIndex (2,7,8),true,(14271/125000)⟩, ⟨areaIndex (2,5,8),false,(569353/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(129221/1000000)⟩, ⟨areaIndex (4,7,8),true,(117809/1000000)⟩, ⟨areaIndex (3,7,9),true,(94191/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 33,[505, 501, 10],⟨areaIndex (1,4,8),true,(303809/1000000)⟩⟩, .regular ⟨.polynomial 35,[22, 53, 489],⟨areaIndex (2,3,4),true,(362919/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[497, 495, 20],⟨areaIndex (2,4,5),true,(3273/10000)⟩⟩, .regular ⟨.polynomial 37,[496, 15, 483],⟨areaIndex (2,5,9),true,(338687/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[492, 490, 17],⟨areaIndex (3,4,5),true,(304009/1000000)⟩⟩, .regular ⟨.polynomial 39,[493, 24, 487],⟨areaIndex (3,4,9),true,(330703/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 61, 514, 9, 479],⟨areaIndex (1,2,3),true,(26647/200000)⟩⟩, .regular ⟨.polynomial 4,[526, 495, 44, 5, 486],⟨areaIndex (2,3,8),true,(79697/500000)⟩⟩,
   .regular ⟨.polynomial 5,[527, 2, 12, 505, 33],⟨areaIndex (0,3,9),true,(43933/200000)⟩⟩, .regular ⟨.polynomial 41,[46, 3, 0, 497, 488],⟨areaIndex (3,8,9),true,(144843/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 4, 13, 507, 35],⟨areaIndex (1,3,9),true,(82773/500000)⟩⟩, .regular ⟨.polynomial 7,[40, 6, 525, 14, 490],⟨areaIndex (1,4,5),true,(7119/50000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(7119/50000)⟩, ⟨areaIndex (1,3,9),true,(82773/500000)⟩, ⟨areaIndex (3,8,9),true,(144843/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(43933/200000)⟩, ⟨areaIndex (2,3,8),true,(79697/500000)⟩, ⟨areaIndex (1,2,3),true,(26647/200000)⟩,
   ⟨areaIndex (3,4,9),true,(330703/1000000)⟩, ⟨areaIndex (3,4,5),true,(304009/1000000)⟩, ⟨areaIndex (2,5,9),true,(338687/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(3273/10000)⟩, ⟨areaIndex (2,3,4),true,(362919/1000000)⟩, ⟨areaIndex (1,4,8),true,(303809/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 8,[41, 500, 16, 11, 487],⟨areaIndex (0,4,8),true,(52421/200000)⟩⟩, .regular ⟨.polynomial 54,[52, 495, 0, 18, 490],⟨areaIndex (2,4,8),true,(55513/500000)⟩⟩,
   .regular ⟨.polynomial 43,[2, 502, 13, 9, 489],⟨areaIndex (4,5,8),true,(59039/500000)⟩⟩, .regular ⟨.polynomial 56,[495, 19, 26, 529, 56, 63, 492],⟨areaIndex (3,5,7),true,(32517/200000)⟩⟩,
   .regular ⟨.polynomial 59,[9, 64, 14, 25, 16, 532, 491],⟨areaIndex (0,2,7),true,(117257/1000000)⟩⟩, .regular ⟨.polynomial 11,[20, 529, 505, 26, 16, 533, 53],⟨areaIndex (0,4,7),true,(27027/125000)⟩⟩,
   .regular ⟨.polynomial 44,[12, 27, 53, 534, 7, 0, 493],⟨areaIndex (0,7,9),true,(139837/1000000)⟩⟩, .regular ⟨.polynomial 45,[14, 28, 533, 64, 20, 524, 498],⟨areaIndex (1,5,7),true,(22801/200000)⟩⟩,
   .regular ⟨.polynomial 12,[24, 521, 508, 29, 57, 525, 44],⟨areaIndex (1,3,7),true,(24131/100000)⟩⟩, .regular ⟨.polynomial 46,[62, 38, 17, 0, 518, 1, 49],⟨areaIndex (1,7,9),true,(91359/500000)⟩⟩,
   .regular ⟨.polynomial 47,[26, 34, 16, 5, 13, 517, 499],⟨areaIndex (2,3,7),true,(95879/500000)⟩⟩, .regular ⟨.polynomial 48,[64, 518, 19, 39, 520, 41, 51],⟨areaIndex (4,7,9),true,(113123/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(113123/500000)⟩, ⟨areaIndex (2,3,7),true,(95879/500000)⟩, ⟨areaIndex (1,7,9),true,(91359/500000)⟩,
   ⟨areaIndex (1,3,7),true,(24131/100000)⟩, ⟨areaIndex (1,5,7),true,(22801/200000)⟩, ⟨areaIndex (0,7,9),true,(139837/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(27027/125000)⟩, ⟨areaIndex (0,2,7),true,(117257/1000000)⟩, ⟨areaIndex (3,5,7),true,(32517/200000)⟩,
   ⟨areaIndex (4,5,8),true,(59039/500000)⟩, ⟨areaIndex (2,4,8),true,(55513/500000)⟩, ⟨areaIndex (0,4,8),true,(52421/200000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 49,[57, 506, 20, 512, 521, 9, 44],⟨areaIndex (3,5,9),true,(136877/500000)⟩⟩, .regular ⟨.polynomial 57,[541, 507, 537, 19, 62, 1, 502],⟨areaIndex (3,7,8),true,(124459/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 8, 521],⟨areaIndex (0,2,4),true,(426473/1000000)⟩⟩, .regular ⟨.polynomial 17,[543, 42, 11],⟨areaIndex (0,3,5),true,(75629/200000)⟩⟩,
   .regular ⟨.polynomial 58,[544, 540, 2],⟨areaIndex (0,3,8),true,(310459/1000000)⟩⟩, .regular ⟨.polynomial 18,[504, 28, 517],⟨areaIndex (1,3,8),false,(124383/250000)⟩⟩,
   .regular ⟨.polynomial 19,[535, 8, 6],⟨areaIndex (1,4,9),true,(125491/250000)⟩⟩, .regular ⟨.polynomial 20,[23, 17, 519],⟨areaIndex (2,3,4),true,(18171/50000)⟩⟩,
   .regular ⟨.polynomial 55,[9, 525, 16],⟨areaIndex (2,3,5),true,(447343/1000000)⟩⟩, .regular ⟨.polynomial 21,[521, 519, 18],⟨areaIndex (3,4,5),true,(152039/500000)⟩⟩,
   .regular ⟨.polynomial 22,[522, 24, 516],⟨areaIndex (3,4,9),true,(330843/1000000)⟩⟩, .support 51 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [37, 49] ⟨areaIndex (0,1,3),true,(175291/1000000)⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(175291/1000000)⟩, ⟨areaIndex (3,4,9),true,(330843/1000000)⟩, ⟨areaIndex (3,4,5),true,(152039/500000)⟩,
   ⟨areaIndex (2,3,5),true,(447343/1000000)⟩, ⟨areaIndex (2,3,4),true,(18171/50000)⟩, ⟨areaIndex (1,4,9),true,(125491/250000)⟩,
   ⟨areaIndex (1,3,8),false,(124383/250000)⟩, ⟨areaIndex (0,3,8),true,(310459/1000000)⟩, ⟨areaIndex (0,3,5),true,(75629/200000)⟩,
   ⟨areaIndex (0,2,4),true,(426473/1000000)⟩, ⟨areaIndex (3,7,8),true,(124459/1000000)⟩, ⟨areaIndex (3,5,9),true,(136877/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [38, 58] ⟨areaIndex (0,1,4),true,(7057/40000)⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,5),false,(347961/500000)⟩⟩,
   .regular ⟨.polynomial 24,[5],⟨areaIndex (3,4,5),false,(552657/1000000)⟩⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (2,4,5),false,(31829/50000)⟩⟩,
   .regular ⟨.polynomial 25,[37],⟨areaIndex (2,3,4),false,(6727/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[520, 529, 28, 12, 520],⟨areaIndex (0,4,8),false,(445441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[521, 530, 29, 13, 6, 45],⟨areaIndex (1,3,8),true,(283941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[522, 531, 30, 14, 6, 518],⟨areaIndex (1,4,8),false,(224979/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[523, 532, 31, 15, 17, 3],⟨areaIndex (2,4,8),false,(306263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[524, 533, 32, 16, 36, 10],⟨areaIndex (3,8,9),true,(7253/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[60, 20, 558, 562, 560, 12, 31],⟨areaIndex (4,5,7),true,(70681/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[524, 23, 28, 29, 573, 47, 555],⟨areaIndex (1,2,7),true,(4003/31250)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(4003/31250)⟩, ⟨areaIndex (4,5,7),true,(70681/500000)⟩, ⟨areaIndex (3,8,9),true,(7253/50000)⟩,
   ⟨areaIndex (2,4,8),false,(306263/1000000)⟩, ⟨areaIndex (1,4,8),false,(224979/500000)⟩, ⟨areaIndex (1,3,8),true,(283941/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(445441/1000000)⟩, ⟨areaIndex (2,3,4),false,(6727/10000)⟩, ⟨areaIndex (2,4,5),false,(31829/50000)⟩,
   ⟨areaIndex (3,4,5),false,(552657/1000000)⟩, ⟨areaIndex (2,3,5),false,(347961/500000)⟩, ⟨areaIndex (0,1,4),true,(7057/40000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[524, 528, 29, 63, 52, 14, 13],⟨areaIndex (3,4,7),true,(351503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[524, 0, 554, 28, 572, 21, 563],⟨areaIndex (0,5,7),true,(122651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[525, 538, 49, 7, 14, 529],⟨areaIndex (0,3,8),false,(18161/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[526, 539, 50, 8, 39, 17],⟨areaIndex (4,5,8),true,(118101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[526, 36, 32, 31, 560, 549, 48],⟨areaIndex (2,7,9),true,(1223/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,3,9, true⟩,[9, 63, 554, 558, 42, 18, 7],⟨areaIndex (3,7,9),true,(94411/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[526, 534, 32, 34, 53, 2, 536],⟨areaIndex (4,7,8),true,(117859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[63, 61, 62, 548, 581, 578, 57],⟨areaIndex (0,1,7),true,(64649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[17, 4, 542, 544, 18, 16],⟨areaIndex (2,5,8),false,(142207/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[526, 539, 11, 545, 34, 552, 4],⟨areaIndex (2,7,8),true,(114257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[527, 540, 12, 546, 42, 11, 538],⟨areaIndex (5,7,8),true,(112433/1000000)⟩⟩, .regular ⟨.polynomial 26,[571, 4],⟨areaIndex (0,3,4),true,(717709/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(717709/1000000)⟩, ⟨areaIndex (5,7,8),true,(112433/1000000)⟩, ⟨areaIndex (2,7,8),true,(114257/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(142207/250000)⟩, ⟨areaIndex (0,1,7),true,(64649/500000)⟩, ⟨areaIndex (4,7,8),true,(117859/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(94411/500000)⟩, ⟨areaIndex (2,7,9),true,(1223/8000)⟩, ⟨areaIndex (4,5,8),true,(118101/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(18161/40000)⟩, ⟨areaIndex (0,5,7),true,(122651/1000000)⟩, ⟨areaIndex (3,4,7),true,(351503/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 27,[561, 34],⟨areaIndex (1,3,4),true,(724309/1000000)⟩⟩, .regular ⟨.polynomial 28,[5, 573, 562],⟨areaIndex (0,1,8),true,(157649/500000)⟩⟩,
   .regular ⟨.polynomial 30,[578, 12, 46],⟨areaIndex (0,3,5),true,(94559/250000)⟩⟩, .regular ⟨.polynomial 32,[15, 568, 558],⟨areaIndex (1,2,4),true,(19631/62500)⟩⟩,
   .regular ⟨.polynomial 33,[569, 565, 9],⟨areaIndex (1,4,8),true,(303859/1000000)⟩⟩, .regular ⟨.polynomial 36,[560, 558, 18],⟨areaIndex (2,4,5),true,(163681/500000)⟩⟩,
   .regular ⟨.polynomial 37,[559, 13, 546],⟨areaIndex (2,5,9),true,(2711/8000)⟩⟩, .regular ⟨.polynomial 38,[555, 553, 15],⟨areaIndex (3,4,5),true,(304101/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[556, 22, 550],⟨areaIndex (3,4,9),true,(16553/50000)⟩⟩, .regular ⟨.polynomial 2,[5, 58, 577, 8, 542],⟨areaIndex (1,2,3),true,(133459/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[589, 1, 10, 567, 29],⟨areaIndex (0,3,9),true,(687/3125)⟩⟩, .regular ⟨.polynomial 41,[42, 2, 0, 559, 550],⟨areaIndex (3,8,9),true,(145159/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(145159/1000000)⟩, ⟨areaIndex (0,3,9),true,(687/3125)⟩, ⟨areaIndex (1,2,3),true,(133459/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(16553/50000)⟩, ⟨areaIndex (3,4,5),true,(304101/1000000)⟩, ⟨areaIndex (2,5,9),true,(2711/8000)⟩,
   ⟨areaIndex (2,4,5),true,(163681/500000)⟩, ⟨areaIndex (1,4,8),true,(303859/1000000)⟩, ⟨areaIndex (1,2,4),true,(19631/62500)⟩,
   ⟨areaIndex (0,3,5),true,(94559/250000)⟩, ⟨areaIndex (0,1,8),true,(157649/500000)⟩, ⟨areaIndex (1,3,4),true,(724309/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 6,[2, 3, 11, 569, 31],⟨areaIndex (1,3,9),true,(82907/500000)⟩⟩, .regular ⟨.polynomial 7,[36, 5, 587, 12, 552],⟨areaIndex (1,4,5),true,(142551/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[37, 562, 14, 9, 549],⟨areaIndex (0,4,8),true,(16387/62500)⟩⟩, .regular ⟨.polynomial 43,[1, 563, 10, 7, 550],⟨areaIndex (4,5,8),true,(1846/15625)⟩⟩,
   .regular ⟨.polynomial 56,[556, 16, 22, 590, 51, 58, 553],⟨areaIndex (3,5,7),true,(16303/100000)⟩⟩, .regular ⟨.polynomial 11,[16, 589, 565, 21, 12, 593, 47],⟨areaIndex (0,4,7),true,(54089/250000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 22, 47, 594, 5, 0, 553],⟨areaIndex (0,7,9),true,(140173/1000000)⟩⟩, .regular ⟨.polynomial 45,[11, 23, 593, 58, 16, 584, 558],⟨areaIndex (1,5,7),true,(114191/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[20, 581, 568, 24, 51, 585, 38],⟨areaIndex (1,3,7),true,(241657/1000000)⟩⟩, .regular ⟨.polynomial 46,[56, 33, 14, 0, 578, 1, 43],⟨areaIndex (1,7,9),true,(91661/500000)⟩⟩,
   .regular ⟨.polynomial 48,[57, 577, 15, 33, 579, 35, 44],⟨areaIndex (4,7,9),true,(56659/250000)⟩⟩, .regular ⟨.polynomial 49,[50, 565, 16, 571, 580, 7, 38],⟨areaIndex (3,5,9),true,(274619/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(274619/1000000)⟩, ⟨areaIndex (4,7,9),true,(56659/250000)⟩, ⟨areaIndex (1,7,9),true,(91661/500000)⟩,
   ⟨areaIndex (1,3,7),true,(241657/1000000)⟩, ⟨areaIndex (1,5,7),true,(114191/1000000)⟩, ⟨areaIndex (0,7,9),true,(140173/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(54089/250000)⟩, ⟨areaIndex (3,5,7),true,(16303/100000)⟩, ⟨areaIndex (4,5,8),true,(1846/15625)⟩,
   ⟨areaIndex (0,4,8),true,(16387/62500)⟩, ⟨areaIndex (1,4,5),true,(142551/1000000)⟩, ⟨areaIndex (1,3,9),true,(82907/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 57,[600, 566, 596, 15, 55, 1, 561],⟨areaIndex (3,7,8),true,(15593/125000)⟩⟩, .regular ⟨.polynomial 17,[601, 35, 8],⟨areaIndex (0,3,5),true,(378681/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[602, 598, 1],⟨areaIndex (0,3,8),true,(38843/125000)⟩⟩, .regular ⟨.polynomial 18,[562, 22, 575],⟨areaIndex (1,3,8),false,(248741/500000)⟩⟩,
   .regular ⟨.polynomial 19,[593, 6, 5],⟨areaIndex (1,4,9),true,(251479/500000)⟩⟩, .regular ⟨.polynomial 21,[577, 575, 13],⟨areaIndex (3,4,5),true,(19009/62500)⟩⟩,
   .regular ⟨.polynomial 22,[578, 18, 572],⟨areaIndex (3,4,9),true,(331159/1000000)⟩⟩, .support 51 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [29, 40] ⟨areaIndex (0,1,3),true,(175363/1000000)⟩,
   .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [30, 48] ⟨areaIndex (0,1,4),true,(22077/125000)⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,5),false,(43491/62500)⟩⟩,
   .regular ⟨.polynomial 25,[28],⟨areaIndex (2,3,4),false,(336319/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[574, 583, 20, 8, 574],⟨areaIndex (0,4,8),false,(111289/250000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(111289/250000)⟩, ⟨areaIndex (2,3,4),false,(336319/500000)⟩, ⟨areaIndex (2,3,5),false,(43491/62500)⟩,
   ⟨areaIndex (0,1,4),true,(22077/125000)⟩, ⟨areaIndex (0,1,3),true,(175363/1000000)⟩, ⟨areaIndex (3,4,9),true,(331159/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(19009/62500)⟩, ⟨areaIndex (1,4,9),true,(251479/500000)⟩, ⟨areaIndex (1,3,8),false,(248741/500000)⟩,
   ⟨areaIndex (0,3,8),true,(38843/125000)⟩, ⟨areaIndex (0,3,5),true,(378681/1000000)⟩, ⟨areaIndex (3,7,8),true,(15593/125000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[575, 584, 21, 9, 4, 35],⟨areaIndex (1,3,8),true,(71087/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[576, 585, 22, 10, 4, 572],⟨areaIndex (1,4,8),false,(112409/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[577, 586, 23, 11, 27, 7],⟨areaIndex (3,8,9),true,(72653/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[48, 14, 611, 615, 613, 9, 23],⟨areaIndex (4,5,7),true,(141399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[577, 17, 21, 22, 626, 36, 608],⟨areaIndex (1,2,7),true,(12821/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[577, 581, 22, 51, 41, 11, 10],⟨areaIndex (3,4,7),true,(70321/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[577, 0, 607, 21, 625, 16, 616],⟨areaIndex (0,5,7),true,(122707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[578, 591, 38, 6, 11, 582],⟨areaIndex (0,3,8),false,(45397/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[579, 592, 39, 7, 30, 14],⟨areaIndex (4,5,8),true,(59079/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[579, 28, 25, 24, 613, 602, 38],⟨areaIndex (2,7,9),true,(153007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,3,9, true⟩,[8, 51, 607, 611, 33, 15, 7],⟨areaIndex (3,7,9),true,(94561/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[579, 587, 25, 27, 42, 2, 589],⟨areaIndex (4,7,8),true,(11789/100000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(11789/100000)⟩, ⟨areaIndex (3,7,9),true,(94561/500000)⟩, ⟨areaIndex (2,7,9),true,(153007/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(59079/500000)⟩, ⟨areaIndex (0,3,8),false,(45397/100000)⟩, ⟨areaIndex (0,5,7),true,(122707/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(70321/200000)⟩, ⟨areaIndex (1,2,7),true,(12821/100000)⟩, ⟨areaIndex (4,5,7),true,(141399/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(72653/500000)⟩, ⟨areaIndex (1,4,8),false,(112409/250000)⟩, ⟨areaIndex (1,3,8),true,(71087/250000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[51, 49, 50, 601, 634, 631, 46],⟨areaIndex (0,1,7),true,(2021/15625)⟩⟩, .regular ⟨.polynomial 26,[621, 1],⟨areaIndex (0,3,4),true,(35887/50000)⟩⟩,
   .regular ⟨.polynomial 27,[611, 25],⟨areaIndex (1,3,4),true,(362297/500000)⟩⟩, .regular ⟨.polynomial 28,[2, 623, 612],⟨areaIndex (0,1,8),true,(19709/62500)⟩⟩,
   .regular ⟨.polynomial 30,[628, 9, 35],⟨areaIndex (0,3,5),true,(378737/1000000)⟩⟩, .regular ⟨.polynomial 32,[12, 618, 608],⟨areaIndex (1,2,4),true,(31421/100000)⟩⟩,
   .regular ⟨.polynomial 33,[619, 615, 6],⟨areaIndex (1,4,8),true,(30389/100000)⟩⟩, .regular ⟨.polynomial 37,[608, 9, 595],⟨areaIndex (2,5,9),true,(339007/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[604, 602, 11],⟨areaIndex (3,4,5),true,(152079/500000)⟩⟩, .regular ⟨.polynomial 39,[605, 18, 599],⟨areaIndex (3,4,9),true,(165653/500000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 45, 626, 7, 591],⟨areaIndex (1,2,3),true,(33401/250000)⟩⟩, .regular ⟨.polynomial 5,[638, 1, 9, 616, 24],⟨areaIndex (0,3,9),true,(109977/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(109977/500000)⟩, ⟨areaIndex (1,2,3),true,(33401/250000)⟩, ⟨areaIndex (3,4,9),true,(165653/500000)⟩,
   ⟨areaIndex (3,4,5),true,(152079/500000)⟩, ⟨areaIndex (2,5,9),true,(339007/1000000)⟩, ⟨areaIndex (1,4,8),true,(30389/100000)⟩,
   ⟨areaIndex (1,2,4),true,(31421/100000)⟩, ⟨areaIndex (0,3,5),true,(378737/1000000)⟩, ⟨areaIndex (0,1,8),true,(19709/62500)⟩,
   ⟨areaIndex (1,3,4),true,(362297/500000)⟩, ⟨areaIndex (0,3,4),true,(35887/50000)⟩, ⟨areaIndex (0,1,7),true,(2021/15625)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 41,[33, 2, 0, 608, 599],⟨areaIndex (3,8,9),true,(36343/250000)⟩⟩, .regular ⟨.polynomial 6,[2, 3, 10, 618, 26],⟨areaIndex (1,3,9),true,(165989/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[29, 5, 636, 11, 601],⟨areaIndex (1,4,5),true,(71331/500000)⟩⟩, .regular ⟨.polynomial 8,[30, 611, 13, 8, 598],⟨areaIndex (0,4,8),true,(32781/125000)⟩⟩,
   .regular ⟨.polynomial 43,[1, 612, 9, 7, 599],⟨areaIndex (4,5,8),true,(23637/200000)⟩⟩, .regular ⟨.polynomial 56,[605, 15, 18, 639, 41, 47, 602],⟨areaIndex (3,5,7),true,(163321/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[15, 638, 614, 17, 11, 642, 38],⟨areaIndex (0,4,7),true,(108223/500000)⟩⟩, .regular ⟨.polynomial 44,[9, 18, 38, 643, 5, 0, 602],⟨areaIndex (0,7,9),true,(35097/250000)⟩⟩,
   .regular ⟨.polynomial 45,[11, 19, 642, 47, 15, 633, 607],⟨areaIndex (1,5,7),true,(114309/1000000)⟩⟩, .regular ⟨.polynomial 12,[19, 630, 617, 20, 42, 634, 33],⟨areaIndex (1,3,7),true,(7559/31250)⟩⟩,
   .regular ⟨.polynomial 46,[46, 29, 14, 0, 627, 1, 36],⟨areaIndex (1,7,9),true,(91859/500000)⟩⟩, .regular ⟨.polynomial 48,[47, 626, 15, 29, 628, 31, 37],⟨areaIndex (4,7,9),true,(113447/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(113447/500000)⟩, ⟨areaIndex (1,7,9),true,(91859/500000)⟩, ⟨areaIndex (1,3,7),true,(7559/31250)⟩,
   ⟨areaIndex (1,5,7),true,(114309/1000000)⟩, ⟨areaIndex (0,7,9),true,(35097/250000)⟩, ⟨areaIndex (0,4,7),true,(108223/500000)⟩,
   ⟨areaIndex (3,5,7),true,(163321/1000000)⟩, ⟨areaIndex (4,5,8),true,(23637/200000)⟩, ⟨areaIndex (0,4,8),true,(32781/125000)⟩,
   ⟨areaIndex (1,4,5),true,(71331/500000)⟩, ⟨areaIndex (1,3,9),true,(165989/1000000)⟩, ⟨areaIndex (3,8,9),true,(36343/250000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 57,[648, 614, 644, 14, 45, 0, 609],⟨areaIndex (3,7,8),true,(24987/200000)⟩⟩, .regular ⟨.polynomial 17,[649, 30, 7],⟨areaIndex (0,3,5),true,(94757/250000)⟩⟩,
   .regular ⟨.polynomial 58,[650, 646, 1],⟨areaIndex (0,3,8),true,(62187/200000)⟩⟩, .regular ⟨.polynomial 60,[8, 7, 3],⟨areaIndex (0,4,9),true,(36483/62500)⟩⟩,
   .regular ⟨.polynomial 61,[33, 8, 616],⟨areaIndex (0,5,9),true,(71219/200000)⟩⟩, .regular ⟨.polynomial 21,[625, 623, 12],⟨areaIndex (3,4,5),true,(60837/200000)⟩⟩,
   .regular ⟨.polynomial 22,[626, 17, 620],⟨areaIndex (3,4,9),true,(82843/250000)⟩⟩, .support 51 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [27, 35] ⟨areaIndex (0,1,3),true,(35081/200000)⟩,
   .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [28, 42] ⟨areaIndex (0,1,4),true,(176741/1000000)⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[620, 629, 17, 6, 1, 30],⟨areaIndex (1,3,8),true,(14231/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[618, 622, 14, 39, 32, 4, 3],⟨areaIndex (3,4,7),true,(35167/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[618, 631, 28, 1, 2, 33],⟨areaIndex (0,4,8),true,(262261/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(262261/1000000)⟩, ⟨areaIndex (3,4,7),true,(35167/100000)⟩, ⟨areaIndex (1,3,8),true,(14231/50000)⟩,
   ⟨areaIndex (0,1,4),true,(176741/1000000)⟩, ⟨areaIndex (0,1,3),true,(35081/200000)⟩, ⟨areaIndex (3,4,9),true,(82843/250000)⟩,
   ⟨areaIndex (3,4,5),true,(60837/200000)⟩, ⟨areaIndex (0,5,9),true,(71219/200000)⟩, ⟨areaIndex (0,4,9),true,(36483/62500)⟩,
   ⟨areaIndex (0,3,8),true,(62187/200000)⟩, ⟨areaIndex (0,3,5),true,(94757/250000)⟩, ⟨areaIndex (3,7,8),true,(24987/200000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[619, 632, 29, 2, 21, 6],⟨areaIndex (4,5,8),true,(59097/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[617, 625, 14, 16, 30, 0, 627],⟨areaIndex (4,7,8),true,(11791/100000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(11791/100000)⟩, ⟨areaIndex (4,5,8),true,(59097/500000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(19709/62500)⟩, ⟨areaIndex (0,3,4),true,(35887/50000)⟩,
   ⟨areaIndex (0,3,5),true,(94757/250000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(62187/200000)⟩,
   ⟨areaIndex (0,3,9),true,(109977/500000)⟩, ⟨areaIndex (0,4,7),true,(108223/500000)⟩, ⟨areaIndex (0,4,8),true,(262261/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(36483/62500)⟩, ⟨areaIndex (0,5,9),true,(71219/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(362297/500000)⟩, ⟨areaIndex (1,4,8),true,(30389/100000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(60837/200000)⟩, ⟨areaIndex (3,4,7),true,(35167/100000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(82843/250000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(11791/100000)⟩]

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
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hsub : exported.all (state51.contains) = true := by decide +kernel
  intro e he
  exact hb52 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmmmpStage0
