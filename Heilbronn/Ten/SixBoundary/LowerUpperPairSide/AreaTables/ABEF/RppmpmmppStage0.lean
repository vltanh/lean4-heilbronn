module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rppmpmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmmppStage0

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
   Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (0,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(584057/1000000)⟩, ⟨areaIndex (2,3,4),false,(864823451/1000000000)⟩, ⟨areaIndex (1,4,9),false,(894341/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (1,2,4),false,(48513/62500)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880189/1000000)⟩, ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩, ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩,
   ⟨areaIndex (0,1,9),false,(54860300483/100000000000)⟩, ⟨areaIndex (0,1,8),false,(76542768289/125000000000)⟩, ⟨areaIndex (0,1,4),false,(145825957539/250000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(415943/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(15318139679/62500000000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(37775002747/250000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (48513/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (212224997253/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (54860300483/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (76542768289/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (145825957539/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (15318139679/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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

def relation2 : Relation := .fan (1,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 3 1 4 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 3 2 4 8 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 7 1 3 4 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 7 1 3 4 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 7 1 4 8 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 4 3 5 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 7 0 4 8 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 4 9 0 2 3 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,2,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,4,8,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,5,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,4,8,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,3,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,4,8,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (3,4,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (3,4,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (4,5,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def terms29 : SignedPoly := [((-1),[(0,1,8),(0,8,9)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms30 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(1,7,8)]), ((1),[(7,8,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation35 : Relation := .fan (0,1,8) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,2,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,3,8) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,8,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (1,2,4) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,4,5) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,4,9) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (3,4,5) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (4,5,9) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨0,2,3,7,8⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨3,2,5,8,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨8,0,1,4,7⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 0 4 3 5 7 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 1 7 0 3 4 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,2,7,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (0,7,8,9)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (1,4,7,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def terms55 : SignedPoly := [((1),[(0,1,8),(0,3,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,3)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation56 : Relation := .fan (0,2,4) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (0,3,5) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (1,4,8) 7

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨7,1,4,8,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 1 7 0 3 4 5

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 1 7 4 5 8 9

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 3 8 0 2 4 9

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 4 9 0 1 3 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 7 8 1 2 4 9

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (1,3,5,7)

def clause65 : Clause := [(relation65.index facts true).getD []]

def terms66 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause66 : Clause := [(terms66.index facts).getD []]

theorem clause66_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause66).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms66 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms66,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms67 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause67 : Clause := [(terms67.index facts).getD []]

theorem clause67_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause67).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms67 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms67,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation68 : Relation := .fan (0,5,9) 7

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨0,1,3,8,9⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨3,1,5,8,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 0 7 1 2 4 9

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 0 8 3 5 7 9

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 1 7 0 4 5 9

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (0,1,3,8)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (4,7,8,9)

def clause77 : Clause := [(relation77.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   clause66_holds S hs,
   clause67_holds S hs,
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 46, 22],⟨areaIndex (0,4,8),false,(4769/10000)⟩⟩, .regular ⟨.polynomial 1,[4, 36, 23],⟨areaIndex (1,3,8),false,(522341/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 37, 16],⟨areaIndex (1,8,9),false,(522341/1000000)⟩⟩, .regular ⟨.polynomial 3,[61, 37, 59, 42, 7],⟨areaIndex (0,1,9),true,(95809/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[44, 41, 43, 42, 6],⟨areaIndex (1,2,3),true,(101179/1000000)⟩⟩, .regular ⟨.polynomial 5,[57, 26, 53, 35, 6],⟨areaIndex (0,3,9),true,(50493/500000)⟩⟩,
   .regular ⟨.polynomial 6,[62, 29, 51, 44, 14],⟨areaIndex (1,4,5),true,(27689/250000)⟩⟩, .regular ⟨.polynomial 7,[63, 29, 55, 42, 10],⟨areaIndex (0,4,8),true,(7109/31250)⟩⟩,
   .regular ⟨.polynomial 8,[46, 22, 43, 29, 10],⟨areaIndex (3,4,8),true,(101179/1000000)⟩⟩, .regular ⟨.polynomial 9,[44, 29, 42, 0, 7],⟨areaIndex (4,5,8),true,(103717/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 36, 54, 49, 12],⟨areaIndex (0,2,9),true,(20411/200000)⟩⟩, .regular ⟨.polynomial 11,[46, 5, 25, 68, 45, 57, 19],⟨areaIndex (1,8,9),true,(138917/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(138917/500000)⟩, ⟨areaIndex (0,2,9),true,(20411/200000)⟩, ⟨areaIndex (4,5,8),true,(103717/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(101179/1000000)⟩, ⟨areaIndex (0,4,8),true,(7109/31250)⟩, ⟨areaIndex (1,4,5),true,(27689/250000)⟩,
   ⟨areaIndex (0,3,9),true,(50493/500000)⟩, ⟨areaIndex (1,2,3),true,(101179/1000000)⟩, ⟨areaIndex (0,1,9),true,(95809/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(522341/1000000)⟩, ⟨areaIndex (1,3,8),false,(522341/1000000)⟩, ⟨areaIndex (0,4,8),false,(4769/10000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[39, 6, 26, 64, 38, 58, 20],⟨areaIndex (2,8,9),true,(12961/100000)⟩⟩, .regular ⟨.polynomial 13,[51, 55, 4, 67, 48, 60, 11],⟨areaIndex (0,4,7),true,(191251/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[35, 68, 48, 61, 51, 0, 17],⟨areaIndex (0,7,9),true,(4069/40000)⟩⟩, .regular ⟨.polynomial 15,[50, 0, 29, 69, 49, 57, 12],⟨areaIndex (0,4,7),true,(38891/200000)⟩⟩,
   .regular ⟨.polynomial 16,[36, 50, 33, 9, 35, 51, 19],⟨areaIndex (5,8,9),true,(14087/125000)⟩⟩, .regular ⟨.polynomial 17,[31, 71, 58, 53, 61, 49, 16],⟨areaIndex (1,7,9),true,(5197/25000)⟩⟩,
   .regular ⟨.polynomial 18,[70, 32, 64, 44, 67, 39, 25],⟨areaIndex (2,3,8),true,(143811/1000000)⟩⟩, .regular ⟨.polynomial 19,[69, 3, 47],⟨areaIndex (0,2,4),true,(76091/200000)⟩⟩,
   .regular ⟨.polynomial 20,[28, 66, 11],⟨areaIndex (0,4,8),false,(468721/1000000)⟩⟩, .regular ⟨.polynomial 20,[29, 13, 12],⟨areaIndex (0,3,8),false,(520233/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[14, 29, 36],⟨areaIndex (0,8,9),false,(559701/1000000)⟩⟩, .regular ⟨.polynomial 22,[66, 8, 35],⟨areaIndex (0,5,9),true,(11509/40000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(11509/40000)⟩, ⟨areaIndex (0,8,9),false,(559701/1000000)⟩, ⟨areaIndex (0,3,8),false,(520233/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(468721/1000000)⟩, ⟨areaIndex (0,2,4),true,(76091/200000)⟩, ⟨areaIndex (2,3,8),true,(143811/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(5197/25000)⟩, ⟨areaIndex (5,8,9),true,(14087/125000)⟩, ⟨areaIndex (0,4,7),true,(38891/200000)⟩,
   ⟨areaIndex (0,7,9),true,(4069/40000)⟩, ⟨areaIndex (0,4,7),true,(191251/1000000)⟩, ⟨areaIndex (2,8,9),true,(12961/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[26, 12, 38],⟨areaIndex (1,4,8),false,(523507/1000000)⟩⟩, .regular ⟨.polynomial 24,[6, 52, 16],⟨areaIndex (2,3,4),true,(33799/100000)⟩⟩,
   .regular ⟨.polynomial 25,[53, 13, 40],⟨areaIndex (2,4,9),true,(31561/100000)⟩⟩, .regular ⟨.polynomial 26,[18, 47, 17],⟨areaIndex (3,4,5),true,(37237/125000)⟩⟩,
   .regular ⟨.polynomial 27,[19, 46, 44],⟨areaIndex (3,4,7),true,(287179/1000000)⟩⟩, .regular ⟨.polynomial 28,[19, 43, 12],⟨areaIndex (4,5,9),true,(309413/1000000)⟩⟩,
   .support 29 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [83, 7] ⟨areaIndex (0,1,9),true,(63177/500000)⟩, .support 30 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [84, 6] ⟨areaIndex (0,1,4),true,(5449/40000)⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (2,3,5),false,(87763/125000)⟩⟩, .regular ⟨.polynomial 32,[7],⟨areaIndex (2,4,5),false,(66201/100000)⟩⟩,
   .regular ⟨.polynomial 32,[63],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[45, 67, 77, 89, 29, 72, 52],⟨areaIndex (3,7,9),true,(23553/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(23553/250000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(66201/100000)⟩,
   ⟨areaIndex (2,3,5),false,(87763/125000)⟩, ⟨areaIndex (0,1,4),true,(5449/40000)⟩, ⟨areaIndex (0,1,9),true,(63177/500000)⟩,
   ⟨areaIndex (4,5,9),true,(309413/1000000)⟩, ⟨areaIndex (3,4,7),true,(287179/1000000)⟩, ⟨areaIndex (3,4,5),true,(37237/125000)⟩,
   ⟨areaIndex (2,4,9),true,(31561/100000)⟩, ⟨areaIndex (2,3,4),true,(33799/100000)⟩, ⟨areaIndex (1,4,8),false,(523507/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,0,2, false⟩,[44, 7, 20, 83, 88, 16],⟨areaIndex (0,2,7),true,(48911/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[45, 8, 21, 84, 95, 32, 77],⟨areaIndex (1,2,7),true,(461/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[46, 29, 30, 84, 6, 41],⟨areaIndex (1,4,8),false,(19103/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[47, 30, 31, 85, 8, 76, 73],⟨areaIndex (1,8,9),true,(589/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,5, false⟩,[48, 31, 32, 86, 91, 7, 6],⟨areaIndex (2,5,8),false,(7427/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[49, 32, 33, 87, 30, 71, 14],⟨areaIndex (2,8,9),true,(83621/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[20, 60, 84, 89, 87, 14, 32],⟨areaIndex (4,5,7),true,(16443/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[49, 55, 28, 86, 89, 63, 60],⟨areaIndex (3,7,8),true,(28163/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[46, 59, 26, 80, 99, 89, 20],⟨areaIndex (0,5,7),true,(3539/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[47, 59, 5, 80, 56, 54],⟨areaIndex (0,1,8),false,(511823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[48, 60, 6, 81, 103, 54, 40],⟨areaIndex (0,3,8),false,(89717/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[49, 61, 7, 82, 16, 54],⟨areaIndex (0,8,9),false,(500937/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(500937/1000000)⟩, ⟨areaIndex (0,3,8),false,(89717/200000)⟩, ⟨areaIndex (0,1,8),false,(511823/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(3539/31250)⟩, ⟨areaIndex (3,7,8),true,(28163/250000)⟩, ⟨areaIndex (4,5,7),true,(16443/125000)⟩,
   ⟨areaIndex (2,8,9),true,(83621/500000)⟩, ⟨areaIndex (2,5,8),false,(7427/12500)⟩, ⟨areaIndex (1,8,9),true,(589/2000)⟩,
   ⟨areaIndex (1,4,8),false,(19103/40000)⟩, ⟨areaIndex (1,2,7),true,(461/4000)⟩, ⟨areaIndex (0,2,7),true,(48911/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[50, 62, 8, 83, 51, 85],⟨areaIndex (1,3,8),false,(493329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[51, 63, 9, 84, 54, 14, 79],⟨areaIndex (2,3,8),false,(7254/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[52, 64, 10, 85, 43, 20],⟨areaIndex (4,5,8),true,(54021/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[10, 64, 75, 76, 109, 106, 104],⟨areaIndex (0,1,7),true,(122113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[52, 1, 72, 43, 16, 67, 64],⟨areaIndex (7,8,9),true,(122841/1000000)⟩⟩, .regular ⟨.polynomial 33,[85, 9],⟨areaIndex (1,3,4),true,(356251/500000)⟩⟩,
   .regular ⟨.polynomial 34,[86, 1],⟨areaIndex (1,4,9),true,(722691/1000000)⟩⟩, .regular ⟨.polynomial 35,[3, 97, 87],⟨areaIndex (0,1,8),true,(308113/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 98, 80],⟨areaIndex (0,2,8),true,(141911/500000)⟩⟩, .regular ⟨.polynomial 37,[104, 99, 13],⟨areaIndex (0,3,8),true,(74663/250000)⟩⟩,
   .regular ⟨.polynomial 38,[100, 43, 5],⟨areaIndex (0,8,9),true,(158783/500000)⟩⟩, .regular ⟨.polynomial 39,[21, 95, 87],⟨areaIndex (1,2,4),true,(241/800)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(241/800)⟩, ⟨areaIndex (0,8,9),true,(158783/500000)⟩, ⟨areaIndex (0,3,8),true,(74663/250000)⟩,
   ⟨areaIndex (0,2,8),true,(141911/500000)⟩, ⟨areaIndex (0,1,8),true,(308113/1000000)⟩, ⟨areaIndex (1,4,9),true,(722691/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(356251/500000)⟩, ⟨areaIndex (7,8,9),true,(122841/1000000)⟩, ⟨areaIndex (0,1,7),true,(122113/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(54021/500000)⟩, ⟨areaIndex (2,3,8),false,(7254/15625)⟩, ⟨areaIndex (1,3,8),false,(493329/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[88, 85, 17],⟨areaIndex (2,4,5),true,(39693/125000)⟩⟩, .regular ⟨.polynomial 41,[88, 19, 75],⟨areaIndex (2,4,9),true,(176621/500000)⟩⟩,
   .regular ⟨.polynomial 42,[53, 82, 11],⟨areaIndex (3,4,5),true,(302221/1000000)⟩⟩, .regular ⟨.polynomial 43,[12, 77, 46],⟨areaIndex (4,5,9),true,(156869/500000)⟩⟩,
   .regular ⟨.polynomial 44,[116, 106, 7, 111, 17],⟨areaIndex (0,2,7),true,(109653/1000000)⟩⟩, .regular ⟨.polynomial 4,[5, 102, 104, 11, 67],⟨areaIndex (1,2,3),true,(105417/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[118, 87, 114, 96, 31],⟨areaIndex (0,3,9),true,(12113/100000)⟩⟩, .regular ⟨.polynomial 45,[1, 88, 13, 97, 32],⟨areaIndex (1,3,9),true,(105501/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[99, 85, 98, 88, 18],⟨areaIndex (3,5,9),true,(101951/1000000)⟩⟩, .regular ⟨.polynomial 6,[37, 6, 114, 15, 77],⟨areaIndex (1,4,5),true,(25311/200000)⟩⟩,
   .regular ⟨.polynomial 8,[16, 84, 105, 91, 72],⟨areaIndex (3,4,8),true,(103103/1000000)⟩⟩, .regular ⟨.polynomial 47,[1, 85, 106, 7, 73],⟨areaIndex (4,5,8),true,(55517/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(55517/500000)⟩, ⟨areaIndex (3,4,8),true,(103103/1000000)⟩, ⟨areaIndex (1,4,5),true,(25311/200000)⟩,
   ⟨areaIndex (3,5,9),true,(101951/1000000)⟩, ⟨areaIndex (1,3,9),true,(105501/1000000)⟩, ⟨areaIndex (0,3,9),true,(12113/100000)⟩,
   ⟨areaIndex (1,2,3),true,(105417/1000000)⟩, ⟨areaIndex (0,2,7),true,(109653/1000000)⟩, ⟨areaIndex (4,5,9),true,(156869/500000)⟩,
   ⟨areaIndex (3,4,5),true,(302221/1000000)⟩, ⟨areaIndex (2,4,9),true,(176621/500000)⟩, ⟨areaIndex (2,4,5),true,(39693/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[16, 1, 14, 107, 23],⟨areaIndex (0,4,8),true,(46659/200000)⟩⟩, .regular ⟨.polynomial 49,[0, 105, 115, 108, 27],⟨areaIndex (4,7,8),true,(18617/200000)⟩⟩,
   .regular ⟨.polynomial 10,[43, 12, 118, 113, 76],⟨areaIndex (0,2,9),true,(122073/1000000)⟩⟩, .regular ⟨.polynomial 50,[87, 123, 39, 120, 6, 59, 82],⟨areaIndex (3,5,7),true,(21161/200000)⟩⟩,
   .regular ⟨.polynomial 13,[22, 118, 5, 24, 111, 123, 27],⟨areaIndex (0,4,7),true,(106217/500000)⟩⟩, .regular ⟨.polynomial 14,[98, 25, 22, 124, 9, 0, 80],⟨areaIndex (0,7,9),true,(28227/250000)⟩⟩,
   .regular ⟨.polynomial 16,[98, 23, 95, 8, 9, 113, 81],⟨areaIndex (5,8,9),true,(24023/200000)⟩⟩, .regular ⟨.polynomial 51,[127, 111, 8, 27, 21, 115, 58],⟨areaIndex (1,3,7),true,(44763/200000)⟩⟩,
   .regular ⟨.polynomial 17,[94, 28, 21, 116, 124, 112, 59],⟨areaIndex (1,7,9),true,(44987/200000)⟩⟩, .regular ⟨.polynomial 18,[133, 95, 23, 19, 24, 102, 88],⟨areaIndex (2,3,8),true,(175741/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[17, 124, 106],⟨areaIndex (0,2,8),true,(295653/1000000)⟩⟩, .regular ⟨.polynomial 22,[38, 5, 95],⟨areaIndex (0,5,9),true,(79789/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(79789/250000)⟩, ⟨areaIndex (0,2,8),true,(295653/1000000)⟩, ⟨areaIndex (2,3,8),true,(175741/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(44987/200000)⟩, ⟨areaIndex (1,3,7),true,(44763/200000)⟩, ⟨areaIndex (5,8,9),true,(24023/200000)⟩,
   ⟨areaIndex (0,7,9),true,(28227/250000)⟩, ⟨areaIndex (0,4,7),true,(106217/500000)⟩, ⟨areaIndex (3,5,7),true,(21161/200000)⟩,
   ⟨areaIndex (0,2,9),true,(122073/1000000)⟩, ⟨areaIndex (4,7,8),true,(18617/200000)⟩, ⟨areaIndex (0,4,8),true,(46659/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 53,[126, 6, 31],⟨areaIndex (0,8,9),true,(328749/1000000)⟩⟩, .regular ⟨.polynomial 54,[121, 117, 11],⟨areaIndex (1,4,8),true,(55817/200000)⟩⟩,
   .regular ⟨.polynomial 23,[0, 88, 100],⟨areaIndex (1,8,9),false,(32641/62500)⟩⟩, .regular ⟨.polynomial 24,[5, 114, 16],⟨areaIndex (2,3,4),true,(92961/250000)⟩⟩,
   .regular ⟨.polynomial 26,[17, 108, 16],⟨areaIndex (3,4,5),true,(307137/1000000)⟩⟩, .regular ⟨.polynomial 28,[17, 103, 10],⟨areaIndex (4,5,9),true,(324149/1000000)⟩⟩,
   .support 55 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [34, 43] ⟨areaIndex (0,1,3),true,(34601/200000)⟩, .support 29 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [35, 43] ⟨areaIndex (0,1,9),true,(157237/1000000)⟩,
   .support 30 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [36, 53] ⟨areaIndex (0,1,4),true,(82137/500000)⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (2,3,5),false,(692863/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6],⟨areaIndex (2,4,5),false,(157039/250000)⟩⟩, .regular ⟨.polynomial 32,[34],⟨areaIndex (2,3,4),false,(85307/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(85307/125000)⟩, ⟨areaIndex (2,4,5),false,(157039/250000)⟩, ⟨areaIndex (2,3,5),false,(692863/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(82137/500000)⟩, ⟨areaIndex (0,1,9),true,(157237/1000000)⟩, ⟨areaIndex (0,1,3),true,(34601/200000)⟩,
   ⟨areaIndex (4,5,9),true,(324149/1000000)⟩, ⟨areaIndex (3,4,5),true,(307137/1000000)⟩, ⟨areaIndex (2,3,4),true,(92961/250000)⟩,
   ⟨areaIndex (1,8,9),false,(32641/62500)⟩, ⟨areaIndex (1,4,8),true,(55817/200000)⟩, ⟨areaIndex (0,8,9),true,(328749/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[50, 128, 138, 44, 29, 28, 113],⟨areaIndex (3,7,9),true,(50191/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[51, 129, 139, 45, 24, 11],⟨areaIndex (4,7,8),true,(93101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[52, 130, 140, 46, 142, 43, 112],⟨areaIndex (4,7,9),true,(15831/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[107, 28, 26, 41, 7, 31, 44],⟨areaIndex (1,8,9),true,(164459/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[108, 29, 27, 42, 25, 130, 38],⟨areaIndex (2,8,9),true,(94043/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, false⟩,[54, 57, 143, 148, 153, 18],⟨areaIndex (0,2,7),true,(56053/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[55, 58, 144, 149, 147, 13, 30],⟨areaIndex (4,5,7),true,(141133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[110, 4, 25, 26, 161, 43, 142],⟨areaIndex (1,2,7),true,(119713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[111, 118, 19, 31, 11, 106],⟨areaIndex (1,4,8),false,(224227/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[111, 117, 27, 60, 47, 125, 122],⟨areaIndex (3,7,8),true,(114729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,9, true⟩,[58, 53, 28, 148, 115, 19],⟨areaIndex (1,7,9),false,(27551/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[109, 8, 26, 143, 162, 152, 23],⟨areaIndex (0,5,7),true,(116517/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(116517/1000000)⟩, ⟨areaIndex (1,7,9),false,(27551/62500)⟩, ⟨areaIndex (3,7,8),true,(114729/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(224227/500000)⟩, ⟨areaIndex (1,2,7),true,(119713/1000000)⟩, ⟨areaIndex (4,5,7),true,(141133/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(56053/500000)⟩, ⟨areaIndex (2,8,9),true,(94043/500000)⟩, ⟨areaIndex (1,8,9),true,(164459/500000)⟩,
   ⟨areaIndex (4,7,9),true,(15831/50000)⟩, ⟨areaIndex (4,7,8),true,(93101/1000000)⟩, ⟨areaIndex (3,7,9),true,(50191/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[110, 122, 8, 22, 119, 117],⟨areaIndex (0,1,8),false,(25591/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[111, 123, 9, 23, 18, 117, 42],⟨areaIndex (0,3,8),false,(439931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[112, 124, 10, 24, 18, 117],⟨areaIndex (0,8,9),false,(248821/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[113, 125, 11, 25, 114, 43],⟨areaIndex (1,3,8),false,(244667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[114, 126, 12, 26, 117, 16, 142],⟨areaIndex (2,3,8),false,(222083/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[115, 127, 13, 27, 59, 134],⟨areaIndex (3,4,8),true,(12889/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[116, 128, 14, 28, 44, 24],⟨areaIndex (4,5,8),true,(14289/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[19, 1, 142, 33, 21, 20],⟨areaIndex (2,5,8),false,(142879/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 129, 140, 141, 174, 171, 60],⟨areaIndex (0,1,7),true,(32001/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[117, 2, 137, 3, 23, 22],⟨areaIndex (2,5,8),false,(560239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[118, 3, 138, 4, 21, 19, 130],⟨areaIndex (7,8,9),true,(32513/250000)⟩⟩, .regular ⟨.polynomial 33,[151, 13],⟨areaIndex (1,3,4),true,(714579/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(714579/1000000)⟩, ⟨areaIndex (7,8,9),true,(32513/250000)⟩, ⟨areaIndex (2,5,8),false,(560239/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(32001/250000)⟩, ⟨areaIndex (2,5,8),false,(142879/250000)⟩, ⟨areaIndex (4,5,8),true,(14289/125000)⟩,
   ⟨areaIndex (3,4,8),true,(12889/125000)⟩, ⟨areaIndex (2,3,8),false,(222083/500000)⟩, ⟨areaIndex (1,3,8),false,(244667/500000)⟩,
   ⟨areaIndex (0,8,9),false,(248821/500000)⟩, ⟨areaIndex (0,3,8),false,(439931/1000000)⟩, ⟨areaIndex (0,1,8),false,(25591/50000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 34,[152, 1],⟨areaIndex (1,4,9),true,(364951/500000)⟩⟩, .regular ⟨.polynomial 35,[4, 163, 153],⟨areaIndex (0,1,8),true,(78501/250000)⟩⟩,
   .regular ⟨.polynomial 56,[20, 45, 150],⟨areaIndex (0,2,4),true,(20877/50000)⟩⟩, .regular ⟨.polynomial 36,[21, 165, 147],⟨areaIndex (0,2,8),true,(149053/500000)⟩⟩,
   .regular ⟨.polynomial 0,[132, 66, 10],⟨areaIndex (0,4,8),false,(13973/31250)⟩⟩, .regular ⟨.polynomial 57,[172, 17, 49],⟨areaIndex (0,3,5),true,(157661/500000)⟩⟩,
   .regular ⟨.polynomial 37,[173, 168, 20],⟨areaIndex (0,3,8),true,(300729/1000000)⟩⟩, .regular ⟨.polynomial 38,[169, 49, 8],⟨areaIndex (0,8,9),true,(8399/25000)⟩⟩,
   .regular ⟨.polynomial 39,[24, 164, 156],⟨areaIndex (1,2,4),true,(305713/1000000)⟩⟩, .regular ⟨.polynomial 58,[165, 161, 31],⟨areaIndex (1,4,8),true,(279101/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[158, 155, 27],⟨areaIndex (2,4,5),true,(327133/1000000)⟩⟩, .regular ⟨.polynomial 41,[158, 30, 145],⟨areaIndex (2,4,9),true,(187043/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(187043/500000)⟩, ⟨areaIndex (2,4,5),true,(327133/1000000)⟩, ⟨areaIndex (1,4,8),true,(279101/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(305713/1000000)⟩, ⟨areaIndex (0,8,9),true,(8399/25000)⟩, ⟨areaIndex (0,3,8),true,(300729/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(157661/500000)⟩, ⟨areaIndex (0,4,8),false,(13973/31250)⟩, ⟨areaIndex (0,2,8),true,(149053/500000)⟩,
   ⟨areaIndex (0,2,4),true,(20877/50000)⟩, ⟨areaIndex (0,1,8),true,(78501/250000)⟩, ⟨areaIndex (1,4,9),true,(364951/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 42,[18, 152, 17],⟨areaIndex (3,4,5),true,(38803/125000)⟩⟩, .regular ⟨.polynomial 43,[18, 147, 54],⟨areaIndex (4,5,9),true,(327427/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[186, 176, 10, 181, 24],⟨areaIndex (0,2,7),true,(114829/1000000)⟩⟩, .regular ⟨.polynomial 4,[6, 67, 174, 15, 137],⟨areaIndex (1,2,3),true,(11037/100000)⟩⟩,
   .regular ⟨.polynomial 5,[188, 157, 184, 166, 40],⟨areaIndex (0,3,9),true,(31993/250000)⟩⟩, .regular ⟨.polynomial 45,[1, 158, 17, 167, 41],⟨areaIndex (1,3,9),true,(112417/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[169, 155, 168, 158, 25],⟨areaIndex (3,5,9),true,(106563/1000000)⟩⟩, .regular ⟨.polynomial 6,[46, 6, 184, 19, 147],⟨areaIndex (1,4,5),true,(34589/250000)⟩⟩,
   .regular ⟨.polynomial 8,[20, 154, 10, 161, 142],⟨areaIndex (3,4,8),true,(103329/1000000)⟩⟩, .regular ⟨.polynomial 59,[177, 22, 173, 42, 34],⟨areaIndex (4,7,8),true,(18847/200000)⟩⟩,
   .regular ⟨.polynomial 10,[50, 10, 186, 181, 144],⟨areaIndex (0,2,9),true,(8621/62500)⟩⟩, .regular ⟨.polynomial 50,[155, 191, 46, 188, 4, 66, 150],⟨areaIndex (3,5,7),true,(27413/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(27413/250000)⟩, ⟨areaIndex (0,2,9),true,(8621/62500)⟩, ⟨areaIndex (4,7,8),true,(18847/200000)⟩,
   ⟨areaIndex (3,4,8),true,(103329/1000000)⟩, ⟨areaIndex (1,4,5),true,(34589/250000)⟩, ⟨areaIndex (3,5,9),true,(106563/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(112417/1000000)⟩, ⟨areaIndex (0,3,9),true,(31993/250000)⟩, ⟨areaIndex (1,2,3),true,(11037/100000)⟩,
   ⟨areaIndex (0,2,7),true,(114829/1000000)⟩, ⟨areaIndex (4,5,9),true,(327427/1000000)⟩, ⟨areaIndex (3,4,5),true,(38803/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 13,[24, 186, 3, 27, 14, 191, 32],⟨areaIndex (0,4,7),true,(107941/500000)⟩⟩, .regular ⟨.polynomial 14,[166, 28, 24, 192, 7, 0, 148],⟨areaIndex (0,7,9),true,(116347/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[166, 25, 163, 6, 7, 16, 149],⟨areaIndex (5,8,9),true,(123543/1000000)⟩⟩, .regular ⟨.polynomial 60,[14, 30, 192, 67, 21, 183, 155],⟨areaIndex (1,5,7),true,(6617/62500)⟩⟩,
   .regular ⟨.polynomial 51,[196, 180, 7, 31, 21, 184, 23],⟨areaIndex (1,3,7),true,(118237/500000)⟩⟩, .regular ⟨.polynomial 17,[163, 32, 21, 185, 193, 181, 42],⟨areaIndex (0,4,8),true,(122149/500000)⟩⟩,
   .regular ⟨.polynomial 17,[164, 33, 22, 186, 194, 182, 25],⟨areaIndex (1,7,9),true,(48169/200000)⟩⟩, .regular ⟨.polynomial 61,[4, 187, 165, 3, 17, 183, 44],⟨areaIndex (4,5,8),true,(58739/500000)⟩⟩,
   .regular ⟨.polynomial 62,[29, 169, 20, 25, 9, 11, 159],⟨areaIndex (2,3,8),true,(188121/1000000)⟩⟩, .regular ⟨.polynomial 63,[62, 167, 26, 32, 31, 174, 160],⟨areaIndex (1,3,8),true,(150419/500000)⟩⟩,
   .regular ⟨.polynomial 64,[25, 35, 22, 186, 193, 12, 156],⟨areaIndex (2,7,8),true,(18631/200000)⟩⟩, .regular ⟨.polynomial 52,[20, 197, 0],⟨areaIndex (0,2,8),true,(37623/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(37623/125000)⟩, ⟨areaIndex (2,7,8),true,(18631/200000)⟩, ⟨areaIndex (1,3,8),true,(150419/500000)⟩,
   ⟨areaIndex (2,3,8),true,(188121/1000000)⟩, ⟨areaIndex (4,5,8),true,(58739/500000)⟩, ⟨areaIndex (1,7,9),true,(48169/200000)⟩,
   ⟨areaIndex (0,4,8),true,(122149/500000)⟩, ⟨areaIndex (1,3,7),true,(118237/500000)⟩, ⟨areaIndex (1,5,7),true,(6617/62500)⟩,
   ⟨areaIndex (5,8,9),true,(123543/1000000)⟩, ⟨areaIndex (0,7,9),true,(116347/1000000)⟩, ⟨areaIndex (0,4,7),true,(107941/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 22,[48, 10, 168],⟨areaIndex (0,5,9),true,(40733/125000)⟩⟩, .regular ⟨.polynomial 53,[199, 11, 38],⟨areaIndex (0,8,9),true,(339399/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[9, 10, 14],⟨areaIndex (1,3,5),true,(225999/500000)⟩⟩, .regular ⟨.polynomial 54,[195, 191, 17],⟨areaIndex (1,4,8),true,(56047/200000)⟩⟩,
   .regular ⟨.polynomial 23,[0, 162, 174],⟨areaIndex (1,8,9),false,(260553/500000)⟩⟩, .regular ⟨.polynomial 24,[8, 188, 20],⟨areaIndex (2,3,4),true,(7689/20000)⟩⟩,
   .regular ⟨.polynomial 26,[21, 182, 10],⟨areaIndex (3,4,5),true,(313807/1000000)⟩⟩, .regular ⟨.polynomial 28,[11, 177, 16],⟨areaIndex (4,5,9),true,(334021/1000000)⟩⟩,
   .support 55 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [42, 54] ⟨areaIndex (0,1,3),true,(178969/1000000)⟩, .support 29 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [43, 54] ⟨areaIndex (0,1,9),true,(32251/200000)⟩,
   .support 30 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [44, 61] ⟨areaIndex (0,1,4),true,(176353/1000000)⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (2,3,5),false,(686193/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(686193/1000000)⟩, ⟨areaIndex (0,1,4),true,(176353/1000000)⟩, ⟨areaIndex (0,1,9),true,(32251/200000)⟩,
   ⟨areaIndex (0,1,3),true,(178969/1000000)⟩, ⟨areaIndex (4,5,9),true,(334021/1000000)⟩, ⟨areaIndex (3,4,5),true,(313807/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(7689/20000)⟩, ⟨areaIndex (1,8,9),false,(260553/500000)⟩, ⟨areaIndex (1,4,8),true,(56047/200000)⟩,
   ⟨areaIndex (1,3,5),true,(225999/500000)⟩, ⟨areaIndex (0,8,9),true,(339399/1000000)⟩, ⟨areaIndex (0,5,9),true,(40733/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 32,[6],⟨areaIndex (2,4,5),false,(12311/20000)⟩⟩, .regular ⟨.polynomial 32,[38],⟨areaIndex (2,3,4),false,(672867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[61, 202, 212, 53, 33, 32, 187],⟨areaIndex (3,7,9),true,(51441/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[62, 203, 213, 54, 21, 11],⟨areaIndex (4,7,8),true,(9531/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[63, 204, 214, 55, 216, 51, 186],⟨areaIndex (4,7,9),true,(79483/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[181, 32, 23, 46, 7, 35, 52],⟨areaIndex (1,8,9),true,(33711/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[182, 33, 24, 47, 31, 204, 42],⟨areaIndex (2,8,9),true,(99023/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, false⟩,[65, 69, 217, 222, 227, 19],⟨areaIndex (0,2,7),true,(57719/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[66, 70, 218, 223, 221, 13, 24],⟨areaIndex (4,5,7),true,(36213/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[184, 4, 31, 32, 235, 48, 216],⟨areaIndex (1,2,7),true,(121117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[185, 192, 20, 28, 11, 180],⟨areaIndex (1,4,8),false,(436357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[185, 191, 33, 71, 52, 199, 196],⟨areaIndex (3,7,8),true,(28737/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(28737/250000)⟩, ⟨areaIndex (1,4,8),false,(436357/1000000)⟩, ⟨areaIndex (1,2,7),true,(121117/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(36213/250000)⟩, ⟨areaIndex (0,2,7),true,(57719/500000)⟩, ⟨areaIndex (2,8,9),true,(99023/500000)⟩,
   ⟨areaIndex (1,8,9),true,(33711/100000)⟩, ⟨areaIndex (4,7,9),true,(79483/250000)⟩, ⟨areaIndex (4,7,8),true,(9531/100000)⟩,
   ⟨areaIndex (3,7,9),true,(51441/500000)⟩, ⟨areaIndex (2,3,4),false,(672867/1000000)⟩, ⟨areaIndex (2,4,5),false,(12311/20000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,9, true⟩,[69, 61, 34, 222, 189, 19],⟨areaIndex (1,7,9),false,(439651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[183, 8, 30, 217, 236, 226, 24],⟨areaIndex (0,5,7),true,(58607/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[184, 196, 8, 22, 193, 191],⟨areaIndex (0,1,8),false,(20471/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[185, 197, 9, 23, 18, 191, 46],⟨areaIndex (0,3,8),false,(5449/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[186, 198, 10, 24, 239, 229, 27],⟨areaIndex (0,5,8),true,(82983/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[187, 199, 11, 25, 19, 192],⟨areaIndex (0,8,9),false,(124023/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[188, 200, 12, 26, 189, 48],⟨areaIndex (1,3,8),false,(485881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[189, 201, 13, 27, 67, 208],⟨areaIndex (3,4,8),true,(103447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[190, 202, 14, 28, 48, 24],⟨areaIndex (4,5,8),true,(2381/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[71, 202, 34, 214, 247, 244, 67],⟨areaIndex (0,1,7),true,(64843/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[190, 1, 210, 2, 22, 21],⟨areaIndex (2,5,8),false,(8647/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[191, 2, 211, 3, 20, 18, 203],⟨areaIndex (7,8,9),true,(13083/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(13083/100000)⟩, ⟨areaIndex (2,5,8),false,(8647/15625)⟩, ⟨areaIndex (0,1,7),true,(64843/500000)⟩,
   ⟨areaIndex (4,5,8),true,(2381/20000)⟩, ⟨areaIndex (3,4,8),true,(103447/1000000)⟩, ⟨areaIndex (1,3,8),false,(485881/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(124023/250000)⟩, ⟨areaIndex (0,5,8),true,(82983/500000)⟩, ⟨areaIndex (0,3,8),false,(5449/12500)⟩,
   ⟨areaIndex (0,1,8),false,(20471/40000)⟩, ⟨areaIndex (0,5,7),true,(58607/500000)⟩, ⟨areaIndex (1,7,9),false,(439651/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 66,[234, 20],⟨areaIndex (0,3,4),true,(17379/25000)⟩⟩, .regular ⟨.polynomial 67,[235, 21],⟨areaIndex (0,4,9),true,(17379/25000)⟩⟩,
   .regular ⟨.polynomial 33,[226, 14],⟨areaIndex (1,3,4),true,(357399/500000)⟩⟩, .regular ⟨.polynomial 34,[227, 3],⟨areaIndex (1,4,9),true,(18267/25000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 238, 228],⟨areaIndex (0,1,8),true,(157843/500000)⟩⟩, .regular ⟨.polynomial 56,[21, 52, 225],⟨areaIndex (0,2,4),true,(1326/3125)⟩⟩,
   .regular ⟨.polynomial 0,[206, 71, 10],⟨areaIndex (0,4,8),false,(111181/250000)⟩⟩, .regular ⟨.polynomial 37,[246, 241, 19],⟨areaIndex (0,3,8),true,(75237/250000)⟩⟩,
   .regular ⟨.polynomial 68,[18, 54, 212],⟨areaIndex (0,5,9),true,(326561/1000000)⟩⟩, .regular ⟨.polynomial 38,[243, 55, 9],⟨areaIndex (0,8,9),true,(340177/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[24, 238, 230],⟨areaIndex (1,2,4),true,(307117/1000000)⟩⟩, .regular ⟨.polynomial 58,[239, 235, 31],⟨areaIndex (1,4,8),true,(28131/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(28131/100000)⟩, ⟨areaIndex (1,2,4),true,(307117/1000000)⟩, ⟨areaIndex (0,8,9),true,(340177/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(326561/1000000)⟩, ⟨areaIndex (0,3,8),true,(75237/250000)⟩, ⟨areaIndex (0,4,8),false,(111181/250000)⟩,
   ⟨areaIndex (0,2,4),true,(1326/3125)⟩, ⟨areaIndex (0,1,8),true,(157843/500000)⟩, ⟨areaIndex (1,4,9),true,(18267/25000)⟩,
   ⟨areaIndex (1,3,4),true,(357399/500000)⟩, ⟨areaIndex (0,4,9),true,(17379/25000)⟩, ⟨areaIndex (0,3,4),true,(17379/25000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 2,[206, 0, 218],⟨areaIndex (1,8,9),false,(520031/1000000)⟩⟩, .regular ⟨.polynomial 40,[233, 230, 28],⟨areaIndex (2,4,5),true,(82713/250000)⟩⟩,
   .regular ⟨.polynomial 41,[233, 31, 220],⟨areaIndex (2,4,9),true,(192023/500000)⟩⟩, .regular ⟨.polynomial 43,[18, 221, 60],⟨areaIndex (4,5,9),true,(335593/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[11, 71, 42, 8, 22],⟨areaIndex (0,1,3),true,(179257/1000000)⟩⟩, .regular ⟨.polynomial 4,[6, 71, 248, 14, 211],⟨areaIndex (1,2,3),true,(112933/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[262, 231, 17, 240, 40],⟨areaIndex (0,3,9),true,(32489/250000)⟩⟩, .regular ⟨.polynomial 45,[1, 232, 16, 241, 41],⟨areaIndex (1,3,9),true,(28601/250000)⟩⟩,
   .regular ⟨.polynomial 70,[53, 229, 0, 232, 25],⟨areaIndex (3,5,9),true,(27103/250000)⟩⟩, .regular ⟨.polynomial 71,[46, 5, 258, 17, 220],⟨areaIndex (1,4,5),true,(144441/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[64, 246, 256, 10, 31],⟨areaIndex (4,7,8),true,(95513/1000000)⟩⟩, .regular ⟨.polynomial 72,[61, 229, 11, 232, 10],⟨areaIndex (3,4,8),true,(26027/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(26027/250000)⟩, ⟨areaIndex (4,7,8),true,(95513/1000000)⟩, ⟨areaIndex (1,4,5),true,(144441/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(27103/250000)⟩, ⟨areaIndex (1,3,9),true,(28601/250000)⟩, ⟨areaIndex (0,3,9),true,(32489/250000)⟩,
   ⟨areaIndex (1,2,3),true,(112933/1000000)⟩, ⟨areaIndex (0,1,3),true,(179257/1000000)⟩, ⟨areaIndex (4,5,9),true,(335593/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(192023/500000)⟩, ⟨areaIndex (2,4,5),true,(82713/250000)⟩, ⟨areaIndex (1,8,9),false,(520031/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 10,[50, 9, 22, 255, 218],⟨areaIndex (0,2,9),true,(141533/1000000)⟩⟩, .regular ⟨.polynomial 73,[14, 71, 10, 27, 256, 72, 219],⟨areaIndex (0,2,7),true,(29523/250000)⟩⟩,
   .regular ⟨.polynomial 13,[23, 260, 2, 28, 14, 265, 31],⟨areaIndex (0,4,7),true,(218447/1000000)⟩⟩, .regular ⟨.polynomial 14,[240, 29, 23, 266, 7, 0, 222],⟨areaIndex (0,7,9),true,(11741/100000)⟩⟩,
   .regular ⟨.polynomial 74,[232, 20, 49, 35, 7, 262, 34],⟨areaIndex (3,5,7),true,(111159/1000000)⟩⟩, .regular ⟨.polynomial 16,[241, 25, 238, 7, 8, 17, 224],⟨areaIndex (5,8,9),true,(125101/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[29, 254, 6, 32, 22, 258, 23],⟨areaIndex (1,3,7),true,(238663/1000000)⟩⟩, .regular ⟨.polynomial 75,[268, 72, 15, 33, 22, 259, 230],⟨areaIndex (1,5,7),true,(109397/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[238, 34, 22, 260, 30, 256, 43],⟨areaIndex (0,4,8),true,(123219/500000)⟩⟩, .regular ⟨.polynomial 17,[239, 35, 23, 261, 31, 257, 26],⟨areaIndex (1,7,9),true,(243627/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[4, 262, 240, 2, 18, 258, 45],⟨areaIndex (4,5,8),true,(7537/62500)⟩⟩, .regular ⟨.polynomial 62,[29, 244, 20, 27, 10, 11, 234],⟨areaIndex (2,3,8),true,(48221/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(48221/250000)⟩, ⟨areaIndex (4,5,8),true,(7537/62500)⟩, ⟨areaIndex (1,7,9),true,(243627/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(123219/500000)⟩, ⟨areaIndex (1,5,7),true,(109397/1000000)⟩, ⟨areaIndex (1,3,7),true,(238663/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(125101/1000000)⟩, ⟨areaIndex (3,5,7),true,(111159/1000000)⟩, ⟨areaIndex (0,7,9),true,(11741/100000)⟩,
   ⟨areaIndex (0,4,7),true,(218447/1000000)⟩, ⟨areaIndex (0,2,7),true,(29523/250000)⟩, ⟨areaIndex (0,2,9),true,(141533/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 63,[19, 242, 28, 32, 31, 249, 235],⟨areaIndex (1,3,8),true,(75531/250000)⟩⟩, .regular ⟨.polynomial 64,[26, 37, 22, 261, 268, 14, 231],⟨areaIndex (2,7,8),true,(18959/200000)⟩⟩,
   .regular ⟨.polynomial 76,[33, 46, 1],⟨areaIndex (0,1,3),true,(18189/100000)⟩⟩, .regular ⟨.polynomial 19,[13, 12, 259],⟨areaIndex (0,2,4),true,(429539/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[240, 32, 16],⟨areaIndex (0,4,8),false,(110961/250000)⟩⟩, .regular ⟨.polynomial 22,[51, 13, 245],⟨areaIndex (0,5,9),true,(40953/125000)⟩⟩,
   .regular ⟨.polynomial 53,[276, 14, 42],⟨areaIndex (0,8,9),true,(8531/25000)⟩⟩, .regular ⟨.polynomial 65,[12, 11, 14],⟨areaIndex (1,3,5),true,(459219/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[272, 268, 21],⟨areaIndex (1,4,8),true,(281513/1000000)⟩⟩, .regular ⟨.polynomial 23,[0, 239, 251],⟨areaIndex (1,8,9),false,(129957/250000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 265, 22],⟨areaIndex (2,3,4),true,(48749/125000)⟩⟩, .regular ⟨.polynomial 26,[23, 259, 12],⟨areaIndex (3,4,5),true,(3177/10000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(3177/10000)⟩, ⟨areaIndex (2,3,4),true,(48749/125000)⟩, ⟨areaIndex (1,8,9),false,(129957/250000)⟩,
   ⟨areaIndex (1,4,8),true,(281513/1000000)⟩, ⟨areaIndex (1,3,5),true,(459219/1000000)⟩, ⟨areaIndex (0,8,9),true,(8531/25000)⟩,
   ⟨areaIndex (0,5,9),true,(40953/125000)⟩, ⟨areaIndex (0,4,8),false,(110961/250000)⟩, ⟨areaIndex (0,2,4),true,(429539/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(18189/100000)⟩, ⟨areaIndex (2,7,8),true,(18959/200000)⟩, ⟨areaIndex (1,3,8),true,(75531/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 28,[13, 254, 18],⟨areaIndex (4,5,9),true,(338693/1000000)⟩⟩, .regular ⟨.polynomial 77,[26, 255, 49],⟨areaIndex (4,7,9),true,(319343/1000000)⟩⟩,
   .support 29 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [45, 56] ⟨areaIndex (0,1,9),true,(162597/1000000)⟩, .support 30 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [46, 64] ⟨areaIndex (0,1,4),true,(181031/1000000)⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (2,3,5),false,(6823/10000)⟩⟩, .regular ⟨.polynomial 32,[6],⟨areaIndex (2,4,5),false,(76251/125000)⟩⟩,
   .regular ⟨.polynomial 32,[40],⟨areaIndex (2,3,4),false,(167287/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[64, 279, 289, 57, 54, 52, 31],⟨areaIndex (3,4,7),true,(322489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[65, 280, 290, 58, 37, 36, 265],⟨areaIndex (3,7,9),true,(20721/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[66, 281, 291, 59, 24, 12],⟨areaIndex (4,7,8),true,(95939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[258, 2, 31, 297, 308, 40, 47],⟨areaIndex (1,2,7),true,(60793/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[259, 35, 26, 51, 8, 39, 55],⟨areaIndex (1,8,9),true,(338793/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(338793/1000000)⟩, ⟨areaIndex (1,2,7),true,(60793/500000)⟩, ⟨areaIndex (4,7,8),true,(95939/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(20721/200000)⟩, ⟨areaIndex (3,4,7),true,(322489/1000000)⟩, ⟨areaIndex (2,3,4),false,(167287/250000)⟩,
   ⟨areaIndex (2,4,5),false,(76251/125000)⟩, ⟨areaIndex (2,3,5),false,(6823/10000)⟩, ⟨areaIndex (0,1,4),true,(181031/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(162597/1000000)⟩, ⟨areaIndex (4,7,9),true,(319343/1000000)⟩, ⟨areaIndex (4,5,9),true,(338693/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[260, 36, 27, 52, 35, 282, 45],⟨areaIndex (2,8,9),true,(50533/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[69, 73, 295, 300, 298, 13, 26],⟨areaIndex (4,5,7),true,(18353/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[261, 268, 19, 29, 10, 256],⟨areaIndex (1,4,8),false,(54249/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[261, 267, 35, 73, 55, 275, 272],⟨areaIndex (3,7,8),true,(114971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,9, true⟩,[70, 64, 36, 298, 265, 18],⟨areaIndex (1,7,9),false,(438949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[259, 15, 31, 293, 312, 302, 23],⟨areaIndex (0,5,7),true,(117397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[260, 272, 6, 21, 269, 267],⟨areaIndex (0,1,8),false,(20469/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[261, 273, 7, 22, 28, 267, 48],⟨areaIndex (0,3,8),false,(108399/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[262, 274, 8, 23, 315, 305, 26],⟨areaIndex (0,5,8),true,(41713/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[263, 275, 9, 24, 18, 268],⟨areaIndex (0,8,9),false,(98939/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[264, 276, 10, 25, 265, 50],⟨areaIndex (1,3,8),false,(483817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[265, 277, 11, 26, 49, 22],⟨areaIndex (4,5,8),true,(12163/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(12163/100000)⟩, ⟨areaIndex (1,3,8),false,(483817/1000000)⟩, ⟨areaIndex (0,8,9),false,(98939/200000)⟩,
   ⟨areaIndex (0,5,8),true,(41713/250000)⟩, ⟨areaIndex (0,3,8),false,(108399/250000)⟩, ⟨areaIndex (0,1,8),false,(20469/40000)⟩,
   ⟨areaIndex (0,5,7),true,(117397/1000000)⟩, ⟨areaIndex (1,7,9),false,(438949/1000000)⟩, ⟨areaIndex (3,7,8),true,(114971/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(54249/125000)⟩, ⟨areaIndex (4,5,7),true,(18353/125000)⟩, ⟨areaIndex (2,8,9),true,(50533/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[73, 277, 34, 289, 322, 319, 67],⟨areaIndex (0,1,7),true,(65211/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[265, 1, 285, 49, 20, 19],⟨areaIndex (2,5,8),false,(54917/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[266, 2, 286, 50, 17, 24, 278],⟨areaIndex (7,8,9),true,(131249/1000000)⟩⟩, .regular ⟨.polynomial 66,[309, 17],⟨areaIndex (0,3,4),true,(695789/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[310, 18],⟨areaIndex (0,4,9),true,(695789/1000000)⟩⟩, .regular ⟨.polynomial 33,[301, 13],⟨areaIndex (1,3,4),true,(714821/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[302, 3],⟨areaIndex (1,4,9),true,(731099/1000000)⟩⟩, .regular ⟨.polynomial 35,[6, 313, 303],⟨areaIndex (0,1,8),true,(158211/500000)⟩⟩,
   .regular ⟨.polynomial 37,[319, 314, 16],⟨areaIndex (0,3,8),true,(300971/1000000)⟩⟩, .regular ⟨.polynomial 68,[15, 53, 285],⟨areaIndex (0,5,9),true,(327807/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[316, 54, 7],⟨areaIndex (0,8,9),true,(341659/1000000)⟩⟩, .regular ⟨.polynomial 39,[24, 311, 303],⟨areaIndex (1,2,4),true,(153793/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(153793/500000)⟩, ⟨areaIndex (0,8,9),true,(341659/1000000)⟩, ⟨areaIndex (0,5,9),true,(327807/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(300971/1000000)⟩, ⟨areaIndex (0,1,8),true,(158211/500000)⟩, ⟨areaIndex (1,4,9),true,(731099/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(714821/1000000)⟩, ⟨areaIndex (0,4,9),true,(695789/1000000)⟩, ⟨areaIndex (0,3,4),true,(695789/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(131249/1000000)⟩, ⟨areaIndex (2,5,8),false,(54917/100000)⟩, ⟨areaIndex (0,1,7),true,(65211/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 58,[312, 308, 26],⟨areaIndex (1,4,8),true,(281939/1000000)⟩⟩, .regular ⟨.polynomial 2,[279, 0, 291],⟨areaIndex (1,8,9),false,(259701/500000)⟩⟩,
   .regular ⟨.polynomial 40,[306, 303, 24],⟨areaIndex (2,4,5),true,(41603/125000)⟩⟩, .regular ⟨.polynomial 41,[306, 26, 293],⟨areaIndex (2,4,9),true,(97033/250000)⟩⟩,
   .regular ⟨.polynomial 43,[16, 294, 58],⟨areaIndex (4,5,9),true,(339731/1000000)⟩⟩, .regular ⟨.polynomial 69,[9, 70, 38, 8, 19],⟨areaIndex (0,1,3),true,(182047/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 70, 321, 12, 284],⟨areaIndex (1,2,3),true,(56839/500000)⟩⟩, .regular ⟨.polynomial 5,[335, 304, 15, 313, 36],⟨areaIndex (0,3,9),true,(26153/200000)⟩⟩,
   .regular ⟨.polynomial 45,[1, 305, 14, 314, 37],⟨areaIndex (1,3,9),true,(115147/1000000)⟩⟩, .regular ⟨.polynomial 70,[49, 302, 0, 305, 22],⟨areaIndex (3,5,9),true,(22081/200000)⟩⟩,
   .regular ⟨.polynomial 71,[42, 5, 331, 15, 293],⟨areaIndex (1,4,5),true,(1839/12500)⟩⟩, .regular ⟨.polynomial 47,[0, 301, 10, 6, 289],⟨areaIndex (4,5,8),true,(61199/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(61199/500000)⟩, ⟨areaIndex (1,4,5),true,(1839/12500)⟩, ⟨areaIndex (3,5,9),true,(22081/200000)⟩,
   ⟨areaIndex (1,3,9),true,(115147/1000000)⟩, ⟨areaIndex (0,3,9),true,(26153/200000)⟩, ⟨areaIndex (1,2,3),true,(56839/500000)⟩,
   ⟨areaIndex (0,1,3),true,(182047/1000000)⟩, ⟨areaIndex (4,5,9),true,(339731/1000000)⟩, ⟨areaIndex (2,4,9),true,(97033/250000)⟩,
   ⟨areaIndex (2,4,5),true,(41603/125000)⟩, ⟨areaIndex (1,8,9),false,(259701/500000)⟩, ⟨areaIndex (1,4,8),true,(281939/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 49,[63, 320, 330, 11, 29],⟨areaIndex (4,7,8),true,(48013/500000)⟩⟩, .regular ⟨.polynomial 72,[60, 303, 12, 306, 11],⟨areaIndex (3,4,8),true,(104577/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[47, 10, 21, 329, 292],⟨areaIndex (0,2,9),true,(71459/500000)⟩⟩, .regular ⟨.polynomial 73,[15, 71, 11, 26, 330, 72, 293],⟨areaIndex (0,2,7),true,(119697/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[22, 334, 2, 27, 15, 339, 29],⟨areaIndex (0,4,7),true,(219789/1000000)⟩⟩, .regular ⟨.polynomial 14,[314, 28, 22, 340, 8, 0, 296],⟨areaIndex (0,7,9),true,(23577/200000)⟩⟩,
   .regular ⟨.polynomial 74,[306, 21, 45, 33, 8, 336, 32],⟨areaIndex (3,5,7),true,(2807/25000)⟩⟩, .regular ⟨.polynomial 16,[315, 24, 312, 8, 9, 18, 298],⟨areaIndex (5,8,9),true,(7883/62500)⟩⟩,
   .regular ⟨.polynomial 51,[28, 328, 6, 31, 23, 332, 63],⟨areaIndex (1,3,7),true,(239583/1000000)⟩⟩, .regular ⟨.polynomial 75,[342, 71, 16, 32, 23, 333, 304],⟨areaIndex (1,5,7),true,(27679/250000)⟩⟩,
   .regular ⟨.polynomial 17,[312, 33, 23, 334, 29, 330, 41],⟨areaIndex (0,4,8),true,(61859/250000)⟩⟩, .regular ⟨.polynomial 17,[313, 34, 24, 335, 30, 331, 66],⟨areaIndex (1,7,9),true,(244707/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(244707/1000000)⟩, ⟨areaIndex (0,4,8),true,(61859/250000)⟩, ⟨areaIndex (1,5,7),true,(27679/250000)⟩,
   ⟨areaIndex (1,3,7),true,(239583/1000000)⟩, ⟨areaIndex (5,8,9),true,(7883/62500)⟩, ⟨areaIndex (3,5,7),true,(2807/25000)⟩,
   ⟨areaIndex (0,7,9),true,(23577/200000)⟩, ⟨areaIndex (0,4,7),true,(219789/1000000)⟩, ⟨areaIndex (0,2,7),true,(119697/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(71459/500000)⟩, ⟨areaIndex (3,4,8),true,(104577/1000000)⟩, ⟨areaIndex (4,7,8),true,(48013/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 62,[68, 317, 20, 27, 9, 10, 307],⟨areaIndex (2,3,8),true,(97541/500000)⟩⟩, .regular ⟨.polynomial 63,[19, 315, 28, 30, 29, 322, 308],⟨areaIndex (1,3,8),true,(302659/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[26, 35, 22, 334, 341, 13, 304],⟨areaIndex (2,7,8),true,(47743/500000)⟩⟩, .regular ⟨.polynomial 76,[31, 43, 1],⟨areaIndex (0,1,3),true,(37097/200000)⟩⟩,
   .regular ⟨.polynomial 19,[12, 11, 332],⟨areaIndex (0,2,4),true,(216243/500000)⟩⟩, .regular ⟨.polynomial 20,[313, 32, 15],⟨areaIndex (0,4,8),false,(55419/125000)⟩⟩,
   .regular ⟨.polynomial 22,[48, 12, 318],⟨areaIndex (0,5,9),true,(164141/500000)⟩⟩, .regular ⟨.polynomial 53,[349, 13, 40],⟨areaIndex (0,8,9),true,(171067/500000)⟩⟩,
   .regular ⟨.polynomial 65,[11, 10, 13],⟨areaIndex (1,3,5),true,(462579/1000000)⟩⟩, .regular ⟨.polynomial 54,[345, 341, 20],⟨areaIndex (1,4,8),true,(141013/500000)⟩⟩,
   .regular ⟨.polynomial 23,[0, 312, 324],⟨areaIndex (1,8,9),false,(103863/200000)⟩⟩, .regular ⟨.polynomial 24,[10, 338, 21],⟨areaIndex (2,3,4),true,(392659/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(392659/1000000)⟩, ⟨areaIndex (1,8,9),false,(103863/200000)⟩, ⟨areaIndex (1,4,8),true,(141013/500000)⟩,
   ⟨areaIndex (1,3,5),true,(462579/1000000)⟩, ⟨areaIndex (0,8,9),true,(171067/500000)⟩, ⟨areaIndex (0,5,9),true,(164141/500000)⟩,
   ⟨areaIndex (0,4,8),false,(55419/125000)⟩, ⟨areaIndex (0,2,4),true,(216243/500000)⟩, ⟨areaIndex (0,1,3),true,(37097/200000)⟩,
   ⟨areaIndex (2,7,8),true,(47743/500000)⟩, ⟨areaIndex (1,3,8),true,(302659/1000000)⟩, ⟨areaIndex (2,3,8),true,(97541/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 26,[22, 332, 24],⟨areaIndex (3,4,5),true,(12799/40000)⟩⟩, .regular ⟨.polynomial 28,[25, 327, 17],⟨areaIndex (4,5,9),true,(170763/500000)⟩⟩,
   .regular ⟨.polynomial 77,[25, 328, 47],⟨areaIndex (4,7,9),true,(12811/40000)⟩⟩, .support 29 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [43, 53] ⟨areaIndex (0,1,9),true,(10213/62500)⟩,
   .support 30 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [44, 61] ⟨areaIndex (0,1,4),true,(22773/125000)⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (2,3,5),false,(27201/40000)⟩⟩,
   .regular ⟨.polynomial 32,[6],⟨areaIndex (2,4,5),false,(607341/1000000)⟩⟩, .regular ⟨.polynomial 32,[40],⟨areaIndex (2,3,4),false,(83397/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[61, 352, 362, 55, 52, 50, 30],⟨areaIndex (3,4,7),true,(322927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[62, 353, 363, 56, 37, 36, 338],⟨areaIndex (3,7,9),true,(6493/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[63, 354, 364, 57, 23, 12],⟨areaIndex (4,7,8),true,(96223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[331, 2, 30, 370, 381, 40, 47],⟨areaIndex (1,2,7),true,(60931/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(60931/500000)⟩, ⟨areaIndex (4,7,8),true,(96223/1000000)⟩, ⟨areaIndex (3,7,9),true,(6493/62500)⟩,
   ⟨areaIndex (3,4,7),true,(322927/1000000)⟩, ⟨areaIndex (2,3,4),false,(83397/125000)⟩, ⟨areaIndex (2,4,5),false,(607341/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(27201/40000)⟩, ⟨areaIndex (0,1,4),true,(22773/125000)⟩, ⟨areaIndex (0,1,9),true,(10213/62500)⟩,
   ⟨areaIndex (4,7,9),true,(12811/40000)⟩, ⟨areaIndex (4,5,9),true,(170763/500000)⟩, ⟨areaIndex (3,4,5),true,(12799/40000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[332, 34, 25, 51, 8, 39, 53],⟨areaIndex (1,8,9),true,(339473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[333, 35, 26, 52, 34, 355, 45],⟨areaIndex (2,8,9),true,(101893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[66, 70, 368, 373, 371, 13, 38],⟨areaIndex (4,5,7),true,(36997/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[334, 341, 19, 28, 10, 329],⟨areaIndex (1,4,8),false,(216481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[334, 340, 34, 70, 55, 348, 345],⟨areaIndex (3,7,8),true,(57487/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,9, true⟩,[67, 62, 35, 371, 338, 18],⟨areaIndex (1,7,9),false,(43849/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[332, 15, 30, 366, 385, 375, 23],⟨areaIndex (0,5,7),true,(58733/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[333, 345, 6, 21, 342, 340],⟨areaIndex (0,1,8),false,(102341/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[334, 346, 7, 22, 28, 340, 48],⟨areaIndex (0,3,8),false,(86481/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[335, 347, 8, 23, 388, 378, 26],⟨areaIndex (0,5,8),true,(33439/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[336, 348, 9, 24, 18, 341],⟨areaIndex (0,8,9),false,(98821/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[337, 349, 10, 25, 338, 50],⟨areaIndex (1,3,8),false,(120751/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(120751/250000)⟩, ⟨areaIndex (0,8,9),false,(98821/200000)⟩, ⟨areaIndex (0,5,8),true,(33439/200000)⟩,
   ⟨areaIndex (0,3,8),false,(86481/200000)⟩, ⟨areaIndex (0,1,8),false,(102341/200000)⟩, ⟨areaIndex (0,5,7),true,(58733/500000)⟩,
   ⟨areaIndex (1,7,9),false,(43849/100000)⟩, ⟨areaIndex (3,7,8),true,(57487/500000)⟩, ⟨areaIndex (1,4,8),false,(216481/500000)⟩,
   ⟨areaIndex (4,5,7),true,(36997/250000)⟩, ⟨areaIndex (2,8,9),true,(101893/500000)⟩, ⟨areaIndex (1,8,9),true,(339473/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[338, 350, 11, 26, 49, 22],⟨areaIndex (4,5,8),true,(122997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[71, 350, 34, 362, 395, 392, 65],⟨areaIndex (0,1,7),true,(26167/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[338, 1, 358, 48, 20, 19],⟨areaIndex (2,5,8),false,(136673/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[339, 2, 359, 49, 17, 24, 351],⟨areaIndex (7,8,9),true,(65741/500000)⟩⟩,
   .regular ⟨.polynomial 66,[382, 17],⟨areaIndex (0,3,4),true,(696073/1000000)⟩⟩, .regular ⟨.polynomial 67,[383, 18],⟨areaIndex (0,4,9),true,(696073/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[374, 13],⟨areaIndex (1,3,4),true,(89353/125000)⟩⟩, .regular ⟨.polynomial 34,[375, 3],⟨areaIndex (1,4,9),true,(182833/250000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 386, 376],⟨areaIndex (0,1,8),true,(63367/200000)⟩⟩, .regular ⟨.polynomial 37,[392, 387, 16],⟨areaIndex (0,3,8),true,(150487/500000)⟩⟩,
   .regular ⟨.polynomial 68,[15, 52, 358],⟨areaIndex (0,5,9),true,(328351/1000000)⟩⟩, .regular ⟨.polynomial 38,[389, 53, 7],⟨areaIndex (0,8,9),true,(342367/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(342367/1000000)⟩, ⟨areaIndex (0,5,9),true,(328351/1000000)⟩, ⟨areaIndex (0,3,8),true,(150487/500000)⟩,
   ⟨areaIndex (0,1,8),true,(63367/200000)⟩, ⟨areaIndex (1,4,9),true,(182833/250000)⟩, ⟨areaIndex (1,3,4),true,(89353/125000)⟩,
   ⟨areaIndex (0,4,9),true,(696073/1000000)⟩, ⟨areaIndex (0,3,4),true,(696073/1000000)⟩, ⟨areaIndex (7,8,9),true,(65741/500000)⟩,
   ⟨areaIndex (2,5,8),false,(136673/250000)⟩, ⟨areaIndex (0,1,7),true,(26167/200000)⟩, ⟨areaIndex (4,5,8),true,(122997/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 39,[24, 384, 376],⟨areaIndex (1,2,4),true,(153931/500000)⟩⟩, .regular ⟨.polynomial 58,[385, 381, 26],⟨areaIndex (1,4,8),true,(282223/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[352, 0, 364],⟨areaIndex (1,8,9),false,(259559/500000)⟩⟩, .regular ⟨.polynomial 40,[379, 376, 24],⟨areaIndex (2,4,5),true,(83497/250000)⟩⟩,
   .regular ⟨.polynomial 41,[379, 26, 366],⟨areaIndex (2,4,9),true,(194893/500000)⟩⟩, .regular ⟨.polynomial 43,[16, 367, 57],⟨areaIndex (4,5,9),true,(2737/8000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 69, 393, 11, 356],⟨areaIndex (1,2,3),true,(113969/1000000)⟩⟩, .regular ⟨.polynomial 5,[407, 376, 14, 385, 35],⟨areaIndex (0,3,9),true,(16399/125000)⟩⟩,
   .regular ⟨.polynomial 45,[1, 377, 13, 386, 36],⟨areaIndex (1,3,9),true,(14441/125000)⟩⟩, .regular ⟨.polynomial 70,[48, 374, 0, 377, 21],⟨areaIndex (3,5,9),true,(111311/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[41, 4, 403, 14, 365],⟨areaIndex (1,4,5),true,(29617/200000)⟩⟩, .regular ⟨.polynomial 47,[0, 373, 9, 5, 361],⟨areaIndex (4,5,8),true,(123361/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(123361/1000000)⟩, ⟨areaIndex (1,4,5),true,(29617/200000)⟩, ⟨areaIndex (3,5,9),true,(111311/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(14441/125000)⟩, ⟨areaIndex (0,3,9),true,(16399/125000)⟩, ⟨areaIndex (1,2,3),true,(113969/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(2737/8000)⟩, ⟨areaIndex (2,4,9),true,(194893/500000)⟩, ⟨areaIndex (2,4,5),true,(83497/250000)⟩,
   ⟨areaIndex (1,8,9),false,(259559/500000)⟩, ⟨areaIndex (1,4,8),true,(282223/1000000)⟩, ⟨areaIndex (1,2,4),true,(153931/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 49,[61, 392, 402, 10, 28],⟨areaIndex (4,7,8),true,(96263/1000000)⟩⟩, .regular ⟨.polynomial 72,[59, 375, 11, 378, 10],⟨areaIndex (3,4,8),true,(104781/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[46, 9, 20, 401, 364],⟨areaIndex (0,2,9),true,(143601/1000000)⟩⟩, .regular ⟨.polynomial 73,[14, 69, 10, 25, 402, 70, 365],⟨areaIndex (0,2,7),true,(120457/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[21, 406, 2, 26, 14, 411, 28],⟨areaIndex (0,4,7),true,(220359/1000000)⟩⟩, .regular ⟨.polynomial 14,[386, 27, 21, 412, 8, 0, 368],⟨areaIndex (0,7,9),true,(118119/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[378, 20, 44, 32, 8, 408, 31],⟨areaIndex (3,5,7),true,(112753/1000000)⟩⟩, .regular ⟨.polynomial 16,[387, 23, 384, 8, 9, 17, 370],⟨areaIndex (5,8,9),true,(126573/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[27, 400, 6, 30, 22, 404, 62],⟨areaIndex (1,3,7),true,(240067/1000000)⟩⟩, .regular ⟨.polynomial 75,[414, 69, 15, 31, 22, 405, 376],⟨areaIndex (1,5,7),true,(111403/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[384, 32, 22, 406, 28, 402, 40],⟨areaIndex (0,4,8),true,(247993/1000000)⟩⟩, .regular ⟨.polynomial 17,[385, 33, 23, 407, 29, 403, 65],⟨areaIndex (1,7,9),true,(245273/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(245273/1000000)⟩, ⟨areaIndex (0,4,8),true,(247993/1000000)⟩, ⟨areaIndex (1,5,7),true,(111403/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(240067/1000000)⟩, ⟨areaIndex (5,8,9),true,(126573/1000000)⟩, ⟨areaIndex (3,5,7),true,(112753/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(118119/1000000)⟩, ⟨areaIndex (0,4,7),true,(220359/1000000)⟩, ⟨areaIndex (0,2,7),true,(120457/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(143601/1000000)⟩, ⟨areaIndex (3,4,8),true,(104781/1000000)⟩, ⟨areaIndex (4,7,8),true,(96263/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 62,[67, 389, 19, 26, 9, 10, 379],⟨areaIndex (2,3,8),true,(7843/40000)⟩⟩, .regular ⟨.polynomial 63,[69, 387, 27, 29, 28, 394, 380],⟨areaIndex (1,3,8),true,(75787/250000)⟩⟩,
   .regular ⟨.polynomial 64,[25, 34, 21, 406, 413, 13, 376],⟨areaIndex (2,7,8),true,(95803/1000000)⟩⟩, .regular ⟨.polynomial 76,[30, 42, 1],⟨areaIndex (0,1,3),true,(93789/500000)⟩⟩,
   .regular ⟨.polynomial 19,[12, 11, 404],⟨areaIndex (0,2,4),true,(54227/125000)⟩⟩, .regular ⟨.polynomial 20,[385, 31, 15],⟨areaIndex (0,4,8),false,(88629/200000)⟩⟩,
   .regular ⟨.polynomial 22,[47, 12, 390],⟨areaIndex (0,5,9),true,(65717/200000)⟩⟩, .regular ⟨.polynomial 53,[421, 13, 39],⟨areaIndex (0,8,9),true,(342601/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[11, 10, 13],⟨areaIndex (1,3,5),true,(464223/1000000)⟩⟩, .regular ⟨.polynomial 54,[417, 413, 20],⟨areaIndex (1,4,8),true,(282263/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[0, 384, 396],⟨areaIndex (1,8,9),false,(259539/500000)⟩⟩, .regular ⟨.polynomial 24,[10, 410, 21],⟨areaIndex (2,3,4),true,(6154/15625)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(6154/15625)⟩, ⟨areaIndex (1,8,9),false,(259539/500000)⟩, ⟨areaIndex (1,4,8),true,(282263/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(464223/1000000)⟩, ⟨areaIndex (0,8,9),true,(342601/1000000)⟩, ⟨areaIndex (0,5,9),true,(65717/200000)⟩,
   ⟨areaIndex (0,4,8),false,(88629/200000)⟩, ⟨areaIndex (0,2,4),true,(54227/125000)⟩, ⟨areaIndex (0,1,3),true,(93789/500000)⟩,
   ⟨areaIndex (2,7,8),true,(95803/1000000)⟩, ⟨areaIndex (1,3,8),true,(75787/250000)⟩, ⟨areaIndex (2,3,8),true,(7843/40000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 26,[22, 404, 24],⟨areaIndex (3,4,5),true,(160571/500000)⟩⟩, .regular ⟨.polynomial 28,[25, 399, 17],⟨areaIndex (4,5,9),true,(171467/500000)⟩⟩,
   .regular ⟨.polynomial 77,[25, 400, 46],⟨areaIndex (4,7,9),true,(64149/200000)⟩⟩, .support 29 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [42, 52] ⟨areaIndex (0,1,9),true,(40951/250000)⟩,
   .support 30 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [43, 60] ⟨areaIndex (0,1,4),true,(182741/1000000)⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (2,3,5),false,(339429/500000)⟩⟩,
   .regular ⟨.polynomial 32,[6],⟨areaIndex (2,4,5),false,(9471/15625)⟩⟩, .regular ⟨.polynomial 32,[39],⟨areaIndex (2,3,4),false,(166503/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[60, 424, 434, 54, 51, 49, 30],⟨areaIndex (3,4,7),true,(161559/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[61, 425, 435, 55, 37, 36, 410],⟨areaIndex (3,7,9),true,(20807/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[62, 426, 436, 56, 23, 12],⟨areaIndex (4,7,8),true,(96371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[403, 2, 30, 442, 453, 40, 46],⟨areaIndex (1,2,7),true,(60991/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(60991/500000)⟩, ⟨areaIndex (4,7,8),true,(96371/1000000)⟩, ⟨areaIndex (3,7,9),true,(20807/200000)⟩,
   ⟨areaIndex (3,4,7),true,(161559/500000)⟩, ⟨areaIndex (2,3,4),false,(166503/250000)⟩, ⟨areaIndex (2,4,5),false,(9471/15625)⟩,
   ⟨areaIndex (2,3,5),false,(339429/500000)⟩, ⟨areaIndex (0,1,4),true,(182741/1000000)⟩, ⟨areaIndex (0,1,9),true,(40951/250000)⟩,
   ⟨areaIndex (4,7,9),true,(64149/200000)⟩, ⟨areaIndex (4,5,9),true,(171467/500000)⟩, ⟨areaIndex (3,4,5),true,(160571/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[404, 34, 25, 50, 8, 39, 52],⟨areaIndex (1,8,9),true,(339817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[405, 35, 26, 51, 34, 427, 44],⟨areaIndex (2,8,9),true,(20447/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[65, 69, 440, 445, 443, 13, 38],⟨areaIndex (4,5,7),true,(148597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[406, 413, 19, 28, 10, 401],⟨areaIndex (1,4,8),false,(108107/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,9, true⟩,[65, 60, 34, 442, 409, 17],⟨areaIndex (1,7,9),false,(27393/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[403, 14, 29, 437, 456, 446, 22],⟨areaIndex (0,5,7),true,(117497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[404, 416, 5, 20, 413, 411],⟨areaIndex (0,1,8),false,(31981/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[405, 417, 6, 21, 27, 411, 47],⟨areaIndex (0,3,8),false,(431793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[406, 418, 7, 22, 459, 449, 25],⟨areaIndex (0,5,8),true,(20919/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[407, 419, 8, 23, 17, 412],⟨areaIndex (0,8,9),false,(493831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[408, 420, 9, 24, 409, 49],⟨areaIndex (1,3,8),false,(482617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[409, 421, 10, 25, 48, 21],⟨areaIndex (4,5,8),true,(7727/62500)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(7727/62500)⟩, ⟨areaIndex (1,3,8),false,(482617/1000000)⟩, ⟨areaIndex (0,8,9),false,(493831/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(20919/125000)⟩, ⟨areaIndex (0,3,8),false,(431793/1000000)⟩, ⟨areaIndex (0,1,8),false,(31981/62500)⟩,
   ⟨areaIndex (0,5,7),true,(117497/1000000)⟩, ⟨areaIndex (1,7,9),false,(27393/62500)⟩, ⟨areaIndex (1,4,8),false,(108107/250000)⟩,
   ⟨areaIndex (4,5,7),true,(148597/1000000)⟩, ⟨areaIndex (2,8,9),true,(20447/100000)⟩, ⟨areaIndex (1,8,9),true,(339817/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[69, 421, 33, 433, 466, 463, 63],⟨areaIndex (0,1,7),true,(131077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[409, 1, 429, 47, 19, 18],⟨areaIndex (2,5,8),false,(136373/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[410, 2, 430, 48, 16, 23, 422],⟨areaIndex (7,8,9),true,(131599/1000000)⟩⟩, .regular ⟨.polynomial 66,[453, 16],⟨areaIndex (0,3,4),true,(696221/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[454, 17],⟨areaIndex (0,4,9),true,(696221/1000000)⟩⟩, .regular ⟨.polynomial 34,[445, 2],⟨areaIndex (1,4,9),true,(731449/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 456, 446],⟨areaIndex (0,1,8),true,(317077/1000000)⟩⟩, .regular ⟨.polynomial 68,[13, 49, 427],⟨areaIndex (0,5,9),true,(41077/125000)⟩⟩,
   .regular ⟨.polynomial 38,[458, 50, 5],⟨areaIndex (0,8,9),true,(171359/500000)⟩⟩, .regular ⟨.polynomial 39,[21, 453, 445],⟨areaIndex (1,2,4),true,(153991/500000)⟩⟩,
   .regular ⟨.polynomial 58,[454, 450, 23],⟨areaIndex (1,4,8),true,(282371/1000000)⟩⟩, .regular ⟨.polynomial 2,[421, 0, 433],⟨areaIndex (1,8,9),false,(51897/100000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(51897/100000)⟩, ⟨areaIndex (1,4,8),true,(282371/1000000)⟩, ⟨areaIndex (1,2,4),true,(153991/500000)⟩,
   ⟨areaIndex (0,8,9),true,(171359/500000)⟩, ⟨areaIndex (0,5,9),true,(41077/125000)⟩, ⟨areaIndex (0,1,8),true,(317077/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(731449/1000000)⟩, ⟨areaIndex (0,4,9),true,(696221/1000000)⟩, ⟨areaIndex (0,3,4),true,(696221/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(131599/1000000)⟩, ⟨areaIndex (2,5,8),false,(136373/250000)⟩, ⟨areaIndex (0,1,7),true,(131077/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 40,[448, 445, 21],⟨areaIndex (2,4,5),true,(334597/1000000)⟩⟩, .regular ⟨.polynomial 41,[448, 23, 435],⟨areaIndex (2,4,9),true,(39047/100000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 436, 54],⟨areaIndex (4,5,9),true,(68641/200000)⟩⟩, .regular ⟨.polynomial 4,[5, 66, 462, 80, 425],⟨areaIndex (1,2,3),true,(28529/250000)⟩⟩,
   .regular ⟨.polynomial 5,[476, 445, 12, 454, 32],⟨areaIndex (0,3,9),true,(131441/1000000)⟩⟩, .regular ⟨.polynomial 45,[1, 446, 82, 455, 33],⟨areaIndex (1,3,9),true,(463/4000)⟩⟩,
   .regular ⟨.polynomial 70,[45, 443, 0, 446, 19],⟨areaIndex (3,5,9),true,(1397/12500)⟩⟩, .regular ⟨.polynomial 71,[38, 4, 472, 13, 434],⟨areaIndex (1,4,5),true,(148539/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 442, 9, 5, 430],⟨areaIndex (4,5,8),true,(61903/500000)⟩⟩, .regular ⟨.polynomial 49,[58, 461, 471, 10, 26],⟨areaIndex (4,7,8),true,(12049/125000)⟩⟩,
   .regular ⟨.polynomial 72,[56, 444, 11, 447, 10],⟨areaIndex (3,4,8),true,(4197/40000)⟩⟩, .regular ⟨.polynomial 10,[43, 9, 18, 470, 433],⟨areaIndex (0,2,9),true,(28783/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(28783/200000)⟩, ⟨areaIndex (3,4,8),true,(4197/40000)⟩, ⟨areaIndex (4,7,8),true,(12049/125000)⟩,
   ⟨areaIndex (4,5,8),true,(61903/500000)⟩, ⟨areaIndex (1,4,5),true,(148539/1000000)⟩, ⟨areaIndex (3,5,9),true,(1397/12500)⟩,
   ⟨areaIndex (1,3,9),true,(463/4000)⟩, ⟨areaIndex (0,3,9),true,(131441/1000000)⟩, ⟨areaIndex (1,2,3),true,(28529/250000)⟩,
   ⟨areaIndex (4,5,9),true,(68641/200000)⟩, ⟨areaIndex (2,4,9),true,(39047/100000)⟩, ⟨areaIndex (2,4,5),true,(334597/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 73,[14, 66, 10, 23, 471, 67, 434],⟨areaIndex (0,2,7),true,(120819/1000000)⟩⟩, .regular ⟨.polynomial 13,[90, 475, 2, 24, 14, 480, 26],⟨areaIndex (0,4,7),true,(13791/62500)⟩⟩,
   .regular ⟨.polynomial 14,[455, 25, 20, 481, 8, 0, 437],⟨areaIndex (0,7,9),true,(473/4000)⟩⟩, .regular ⟨.polynomial 74,[447, 89, 41, 30, 8, 477, 29],⟨areaIndex (3,5,7),true,(112983/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[456, 22, 453, 8, 9, 17, 439],⟨areaIndex (5,8,9),true,(126793/1000000)⟩⟩, .regular ⟨.polynomial 51,[25, 469, 6, 28, 91, 473, 59],⟨areaIndex (1,3,7),true,(24031/100000)⟩⟩,
   .regular ⟨.polynomial 75,[483, 66, 15, 29, 22, 474, 445],⟨areaIndex (1,5,7),true,(55873/500000)⟩⟩, .regular ⟨.polynomial 17,[453, 30, 22, 475, 26, 471, 38],⟨areaIndex (0,4,8),true,(31033/125000)⟩⟩,
   .regular ⟨.polynomial 17,[454, 31, 23, 476, 27, 472, 62],⟨areaIndex (1,7,9),true,(245543/1000000)⟩⟩, .regular ⟨.polynomial 62,[64, 458, 19, 95, 9, 10, 448],⟨areaIndex (2,3,8),true,(19651/100000)⟩⟩,
   .regular ⟨.polynomial 63,[66, 456, 96, 28, 27, 463, 449],⟨areaIndex (1,3,8),true,(151717/500000)⟩⟩, .regular ⟨.polynomial 64,[25, 32, 21, 475, 482, 13, 445],⟨areaIndex (2,7,8),true,(19189/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(19189/200000)⟩, ⟨areaIndex (1,3,8),true,(151717/500000)⟩, ⟨areaIndex (2,3,8),true,(19651/100000)⟩,
   ⟨areaIndex (1,7,9),true,(245543/1000000)⟩, ⟨areaIndex (0,4,8),true,(31033/125000)⟩, ⟨areaIndex (1,5,7),true,(55873/500000)⟩,
   ⟨areaIndex (1,3,7),true,(24031/100000)⟩, ⟨areaIndex (5,8,9),true,(126793/1000000)⟩, ⟨areaIndex (3,5,7),true,(112983/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(473/4000)⟩, ⟨areaIndex (0,4,7),true,(13791/62500)⟩, ⟨areaIndex (0,2,7),true,(120819/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 76,[29, 40, 1],⟨areaIndex (0,1,3),true,(94359/500000)⟩⟩, .regular ⟨.polynomial 19,[12, 11, 473],⟨areaIndex (0,2,4),true,(17379/40000)⟩⟩,
   .regular ⟨.polynomial 20,[454, 100, 15],⟨areaIndex (0,4,8),false,(443001/1000000)⟩⟩, .regular ⟨.polynomial 22,[45, 12, 459],⟨areaIndex (0,5,9),true,(328747/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[490, 13, 37],⟨areaIndex (0,8,9),true,(342849/1000000)⟩⟩, .regular ⟨.polynomial 65,[11, 10, 13],⟨areaIndex (1,3,5),true,(465039/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[486, 482, 20],⟨areaIndex (1,4,8),true,(35299/125000)⟩⟩, .regular ⟨.polynomial 23,[0, 453, 465],⟨areaIndex (1,8,9),false,(518949/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 479, 21],⟨areaIndex (2,3,4),true,(78887/200000)⟩⟩, .regular ⟨.polynomial 26,[22, 473, 24],⟨areaIndex (3,4,5),true,(321731/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[25, 468, 17],⟨areaIndex (4,5,9),true,(343599/1000000)⟩⟩, .regular ⟨.polynomial 77,[25, 469, 44],⟨areaIndex (4,7,9),true,(320991/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(320991/1000000)⟩, ⟨areaIndex (4,5,9),true,(343599/1000000)⟩, ⟨areaIndex (3,4,5),true,(321731/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(78887/200000)⟩, ⟨areaIndex (1,8,9),false,(518949/1000000)⟩, ⟨areaIndex (1,4,8),true,(35299/125000)⟩,
   ⟨areaIndex (1,3,5),true,(465039/1000000)⟩, ⟨areaIndex (0,8,9),true,(342849/1000000)⟩, ⟨areaIndex (0,5,9),true,(328747/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(443001/1000000)⟩, ⟨areaIndex (0,2,4),true,(17379/40000)⟩, ⟨areaIndex (0,1,3),true,(94359/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.support 29 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [41, 50] ⟨areaIndex (0,1,9),true,(82007/500000)⟩, .support 30 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [42, 57] ⟨areaIndex (0,1,4),true,(91523/500000)⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (2,3,5),false,(678269/1000000)⟩⟩, .regular ⟨.polynomial 32,[6],⟨areaIndex (2,4,5),false,(121113/200000)⟩⟩,
   .regular ⟨.polynomial 32,[39],⟨areaIndex (2,3,4),false,(665403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[58, 493, 503, 52, 49, 118, 30],⟨areaIndex (3,4,7),true,(8081/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[59, 494, 504, 53, 37, 36, 479],⟨areaIndex (3,7,9),true,(104121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[60, 495, 505, 54, 23, 12],⟨areaIndex (4,7,8),true,(19289/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[472, 2, 30, 511, 522, 40, 46],⟨areaIndex (1,2,7),true,(3051/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[473, 34, 25, 119, 8, 39, 51],⟨areaIndex (1,8,9),true,(340009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[474, 35, 26, 120, 34, 496, 44],⟨areaIndex (2,8,9),true,(204759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[63, 138, 509, 514, 512, 13, 38],⟨areaIndex (4,5,7),true,(148899/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(148899/1000000)⟩, ⟨areaIndex (2,8,9),true,(204759/1000000)⟩, ⟨areaIndex (1,8,9),true,(340009/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(3051/25000)⟩, ⟨areaIndex (4,7,8),true,(19289/200000)⟩, ⟨areaIndex (3,7,9),true,(104121/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(8081/25000)⟩, ⟨areaIndex (2,3,4),false,(665403/1000000)⟩, ⟨areaIndex (2,4,5),false,(121113/200000)⟩,
   ⟨areaIndex (2,3,5),false,(678269/1000000)⟩, ⟨areaIndex (0,1,4),true,(91523/500000)⟩, ⟨areaIndex (0,1,9),true,(82007/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[475, 482, 19, 28, 10, 470],⟨areaIndex (1,4,8),false,(27009/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,9, true⟩,[63, 58, 34, 511, 478, 17],⟨areaIndex (1,7,9),false,(109547/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[472, 14, 29, 506, 525, 515, 22],⟨areaIndex (0,5,7),true,(58757/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[473, 485, 5, 20, 482, 480],⟨areaIndex (0,1,8),false,(511691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[474, 486, 6, 21, 27, 480, 47],⟨areaIndex (0,3,8),false,(86291/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[475, 487, 7, 22, 528, 518, 25],⟨areaIndex (0,5,8),true,(83719/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[476, 488, 8, 23, 17, 481],⟨areaIndex (0,8,9),false,(246841/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[477, 489, 9, 24, 478, 49],⟨areaIndex (1,3,8),false,(482401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[478, 490, 10, 25, 48, 21],⟨areaIndex (4,5,8),true,(123939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[67, 490, 33, 502, 535, 532, 62],⟨areaIndex (0,1,7),true,(65601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[478, 1, 498, 47, 19, 18],⟨areaIndex (2,5,8),false,(544843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[479, 2, 499, 48, 16, 23, 491],⟨areaIndex (7,8,9),true,(131663/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(131663/1000000)⟩, ⟨areaIndex (2,5,8),false,(544843/1000000)⟩, ⟨areaIndex (0,1,7),true,(65601/500000)⟩,
   ⟨areaIndex (4,5,8),true,(123939/1000000)⟩, ⟨areaIndex (1,3,8),false,(482401/1000000)⟩, ⟨areaIndex (0,8,9),false,(246841/500000)⟩,
   ⟨areaIndex (0,5,8),true,(83719/500000)⟩, ⟨areaIndex (0,3,8),false,(86291/200000)⟩, ⟨areaIndex (0,1,8),false,(511691/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(58757/500000)⟩, ⟨areaIndex (1,7,9),false,(109547/250000)⟩, ⟨areaIndex (1,4,8),false,(27009/62500)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 66,[522, 16],⟨areaIndex (0,3,4),true,(139259/200000)⟩⟩, .regular ⟨.polynomial 67,[523, 17],⟨areaIndex (0,4,9),true,(139259/200000)⟩⟩,
   .regular ⟨.polynomial 34,[514, 2],⟨areaIndex (1,4,9),true,(731513/1000000)⟩⟩, .regular ⟨.polynomial 35,[5, 525, 515],⟨areaIndex (0,1,8),true,(158601/500000)⟩⟩,
   .regular ⟨.polynomial 68,[13, 49, 496],⟨areaIndex (0,5,9),true,(82191/250000)⟩⟩, .regular ⟨.polynomial 38,[527, 50, 5],⟨areaIndex (0,8,9),true,(342913/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[21, 522, 514],⟨areaIndex (1,2,4),true,(7701/25000)⟩⟩, .regular ⟨.polynomial 58,[523, 519, 23],⟨areaIndex (1,4,8),true,(56489/200000)⟩⟩,
   .regular ⟨.polynomial 2,[490, 0, 502],⟨areaIndex (1,8,9),false,(32431/62500)⟩⟩, .regular ⟨.polynomial 40,[517, 514, 21],⟨areaIndex (2,4,5),true,(334899/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[517, 23, 504],⟨areaIndex (2,4,9),true,(390759/1000000)⟩⟩, .regular ⟨.polynomial 43,[14, 505, 54],⟨areaIndex (4,5,9),true,(85933/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(85933/250000)⟩, ⟨areaIndex (2,4,9),true,(390759/1000000)⟩, ⟨areaIndex (2,4,5),true,(334899/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(32431/62500)⟩, ⟨areaIndex (1,4,8),true,(56489/200000)⟩, ⟨areaIndex (1,2,4),true,(7701/25000)⟩,
   ⟨areaIndex (0,8,9),true,(342913/1000000)⟩, ⟨areaIndex (0,5,9),true,(82191/250000)⟩, ⟨areaIndex (0,1,8),true,(158601/500000)⟩,
   ⟨areaIndex (1,4,9),true,(731513/1000000)⟩, ⟨areaIndex (0,4,9),true,(139259/200000)⟩, ⟨areaIndex (0,3,4),true,(139259/200000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 4,[5, 66, 531, 149, 494],⟨areaIndex (1,2,3),true,(571/5000)⟩⟩, .regular ⟨.polynomial 5,[545, 514, 12, 523, 32],⟨areaIndex (0,3,9),true,(32893/250000)⟩⟩,
   .regular ⟨.polynomial 45,[1, 515, 151, 524, 33],⟨areaIndex (1,3,9),true,(28967/250000)⟩⟩, .regular ⟨.polynomial 70,[45, 512, 0, 515, 19],⟨areaIndex (3,5,9),true,(11199/100000)⟩⟩,
   .regular ⟨.polynomial 71,[38, 4, 541, 13, 503],⟨areaIndex (1,4,5),true,(74387/500000)⟩⟩, .regular ⟨.polynomial 47,[0, 511, 9, 5, 499],⟨areaIndex (4,5,8),true,(4961/40000)⟩⟩,
   .regular ⟨.polynomial 49,[58, 530, 540, 10, 26],⟨areaIndex (4,7,8),true,(12057/125000)⟩⟩, .regular ⟨.polynomial 72,[56, 513, 11, 516, 10],⟨areaIndex (3,4,8),true,(21001/200000)⟩⟩,
   .regular ⟨.polynomial 10,[43, 9, 18, 539, 502],⟨areaIndex (0,2,9),true,(144067/1000000)⟩⟩, .regular ⟨.polynomial 13,[158, 543, 1, 23, 13, 548, 25],⟨areaIndex (0,4,7),true,(110409/500000)⟩⟩,
   .regular ⟨.polynomial 14,[523, 24, 19, 549, 7, 0, 505],⟨areaIndex (0,7,9),true,(118319/1000000)⟩⟩, .regular ⟨.polynomial 74,[515, 157, 40, 29, 7, 545, 28],⟨areaIndex (3,5,7),true,(28277/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(28277/250000)⟩, ⟨areaIndex (0,7,9),true,(118319/1000000)⟩, ⟨areaIndex (0,4,7),true,(110409/500000)⟩,
   ⟨areaIndex (0,2,9),true,(144067/1000000)⟩, ⟨areaIndex (3,4,8),true,(21001/200000)⟩, ⟨areaIndex (4,7,8),true,(12057/125000)⟩,
   ⟨areaIndex (4,5,8),true,(4961/40000)⟩, ⟨areaIndex (1,4,5),true,(74387/500000)⟩, ⟨areaIndex (3,5,9),true,(11199/100000)⟩,
   ⟨areaIndex (1,3,9),true,(28967/250000)⟩, ⟨areaIndex (0,3,9),true,(32893/250000)⟩, ⟨areaIndex (1,2,3),true,(571/5000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 16,[524, 21, 521, 7, 8, 16, 507],⟨areaIndex (5,8,9),true,(63453/500000)⟩⟩, .regular ⟨.polynomial 51,[24, 537, 5, 27, 159, 541, 58],⟨areaIndex (1,3,7),true,(240457/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[551, 65, 14, 28, 21, 542, 513],⟨areaIndex (1,5,7),true,(111917/1000000)⟩⟩, .regular ⟨.polynomial 17,[521, 29, 21, 543, 25, 539, 37],⟨areaIndex (0,4,8),true,(49681/200000)⟩⟩,
   .regular ⟨.polynomial 17,[522, 30, 22, 544, 26, 540, 61],⟨areaIndex (1,7,9),true,(122853/500000)⟩⟩, .regular ⟨.polynomial 62,[63, 526, 18, 163, 8, 9, 516],⟨areaIndex (2,3,8),true,(19671/100000)⟩⟩,
   .regular ⟨.polynomial 63,[65, 524, 164, 27, 26, 531, 517],⟨areaIndex (1,3,8),true,(30359/100000)⟩⟩, .regular ⟨.polynomial 64,[24, 31, 20, 543, 550, 12, 513],⟨areaIndex (2,7,8),true,(96013/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[28, 39, 1],⟨areaIndex (0,1,3),true,(189337/1000000)⟩⟩, .regular ⟨.polynomial 20,[521, 167, 13],⟨areaIndex (0,4,8),false,(442921/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[43, 11, 526],⟨areaIndex (0,5,9),true,(328833/1000000)⟩⟩, .regular ⟨.polynomial 53,[557, 12, 35],⟨areaIndex (0,8,9),true,(171491/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(171491/500000)⟩, ⟨areaIndex (0,5,9),true,(328833/1000000)⟩, ⟨areaIndex (0,4,8),false,(442921/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(189337/1000000)⟩, ⟨areaIndex (2,7,8),true,(96013/1000000)⟩, ⟨areaIndex (1,3,8),true,(30359/100000)⟩,
   ⟨areaIndex (2,3,8),true,(19671/100000)⟩, ⟨areaIndex (1,7,9),true,(122853/500000)⟩, ⟨areaIndex (0,4,8),true,(49681/200000)⟩,
   ⟨areaIndex (1,5,7),true,(111917/1000000)⟩, ⟨areaIndex (1,3,7),true,(240457/1000000)⟩, ⟨areaIndex (5,8,9),true,(63453/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 65,[10, 9, 12],⟨areaIndex (1,3,5),true,(232741/500000)⟩⟩, .regular ⟨.polynomial 54,[553, 549, 18],⟨areaIndex (1,4,8),true,(35307/125000)⟩⟩,
   .regular ⟨.polynomial 23,[0, 520, 532],⟨areaIndex (1,8,9),false,(103777/200000)⟩⟩, .regular ⟨.polynomial 24,[9, 546, 19],⟨areaIndex (2,3,4),true,(78943/200000)⟩⟩,
   .regular ⟨.polynomial 26,[20, 540, 22],⟨areaIndex (3,4,5),true,(32203/100000)⟩⟩, .regular ⟨.polynomial 28,[23, 535, 16],⟨areaIndex (4,5,9),true,(343931/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[23, 536, 42],⟨areaIndex (4,7,9),true,(321119/1000000)⟩⟩, .support 29 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [39, 48] ⟨areaIndex (0,1,9),true,(1313/8000)⟩,
   .support 30 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [40, 55] ⟨areaIndex (0,1,4),true,(91603/500000)⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (2,3,5),false,(67797/100000)⟩⟩,
   .regular ⟨.polynomial 32,[6],⟨areaIndex (2,4,5),false,(121057/200000)⟩⟩, .regular ⟨.polynomial 32,[37],⟨areaIndex (2,3,4),false,(665101/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(665101/1000000)⟩, ⟨areaIndex (2,4,5),false,(121057/200000)⟩, ⟨areaIndex (2,3,5),false,(67797/100000)⟩,
   ⟨areaIndex (0,1,4),true,(91603/500000)⟩, ⟨areaIndex (0,1,9),true,(1313/8000)⟩, ⟨areaIndex (4,7,9),true,(321119/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(343931/1000000)⟩, ⟨areaIndex (3,4,5),true,(32203/100000)⟩, ⟨areaIndex (2,3,4),true,(78943/200000)⟩,
   ⟨areaIndex (1,8,9),false,(103777/200000)⟩, ⟨areaIndex (1,4,8),true,(35307/125000)⟩, ⟨areaIndex (1,3,5),true,(232741/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[56, 560, 570, 50, 47, 185, 28],⟨areaIndex (3,4,7),true,(161653/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[57, 561, 571, 51, 35, 34, 546],⟨areaIndex (3,7,9),true,(52083/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[58, 562, 572, 52, 22, 12],⟨areaIndex (4,7,8),true,(24121/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[539, 2, 29, 578, 589, 38, 44],⟨areaIndex (1,2,7),true,(15259/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[540, 32, 24, 186, 8, 37, 49],⟨areaIndex (1,8,9),true,(340111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[541, 33, 25, 187, 32, 563, 42],⟨areaIndex (2,8,9),true,(40977/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[61, 205, 576, 581, 579, 13, 36],⟨areaIndex (4,5,7),true,(74527/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[542, 549, 19, 27, 10, 537],⟨areaIndex (1,4,8),false,(53999/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,9, true⟩,[61, 56, 33, 578, 545, 17],⟨areaIndex (1,7,9),false,(87627/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[539, 14, 28, 573, 592, 582, 22],⟨areaIndex (0,5,7),true,(117523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[540, 552, 5, 20, 549, 547],⟨areaIndex (0,1,8),false,(511689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[541, 553, 6, 21, 15, 546],⟨areaIndex (0,8,9),false,(61701/125000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(61701/125000)⟩, ⟨areaIndex (0,1,8),false,(511689/1000000)⟩, ⟨areaIndex (0,5,7),true,(117523/1000000)⟩,
   ⟨areaIndex (1,7,9),false,(87627/200000)⟩, ⟨areaIndex (1,4,8),false,(53999/125000)⟩, ⟨areaIndex (4,5,7),true,(74527/500000)⟩,
   ⟨areaIndex (2,8,9),true,(40977/200000)⟩, ⟨areaIndex (1,8,9),true,(340111/1000000)⟩, ⟨areaIndex (1,2,7),true,(15259/125000)⟩,
   ⟨areaIndex (4,7,8),true,(24121/250000)⟩, ⟨areaIndex (3,7,9),true,(52083/500000)⟩, ⟨areaIndex (3,4,7),true,(161653/500000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[542, 554, 7, 22, 543, 45],⟨areaIndex (1,3,8),false,(482291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[543, 555, 8, 23, 44, 19],⟨areaIndex (4,5,8),true,(31023/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[63, 555, 30, 567, 600, 597, 58],⟨areaIndex (0,1,7),true,(131269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[543, 1, 563, 43, 17, 16],⟨areaIndex (2,5,8),false,(136127/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[544, 2, 564, 44, 14, 21, 556],⟨areaIndex (7,8,9),true,(8231/62500)⟩⟩, .regular ⟨.polynomial 66,[587, 14],⟨areaIndex (0,3,4),true,(348167/500000)⟩⟩,
   .regular ⟨.polynomial 67,[588, 15],⟨areaIndex (0,4,9),true,(348167/500000)⟩⟩, .regular ⟨.polynomial 34,[579, 2],⟨areaIndex (1,4,9),true,(365773/500000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 590, 580],⟨areaIndex (0,1,8),true,(317269/1000000)⟩⟩, .regular ⟨.polynomial 38,[591, 46, 4],⟨areaIndex (0,8,9),true,(68603/200000)⟩⟩,
   .regular ⟨.polynomial 39,[18, 586, 578],⟨areaIndex (1,2,4),true,(38509/125000)⟩⟩, .regular ⟨.polynomial 58,[587, 583, 20],⟨areaIndex (1,4,8),true,(70621/250000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(70621/250000)⟩, ⟨areaIndex (1,2,4),true,(38509/125000)⟩, ⟨areaIndex (0,8,9),true,(68603/200000)⟩,
   ⟨areaIndex (0,1,8),true,(317269/1000000)⟩, ⟨areaIndex (1,4,9),true,(365773/500000)⟩, ⟨areaIndex (0,4,9),true,(348167/500000)⟩,
   ⟨areaIndex (0,3,4),true,(348167/500000)⟩, ⟨areaIndex (7,8,9),true,(8231/62500)⟩, ⟨areaIndex (2,5,8),false,(136127/250000)⟩,
   ⟨areaIndex (0,1,7),true,(131269/1000000)⟩, ⟨areaIndex (4,5,8),true,(31023/250000)⟩, ⟨areaIndex (1,3,8),false,(482291/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 2,[554, 0, 566],⟨areaIndex (1,8,9),false,(518857/1000000)⟩⟩, .regular ⟨.polynomial 40,[581, 578, 18],⟨areaIndex (2,4,5),true,(167527/500000)⟩⟩,
   .regular ⟨.polynomial 41,[581, 20, 568],⟨areaIndex (2,4,9),true,(78177/200000)⟩⟩, .regular ⟨.polynomial 43,[13, 569, 50],⟨areaIndex (4,5,9),true,(171999/500000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 61, 595, 213, 558],⟨areaIndex (1,2,3),true,(22849/200000)⟩⟩, .regular ⟨.polynomial 5,[609, 578, 11, 587, 29],⟨areaIndex (0,3,9),true,(131637/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[1, 579, 215, 588, 30],⟨areaIndex (1,3,9),true,(115927/1000000)⟩⟩, .regular ⟨.polynomial 70,[42, 576, 0, 579, 18],⟨areaIndex (3,5,9),true,(7007/62500)⟩⟩,
   .regular ⟨.polynomial 71,[35, 4, 605, 12, 567],⟨areaIndex (1,4,5),true,(29779/200000)⟩⟩, .regular ⟨.polynomial 47,[0, 575, 9, 5, 563],⟨areaIndex (4,5,8),true,(124137/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[54, 594, 604, 10, 23],⟨areaIndex (4,7,8),true,(96489/1000000)⟩⟩, .regular ⟨.polynomial 72,[52, 577, 11, 580, 10],⟨areaIndex (3,4,8),true,(105047/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(105047/1000000)⟩, ⟨areaIndex (4,7,8),true,(96489/1000000)⟩, ⟨areaIndex (4,5,8),true,(124137/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(29779/200000)⟩, ⟨areaIndex (3,5,9),true,(7007/62500)⟩, ⟨areaIndex (1,3,9),true,(115927/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(131637/1000000)⟩, ⟨areaIndex (1,2,3),true,(22849/200000)⟩, ⟨areaIndex (4,5,9),true,(171999/500000)⟩,
   ⟨areaIndex (2,4,9),true,(78177/200000)⟩, ⟨areaIndex (2,4,5),true,(167527/500000)⟩, ⟨areaIndex (1,8,9),false,(518857/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 13,[221, 606, 0, 21, 12, 611, 23],⟨areaIndex (0,4,7),true,(110451/500000)⟩⟩, .regular ⟨.polynomial 14,[586, 22, 17, 612, 6, 0, 568],⟨areaIndex (0,7,9),true,(23671/200000)⟩⟩,
   .regular ⟨.polynomial 16,[586, 18, 583, 5, 6, 14, 569],⟨areaIndex (5,8,9),true,(25393/200000)⟩⟩, .regular ⟨.polynomial 17,[581, 24, 17, 603, 20, 599, 30],⟨areaIndex (0,4,8),true,(248479/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[582, 25, 18, 604, 21, 600, 54],⟨areaIndex (1,7,9),true,(122897/500000)⟩⟩, .regular ⟨.polynomial 63,[56, 583, 223, 21, 20, 590, 576],⟨areaIndex (1,3,8),true,(151837/500000)⟩⟩,
   .regular ⟨.polynomial 64,[19, 25, 15, 602, 609, 7, 572],⟨areaIndex (2,7,8),true,(19209/200000)⟩⟩, .regular ⟨.polynomial 22,[33, 5, 583],⟨areaIndex (0,5,9),true,(164439/500000)⟩⟩,
   .regular ⟨.polynomial 54,[608, 604, 9],⟨areaIndex (1,4,8),true,(282489/1000000)⟩⟩, .regular ⟨.polynomial 23,[0, 575, 587],⟨areaIndex (1,8,9),false,(129713/250000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 588, 7],⟨areaIndex (4,5,9),true,(172051/500000)⟩⟩, .regular ⟨.polynomial 77,[12, 589, 30],⟨areaIndex (4,7,9),true,(64237/200000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(64237/200000)⟩, ⟨areaIndex (4,5,9),true,(172051/500000)⟩, ⟨areaIndex (1,8,9),false,(129713/250000)⟩,
   ⟨areaIndex (1,4,8),true,(282489/1000000)⟩, ⟨areaIndex (0,5,9),true,(164439/500000)⟩, ⟨areaIndex (2,7,8),true,(19209/200000)⟩,
   ⟨areaIndex (1,3,8),true,(151837/500000)⟩, ⟨areaIndex (1,7,9),true,(122897/500000)⟩, ⟨areaIndex (0,4,8),true,(248479/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(25393/200000)⟩, ⟨areaIndex (0,7,9),true,(23671/200000)⟩, ⟨areaIndex (0,4,7),true,(110451/500000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.support 29 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [27, 36] ⟨areaIndex (0,1,9),true,(164183/1000000)⟩, .support 30 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [28, 41] ⟨areaIndex (0,1,4),true,(45823/250000)⟩,
   .regular ⟨.polynomial 32,[24],⟨areaIndex (2,3,4),false,(332473/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[40, 611, 621, 36, 33, 236, 15],⟨areaIndex (3,4,7),true,(323341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[41, 612, 622, 37, 22, 21, 597],⟨areaIndex (3,7,9),true,(104189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[42, 613, 623, 38, 13, 8],⟨areaIndex (4,7,8),true,(96503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[590, 2, 17, 629, 640, 25, 31],⟨areaIndex (1,2,7),true,(12209/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[591, 19, 15, 237, 6, 24, 35],⟨areaIndex (1,8,9),true,(340163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,9, true⟩,[44, 39, 18, 626, 593, 10],⟨areaIndex (1,7,9),false,(109527/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[587, 9, 16, 621, 640, 630, 13],⟨areaIndex (0,5,7),true,(14691/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[588, 600, 2, 13, 597, 595],⟨areaIndex (0,1,8),false,(63961/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[589, 601, 3, 14, 590, 28],⟨areaIndex (1,3,8),false,(96447/200000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(96447/200000)⟩, ⟨areaIndex (0,1,8),false,(63961/125000)⟩, ⟨areaIndex (0,5,7),true,(14691/125000)⟩,
   ⟨areaIndex (1,7,9),false,(109527/250000)⟩, ⟨areaIndex (1,8,9),true,(340163/1000000)⟩, ⟨areaIndex (1,2,7),true,(12209/100000)⟩,
   ⟨areaIndex (4,7,8),true,(96503/1000000)⟩, ⟨areaIndex (3,7,9),true,(104189/1000000)⟩, ⟨areaIndex (3,4,7),true,(323341/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(332473/500000)⟩, ⟨areaIndex (0,1,4),true,(45823/250000)⟩, ⟨areaIndex (0,1,9),true,(164183/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[590, 602, 4, 15, 27, 13],⟨areaIndex (4,5,8),true,(31043/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[45, 602, 18, 614, 647, 644, 40],⟨areaIndex (0,1,7),true,(16413/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[590, 1, 610, 26, 9, 14, 602],⟨areaIndex (7,8,9),true,(2058/15625)⟩⟩, .regular ⟨.polynomial 66,[633, 9],⟨areaIndex (0,3,4),true,(696353/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[634, 10],⟨areaIndex (0,4,9),true,(696353/1000000)⟩⟩, .regular ⟨.polynomial 34,[625, 2],⟨areaIndex (1,4,9),true,(365781/500000)⟩⟩,
   .regular ⟨.polynomial 38,[636, 28, 3],⟨areaIndex (0,8,9),true,(343067/1000000)⟩⟩, .regular ⟨.polynomial 39,[12, 631, 623],⟨areaIndex (1,2,4),true,(30809/100000)⟩⟩,
   .regular ⟨.polynomial 58,[632, 628, 14],⟨areaIndex (1,4,8),true,(282503/1000000)⟩⟩, .regular ⟨.polynomial 2,[599, 0, 611],⟨areaIndex (1,8,9),false,(259419/500000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 612, 31],⟨areaIndex (4,5,9),true,(344137/1000000)⟩⟩, .regular ⟨.polynomial 4,[3, 40, 638, 256, 601],⟨areaIndex (1,2,3),true,(28567/250000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(28567/250000)⟩, ⟨areaIndex (4,5,9),true,(344137/1000000)⟩, ⟨areaIndex (1,8,9),false,(259419/500000)⟩,
   ⟨areaIndex (1,4,8),true,(282503/1000000)⟩, ⟨areaIndex (1,2,4),true,(30809/100000)⟩, ⟨areaIndex (0,8,9),true,(343067/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(365781/500000)⟩, ⟨areaIndex (0,4,9),true,(696353/1000000)⟩, ⟨areaIndex (0,3,4),true,(696353/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(2058/15625)⟩, ⟨areaIndex (0,1,7),true,(16413/125000)⟩, ⟨areaIndex (4,5,8),true,(31043/250000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 45,[0, 621, 257, 630, 21],⟨areaIndex (1,3,9),true,(115957/1000000)⟩⟩, .regular ⟨.polynomial 71,[23, 2, 646, 7, 608],⟨areaIndex (1,4,5),true,(148959/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 616, 5, 3, 604],⟨areaIndex (4,5,8),true,(24839/200000)⟩⟩, .regular ⟨.polynomial 49,[35, 635, 645, 6, 16],⟨areaIndex (4,7,8),true,(48253/500000)⟩⟩,
   .regular ⟨.polynomial 72,[34, 618, 7, 621, 6],⟨areaIndex (3,4,8),true,(10507/100000)⟩⟩, .regular ⟨.polynomial 13,[262, 647, 0, 15, 8, 652, 17],⟨areaIndex (0,4,7),true,(44189/200000)⟩⟩,
   .regular ⟨.polynomial 14,[627, 16, 12, 653, 5, 0, 609],⟨areaIndex (0,7,9),true,(118373/1000000)⟩⟩, .regular ⟨.polynomial 17,[621, 17, 12, 643, 14, 639, 22],⟨areaIndex (0,4,8),true,(248517/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[22, 1, 620],⟨areaIndex (0,5,9),true,(328901/1000000)⟩⟩, .regular ⟨.polynomial 54,[645, 641, 5],⟨areaIndex (1,4,8),true,(141253/500000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 630, 7],⟨areaIndex (3,4,5),true,(64453/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[24, 643, 653, 21, 19, 268, 6],⟨areaIndex (3,4,7),true,(2021/6250)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(2021/6250)⟩, ⟨areaIndex (3,4,5),true,(64453/200000)⟩, ⟨areaIndex (1,4,8),true,(141253/500000)⟩,
   ⟨areaIndex (0,5,9),true,(328901/1000000)⟩, ⟨areaIndex (0,4,8),true,(248517/1000000)⟩, ⟨areaIndex (0,7,9),true,(118373/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(44189/200000)⟩, ⟨areaIndex (3,4,8),true,(10507/100000)⟩, ⟨areaIndex (4,7,8),true,(48253/500000)⟩,
   ⟨areaIndex (4,5,8),true,(24839/200000)⟩, ⟨areaIndex (1,4,5),true,(148959/1000000)⟩, ⟨areaIndex (1,3,9),true,(115957/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(696353/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(150487/500000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(44189/200000)⟩, ⟨areaIndex (0,4,8),true,(248517/1000000)⟩, ⟨areaIndex (0,4,9),true,(696353/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(328901/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(89353/125000)⟩,
   ⟨areaIndex (1,4,8),true,(141253/500000)⟩, ⟨areaIndex (1,4,9),true,(365781/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(64453/200000)⟩, ⟨areaIndex (3,4,7),true,(2021/6250)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state50.contains) = true := by decide +kernel
  intro e he
  exact hb51 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmmppStage0
