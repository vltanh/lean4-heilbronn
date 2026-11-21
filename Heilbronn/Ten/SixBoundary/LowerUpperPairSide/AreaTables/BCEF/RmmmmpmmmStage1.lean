module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmmmmpmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmmpmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((44737/200000),(334889/500000)), ((12103/100000),(288381/1000000)), ((19123/40000),(881489/1000000)), ((87157/125000),(907/1000)), ((12103/100000),(288381/1000000)), ((87157/125000),(495999/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((381471/1000000),(393721/500000)), ((142041/1000000),(53069/100000)), ((268647/500000),(438877/500000)), ((192771/500000),(785001/1000000)), ((71/100),(1)), ((61147/500000),(3431/6250))]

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
   Bracket.fact (2,4,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,2,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) true, Bracket.fact (2,4,8) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,3,4),false,(169152963/200000000)⟩, ⟨areaIndex (1,4,5),false,(288381/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(34486651641/50000000000)⟩, ⟨areaIndex (1,3,5),false,(49085534603/50000000000)⟩, ⟨areaIndex (1,3,4),false,(87897/100000)⟩,
   ⟨areaIndex (1,2,4),false,(760459/1000000)⟩, ⟨areaIndex (1,2,3),false,(689736313/1000000000)⟩, ⟨areaIndex (0,2,3),false,(439443291779/500000000000)⟩,
   ⟨areaIndex (0,1,9),false,(32757769873/50000000000)⟩, ⟨areaIndex (0,1,4),false,(288381/1000000)⟩, ⟨areaIndex (0,1,3),false,(369094158791/500000000000)⟩,
   ⟨areaIndex (0,1,2),false,(254669354051/500000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(12388707409/100000000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(87157/125000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(12103/100000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(87157/125000)⟩, ⟨areaIndex (1,3,4),true,(711619/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(94847/500000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(12454011127/50000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(130905841209/500000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(23893411399/100000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(1397741611/10000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(12103/100000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (169152963/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (288381/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (34486651641/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (49085534603/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (87897/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (760459/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (689736313/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (439443291779/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (32757769873/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (288381/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (369094158791/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (254669354051/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (12388707409/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (87157/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (12103/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (87157/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (711619/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (94847/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (12454011127/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (130905841209/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (23893411399/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (1397741611/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (12103/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 3 0 2 7 8

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 3 2 4 7 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 4 0 1 3 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 7 1 3 4 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 8 9 0 1 3 4

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,1,3,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,7,8)

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,3,8,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,2,3,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,3,4,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,7,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,4,7,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (3,4,8,9)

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

def relation23 : Relation := .fan (0,3,7) 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (1,2,3) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (1,3,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (2,3,4) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (3,4,7) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 1 3 4 5 8 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 1 5 0 2 3 4

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 2 7 1 3 4 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 4 7 0 2 3 5

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (3,5,8,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (1,2,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (3,4,9) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 4 7 1 2 3 5

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 7 9 0 1 3 4

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,2,7,8)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (1,4,7,9)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨4,1,3,5,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,2,7,8)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (0,1,9) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[47, 42, 31],⟨areaIndex (0,1,3),true,(162887/500000)⟩⟩, .regular ⟨.polynomial 1,[6, 32, 18],⟨areaIndex (1,4,8),false,(69297/100000)⟩⟩,
   .regular ⟨.polynomial 2,[52, 43, 50, 47, 12],⟨areaIndex (0,2,5),true,(21409/200000)⟩⟩, .regular ⟨.polynomial 3,[49, 24, 48, 27, 4],⟨areaIndex (0,2,7),true,(20517/200000)⟩⟩,
   .regular ⟨.polynomial 4,[47, 35, 46, 38, 15],⟨areaIndex (3,4,8),true,(30659/250000)⟩⟩, .regular ⟨.polynomial 5,[54, 23, 46, 39, 7],⟨areaIndex (0,3,4),true,(268521/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[54, 24, 47, 39, 8],⟨areaIndex (0,3,5),true,(254849/1000000)⟩⟩, .regular ⟨.polynomial 7,[3, 38, 26, 6, 51, 39, 14],⟨areaIndex (0,7,8),true,(5961/62500)⟩⟩,
   .regular ⟨.polynomial 8,[29, 39, 27, 42, 28, 40, 15],⟨areaIndex (4,7,8),true,(36527/250000)⟩⟩, .regular ⟨.polynomial 9,[8, 29, 40, 54, 51, 47, 10],⟨areaIndex (0,1,8),true,(154597/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[44, 29, 5, 47, 41, 31, 8],⟨areaIndex (2,3,7),true,(62221/500000)⟩⟩, .regular ⟨.polynomial 11,[10, 24, 5, 38, 60, 26, 16],⟨areaIndex (0,8,9),true,(132507/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(132507/1000000)⟩, ⟨areaIndex (2,3,7),true,(62221/500000)⟩, ⟨areaIndex (0,1,8),true,(154597/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(36527/250000)⟩, ⟨areaIndex (0,7,8),true,(5961/62500)⟩, ⟨areaIndex (0,3,5),true,(254849/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(268521/1000000)⟩, ⟨areaIndex (3,4,8),true,(30659/250000)⟩, ⟨areaIndex (0,2,7),true,(20517/200000)⟩,
   ⟨areaIndex (0,2,5),true,(21409/200000)⟩, ⟨areaIndex (1,4,8),false,(69297/100000)⟩, ⟨areaIndex (0,1,3),true,(162887/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[2, 54, 43],⟨areaIndex (0,1,3),true,(340597/1000000)⟩⟩, .regular ⟨.polynomial 13,[55, 5, 29],⟨areaIndex (0,3,7),true,(8793/31250)⟩⟩,
   .regular ⟨.polynomial 14,[56, 2, 29],⟨areaIndex (0,3,9),true,(318507/1000000)⟩⟩, .regular ⟨.polynomial 15,[52, 47, 4],⟨areaIndex (1,2,3),true,(155221/500000)⟩⟩,
   .regular ⟨.polynomial 16,[17, 5, 37],⟨areaIndex (3,4,7),false,(628323/1000000)⟩⟩, .regular ⟨.polynomial 17,[38, 36, 8],⟨areaIndex (2,4,8),true,(83027/250000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 34, 9],⟨areaIndex (3,4,7),true,(22609/62500)⟩⟩, .regular ⟨.polynomial 19,[14, 34, 32],⟨areaIndex (3,4,9),true,(77159/250000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(155221/500000)⟩⟩, .regular ⟨.polynomial 21,[39],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 22,[48],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[34, 54, 65, 13, 73, 31],⟨areaIndex (0,2,8),false,(645719/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(645719/1000000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(155221/500000)⟩, ⟨areaIndex (3,4,9),true,(77159/250000)⟩, ⟨areaIndex (3,4,7),true,(22609/62500)⟩,
   ⟨areaIndex (2,4,8),true,(83027/250000)⟩, ⟨areaIndex (3,4,7),false,(628323/1000000)⟩, ⟨areaIndex (1,2,3),true,(155221/500000)⟩,
   ⟨areaIndex (0,3,9),true,(318507/1000000)⟩, ⟨areaIndex (0,3,7),true,(8793/31250)⟩, ⟨areaIndex (0,1,3),true,(340597/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[35, 55, 66, 14, 36, 31],⟨areaIndex (1,2,8),false,(290057/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,4, false⟩,[36, 56, 67, 15, 74, 30],⟨areaIndex (1,4,8),false,(2569/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[37, 57, 68, 16, 72, 10],⟨areaIndex (2,3,8),true,(126543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[38, 58, 69, 17, 72, 65, 28],⟨areaIndex (2,4,8),false,(578659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[39, 59, 70, 18, 22, 62],⟨areaIndex (3,4,8),true,(61741/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[40, 60, 71, 19, 22, 62],⟨areaIndex (3,5,8),true,(2399/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[41, 61, 72, 20, 71, 60, 48],⟨areaIndex (4,5,8),true,(96531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[7, 50, 23, 27, 16, 54, 46],⟨areaIndex (3,7,9),true,(62739/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[7, 51, 61, 69, 62, 54, 1],⟨areaIndex (4,5,7),true,(26211/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[36, 1, 61, 65, 82, 27, 73],⟨areaIndex (0,4,7),true,(79091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[35, 15, 55, 23, 84, 21, 83],⟨areaIndex (0,1,7),true,(124349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[36, 6, 17, 8, 85, 22, 84],⟨areaIndex (0,1,8),true,(97209/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(97209/500000)⟩, ⟨areaIndex (0,1,7),true,(124349/1000000)⟩, ⟨areaIndex (0,4,7),true,(79091/500000)⟩,
   ⟨areaIndex (4,5,7),true,(26211/250000)⟩, ⟨areaIndex (3,7,9),true,(62739/500000)⟩, ⟨areaIndex (4,5,8),true,(96531/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(2399/20000)⟩, ⟨areaIndex (3,4,8),true,(61741/500000)⟩, ⟨areaIndex (2,4,8),false,(578659/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(126543/1000000)⟩, ⟨areaIndex (1,4,8),false,(2569/4000)⟩, ⟨areaIndex (1,2,8),false,(290057/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[37, 7, 18, 9, 33, 29, 77],⟨areaIndex (0,5,8),true,(39651/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[38, 8, 19, 10, 16, 70, 67],⟨areaIndex (1,5,8),true,(374951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[10, 29, 57, 59, 64, 11],⟨areaIndex (2,3,7),true,(65937/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[11, 30, 58, 60, 62, 19, 54],⟨areaIndex (3,7,9),true,(15957/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[23, 31, 56, 11, 66, 1],⟨areaIndex (2,3,8),true,(128637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[41, 54, 56, 12, 27, 7, 80],⟨areaIndex (0,7,8),true,(63489/500000)⟩⟩,
   .regular ⟨.polynomial 0,[6, 84, 73],⟨areaIndex (0,1,3),true,(190209/500000)⟩⟩, .regular ⟨.polynomial 23,[85, 1, 59],⟨areaIndex (0,3,7),true,(156489/500000)⟩⟩,
   .regular ⟨.polynomial 24,[81, 76, 5],⟨areaIndex (1,2,3),true,(158937/500000)⟩⟩, .regular ⟨.polynomial 25,[77, 73, 5],⟨areaIndex (1,3,9),true,(39207/125000)⟩⟩,
   .regular ⟨.polynomial 26,[47, 7, 67],⟨areaIndex (3,4,7),false,(620891/1000000)⟩⟩, .regular ⟨.polynomial 27,[18, 63, 38],⟨areaIndex (3,4,7),true,(36259/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(36259/100000)⟩, ⟨areaIndex (3,4,7),false,(620891/1000000)⟩, ⟨areaIndex (1,3,9),true,(39207/125000)⟩,
   ⟨areaIndex (1,2,3),true,(158937/500000)⟩, ⟨areaIndex (0,3,7),true,(156489/500000)⟩, ⟨areaIndex (0,1,3),true,(190209/500000)⟩,
   ⟨areaIndex (0,7,8),true,(63489/500000)⟩, ⟨areaIndex (2,3,8),true,(128637/1000000)⟩, ⟨areaIndex (3,7,9),true,(15957/125000)⟩,
   ⟨areaIndex (2,3,7),true,(65937/500000)⟩, ⟨areaIndex (1,5,8),true,(374951/1000000)⟩, ⟨areaIndex (0,5,8),true,(39651/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[3, 70, 27, 74, 26],⟨areaIndex (1,2,4),true,(70239/250000)⟩⟩, .regular ⟨.polynomial 29,[75, 68, 8, 70, 21],⟨areaIndex (2,3,7),true,(132211/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[76, 66, 0, 21, 3],⟨areaIndex (2,3,8),true,(32561/250000)⟩⟩, .regular ⟨.polynomial 31,[96, 69, 92, 77, 28],⟨areaIndex (0,3,4),true,(141769/500000)⟩⟩,
   .regular ⟨.polynomial 32,[3, 70, 82, 78, 57],⟨areaIndex (2,4,5),true,(125287/1000000)⟩⟩, .regular ⟨.polynomial 33,[101, 78, 46, 32, 57],⟨areaIndex (0,2,5),true,(73321/500000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 72, 95, 79, 31],⟨areaIndex (0,3,5),true,(128239/500000)⟩⟩, .regular ⟨.polynomial 8,[76, 86, 74, 89, 37, 87, 62],⟨areaIndex (4,7,8),true,(153269/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[25, 10, 69, 89, 70, 87, 61],⟨areaIndex (5,8,9),true,(5903/50000)⟩⟩, .regular ⟨.polynomial 36,[103, 87, 83, 105, 5, 36, 61],⟨areaIndex (0,2,4),true,(120483/500000)⟩⟩,
   .regular ⟨.polynomial 9,[15, 40, 89, 0, 100, 9, 59],⟨areaIndex (0,1,8),true,(206769/1000000)⟩⟩, .regular ⟨.polynomial 37,[77, 96, 89, 9, 92, 80, 64],⟨areaIndex (2,5,7),true,(50909/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(50909/500000)⟩, ⟨areaIndex (0,1,8),true,(206769/1000000)⟩, ⟨areaIndex (0,2,4),true,(120483/500000)⟩,
   ⟨areaIndex (5,8,9),true,(5903/50000)⟩, ⟨areaIndex (4,7,8),true,(153269/1000000)⟩, ⟨areaIndex (0,3,5),true,(128239/500000)⟩,
   ⟨areaIndex (0,2,5),true,(73321/500000)⟩, ⟨areaIndex (2,4,5),true,(125287/1000000)⟩, ⟨areaIndex (0,3,4),true,(141769/500000)⟩,
   ⟨areaIndex (2,3,8),true,(32561/250000)⟩, ⟨areaIndex (2,3,7),true,(132211/1000000)⟩, ⟨areaIndex (1,2,4),true,(70239/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 10,[94, 79, 31, 97, 91, 81, 34],⟨areaIndex (2,3,7),true,(16799/125000)⟩⟩, .regular ⟨.polynomial 38,[107, 28, 6, 82, 7, 13, 39],⟨areaIndex (0,4,7),true,(165143/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[3, 104, 93],⟨areaIndex (0,1,3),true,(392769/1000000)⟩⟩, .regular ⟨.polynomial 15,[100, 95, 2],⟨areaIndex (1,2,3),true,(40049/125000)⟩⟩,
   .regular ⟨.polynomial 16,[65, 3, 85],⟨areaIndex (3,4,7),false,(618373/1000000)⟩⟩, .regular ⟨.polynomial 17,[86, 84, 9],⟨areaIndex (2,4,8),true,(339269/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[37, 82, 10],⟨areaIndex (3,4,7),true,(369751/1000000)⟩⟩, .regular ⟨.polynomial 39,[37, 82, 10],⟨areaIndex (3,5,9),true,(33101/100000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(40049/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[80, 100, 111, 10, 11, 20, 70],⟨areaIndex (2,4,8),false,(283453/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[81, 101, 112, 11, 16, 1, 48],⟨areaIndex (2,5,8),false,(309813/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[82, 102, 113, 12, 19, 105],⟨areaIndex (3,4,8),true,(125373/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(125373/1000000)⟩, ⟨areaIndex (2,5,8),false,(309813/500000)⟩, ⟨areaIndex (2,4,8),false,(283453/500000)⟩,
   ⟨areaIndex (1,2,5),true,(40049/125000)⟩, ⟨areaIndex (3,5,9),true,(33101/100000)⟩, ⟨areaIndex (3,4,7),true,(369751/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(339269/1000000)⟩, ⟨areaIndex (3,4,7),false,(618373/1000000)⟩, ⟨areaIndex (1,2,3),true,(40049/125000)⟩,
   ⟨areaIndex (0,1,3),true,(392769/1000000)⟩, ⟨areaIndex (0,4,7),true,(165143/1000000)⟩, ⟨areaIndex (2,3,7),true,(16799/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[81, 100, 111, 37, 35, 34, 15],⟨areaIndex (5,7,8),true,(160281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[48, 92, 102, 110, 103, 20, 42],⟨areaIndex (4,5,7),true,(26267/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[75, 7, 95, 13, 124, 11, 123],⟨areaIndex (0,1,7),true,(8151/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[76, 3, 9, 24, 125, 12, 124],⟨areaIndex (0,1,8),true,(43513/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[77, 4, 10, 25, 22, 21, 117],⟨areaIndex (0,5,8),true,(166529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[78, 5, 11, 26, 8, 110, 107],⟨areaIndex (1,5,8),true,(381729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[8, 22, 97, 99, 104, 27],⟨areaIndex (2,3,7),true,(27043/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[8, 6, 98, 19, 10, 115],⟨areaIndex (1,2,7),true,(93933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 7, 99, 20, 103, 12, 95],⟨areaIndex (3,7,9),true,(128723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[16, 25, 97, 9, 107, 2],⟨areaIndex (2,3,8),true,(32947/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[82, 95, 97, 10, 38, 20, 121],⟨areaIndex (0,7,8),true,(26429/200000)⟩⟩, .regular ⟨.polynomial 0,[7, 125, 114],⟨areaIndex (0,1,3),true,(80713/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(80713/200000)⟩, ⟨areaIndex (0,7,8),true,(26429/200000)⟩, ⟨areaIndex (2,3,8),true,(32947/250000)⟩,
   ⟨areaIndex (3,7,9),true,(128723/1000000)⟩, ⟨areaIndex (1,2,7),true,(93933/1000000)⟩, ⟨areaIndex (2,3,7),true,(27043/200000)⟩,
   ⟨areaIndex (1,5,8),true,(381729/1000000)⟩, ⟨areaIndex (0,5,8),true,(166529/1000000)⟩, ⟨areaIndex (0,1,8),true,(43513/200000)⟩,
   ⟨areaIndex (0,1,7),true,(8151/62500)⟩, ⟨areaIndex (4,5,7),true,(26267/250000)⟩, ⟨areaIndex (5,7,8),true,(160281/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 23,[126, 1, 100],⟨areaIndex (0,3,7),true,(63629/200000)⟩⟩, .regular ⟨.polynomial 24,[5, 117, 6],⟨areaIndex (1,2,3),true,(80537/250000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 115, 105],⟨areaIndex (1,2,8),true,(279933/1000000)⟩⟩, .regular ⟨.polynomial 25,[119, 115, 6],⟨areaIndex (1,3,9),true,(314723/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[89, 9, 109],⟨areaIndex (3,4,7),false,(12351/20000)⟩⟩, .regular ⟨.polynomial 27,[17, 105, 33],⟨areaIndex (3,4,7),true,(185821/500000)⟩⟩,
   .regular ⟨.polynomial 41,[18, 105, 103],⟨areaIndex (3,4,9),true,(311373/1000000)⟩⟩, .regular ⟨.polynomial 28,[5, 38, 22, 117, 69],⟨areaIndex (1,2,4),true,(5793/20000)⟩⟩,
   .regular ⟨.polynomial 42,[23, 111, 5, 32, 21],⟨areaIndex (1,2,7),true,(47043/500000)⟩⟩, .regular ⟨.polynomial 29,[119, 112, 11, 114, 23],⟨areaIndex (2,3,7),true,(135469/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[120, 110, 0, 22, 5],⟨areaIndex (2,3,8),true,(26403/200000)⟩⟩, .regular ⟨.polynomial 31,[37, 113, 136, 121, 72],⟨areaIndex (0,3,4),true,(71039/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(71039/250000)⟩, ⟨areaIndex (2,3,8),true,(26403/200000)⟩, ⟨areaIndex (2,3,7),true,(135469/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(47043/500000)⟩, ⟨areaIndex (1,2,4),true,(5793/20000)⟩, ⟨areaIndex (3,4,9),true,(311373/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(185821/500000)⟩, ⟨areaIndex (3,4,7),false,(12351/20000)⟩, ⟨areaIndex (1,3,9),true,(314723/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(279933/1000000)⟩, ⟨areaIndex (1,2,3),true,(80537/250000)⟩, ⟨areaIndex (0,3,7),true,(63629/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 32,[4, 114, 126, 122, 101],⟨areaIndex (2,4,5),true,(126207/1000000)⟩⟩, .regular ⟨.polynomial 33,[145, 122, 42, 28, 101],⟨areaIndex (0,2,5),true,(149757/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 116, 139, 123, 75],⟨areaIndex (0,3,5),true,(10297/40000)⟩⟩, .regular ⟨.polynomial 8,[120, 130, 118, 133, 33, 131, 106],⟨areaIndex (4,7,8),true,(30847/200000)⟩⟩,
   .regular ⟨.polynomial 35,[69, 12, 113, 133, 114, 131, 105],⟨areaIndex (5,8,9),true,(118177/1000000)⟩⟩, .regular ⟨.polynomial 36,[147, 131, 127, 149, 5, 32, 105],⟨areaIndex (0,2,4),true,(244041/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[18, 36, 133, 0, 144, 10, 103],⟨areaIndex (0,1,8),true,(22057/100000)⟩⟩, .regular ⟨.polynomial 37,[121, 10, 133, 9, 136, 124, 108],⟨areaIndex (2,5,7),true,(102381/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[150, 30, 5, 125, 6, 14, 82],⟨areaIndex (0,4,7),true,(168151/1000000)⟩⟩, .regular ⟨.polynomial 43,[19, 31, 138, 126, 36, 15, 83],⟨areaIndex (1,4,7),true,(240091/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[140, 145, 10, 134, 155, 25, 117],⟨areaIndex (4,7,9),true,(36639/250000)⟩⟩, .regular ⟨.polynomial 12,[4, 149, 138],⟨areaIndex (0,1,3),true,(40657/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(40657/100000)⟩, ⟨areaIndex (4,7,9),true,(36639/250000)⟩, ⟨areaIndex (1,4,7),true,(240091/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(168151/1000000)⟩, ⟨areaIndex (2,5,7),true,(102381/1000000)⟩, ⟨areaIndex (0,1,8),true,(22057/100000)⟩,
   ⟨areaIndex (0,2,4),true,(244041/1000000)⟩, ⟨areaIndex (5,8,9),true,(118177/1000000)⟩, ⟨areaIndex (4,7,8),true,(30847/200000)⟩,
   ⟨areaIndex (0,3,5),true,(10297/40000)⟩, ⟨areaIndex (0,2,5),true,(149757/1000000)⟩, ⟨areaIndex (2,4,5),true,(126207/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 15,[15, 140, 14],⟨areaIndex (1,2,3),true,(64511/200000)⟩⟩, .regular ⟨.polynomial 45,[16, 138, 128],⟨areaIndex (1,2,8),true,(140043/500000)⟩⟩,
   .regular ⟨.polynomial 46,[4, 138, 3],⟨areaIndex (1,4,9),true,(479647/1000000)⟩⟩, .regular ⟨.polynomial 16,[112, 17, 132],⟨areaIndex (3,4,7),false,(38581/62500)⟩⟩,
   .regular ⟨.polynomial 17,[133, 131, 12],⟨areaIndex (2,4,8),true,(68047/200000)⟩⟩, .regular ⟨.polynomial 18,[41, 129, 13],⟨areaIndex (3,4,7),true,(5822/15625)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (1,2,5),true,(64511/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[126, 146, 157, 12, 13, 23, 116],⟨areaIndex (2,4,8),false,(565423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[127, 147, 158, 13, 18, 1, 94],⟨areaIndex (2,5,8),false,(309481/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[128, 148, 159, 14, 21, 151],⟨areaIndex (3,4,8),true,(125451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[127, 146, 157, 43, 41, 40, 17],⟨areaIndex (5,7,8),true,(40613/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[94, 138, 148, 26, 149, 22, 88],⟨areaIndex (4,5,7),true,(21043/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(21043/200000)⟩, ⟨areaIndex (5,7,8),true,(40613/250000)⟩, ⟨areaIndex (3,4,8),true,(125451/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(309481/500000)⟩, ⟨areaIndex (2,4,8),false,(565423/1000000)⟩, ⟨areaIndex (1,2,5),true,(64511/200000)⟩,
   ⟨areaIndex (3,4,7),true,(5822/15625)⟩, ⟨areaIndex (2,4,8),true,(68047/200000)⟩, ⟨areaIndex (3,4,7),false,(38581/62500)⟩,
   ⟨areaIndex (1,4,9),true,(479647/1000000)⟩, ⟨areaIndex (1,2,8),true,(140043/500000)⟩, ⟨areaIndex (1,2,3),true,(64511/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[121, 6, 141, 26, 170, 12, 169],⟨areaIndex (0,1,7),true,(131969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[122, 3, 8, 26, 171, 13, 170],⟨areaIndex (0,1,8),true,(111759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[123, 4, 9, 27, 24, 23, 163],⟨areaIndex (0,5,8),true,(167563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[124, 5, 10, 28, 8, 156, 153],⟨areaIndex (1,5,8),true,(191363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[8, 24, 143, 145, 150, 29],⟨areaIndex (2,3,7),true,(135861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[9, 25, 144, 146, 148, 34, 140],⟨areaIndex (3,7,9),true,(128917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[9, 7, 145, 22, 11, 16],⟨areaIndex (1,2,7),true,(11849/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[15, 27, 143, 9, 153, 2],⟨areaIndex (2,3,8),true,(66083/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[128, 141, 143, 10, 43, 23, 167],⟨areaIndex (0,7,8),true,(133241/1000000)⟩⟩, .regular ⟨.polynomial 0,[7, 171, 160],⟨areaIndex (0,1,3),true,(204759/500000)⟩⟩,
   .regular ⟨.polynomial 23,[172, 1, 146],⟨areaIndex (0,3,7),true,(319241/1000000)⟩⟩, .regular ⟨.polynomial 24,[4, 163, 6],⟨areaIndex (1,2,3),true,(323653/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(323653/1000000)⟩, ⟨areaIndex (0,3,7),true,(319241/1000000)⟩, ⟨areaIndex (0,1,3),true,(204759/500000)⟩,
   ⟨areaIndex (0,7,8),true,(133241/1000000)⟩, ⟨areaIndex (2,3,8),true,(66083/500000)⟩, ⟨areaIndex (1,2,7),true,(11849/125000)⟩,
   ⟨areaIndex (3,7,9),true,(128917/1000000)⟩, ⟨areaIndex (2,3,7),true,(135861/1000000)⟩, ⟨areaIndex (1,5,8),true,(191363/500000)⟩,
   ⟨areaIndex (0,5,8),true,(167563/1000000)⟩, ⟨areaIndex (0,1,8),true,(111759/500000)⟩, ⟨areaIndex (0,1,7),true,(131969/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 40,[5, 161, 151],⟨areaIndex (1,2,8),true,(35099/125000)⟩⟩, .regular ⟨.polynomial 25,[165, 161, 7],⟨areaIndex (1,3,9),true,(314917/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[135, 9, 155],⟨areaIndex (3,4,7),false,(77113/125000)⟩⟩, .regular ⟨.polynomial 27,[17, 151, 35],⟨areaIndex (3,4,7),true,(186343/500000)⟩⟩,
   .regular ⟨.polynomial 41,[18, 151, 149],⟨areaIndex (3,4,9),true,(311451/1000000)⟩⟩, .regular ⟨.polynomial 3,[183, 158, 35, 12, 138],⟨areaIndex (0,2,7),true,(115513/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 41, 23, 164, 116],⟨areaIndex (1,2,4),true,(291841/1000000)⟩⟩, .regular ⟨.polynomial 42,[24, 158, 6, 35, 22],⟨areaIndex (1,2,7),true,(94909/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[166, 159, 12, 161, 24],⟨areaIndex (2,3,7),true,(67943/500000)⟩⟩, .regular ⟨.polynomial 30,[167, 157, 0, 23, 6],⟨areaIndex (2,3,8),true,(26451/200000)⟩⟩,
   .regular ⟨.polynomial 31,[40, 160, 183, 168, 119],⟨areaIndex (0,3,4),true,(28509/100000)⟩⟩, .regular ⟨.polynomial 32,[4, 161, 173, 169, 148],⟨areaIndex (2,4,5),true,(63219/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(63219/500000)⟩, ⟨areaIndex (0,3,4),true,(28509/100000)⟩, ⟨areaIndex (2,3,8),true,(26451/200000)⟩,
   ⟨areaIndex (2,3,7),true,(67943/500000)⟩, ⟨areaIndex (1,2,7),true,(94909/1000000)⟩, ⟨areaIndex (1,2,4),true,(291841/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(115513/1000000)⟩, ⟨areaIndex (3,4,9),true,(311451/1000000)⟩, ⟨areaIndex (3,4,7),true,(186343/500000)⟩,
   ⟨areaIndex (3,4,7),false,(77113/125000)⟩, ⟨areaIndex (1,3,9),true,(314917/1000000)⟩, ⟨areaIndex (1,2,8),true,(35099/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 47,[174, 7, 33, 162, 149],⟨areaIndex (4,5,9),true,(46817/500000)⟩⟩, .regular ⟨.polynomial 33,[193, 170, 46, 30, 149],⟨areaIndex (0,2,5),true,(150633/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 164, 187, 171, 123],⟨areaIndex (0,3,5),true,(257691/1000000)⟩⟩, .regular ⟨.polynomial 8,[168, 178, 166, 181, 34, 179, 154],⟨areaIndex (4,7,8),true,(30873/200000)⟩⟩,
   .regular ⟨.polynomial 35,[117, 14, 161, 181, 3, 179, 153],⟨areaIndex (5,8,9),true,(23653/200000)⟩⟩, .regular ⟨.polynomial 36,[195, 179, 175, 197, 6, 34, 153],⟨areaIndex (0,2,4),true,(122487/500000)⟩⟩,
   .regular ⟨.polynomial 9,[20, 37, 181, 0, 192, 11, 151],⟨areaIndex (0,1,8),true,(223769/1000000)⟩⟩, .regular ⟨.polynomial 37,[169, 11, 181, 10, 184, 172, 156],⟨areaIndex (2,5,7),true,(51263/500000)⟩⟩,
   .regular ⟨.polynomial 38,[198, 32, 5, 173, 6, 16, 130],⟨areaIndex (0,4,7),true,(168823/1000000)⟩⟩, .regular ⟨.polynomial 43,[21, 33, 186, 174, 38, 17, 131],⟨areaIndex (1,4,7),true,(30197/125000)⟩⟩,
   .regular ⟨.polynomial 44,[188, 193, 11, 182, 203, 28, 165],⟨areaIndex (4,7,9),true,(73353/500000)⟩⟩, .regular ⟨.polynomial 12,[4, 197, 186],⟨areaIndex (0,1,3),true,(409769/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(409769/1000000)⟩, ⟨areaIndex (4,7,9),true,(73353/500000)⟩, ⟨areaIndex (1,4,7),true,(30197/125000)⟩,
   ⟨areaIndex (0,4,7),true,(168823/1000000)⟩, ⟨areaIndex (2,5,7),true,(51263/500000)⟩, ⟨areaIndex (0,1,8),true,(223769/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(122487/500000)⟩, ⟨areaIndex (5,8,9),true,(23653/200000)⟩, ⟨areaIndex (4,7,8),true,(30873/200000)⟩,
   ⟨areaIndex (0,3,5),true,(257691/1000000)⟩, ⟨areaIndex (0,2,5),true,(150633/1000000)⟩, ⟨areaIndex (4,5,9),true,(46817/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 48,[18, 27, 175],⟨areaIndex (0,2,8),true,(170877/500000)⟩⟩, .regular ⟨.polynomial 15,[17, 189, 16],⟨areaIndex (1,2,3),true,(64759/200000)⟩⟩,
   .regular ⟨.polynomial 45,[18, 187, 177],⟨areaIndex (1,2,8),true,(280909/1000000)⟩⟩, .regular ⟨.polynomial 46,[5, 187, 4],⟨areaIndex (1,4,9),true,(240641/500000)⟩⟩,
   .regular ⟨.polynomial 16,[161, 19, 181],⟨areaIndex (3,4,7),false,(616879/1000000)⟩⟩, .regular ⟨.polynomial 17,[182, 180, 13],⟨areaIndex (2,4,8),true,(68073/200000)⟩⟩,
   .regular ⟨.polynomial 18,[44, 178, 14],⟨areaIndex (3,4,7),true,(23301/62500)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (1,2,5),true,(64759/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[175, 195, 206, 13, 14, 25, 165],⟨areaIndex (2,4,8),false,(565029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[176, 196, 207, 14, 19, 1, 143],⟨areaIndex (2,5,8),false,(123739/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[177, 197, 208, 15, 23, 200],⟨areaIndex (3,4,8),true,(125569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[176, 195, 206, 46, 44, 43, 18],⟨areaIndex (5,7,8),true,(162803/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(162803/1000000)⟩, ⟨areaIndex (3,4,8),true,(125569/1000000)⟩, ⟨areaIndex (2,5,8),false,(123739/200000)⟩,
   ⟨areaIndex (2,4,8),false,(565029/1000000)⟩, ⟨areaIndex (1,2,5),true,(64759/200000)⟩, ⟨areaIndex (3,4,7),true,(23301/62500)⟩,
   ⟨areaIndex (2,4,8),true,(68073/200000)⟩, ⟨areaIndex (3,4,7),false,(616879/1000000)⟩, ⟨areaIndex (1,4,9),true,(240641/500000)⟩,
   ⟨areaIndex (1,2,8),true,(280909/1000000)⟩, ⟨areaIndex (1,2,3),true,(64759/200000)⟩, ⟨areaIndex (0,2,8),true,(170877/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[176, 26, 210, 11, 209, 24, 186],⟨areaIndex (4,5,8),true,(48269/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[144, 188, 198, 29, 199, 25, 0],⟨areaIndex (4,5,7),true,(105257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[171, 7, 191, 29, 220, 14, 219],⟨areaIndex (0,1,7),true,(26467/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[172, 4, 9, 29, 221, 15, 220],⟨areaIndex (0,1,8),true,(224861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[173, 5, 10, 30, 26, 25, 213],⟨areaIndex (0,5,8),true,(83917/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[174, 6, 11, 31, 9, 206, 203],⟨areaIndex (1,5,8),true,(383027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[9, 26, 193, 195, 200, 32],⟨areaIndex (2,3,7),true,(33999/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[10, 27, 194, 196, 198, 38, 190],⟨areaIndex (3,7,9),true,(25791/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[10, 8, 195, 24, 12, 17],⟨areaIndex (1,2,7),true,(47611/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[16, 29, 193, 10, 203, 2],⟨areaIndex (2,3,8),true,(132309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[178, 191, 193, 11, 47, 25, 217],⟨areaIndex (0,7,8),true,(66739/500000)⟩⟩, .regular ⟨.polynomial 0,[7, 221, 210],⟨areaIndex (0,1,3),true,(410861/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(410861/1000000)⟩, ⟨areaIndex (0,7,8),true,(66739/500000)⟩, ⟨areaIndex (2,3,8),true,(132309/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(47611/500000)⟩, ⟨areaIndex (3,7,9),true,(25791/200000)⟩, ⟨areaIndex (2,3,7),true,(33999/250000)⟩,
   ⟨areaIndex (1,5,8),true,(383027/1000000)⟩, ⟨areaIndex (0,5,8),true,(83917/500000)⟩, ⟨areaIndex (0,1,8),true,(224861/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(26467/200000)⟩, ⟨areaIndex (4,5,7),true,(105257/1000000)⟩, ⟨areaIndex (4,5,8),true,(48269/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 23,[222, 1, 196],⟨areaIndex (0,3,7),true,(159739/500000)⟩⟩, .regular ⟨.polynomial 24,[4, 213, 6],⟨areaIndex (1,2,3),true,(162109/500000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 211, 201],⟨areaIndex (1,2,8),true,(140611/500000)⟩⟩, .regular ⟨.polynomial 25,[215, 211, 7],⟨areaIndex (1,3,9),true,(62991/200000)⟩⟩,
   .regular ⟨.polynomial 26,[185, 9, 205],⟨areaIndex (3,4,7),false,(616769/1000000)⟩⟩, .regular ⟨.polynomial 27,[18, 201, 37],⟨areaIndex (3,4,7),true,(186467/500000)⟩⟩,
   .regular ⟨.polynomial 41,[19, 201, 199],⟨areaIndex (3,4,9),true,(311569/1000000)⟩⟩, .regular ⟨.polynomial 3,[233, 208, 37, 12, 188],⟨areaIndex (0,2,7),true,(57851/500000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 44, 24, 214, 166],⟨areaIndex (1,2,4),true,(292951/1000000)⟩⟩, .regular ⟨.polynomial 42,[25, 208, 6, 37, 23],⟨areaIndex (1,2,7),true,(95273/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[216, 209, 12, 211, 25],⟨areaIndex (2,3,7),true,(34001/250000)⟩⟩, .regular ⟨.polynomial 30,[217, 207, 0, 24, 6],⟨areaIndex (2,3,8),true,(66167/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(66167/500000)⟩, ⟨areaIndex (2,3,7),true,(34001/250000)⟩, ⟨areaIndex (1,2,7),true,(95273/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(292951/1000000)⟩, ⟨areaIndex (0,2,7),true,(57851/500000)⟩, ⟨areaIndex (3,4,9),true,(311569/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(186467/500000)⟩, ⟨areaIndex (3,4,7),false,(616769/1000000)⟩, ⟨areaIndex (1,3,9),true,(62991/200000)⟩,
   ⟨areaIndex (1,2,8),true,(140611/500000)⟩, ⟨areaIndex (1,2,3),true,(162109/500000)⟩, ⟨areaIndex (0,3,7),true,(159739/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 31,[42, 210, 233, 218, 169],⟨areaIndex (0,3,4),true,(142687/500000)⟩⟩, .regular ⟨.polynomial 32,[4, 211, 223, 219, 198],⟨areaIndex (2,4,5),true,(31639/250000)⟩⟩,
   .regular ⟨.polynomial 47,[224, 7, 34, 212, 199],⟨areaIndex (4,5,9),true,(93823/1000000)⟩⟩, .regular ⟨.polynomial 33,[243, 220, 48, 31, 199],⟨areaIndex (0,2,5),true,(75523/500000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 214, 237, 221, 173],⟨areaIndex (0,3,5),true,(257817/1000000)⟩⟩, .regular ⟨.polynomial 8,[218, 228, 216, 231, 35, 229, 204],⟨areaIndex (4,7,8),true,(77191/500000)⟩⟩,
   .regular ⟨.polynomial 35,[29, 14, 211, 231, 3, 229, 203],⟨areaIndex (5,8,9),true,(29573/250000)⟩⟩, .regular ⟨.polynomial 36,[245, 229, 225, 247, 6, 35, 203],⟨areaIndex (0,2,4),true,(61357/250000)⟩⟩,
   .regular ⟨.polynomial 37,[218, 10, 230, 9, 233, 221, 205],⟨areaIndex (2,5,7),true,(102581/1000000)⟩⟩, .regular ⟨.polynomial 38,[247, 31, 4, 222, 5, 15, 179],⟨areaIndex (0,4,7),true,(169079/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[20, 32, 235, 223, 38, 16, 180],⟨areaIndex (1,4,7),true,(121127/500000)⟩⟩, .regular ⟨.polynomial 44,[237, 242, 10, 231, 252, 27, 214],⟨areaIndex (4,7,9),true,(36687/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(36687/250000)⟩, ⟨areaIndex (1,4,7),true,(121127/500000)⟩, ⟨areaIndex (0,4,7),true,(169079/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(102581/1000000)⟩, ⟨areaIndex (0,2,4),true,(61357/250000)⟩, ⟨areaIndex (5,8,9),true,(29573/250000)⟩,
   ⟨areaIndex (4,7,8),true,(77191/500000)⟩, ⟨areaIndex (0,3,5),true,(257817/1000000)⟩, ⟨areaIndex (0,2,5),true,(75523/500000)⟩,
   ⟨areaIndex (4,5,9),true,(93823/1000000)⟩, ⟨areaIndex (2,4,5),true,(31639/250000)⟩, ⟨areaIndex (0,3,4),true,(142687/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 48,[16, 25, 223],⟨areaIndex (0,2,8),true,(17109/50000)⟩⟩, .regular ⟨.polynomial 15,[15, 237, 14],⟨areaIndex (1,2,3),true,(324277/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[16, 235, 225],⟨areaIndex (1,2,8),true,(281273/1000000)⟩⟩, .regular ⟨.polynomial 46,[4, 235, 3],⟨areaIndex (1,4,9),true,(241001/500000)⟩⟩,
   .regular ⟨.polynomial 16,[209, 17, 229],⟨areaIndex (3,4,7),false,(616761/1000000)⟩⟩, .regular ⟨.polynomial 17,[230, 228, 11],⟨areaIndex (2,4,8),true,(170191/500000)⟩⟩,
   .regular ⟨.polynomial 18,[43, 226, 12],⟨areaIndex (3,4,7),true,(372951/1000000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (1,2,5),true,(324277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[223, 243, 254, 40, 12, 23, 213],⟨areaIndex (2,4,8),false,(17651/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[224, 244, 255, 41, 17, 1, 191],⟨areaIndex (2,5,8),false,(309291/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[225, 245, 256, 42, 21, 248],⟨areaIndex (3,4,8),true,(25121/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[224, 243, 254, 44, 42, 41, 16],⟨areaIndex (5,7,8),true,(162903/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(162903/1000000)⟩, ⟨areaIndex (3,4,8),true,(25121/200000)⟩, ⟨areaIndex (2,5,8),false,(309291/500000)⟩,
   ⟨areaIndex (2,4,8),false,(17651/31250)⟩, ⟨areaIndex (1,2,5),true,(324277/1000000)⟩, ⟨areaIndex (3,4,7),true,(372951/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(170191/500000)⟩, ⟨areaIndex (3,4,7),false,(616761/1000000)⟩, ⟨areaIndex (1,4,9),true,(241001/500000)⟩,
   ⟨areaIndex (1,2,8),true,(281273/1000000)⟩, ⟨areaIndex (1,2,3),true,(324277/1000000)⟩, ⟨areaIndex (0,2,8),true,(17109/50000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[224, 24, 258, 11, 257, 22, 234],⟨areaIndex (4,5,8),true,(1931/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[192, 236, 246, 27, 247, 23, 0],⟨areaIndex (4,5,7),true,(26321/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[219, 7, 239, 27, 268, 38, 267],⟨areaIndex (0,1,7),true,(132459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[220, 4, 9, 27, 269, 39, 268],⟨areaIndex (0,1,8),true,(22531/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[221, 5, 10, 28, 24, 23, 261],⟨areaIndex (0,5,8),true,(167951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[222, 6, 11, 29, 9, 254, 251],⟨areaIndex (1,5,8),true,(383119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[9, 24, 241, 243, 248, 30],⟨areaIndex (2,3,7),true,(17007/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[10, 25, 242, 244, 246, 36, 238],⟨areaIndex (3,7,9),true,(128987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[10, 8, 243, 23, 12, 17],⟨areaIndex (1,2,7),true,(95397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[16, 27, 241, 10, 251, 2],⟨areaIndex (2,3,8),true,(66177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[226, 239, 241, 11, 45, 24, 265],⟨areaIndex (0,7,8),true,(16693/125000)⟩⟩, .regular ⟨.polynomial 0,[7, 269, 258],⟨areaIndex (0,1,3),true,(41131/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(41131/100000)⟩, ⟨areaIndex (0,7,8),true,(16693/125000)⟩, ⟨areaIndex (2,3,8),true,(66177/500000)⟩,
   ⟨areaIndex (1,2,7),true,(95397/1000000)⟩, ⟨areaIndex (3,7,9),true,(128987/1000000)⟩, ⟨areaIndex (2,3,7),true,(17007/125000)⟩,
   ⟨areaIndex (1,5,8),true,(383119/1000000)⟩, ⟨areaIndex (0,5,8),true,(167951/1000000)⟩, ⟨areaIndex (0,1,8),true,(22531/100000)⟩,
   ⟨areaIndex (0,1,7),true,(132459/1000000)⟩, ⟨areaIndex (4,5,7),true,(26321/250000)⟩, ⟨areaIndex (4,5,8),true,(1931/20000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 23,[270, 1, 244],⟨areaIndex (0,3,7),true,(39943/125000)⟩⟩, .regular ⟨.polynomial 24,[4, 261, 6],⟨areaIndex (1,2,3),true,(324453/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 259, 249],⟨areaIndex (1,2,8),true,(281397/1000000)⟩⟩, .regular ⟨.polynomial 25,[263, 259, 7],⟨areaIndex (1,3,9),true,(314987/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[233, 9, 253],⟨areaIndex (3,4,7),false,(616709/1000000)⟩⟩, .regular ⟨.polynomial 27,[18, 249, 35],⟨areaIndex (3,4,7),true,(372987/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[19, 249, 247],⟨areaIndex (3,4,9),true,(62321/200000)⟩⟩, .regular ⟨.polynomial 3,[281, 256, 35, 12, 236],⟨areaIndex (0,2,7),true,(115793/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 42, 24, 262, 214],⟨areaIndex (1,2,4),true,(58679/200000)⟩⟩, .regular ⟨.polynomial 42,[25, 256, 6, 36, 23],⟨areaIndex (1,2,7),true,(95417/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[264, 257, 12, 259, 25],⟨areaIndex (2,3,7),true,(136059/1000000)⟩⟩, .regular ⟨.polynomial 30,[265, 255, 0, 24, 6],⟨areaIndex (2,3,8),true,(66183/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(66183/500000)⟩, ⟨areaIndex (2,3,7),true,(136059/1000000)⟩, ⟨areaIndex (1,2,7),true,(95417/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(58679/200000)⟩, ⟨areaIndex (0,2,7),true,(115793/1000000)⟩, ⟨areaIndex (3,4,9),true,(62321/200000)⟩,
   ⟨areaIndex (3,4,7),true,(372987/1000000)⟩, ⟨areaIndex (3,4,7),false,(616709/1000000)⟩, ⟨areaIndex (1,3,9),true,(314987/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(281397/1000000)⟩, ⟨areaIndex (1,2,3),true,(324453/1000000)⟩, ⟨areaIndex (0,3,7),true,(39943/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 31,[40, 258, 281, 266, 217],⟨areaIndex (0,3,4),true,(35689/125000)⟩⟩, .regular ⟨.polynomial 32,[4, 259, 271, 267, 246],⟨areaIndex (2,4,5),true,(126603/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[272, 7, 34, 260, 247],⟨areaIndex (4,5,9),true,(18781/200000)⟩⟩, .regular ⟨.polynomial 33,[291, 268, 46, 31, 247],⟨areaIndex (0,2,5),true,(75607/500000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 262, 285, 269, 221],⟨areaIndex (0,3,5),true,(64467/250000)⟩⟩, .regular ⟨.polynomial 8,[266, 276, 264, 279, 35, 277, 252],⟨areaIndex (4,7,8),true,(30877/200000)⟩⟩,
   .regular ⟨.polynomial 35,[29, 14, 259, 279, 3, 277, 251],⟨areaIndex (5,8,9),true,(29577/250000)⟩⟩, .regular ⟨.polynomial 36,[293, 277, 273, 295, 6, 35, 251],⟨areaIndex (0,2,4),true,(245613/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[266, 10, 278, 9, 281, 269, 253],⟨areaIndex (2,5,7),true,(102603/1000000)⟩⟩, .regular ⟨.polynomial 38,[295, 31, 4, 270, 5, 15, 227],⟨areaIndex (0,4,7),true,(169183/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[20, 32, 283, 271, 38, 16, 228],⟨areaIndex (1,4,7),true,(60627/250000)⟩⟩, .regular ⟨.polynomial 44,[285, 290, 10, 279, 300, 27, 262],⟨areaIndex (4,7,9),true,(14677/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(14677/100000)⟩, ⟨areaIndex (1,4,7),true,(60627/250000)⟩, ⟨areaIndex (0,4,7),true,(169183/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(102603/1000000)⟩, ⟨areaIndex (0,2,4),true,(245613/1000000)⟩, ⟨areaIndex (5,8,9),true,(29577/250000)⟩,
   ⟨areaIndex (4,7,8),true,(30877/200000)⟩, ⟨areaIndex (0,3,5),true,(64467/250000)⟩, ⟨areaIndex (0,2,5),true,(75607/500000)⟩,
   ⟨areaIndex (4,5,9),true,(18781/200000)⟩, ⟨areaIndex (2,4,5),true,(126603/1000000)⟩, ⟨areaIndex (0,3,4),true,(35689/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 48,[16, 25, 271],⟨areaIndex (0,2,8),true,(342337/1000000)⟩⟩, .regular ⟨.polynomial 15,[15, 285, 14],⟨areaIndex (1,2,3),true,(81119/250000)⟩⟩,
   .regular ⟨.polynomial 45,[16, 283, 273],⟨areaIndex (1,2,8),true,(281417/1000000)⟩⟩, .regular ⟨.polynomial 46,[4, 283, 3],⟨areaIndex (1,4,9),true,(241139/500000)⟩⟩,
   .regular ⟨.polynomial 16,[257, 17, 277],⟨areaIndex (3,4,7),false,(308353/500000)⟩⟩, .regular ⟨.polynomial 17,[278, 276, 11],⟨areaIndex (2,4,8),true,(68077/200000)⟩⟩,
   .regular ⟨.polynomial 18,[43, 274, 12],⟨areaIndex (3,4,7),true,(37299/100000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (1,2,5),true,(81119/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[271, 291, 302, 40, 12, 23, 261],⟨areaIndex (2,4,8),false,(564753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[272, 292, 303, 41, 17, 1, 239],⟨areaIndex (2,5,8),false,(77317/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[273, 293, 304, 42, 21, 296],⟨areaIndex (3,4,8),true,(62811/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[272, 291, 302, 44, 42, 41, 16],⟨areaIndex (5,7,8),true,(32589/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(32589/200000)⟩, ⟨areaIndex (3,4,8),true,(62811/500000)⟩, ⟨areaIndex (2,5,8),false,(77317/125000)⟩,
   ⟨areaIndex (2,4,8),false,(564753/1000000)⟩, ⟨areaIndex (1,2,5),true,(81119/250000)⟩, ⟨areaIndex (3,4,7),true,(37299/100000)⟩,
   ⟨areaIndex (2,4,8),true,(68077/200000)⟩, ⟨areaIndex (3,4,7),false,(308353/500000)⟩, ⟨areaIndex (1,4,9),true,(241139/500000)⟩,
   ⟨areaIndex (1,2,8),true,(281417/1000000)⟩, ⟨areaIndex (1,2,3),true,(81119/250000)⟩, ⟨areaIndex (0,2,8),true,(342337/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[272, 24, 306, 11, 305, 22, 282],⟨areaIndex (4,5,8),true,(19311/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[240, 284, 294, 27, 295, 23, 0],⟨areaIndex (4,5,7),true,(21059/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[267, 7, 287, 27, 316, 38, 315],⟨areaIndex (0,1,7),true,(13251/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[268, 4, 9, 27, 317, 39, 316],⟨areaIndex (0,1,8),true,(225493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[269, 5, 10, 28, 24, 23, 309],⟨areaIndex (0,5,8),true,(167999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[270, 6, 11, 29, 9, 302, 299],⟨areaIndex (1,5,8),true,(191577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[9, 24, 289, 291, 296, 30],⟨areaIndex (2,3,7),true,(1701/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[10, 25, 290, 292, 294, 36, 286],⟨areaIndex (3,7,9),true,(64499/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[10, 8, 291, 23, 12, 17],⟨areaIndex (1,2,7),true,(23867/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[16, 27, 289, 10, 299, 2],⟨areaIndex (2,3,8),true,(1059/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[274, 287, 289, 11, 45, 24, 313],⟨areaIndex (0,7,8),true,(133567/1000000)⟩⟩, .regular ⟨.polynomial 0,[7, 317, 306],⟨areaIndex (0,1,3),true,(411493/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(411493/1000000)⟩, ⟨areaIndex (0,7,8),true,(133567/1000000)⟩, ⟨areaIndex (2,3,8),true,(1059/8000)⟩,
   ⟨areaIndex (1,2,7),true,(23867/250000)⟩, ⟨areaIndex (3,7,9),true,(64499/500000)⟩, ⟨areaIndex (2,3,7),true,(1701/12500)⟩,
   ⟨areaIndex (1,5,8),true,(191577/500000)⟩, ⟨areaIndex (0,5,8),true,(167999/1000000)⟩, ⟨areaIndex (0,1,8),true,(225493/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(13251/100000)⟩, ⟨areaIndex (4,5,7),true,(21059/200000)⟩, ⟨areaIndex (4,5,8),true,(19311/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 23,[318, 1, 292],⟨areaIndex (0,3,7),true,(319567/1000000)⟩⟩, .regular ⟨.polynomial 24,[4, 309, 6],⟨areaIndex (1,2,3),true,(81137/250000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 307, 297],⟨areaIndex (1,2,8),true,(70367/250000)⟩⟩, .regular ⟨.polynomial 25,[311, 307, 7],⟨areaIndex (1,3,9),true,(157499/500000)⟩⟩,
   .regular ⟨.polynomial 26,[281, 9, 301],⟨areaIndex (3,4,7),false,(123337/200000)⟩⟩, .regular ⟨.polynomial 27,[18, 297, 35],⟨areaIndex (3,4,7),true,(373007/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[19, 297, 295],⟨areaIndex (3,4,9),true,(155811/500000)⟩⟩, .regular ⟨.polynomial 3,[329, 304, 35, 12, 284],⟨areaIndex (0,2,7),true,(11583/100000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 42, 24, 310, 262],⟨areaIndex (1,2,4),true,(293577/1000000)⟩⟩, .regular ⟨.polynomial 42,[25, 304, 6, 36, 23],⟨areaIndex (1,2,7),true,(23869/250000)⟩⟩,
   .regular ⟨.polynomial 29,[312, 305, 12, 307, 25],⟨areaIndex (2,3,7),true,(68041/500000)⟩⟩, .regular ⟨.polynomial 30,[313, 303, 0, 24, 6],⟨areaIndex (2,3,8),true,(6619/50000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(6619/50000)⟩, ⟨areaIndex (2,3,7),true,(68041/500000)⟩, ⟨areaIndex (1,2,7),true,(23869/250000)⟩,
   ⟨areaIndex (1,2,4),true,(293577/1000000)⟩, ⟨areaIndex (0,2,7),true,(11583/100000)⟩, ⟨areaIndex (3,4,9),true,(155811/500000)⟩,
   ⟨areaIndex (3,4,7),true,(373007/1000000)⟩, ⟨areaIndex (3,4,7),false,(123337/200000)⟩, ⟨areaIndex (1,3,9),true,(157499/500000)⟩,
   ⟨areaIndex (1,2,8),true,(70367/250000)⟩, ⟨areaIndex (1,2,3),true,(81137/250000)⟩, ⟨areaIndex (0,3,7),true,(319567/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 31,[40, 306, 329, 314, 265],⟨areaIndex (0,3,4),true,(4462/15625)⟩⟩, .regular ⟨.polynomial 32,[4, 307, 319, 315, 294],⟨areaIndex (2,4,5),true,(63311/500000)⟩⟩,
   .regular ⟨.polynomial 47,[320, 7, 34, 308, 295],⟨areaIndex (4,5,9),true,(5871/62500)⟩⟩, .regular ⟨.polynomial 33,[339, 316, 46, 31, 295],⟨areaIndex (0,2,5),true,(151283/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 310, 333, 317, 269],⟨areaIndex (0,3,5),true,(257889/1000000)⟩⟩, .regular ⟨.polynomial 35,[28, 13, 306, 326, 2, 324, 298],⟨areaIndex (5,8,9),true,(23663/200000)⟩⟩,
   .regular ⟨.polynomial 36,[340, 324, 320, 342, 5, 34, 298],⟨areaIndex (0,2,4),true,(24569/100000)⟩⟩, .regular ⟨.polynomial 37,[313, 9, 325, 8, 328, 316, 300],⟨areaIndex (2,5,7),true,(102613/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[342, 30, 3, 317, 4, 14, 274],⟨areaIndex (0,4,7),true,(84613/500000)⟩⟩, .regular ⟨.polynomial 43,[19, 31, 330, 318, 37, 15, 275],⟨areaIndex (1,4,7),true,(60653/250000)⟩⟩,
   .regular ⟨.polynomial 44,[332, 337, 9, 326, 347, 26, 309],⟨areaIndex (4,7,9),true,(146779/1000000)⟩⟩, .regular ⟨.polynomial 48,[15, 24, 318],⟨areaIndex (0,2,8),true,(342397/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(342397/1000000)⟩, ⟨areaIndex (4,7,9),true,(146779/1000000)⟩, ⟨areaIndex (1,4,7),true,(60653/250000)⟩,
   ⟨areaIndex (0,4,7),true,(84613/500000)⟩, ⟨areaIndex (2,5,7),true,(102613/1000000)⟩, ⟨areaIndex (0,2,4),true,(24569/100000)⟩,
   ⟨areaIndex (5,8,9),true,(23663/200000)⟩, ⟨areaIndex (0,3,5),true,(257889/1000000)⟩, ⟨areaIndex (0,2,5),true,(151283/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(5871/62500)⟩, ⟨areaIndex (2,4,5),true,(63311/500000)⟩, ⟨areaIndex (0,3,4),true,(4462/15625)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 15,[14, 332, 13],⟨areaIndex (1,2,3),true,(162279/500000)⟩⟩, .regular ⟨.polynomial 45,[15, 330, 320],⟨areaIndex (1,2,8),true,(70369/250000)⟩⟩,
   .regular ⟨.polynomial 46,[4, 330, 3],⟨areaIndex (1,4,9),true,(482391/1000000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (1,2,5),true,(162279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[315, 335, 346, 36, 9, 19, 305],⟨areaIndex (2,4,8),false,(7059/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[316, 336, 347, 37, 13, 1, 283],⟨areaIndex (2,5,8),false,(618517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[317, 337, 348, 38, 17, 340],⟨areaIndex (3,4,8),true,(125629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[316, 335, 346, 40, 38, 37, 13],⟨areaIndex (5,7,8),true,(162961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[316, 20, 350, 8, 349, 18, 326],⟨areaIndex (4,5,8),true,(96557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[284, 328, 338, 23, 339, 19, 0],⟨areaIndex (4,5,7),true,(1053/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[311, 28, 331, 23, 360, 34, 359],⟨areaIndex (0,1,7),true,(132531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[312, 4, 53, 23, 361, 35, 360],⟨areaIndex (0,1,8),true,(225567/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(225567/1000000)⟩, ⟨areaIndex (0,1,7),true,(132531/1000000)⟩, ⟨areaIndex (4,5,7),true,(1053/10000)⟩,
   ⟨areaIndex (4,5,8),true,(96557/1000000)⟩, ⟨areaIndex (5,7,8),true,(162961/1000000)⟩, ⟨areaIndex (3,4,8),true,(125629/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(618517/1000000)⟩, ⟨areaIndex (2,4,8),false,(7059/12500)⟩, ⟨areaIndex (1,2,5),true,(162279/500000)⟩,
   ⟨areaIndex (1,4,9),true,(482391/1000000)⟩, ⟨areaIndex (1,2,8),true,(70369/250000)⟩, ⟨areaIndex (1,2,3),true,(162279/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[313, 5, 54, 24, 20, 19, 353],⟨areaIndex (0,5,8),true,(84009/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[314, 6, 55, 25, 9, 346, 343],⟨areaIndex (1,5,8),true,(5987/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[9, 68, 333, 335, 340, 26],⟨areaIndex (2,3,7),true,(136091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[10, 69, 334, 336, 338, 32, 330],⟨areaIndex (3,7,9),true,(129003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[10, 8, 335, 20, 12, 14],⟨areaIndex (1,2,7),true,(95497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[317, 330, 332, 10, 40, 20, 356],⟨areaIndex (0,7,8),true,(16697/125000)⟩⟩,
   .regular ⟨.polynomial 0,[6, 360, 349],⟨areaIndex (0,1,3),true,(411567/1000000)⟩⟩, .regular ⟨.polynomial 24,[2, 351, 4],⟨areaIndex (1,2,3),true,(81147/250000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 349, 339],⟨areaIndex (1,2,8),true,(281497/1000000)⟩⟩, .regular ⟨.polynomial 25,[353, 349, 5],⟨areaIndex (1,3,9),true,(315003/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[323, 7, 343],⟨areaIndex (3,4,7),false,(308337/500000)⟩⟩, .regular ⟨.polynomial 27,[16, 339, 77],⟨areaIndex (3,4,7),true,(186507/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(186507/500000)⟩, ⟨areaIndex (3,4,7),false,(308337/500000)⟩, ⟨areaIndex (1,3,9),true,(315003/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(281497/1000000)⟩, ⟨areaIndex (1,2,3),true,(81147/250000)⟩, ⟨areaIndex (0,1,3),true,(411567/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(16697/125000)⟩, ⟨areaIndex (1,2,7),true,(95497/1000000)⟩, ⟨areaIndex (3,7,9),true,(129003/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(136091/1000000)⟩, ⟨areaIndex (1,5,8),true,(5987/15625)⟩, ⟨areaIndex (0,5,8),true,(84009/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 41,[17, 339, 337],⟨areaIndex (3,4,9),true,(311629/1000000)⟩⟩, .regular ⟨.polynomial 3,[371, 346, 30, 10, 326],⟨areaIndex (0,2,7),true,(23169/200000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 36, 22, 352, 304],⟨areaIndex (1,2,4),true,(73413/250000)⟩⟩, .regular ⟨.polynomial 42,[23, 346, 6, 31, 21],⟨areaIndex (1,2,7),true,(95501/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[354, 344, 13, 21, 5],⟨areaIndex (2,3,8),true,(26477/200000)⟩⟩, .regular ⟨.polynomial 31,[34, 347, 370, 355, 306],⟨areaIndex (0,3,4),true,(35699/125000)⟩⟩,
   .regular ⟨.polynomial 32,[3, 348, 360, 356, 335],⟨areaIndex (2,4,5),true,(12663/100000)⟩⟩, .regular ⟨.polynomial 47,[361, 6, 28, 349, 336],⟨areaIndex (4,5,9),true,(93949/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[380, 357, 39, 28, 336],⟨areaIndex (0,2,5),true,(9457/62500)⟩⟩, .regular ⟨.polynomial 34,[0, 351, 374, 358, 310],⟨areaIndex (0,3,5),true,(128949/500000)⟩⟩,
   .regular ⟨.polynomial 35,[25, 12, 347, 367, 2, 365, 339],⟨areaIndex (5,8,9),true,(118317/1000000)⟩⟩, .regular ⟨.polynomial 36,[381, 365, 361, 383, 5, 31, 339],⟨areaIndex (0,2,4),true,(122861/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(122861/500000)⟩, ⟨areaIndex (5,8,9),true,(118317/1000000)⟩, ⟨areaIndex (0,3,5),true,(128949/500000)⟩,
   ⟨areaIndex (0,2,5),true,(9457/62500)⟩, ⟨areaIndex (4,5,9),true,(93949/1000000)⟩, ⟨areaIndex (2,4,5),true,(12663/100000)⟩,
   ⟨areaIndex (0,3,4),true,(35699/125000)⟩, ⟨areaIndex (2,3,8),true,(26477/200000)⟩, ⟨areaIndex (1,2,7),true,(95501/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(73413/250000)⟩, ⟨areaIndex (0,2,7),true,(23169/200000)⟩, ⟨areaIndex (3,4,9),true,(311629/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 37,[354, 8, 366, 21, 369, 357, 341],⟨areaIndex (2,5,7),true,(102617/1000000)⟩⟩, .regular ⟨.polynomial 43,[17, 27, 370, 358, 33, 13, 315],⟨areaIndex (1,4,7),true,(48531/200000)⟩⟩,
   .regular ⟨.polynomial 44,[372, 377, 8, 366, 387, 22, 349],⟨areaIndex (4,7,9),true,(146783/1000000)⟩⟩, .regular ⟨.polynomial 48,[13, 21, 358],⟨areaIndex (0,2,8),true,(342421/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 372, 25],⟨areaIndex (1,2,3),true,(20287/62500)⟩⟩, .regular ⟨.polynomial 45,[13, 370, 360],⟨areaIndex (1,2,8),true,(281501/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[4, 370, 3],⟨areaIndex (1,4,9),true,(241219/500000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (1,2,5),true,(20287/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[355, 375, 386, 32, 8, 17, 345],⟨areaIndex (2,4,8),false,(564707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[356, 376, 387, 33, 12, 1, 323],⟨areaIndex (2,5,8),false,(618509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[357, 377, 388, 34, 16, 380],⟨areaIndex (3,4,8),true,(1963/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[356, 375, 386, 36, 34, 33, 12],⟨areaIndex (5,7,8),true,(162967/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(162967/1000000)⟩, ⟨areaIndex (3,4,8),true,(1963/15625)⟩, ⟨areaIndex (2,5,8),false,(618509/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(564707/1000000)⟩, ⟨areaIndex (1,2,5),true,(20287/62500)⟩, ⟨areaIndex (1,4,9),true,(241219/500000)⟩,
   ⟨areaIndex (1,2,8),true,(281501/1000000)⟩, ⟨areaIndex (1,2,3),true,(20287/62500)⟩, ⟨areaIndex (0,2,8),true,(342421/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(146783/1000000)⟩, ⟨areaIndex (1,4,7),true,(48531/200000)⟩, ⟨areaIndex (2,5,7),true,(102617/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[356, 19, 390, 8, 389, 17, 366],⟨areaIndex (4,5,8),true,(48279/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[350, 25, 370, 34, 399, 30, 398],⟨areaIndex (0,1,7),true,(132539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[351, 3, 92, 21, 400, 31, 399],⟨areaIndex (0,1,8),true,(225597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[352, 4, 93, 22, 18, 17, 392],⟨areaIndex (0,5,8),true,(84013/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[353, 5, 94, 23, 8, 385, 382],⟨areaIndex (1,5,8),true,(191587/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[8, 107, 372, 374, 379, 24],⟨areaIndex (2,3,7),true,(27219/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[9, 108, 373, 375, 377, 29, 369],⟨areaIndex (3,7,9),true,(25801/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[9, 7, 374, 18, 11, 13],⟨areaIndex (1,2,7),true,(9551/100000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 398, 387],⟨areaIndex (0,1,3),true,(411597/1000000)⟩⟩, .regular ⟨.polynomial 24,[1, 389, 3],⟨areaIndex (1,2,3),true,(64921/200000)⟩⟩,
   .regular ⟨.polynomial 40,[2, 387, 377],⟨areaIndex (1,2,8),true,(28151/100000)⟩⟩, .regular ⟨.polynomial 25,[391, 387, 4],⟨areaIndex (1,3,9),true,(63001/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(63001/200000)⟩, ⟨areaIndex (1,2,8),true,(28151/100000)⟩, ⟨areaIndex (1,2,3),true,(64921/200000)⟩,
   ⟨areaIndex (0,1,3),true,(411597/1000000)⟩, ⟨areaIndex (1,2,7),true,(9551/100000)⟩, ⟨areaIndex (3,7,9),true,(25801/200000)⟩,
   ⟨areaIndex (2,3,7),true,(27219/200000)⟩, ⟨areaIndex (1,5,8),true,(191587/500000)⟩, ⟨areaIndex (0,5,8),true,(84013/500000)⟩,
   ⟨areaIndex (0,1,8),true,(225597/1000000)⟩, ⟨areaIndex (0,1,7),true,(132539/1000000)⟩, ⟨areaIndex (4,5,8),true,(48279/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 26,[361, 6, 381],⟨areaIndex (3,4,7),false,(61667/100000)⟩⟩, .regular ⟨.polynomial 27,[14, 377, 115],⟨areaIndex (3,4,7),true,(373017/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[15, 377, 375],⟨areaIndex (3,4,9),true,(19477/62500)⟩⟩, .regular ⟨.polynomial 28,[5, 32, 19, 389, 341],⟨areaIndex (1,2,4),true,(73421/250000)⟩⟩,
   .regular ⟨.polynomial 42,[20, 383, 5, 27, 18],⟨areaIndex (1,2,7),true,(95511/1000000)⟩⟩, .regular ⟨.polynomial 30,[391, 381, 11, 18, 4],⟨areaIndex (2,3,8),true,(33097/250000)⟩⟩,
   .regular ⟨.polynomial 31,[30, 384, 407, 392, 343],⟨areaIndex (0,3,4),true,(285601/1000000)⟩⟩, .regular ⟨.polynomial 32,[3, 385, 397, 393, 372],⟨areaIndex (2,4,5),true,(126633/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[398, 5, 25, 386, 373],⟨areaIndex (4,5,9),true,(46977/500000)⟩⟩, .regular ⟨.polynomial 33,[417, 394, 35, 25, 373],⟨areaIndex (0,2,5),true,(37831/250000)⟩⟩,
   .regular ⟨.polynomial 35,[21, 10, 383, 403, 1, 401, 375],⟨areaIndex (5,8,9),true,(59159/500000)⟩⟩, .regular ⟨.polynomial 36,[417, 401, 397, 419, 4, 27, 375],⟨areaIndex (0,2,4),true,(122867/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(122867/500000)⟩, ⟨areaIndex (5,8,9),true,(59159/500000)⟩, ⟨areaIndex (0,2,5),true,(37831/250000)⟩,
   ⟨areaIndex (4,5,9),true,(46977/500000)⟩, ⟨areaIndex (2,4,5),true,(126633/1000000)⟩, ⟨areaIndex (0,3,4),true,(285601/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(33097/250000)⟩, ⟨areaIndex (1,2,7),true,(95511/1000000)⟩, ⟨areaIndex (1,2,4),true,(73421/250000)⟩,
   ⟨areaIndex (3,4,9),true,(19477/62500)⟩, ⟨areaIndex (3,4,7),true,(373017/1000000)⟩, ⟨areaIndex (3,4,7),false,(61667/100000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 37,[390, 7, 402, 18, 405, 393, 377],⟨areaIndex (2,5,7),true,(51309/500000)⟩⟩, .regular ⟨.polynomial 15,[8, 405, 19],⟨areaIndex (1,2,3),true,(162303/500000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 403, 393],⟨areaIndex (1,2,8),true,(281511/1000000)⟩⟩, .regular ⟨.polynomial 20,[1],⟨areaIndex (1,2,5),true,(162303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[387, 407, 418, 25, 4, 12, 377],⟨areaIndex (2,4,8),false,(564701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[388, 408, 419, 26, 7, 1, 355],⟨areaIndex (2,5,8),false,(309253/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[389, 409, 420, 27, 11, 412],⟨areaIndex (3,4,8),true,(125633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[388, 407, 418, 29, 27, 26, 8],⟨areaIndex (5,7,8),true,(16297/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[381, 18, 401, 26, 430, 23, 429],⟨areaIndex (0,1,7),true,(132543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[382, 2, 123, 15, 431, 24, 430],⟨areaIndex (0,1,8),true,(225609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[5, 136, 401, 403, 408, 16],⟨areaIndex (2,3,7),true,(4253/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[6, 137, 402, 404, 406, 20, 398],⟨areaIndex (3,7,9),true,(64503/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(64503/500000)⟩, ⟨areaIndex (2,3,7),true,(4253/31250)⟩, ⟨areaIndex (0,1,8),true,(225609/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(132543/1000000)⟩, ⟨areaIndex (5,7,8),true,(16297/100000)⟩, ⟨areaIndex (3,4,8),true,(125633/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(309253/500000)⟩, ⟨areaIndex (2,4,8),false,(564701/1000000)⟩, ⟨areaIndex (1,2,5),true,(162303/500000)⟩,
   ⟨areaIndex (1,2,8),true,(281511/1000000)⟩, ⟨areaIndex (1,2,3),true,(162303/500000)⟩, ⟨areaIndex (2,5,7),true,(51309/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[6, 4, 403, 11, 8, 9],⟨areaIndex (1,2,7),true,(47757/500000)⟩⟩, .regular ⟨.polynomial 49,[4, 424, 413],⟨areaIndex (0,1,9),true,(318543/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[1, 418, 3],⟨areaIndex (1,2,3),true,(32461/100000)⟩⟩, .regular ⟨.polynomial 40,[2, 416, 406],⟨areaIndex (1,2,8),true,(140757/500000)⟩⟩,
   .regular ⟨.polynomial 25,[420, 416, 4],⟨areaIndex (1,3,9),true,(157503/500000)⟩⟩, .regular ⟨.polynomial 26,[390, 6, 410],⟨areaIndex (3,4,7),false,(616669/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 22, 14, 416, 368],⟨areaIndex (1,2,4),true,(4589/15625)⟩⟩, .regular ⟨.polynomial 42,[15, 410, 3, 18, 13],⟨areaIndex (1,2,7),true,(19103/200000)⟩⟩,
   .regular ⟨.polynomial 31,[20, 410, 433, 418, 369],⟨areaIndex (0,3,4),true,(57121/200000)⟩⟩, .regular ⟨.polynomial 36,[439, 423, 419, 441, 0, 17, 397],⟨areaIndex (0,2,4),true,(12287/50000)⟩⟩,
   .regular ⟨.polynomial 15,[2, 426, 11],⟨areaIndex (1,2,3),true,(324611/1000000)⟩⟩, .regular ⟨.polynomial 45,[3, 424, 414],⟨areaIndex (1,2,8),true,(56303/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(56303/200000)⟩, ⟨areaIndex (1,2,3),true,(324611/1000000)⟩, ⟨areaIndex (0,2,4),true,(12287/50000)⟩,
   ⟨areaIndex (0,3,4),true,(57121/200000)⟩, ⟨areaIndex (1,2,7),true,(19103/200000)⟩, ⟨areaIndex (1,2,4),true,(4589/15625)⟩,
   ⟨areaIndex (3,4,7),false,(616669/1000000)⟩, ⟨areaIndex (1,3,9),true,(157503/500000)⟩, ⟨areaIndex (1,2,8),true,(140757/500000)⟩,
   ⟨areaIndex (1,2,3),true,(32461/100000)⟩, ⟨areaIndex (0,1,9),true,(318543/1000000)⟩, ⟨areaIndex (1,2,7),true,(47757/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[407, 427, 438, 14, 2, 5, 397],⟨areaIndex (2,4,8),false,(564699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[408, 428, 439, 15, 4, 431],⟨areaIndex (3,4,8),true,(62817/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[1, 152, 417, 419, 424, 32],⟨areaIndex (2,3,7),true,(136097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[9, 153, 415, 1, 425, 0],⟨areaIndex (2,3,8),true,(132389/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(132389/1000000)⟩, ⟨areaIndex (2,3,7),true,(136097/1000000)⟩, ⟨areaIndex (3,4,8),true,(62817/500000)⟩,
   ⟨areaIndex (2,4,8),false,(564699/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(318543/1000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(324611/1000000)⟩, ⟨areaIndex (1,2,4),false,(760459/1000000)⟩, ⟨areaIndex (1,2,8),true,(56303/200000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(157503/500000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,8),true,(132389/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(68077/200000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩]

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
  have hsub : exported.all (state33.contains) = true := by decide +kernel
  intro e he
  exact hb34 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmmpmmmStage1
