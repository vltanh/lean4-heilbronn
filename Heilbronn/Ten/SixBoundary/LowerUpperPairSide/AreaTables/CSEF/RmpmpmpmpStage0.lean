module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmpmpmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmpmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(666111/1000000)), ((105659/1000000),(58437/200000)), ((440739/1000000),(881867/1000000)), ((606037/1000000),(907/1000)), ((105659/1000000),(58437/200000)), ((305033/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((71643/200000),(440929/500000)), ((30383/200000),(65421/100000)), ((276039/1000000),(391949/500000)), ((430543/1000000),(217683/250000)), ((324303/500000),(1)), ((119813/1000000),(595039/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(409933321/500000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,8,9),false,(9140146443/15625000000)⟩,
   ⟨areaIndex (2,5,9),false,(821517893821/1000000000000)⟩, ⟨areaIndex (2,3,8),false,(163087044839/250000000000)⟩, ⟨areaIndex (2,3,5),false,(959011273/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(2697433/3125000)⟩, ⟨areaIndex (1,5,9),false,(957212225701/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(58437/200000)⟩,
   ⟨areaIndex (1,3,9),false,(704013608767/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787187/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(105659/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(105659/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(121777757327/200000000000)⟩,
   ⟨areaIndex (1,3,4),true,(141563/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(105659/1000000)⟩, ⟨areaIndex (0,1,3),true,(85592576467/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (409933321/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (9140146443/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (821517893821/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (163087044839/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (959011273/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (2697433/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (957212225701/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (58437/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (704013608767/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787187/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (121777757327/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (141563/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (85592576467/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,3,4,5,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 1 3 0 5 7 9

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 3 5 2 4 8 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 4 9 2 3 5 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 7 8 2 3 4 5

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 8 9 2 3 4 5

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (0,5,7,9)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,3,4,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,3,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,5,7,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (3,5,7,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (3,5,8,9)

def clause16 : Clause := [(relation16.index facts false).getD []]

def terms17 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((-1),[(2,7,8)]), ((-1),[(4,7,8)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation21 : Relation := .fan (0,3,5) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (0,5,9) 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (0,8,9) 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (1,2,3) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (1,5,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (2,3,5) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,4,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (3,5,7) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 4 8 1 2 3 5

def clause32 : Clause := [(relation32.index facts true).getD []]

def terms33 : SignedPoly := [((1),[(1,2,5),(1,4,5)]), ((-110889/40000),[(1,2,5)]), ((110889/40000),[(1,2,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 1) (b := 2)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((833/1000) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (833/1000))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation34 : Relation := .affine (2,4,7,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (3,4,7,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 33, 24],⟨areaIndex (2,4,8),false,(491179/1000000)⟩⟩, .regular ⟨.polynomial 1,[36, 31, 34, 32, 7],⟨areaIndex (2,5,8),true,(108923/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[38, 30, 36, 32, 6],⟨areaIndex (2,4,7),true,(28049/250000)⟩⟩, .regular ⟨.polynomial 3,[38, 31, 37, 1, 7],⟨areaIndex (2,5,7),true,(57233/500000)⟩⟩,
   .regular ⟨.polynomial 4,[40, 27, 37, 29, 9],⟨areaIndex (3,4,8),true,(23589/250000)⟩⟩, .regular ⟨.polynomial 5,[38, 21, 31, 0, 4],⟨areaIndex (3,8,9),true,(53211/500000)⟩⟩,
   .regular ⟨.polynomial 6,[21, 61, 52, 47, 53, 46, 15],⟨areaIndex (0,5,7),true,(139903/1000000)⟩⟩, .regular ⟨.polynomial 7,[23, 42, 33, 32, 36, 30, 7],⟨areaIndex (2,4,8),true,(71009/500000)⟩⟩,
   .regular ⟨.polynomial 8,[43, 24, 31, 37, 41, 27, 9],⟨areaIndex (2,5,8),true,(6711/40000)⟩⟩, .regular ⟨.polynomial 9,[34, 37, 40, 31, 44, 27, 15],⟨areaIndex (5,7,8),true,(6011/62500)⟩⟩,
   .regular ⟨.polynomial 10,[35, 36, 41, 4, 45, 26, 16],⟨areaIndex (5,8,9),true,(117859/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 57, 26],⟨areaIndex (0,5,9),true,(325903/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(325903/1000000)⟩, ⟨areaIndex (5,8,9),true,(117859/1000000)⟩, ⟨areaIndex (5,7,8),true,(6011/62500)⟩,
   ⟨areaIndex (2,5,8),true,(6711/40000)⟩, ⟨areaIndex (2,4,8),true,(71009/500000)⟩, ⟨areaIndex (0,5,7),true,(139903/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(53211/500000)⟩, ⟨areaIndex (3,4,8),true,(23589/250000)⟩, ⟨areaIndex (2,5,7),true,(57233/500000)⟩,
   ⟨areaIndex (2,4,7),true,(28049/250000)⟩, ⟨areaIndex (2,5,8),true,(108923/1000000)⟩, ⟨areaIndex (2,4,8),false,(491179/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[18, 46, 9],⟨areaIndex (3,4,7),false,(657983/1000000)⟩⟩, .regular ⟨.polynomial 13,[19, 5, 8],⟨areaIndex (2,3,8),false,(125361/200000)⟩⟩,
   .regular ⟨.polynomial 14,[10, 41, 29],⟨areaIndex (2,5,9),true,(150233/500000)⟩⟩, .regular ⟨.polynomial 15,[38, 37, 5],⟨areaIndex (3,5,7),true,(4409/15625)⟩⟩,
   .regular ⟨.polynomial 16,[39, 10, 5],⟨areaIndex (3,5,9),true,(317281/1000000)⟩⟩, .regular ⟨.polynomial 17,[61],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 18,[43],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[32, 40, 65, 69, 75, 63, 62],⟨areaIndex (1,2,7),true,(57487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[32, 54, 60, 0, 58, 51, 45],⟨areaIndex (4,5,7),true,(12049/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[30, 42, 58, 61, 74, 72, 9],⟨areaIndex (0,5,7),true,(9271/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[31, 43, 59, 62, 74, 71, 67],⟨areaIndex (0,7,8),true,(11757/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[29, 18, 15, 56, 79, 78, 77],⟨areaIndex (0,1,8),true,(21991/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(21991/200000)⟩, ⟨areaIndex (0,7,8),true,(11757/100000)⟩, ⟨areaIndex (0,5,7),true,(9271/62500)⟩,
   ⟨areaIndex (4,5,7),true,(12049/125000)⟩, ⟨areaIndex (1,2,7),true,(57487/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,9),true,(317281/1000000)⟩, ⟨areaIndex (3,5,7),true,(4409/15625)⟩,
   ⟨areaIndex (2,5,9),true,(150233/500000)⟩, ⟨areaIndex (2,3,8),false,(125361/200000)⟩, ⟨areaIndex (3,4,7),false,(657983/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[30, 19, 16, 57, 6, 65, 62],⟨areaIndex (1,5,8),true,(207403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[6, 48, 16, 58, 31, 56],⟨areaIndex (2,4,8),false,(476651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[7, 49, 17, 59, 62, 51],⟨areaIndex (3,4,8),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[8, 50, 18, 60, 59, 10],⟨areaIndex (3,8,9),true,(107133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[14, 50, 56, 62, 84, 83, 4],⟨areaIndex (0,1,7),true,(26779/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[15, 51, 57, 63, 11, 70, 4],⟨areaIndex (1,5,7),true,(55519/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[16, 52, 58, 64, 66, 22],⟨areaIndex (2,4,7),true,(124041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[17, 53, 59, 65, 66, 22],⟨areaIndex (2,5,7),true,(63931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[35, 47, 59, 0, 24, 52, 48],⟨areaIndex (4,7,8),true,(98549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[20, 0, 55, 6, 88, 87, 4],⟨areaIndex (0,1,8),true,(57847/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[35, 50, 6, 7, 85, 82, 22],⟨areaIndex (0,5,8),true,(75703/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[36, 51, 7, 8, 70, 66, 20],⟨areaIndex (2,5,8),true,(26563/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(26563/125000)⟩, ⟨areaIndex (0,5,8),true,(75703/500000)⟩, ⟨areaIndex (0,1,8),true,(57847/500000)⟩,
   ⟨areaIndex (4,7,8),true,(98549/1000000)⟩, ⟨areaIndex (2,5,7),true,(63931/500000)⟩, ⟨areaIndex (2,4,7),true,(124041/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(55519/200000)⟩, ⟨areaIndex (0,1,7),true,(26779/250000)⟩, ⟨areaIndex (3,8,9),true,(107133/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(99767/1000000)⟩, ⟨areaIndex (2,4,8),false,(476651/1000000)⟩, ⟨areaIndex (1,5,8),true,(207403/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[37, 52, 8, 9, 20, 15, 51],⟨areaIndex (5,7,8),true,(59437/500000)⟩⟩, .regular ⟨.polynomial 19,[65, 4],⟨areaIndex (2,3,4),true,(698399/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[66, 1],⟨areaIndex (2,3,5),true,(179681/250000)⟩⟩, .regular ⟨.polynomial 21,[88, 4, 62],⟨areaIndex (0,3,5),true,(168703/500000)⟩⟩,
   .regular ⟨.polynomial 22,[18, 86, 55],⟨areaIndex (0,5,9),true,(5224/15625)⟩⟩, .regular ⟨.polynomial 23,[18, 87, 55],⟨areaIndex (0,8,9),true,(30357/100000)⟩⟩,
   .regular ⟨.polynomial 24,[22, 82, 76],⟨areaIndex (1,2,3),true,(150487/500000)⟩⟩, .regular ⟨.polynomial 25,[13, 80, 58],⟨areaIndex (1,5,9),true,(92719/200000)⟩⟩,
   .regular ⟨.polynomial 26,[25, 8, 67],⟨areaIndex (2,3,8),false,(75187/125000)⟩⟩, .regular ⟨.polynomial 27,[14, 72, 62],⟨areaIndex (2,4,9),true,(310041/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[69, 68, 9],⟨areaIndex (3,5,7),true,(152437/500000)⟩⟩, .regular ⟨.polynomial 29,[4, 78, 29, 9, 28],⟨areaIndex (1,2,4),true,(124947/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(124947/500000)⟩, ⟨areaIndex (3,5,7),true,(152437/500000)⟩, ⟨areaIndex (2,4,9),true,(310041/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(75187/125000)⟩, ⟨areaIndex (1,5,9),true,(92719/200000)⟩, ⟨areaIndex (1,2,3),true,(150487/500000)⟩,
   ⟨areaIndex (0,8,9),true,(30357/100000)⟩, ⟨areaIndex (0,5,9),true,(5224/15625)⟩, ⟨areaIndex (0,3,5),true,(168703/500000)⟩,
   ⟨areaIndex (2,3,5),true,(179681/250000)⟩, ⟨areaIndex (2,3,4),true,(698399/1000000)⟩, ⟨areaIndex (5,7,8),true,(59437/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 2,[10, 76, 82, 40, 3],⟨areaIndex (2,4,7),true,(6497/50000)⟩⟩, .regular ⟨.polynomial 3,[10, 77, 83, 13, 4],⟨areaIndex (2,5,7),true,(143981/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[12, 73, 83, 75, 31],⟨areaIndex (3,4,8),true,(50109/500000)⟩⟩, .regular ⟨.polynomial 30,[3, 76, 89, 13, 62],⟨areaIndex (2,4,5),true,(21699/200000)⟩⟩,
   .regular ⟨.polynomial 31,[105, 13, 12, 34, 62],⟨areaIndex (0,2,5),true,(6503/40000)⟩⟩, .regular ⟨.polynomial 5,[86, 69, 79, 2, 27],⟨areaIndex (3,8,9),true,(113097/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[70, 15, 80, 79, 8, 77, 54],⟨areaIndex (2,4,8),true,(148343/1000000)⟩⟩, .regular ⟨.polynomial 32,[12, 75, 96, 0, 37, 4, 36],⟨areaIndex (1,4,8),true,(80637/500000)⟩⟩,
   .regular ⟨.polynomial 12,[62, 90, 7],⟨areaIndex (3,4,7),false,(640239/1000000)⟩⟩, .regular ⟨.polynomial 14,[7, 84, 72],⟨areaIndex (2,5,9),true,(329981/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[15],⟨areaIndex (1,2,5),true,(150487/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[72, 80, 105, 109, 115, 16, 102],⟨areaIndex (1,2,7),true,(11757/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(11757/100000)⟩, ⟨areaIndex (1,2,5),true,(150487/500000)⟩, ⟨areaIndex (2,5,9),true,(329981/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(640239/1000000)⟩, ⟨areaIndex (1,4,8),true,(80637/500000)⟩, ⟨areaIndex (2,4,8),true,(148343/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(113097/1000000)⟩, ⟨areaIndex (0,2,5),true,(6503/40000)⟩, ⟨areaIndex (2,4,5),true,(21699/200000)⟩,
   ⟨areaIndex (3,4,8),true,(50109/500000)⟩, ⟨areaIndex (2,5,7),true,(143981/1000000)⟩, ⟨areaIndex (2,4,7),true,(6497/50000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[72, 94, 100, 0, 98, 8, 85],⟨areaIndex (4,5,7),true,(24193/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[70, 82, 98, 101, 27, 110, 19],⟨areaIndex (0,7,8),true,(61907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[69, 77, 99, 32, 6, 82, 78],⟨areaIndex (4,7,8),true,(99633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[69, 12, 8, 96, 4, 104, 101],⟨areaIndex (1,5,8),true,(214819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[45, 87, 28, 97, 70, 12],⟨areaIndex (2,4,8),false,(237889/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[20, 87, 93, 99, 121, 120, 31],⟨areaIndex (0,1,7),true,(108597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[21, 88, 94, 100, 7, 107, 2],⟨areaIndex (1,5,7),true,(72267/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[22, 89, 95, 101, 29, 12],⟨areaIndex (2,4,7),true,(65459/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[70, 82, 95, 96, 15, 33, 27],⟨areaIndex (0,5,7),true,(22783/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[12, 6, 91, 18, 124, 123, 3],⟨areaIndex (0,1,8),true,(23263/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[71, 86, 16, 19, 30, 118, 29],⟨areaIndex (0,5,8),true,(80301/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[72, 87, 17, 20, 112, 109, 27],⟨areaIndex (1,5,8),true,(112391/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(112391/500000)⟩, ⟨areaIndex (0,5,8),true,(80301/500000)⟩, ⟨areaIndex (0,1,8),true,(23263/200000)⟩,
   ⟨areaIndex (0,5,7),true,(22783/125000)⟩, ⟨areaIndex (2,4,7),true,(65459/500000)⟩, ⟨areaIndex (1,5,7),true,(72267/250000)⟩,
   ⟨areaIndex (0,1,7),true,(108597/1000000)⟩, ⟨areaIndex (2,4,8),false,(237889/500000)⟩, ⟨areaIndex (1,5,8),true,(214819/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(99633/1000000)⟩, ⟨areaIndex (0,7,8),true,(61907/500000)⟩, ⟨areaIndex (4,5,7),true,(24193/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[73, 88, 18, 21, 33, 20, 14],⟨areaIndex (2,5,8),true,(222253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[74, 89, 19, 22, 26, 12, 88],⟨areaIndex (5,7,8),true,(122007/1000000)⟩⟩,
   .support 33 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [15, 82] ⟨areaIndex (1,2,4),true,(67313/250000)⟩, .regular ⟨.polynomial 19,[103, 12],⟨areaIndex (2,3,4),true,(699483/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[104, 2],⟨areaIndex (2,3,5),true,(721857/1000000)⟩⟩, .regular ⟨.polynomial 21,[126, 6, 100],⟨areaIndex (0,3,5),true,(173301/500000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 124, 93],⟨areaIndex (0,5,9),true,(46033/125000)⟩⟩, .regular ⟨.polynomial 23,[17, 125, 93],⟨areaIndex (0,8,9),true,(154907/500000)⟩⟩,
   .regular ⟨.polynomial 24,[20, 120, 114],⟨areaIndex (1,2,3),true,(30357/100000)⟩⟩, .regular ⟨.polynomial 25,[14, 118, 96],⟨areaIndex (1,5,9),true,(118767/250000)⟩⟩,
   .regular ⟨.polynomial 26,[63, 9, 105],⟨areaIndex (2,3,8),false,(591747/1000000)⟩⟩, .regular ⟨.polynomial 27,[15, 110, 100],⟨areaIndex (2,4,9),true,(158459/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(158459/500000)⟩, ⟨areaIndex (2,3,8),false,(591747/1000000)⟩, ⟨areaIndex (1,5,9),true,(118767/250000)⟩,
   ⟨areaIndex (1,2,3),true,(30357/100000)⟩, ⟨areaIndex (0,8,9),true,(154907/500000)⟩, ⟨areaIndex (0,5,9),true,(46033/125000)⟩,
   ⟨areaIndex (0,3,5),true,(173301/500000)⟩, ⟨areaIndex (2,3,5),true,(721857/1000000)⟩, ⟨areaIndex (2,3,4),true,(699483/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(67313/250000)⟩, ⟨areaIndex (5,7,8),true,(122007/1000000)⟩, ⟨areaIndex (2,5,8),true,(222253/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 28,[107, 106, 10],⟨areaIndex (3,5,7),true,(308007/1000000)⟩⟩, .regular ⟨.polynomial 2,[9, 113, 119, 30, 2],⟨areaIndex (2,4,7),true,(26649/200000)⟩⟩,
   .regular ⟨.polynomial 3,[9, 114, 120, 13, 3],⟨areaIndex (2,5,7),true,(148377/1000000)⟩⟩, .regular ⟨.polynomial 4,[11, 110, 120, 112, 68],⟨areaIndex (3,4,8),true,(100329/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 113, 126, 12, 99],⟨areaIndex (2,4,5),true,(27659/250000)⟩⟩, .regular ⟨.polynomial 31,[142, 12, 11, 30, 99],⟨areaIndex (0,2,5),true,(5411/31250)⟩⟩,
   .regular ⟨.polynomial 5,[123, 106, 116, 2, 25],⟨areaIndex (3,8,9),true,(113369/1000000)⟩⟩, .regular ⟨.polynomial 7,[107, 14, 117, 116, 7, 114, 91],⟨areaIndex (2,4,8),true,(149479/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 112, 133, 0, 33, 4, 73],⟨areaIndex (1,4,8),true,(164767/1000000)⟩⟩, .regular ⟨.polynomial 12,[99, 127, 7],⟨areaIndex (3,4,7),false,(318467/500000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 121, 109],⟨areaIndex (2,5,9),true,(334377/1000000)⟩⟩, .regular ⟨.polynomial 17,[14],⟨areaIndex (1,2,5),true,(30357/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(30357/100000)⟩, ⟨areaIndex (2,5,9),true,(334377/1000000)⟩, ⟨areaIndex (3,4,7),false,(318467/500000)⟩,
   ⟨areaIndex (1,4,8),true,(164767/1000000)⟩, ⟨areaIndex (2,4,8),true,(149479/1000000)⟩, ⟨areaIndex (3,8,9),true,(113369/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(5411/31250)⟩, ⟨areaIndex (2,4,5),true,(27659/250000)⟩, ⟨areaIndex (3,4,8),true,(100329/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(148377/1000000)⟩, ⟨areaIndex (2,4,7),true,(26649/200000)⟩, ⟨areaIndex (3,5,7),true,(308007/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[109, 117, 142, 146, 152, 15, 139],⟨areaIndex (1,2,7),true,(117877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[109, 131, 137, 0, 135, 8, 122],⟨areaIndex (4,5,7),true,(97059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[107, 119, 135, 138, 28, 147, 18],⟨areaIndex (0,7,8),true,(1559/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[106, 114, 136, 32, 6, 119, 115],⟨areaIndex (4,7,8),true,(24993/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[81, 123, 27, 133, 106, 11],⟨areaIndex (2,4,8),false,(5939/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[18, 123, 129, 135, 157, 156, 31],⟨areaIndex (0,1,7),true,(108951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[19, 124, 130, 136, 6, 143, 30],⟨areaIndex (1,5,7),true,(297531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[20, 125, 131, 137, 27, 11],⟨areaIndex (2,4,7),true,(8339/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[106, 118, 131, 132, 14, 33, 25],⟨areaIndex (0,5,7),true,(195611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[11, 5, 127, 17, 160, 159, 3],⟨areaIndex (0,1,8),true,(58231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[107, 122, 15, 18, 28, 154, 27],⟨areaIndex (0,5,8),true,(83389/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[108, 123, 16, 19, 148, 145, 25],⟨areaIndex (1,5,8),true,(113249/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(113249/500000)⟩, ⟨areaIndex (0,5,8),true,(83389/500000)⟩, ⟨areaIndex (0,1,8),true,(58231/500000)⟩,
   ⟨areaIndex (0,5,7),true,(195611/1000000)⟩, ⟨areaIndex (2,4,7),true,(8339/62500)⟩, ⟨areaIndex (1,5,7),true,(297531/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(108951/1000000)⟩, ⟨areaIndex (2,4,8),false,(5939/12500)⟩, ⟨areaIndex (4,7,8),true,(24993/250000)⟩,
   ⟨areaIndex (0,7,8),true,(1559/12500)⟩, ⟨areaIndex (4,5,7),true,(97059/1000000)⟩, ⟨areaIndex (1,2,7),true,(117877/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[109, 124, 17, 20, 31, 19, 13],⟨areaIndex (2,5,8),true,(28111/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[110, 125, 18, 21, 24, 11, 124],⟨areaIndex (5,7,8),true,(4899/40000)⟩⟩,
   .support 33 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [14, 118] ⟨areaIndex (1,2,4),true,(135787/500000)⟩, .regular ⟨.polynomial 19,[139, 11],⟨areaIndex (2,3,4),true,(349911/500000)⟩⟩,
   .regular ⟨.polynomial 20,[140, 2],⟨areaIndex (2,3,5),true,(28893/40000)⟩⟩, .regular ⟨.polynomial 21,[162, 6, 136],⟨areaIndex (0,3,5),true,(176389/500000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 160, 129],⟨areaIndex (0,5,9),true,(381611/1000000)⟩⟩, .regular ⟨.polynomial 23,[16, 161, 129],⟨areaIndex (0,8,9),true,(971/3125)⟩⟩,
   .regular ⟨.polynomial 24,[19, 156, 150],⟨areaIndex (1,2,3),true,(303877/1000000)⟩⟩, .regular ⟨.polynomial 25,[14, 154, 132],⟨areaIndex (1,5,9),true,(483531/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[99, 9, 141],⟨areaIndex (2,3,8),false,(73639/125000)⟩⟩, .regular ⟨.polynomial 27,[15, 146, 136],⟨areaIndex (2,4,9),true,(4991/15625)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(4991/15625)⟩, ⟨areaIndex (2,3,8),false,(73639/125000)⟩, ⟨areaIndex (1,5,9),true,(483531/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(303877/1000000)⟩, ⟨areaIndex (0,8,9),true,(971/3125)⟩, ⟨areaIndex (0,5,9),true,(381611/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(176389/500000)⟩, ⟨areaIndex (2,3,5),true,(28893/40000)⟩, ⟨areaIndex (2,3,4),true,(349911/500000)⟩,
   ⟨areaIndex (1,2,4),true,(135787/500000)⟩, ⟨areaIndex (5,7,8),true,(4899/40000)⟩, ⟨areaIndex (2,5,8),true,(28111/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 28,[143, 142, 10],⟨areaIndex (3,5,7),true,(12339/40000)⟩⟩, .regular ⟨.polynomial 2,[9, 149, 155, 29, 2],⟨areaIndex (2,4,7),true,(67037/500000)⟩⟩,
   .regular ⟨.polynomial 3,[9, 150, 156, 13, 3],⟨areaIndex (2,5,7),true,(149531/1000000)⟩⟩, .regular ⟨.polynomial 4,[11, 146, 156, 148, 104],⟨areaIndex (3,4,8),true,(25091/250000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 149, 162, 12, 135],⟨areaIndex (2,4,5),true,(55459/500000)⟩⟩, .regular ⟨.polynomial 31,[178, 12, 11, 29, 135],⟨areaIndex (0,2,5),true,(87999/500000)⟩⟩,
   .regular ⟨.polynomial 5,[159, 142, 152, 2, 25],⟨areaIndex (3,8,9),true,(113547/1000000)⟩⟩, .regular ⟨.polynomial 7,[143, 14, 153, 152, 7, 150, 127],⟨areaIndex (2,4,8),true,(18727/125000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 148, 169, 0, 32, 4, 109],⟨areaIndex (1,4,8),true,(41331/250000)⟩⟩, .regular ⟨.polynomial 12,[135, 163, 7],⟨areaIndex (3,4,7),false,(127221/200000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 157, 145],⟨areaIndex (2,5,9),true,(335531/1000000)⟩⟩, .regular ⟨.polynomial 17,[14],⟨areaIndex (1,2,5),true,(303877/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(303877/1000000)⟩, ⟨areaIndex (2,5,9),true,(335531/1000000)⟩, ⟨areaIndex (3,4,7),false,(127221/200000)⟩,
   ⟨areaIndex (1,4,8),true,(41331/250000)⟩, ⟨areaIndex (2,4,8),true,(18727/125000)⟩, ⟨areaIndex (3,8,9),true,(113547/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(87999/500000)⟩, ⟨areaIndex (2,4,5),true,(55459/500000)⟩, ⟨areaIndex (3,4,8),true,(25091/250000)⟩,
   ⟨areaIndex (2,5,7),true,(149531/1000000)⟩, ⟨areaIndex (2,4,7),true,(67037/500000)⟩, ⟨areaIndex (3,5,7),true,(12339/40000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[145, 153, 178, 182, 188, 15, 175],⟨areaIndex (1,2,7),true,(117913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[145, 167, 173, 0, 171, 8, 158],⟨areaIndex (4,5,7),true,(97097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[143, 155, 171, 174, 28, 183, 18],⟨areaIndex (0,7,8),true,(6243/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[142, 150, 172, 32, 6, 155, 151],⟨areaIndex (4,7,8),true,(50013/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[117, 159, 27, 169, 142, 11],⟨areaIndex (2,4,8),false,(475033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[18, 159, 165, 171, 193, 192, 31],⟨areaIndex (0,1,7),true,(54523/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[19, 160, 166, 172, 6, 179, 30],⟨areaIndex (1,5,7),true,(299079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[20, 161, 167, 173, 27, 11],⟨areaIndex (2,4,7),true,(134127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[142, 154, 167, 168, 14, 33, 25],⟨areaIndex (0,5,7),true,(101199/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[11, 5, 163, 17, 196, 195, 3],⟨areaIndex (0,1,8),true,(116497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[143, 158, 15, 18, 28, 190, 27],⟨areaIndex (0,5,8),true,(169549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[144, 159, 16, 19, 184, 181, 25],⟨areaIndex (1,5,8),true,(227741/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(227741/1000000)⟩, ⟨areaIndex (0,5,8),true,(169549/1000000)⟩, ⟨areaIndex (0,1,8),true,(116497/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(101199/500000)⟩, ⟨areaIndex (2,4,7),true,(134127/1000000)⟩, ⟨areaIndex (1,5,7),true,(299079/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(54523/500000)⟩, ⟨areaIndex (2,4,8),false,(475033/1000000)⟩, ⟨areaIndex (4,7,8),true,(50013/500000)⟩,
   ⟨areaIndex (0,7,8),true,(6243/50000)⟩, ⟨areaIndex (4,5,7),true,(97097/1000000)⟩, ⟨areaIndex (1,2,7),true,(117913/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[145, 160, 17, 20, 31, 19, 13],⟨areaIndex (2,5,8),true,(56333/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[146, 161, 18, 21, 24, 11, 160],⟨areaIndex (5,7,8),true,(24509/200000)⟩⟩,
   .support 33 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [14, 154] ⟨areaIndex (1,2,4),true,(271849/1000000)⟩, .regular ⟨.polynomial 19,[175, 11],⟨areaIndex (2,3,4),true,(174969/250000)⟩⟩,
   .regular ⟨.polynomial 20,[176, 2],⟨areaIndex (2,3,5),true,(144479/200000)⟩⟩, .regular ⟨.polynomial 21,[198, 6, 172],⟨areaIndex (0,3,5),true,(355549/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 196, 165],⟨areaIndex (0,5,9),true,(194199/500000)⟩⟩, .regular ⟨.polynomial 23,[16, 197, 165],⟨areaIndex (0,8,9),true,(15543/50000)⟩⟩,
   .regular ⟨.polynomial 24,[19, 192, 186],⟨areaIndex (1,2,3),true,(303913/1000000)⟩⟩, .regular ⟨.polynomial 26,[134, 8, 176],⟨areaIndex (2,3,8),false,(147167/250000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 181, 171],⟨areaIndex (2,4,9),true,(320127/1000000)⟩⟩, .regular ⟨.polynomial 28,[178, 177, 9],⟨areaIndex (3,5,7),true,(61709/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(61709/200000)⟩, ⟨areaIndex (2,4,9),true,(320127/1000000)⟩, ⟨areaIndex (2,3,8),false,(147167/250000)⟩,
   ⟨areaIndex (1,2,3),true,(303913/1000000)⟩, ⟨areaIndex (0,8,9),true,(15543/50000)⟩, ⟨areaIndex (0,5,9),true,(194199/500000)⟩,
   ⟨areaIndex (0,3,5),true,(355549/1000000)⟩, ⟨areaIndex (2,3,5),true,(144479/200000)⟩, ⟨areaIndex (2,3,4),true,(174969/250000)⟩,
   ⟨areaIndex (1,2,4),true,(271849/1000000)⟩, ⟨areaIndex (5,7,8),true,(24509/200000)⟩, ⟨areaIndex (2,5,8),true,(56333/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 2,[8, 184, 190, 28, 2],⟨areaIndex (2,4,7),true,(134237/1000000)⟩⟩, .regular ⟨.polynomial 3,[8, 185, 191, 12, 3],⟨areaIndex (2,5,7),true,(5989/40000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 181, 191, 183, 139],⟨areaIndex (3,4,8),true,(100369/1000000)⟩⟩, .regular ⟨.polynomial 30,[12, 184, 197, 11, 170],⟨areaIndex (2,4,5),true,(110953/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[213, 11, 10, 28, 170],⟨areaIndex (0,2,5),true,(44241/250000)⟩⟩, .regular ⟨.polynomial 5,[194, 177, 187, 2, 24],⟨areaIndex (3,8,9),true,(11357/100000)⟩⟩,
   .regular ⟨.polynomial 7,[178, 13, 188, 187, 7, 185, 162],⟨areaIndex (2,4,8),true,(9369/62500)⟩⟩, .regular ⟨.polynomial 32,[10, 183, 204, 0, 31, 4, 144],⟨areaIndex (1,4,8),true,(82711/500000)⟩⟩,
   .regular ⟨.polynomial 12,[170, 198, 7],⟨areaIndex (3,4,7),false,(317971/500000)⟩⟩, .regular ⟨.polynomial 14,[7, 192, 180],⟨areaIndex (2,5,9),true,(13429/40000)⟩⟩,
   .regular ⟨.polynomial 17,[13],⟨areaIndex (1,2,5),true,(303913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[180, 188, 213, 217, 223, 14, 210],⟨areaIndex (1,2,7),true,(117917/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(117917/1000000)⟩, ⟨areaIndex (1,2,5),true,(303913/1000000)⟩, ⟨areaIndex (2,5,9),true,(13429/40000)⟩,
   ⟨areaIndex (3,4,7),false,(317971/500000)⟩, ⟨areaIndex (1,4,8),true,(82711/500000)⟩, ⟨areaIndex (2,4,8),true,(9369/62500)⟩,
   ⟨areaIndex (3,8,9),true,(11357/100000)⟩, ⟨areaIndex (0,2,5),true,(44241/250000)⟩, ⟨areaIndex (2,4,5),true,(110953/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(100369/1000000)⟩, ⟨areaIndex (2,5,7),true,(5989/40000)⟩, ⟨areaIndex (2,4,7),true,(134237/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[180, 202, 208, 0, 206, 8, 193],⟨areaIndex (4,5,7),true,(48551/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[178, 190, 206, 209, 27, 218, 17],⟨areaIndex (0,7,8),true,(124883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[177, 185, 207, 31, 6, 190, 186],⟨areaIndex (4,7,8),true,(25009/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[152, 194, 26, 204, 177, 11],⟨areaIndex (2,4,8),false,(237511/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[18, 194, 200, 206, 228, 227, 30],⟨areaIndex (0,1,7),true,(13633/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[19, 195, 201, 207, 6, 214, 29],⟨areaIndex (1,5,7),true,(29999/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[20, 196, 202, 208, 26, 11],⟨areaIndex (2,4,7),true,(134251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[177, 189, 202, 203, 14, 32, 24],⟨areaIndex (0,5,7),true,(205521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[11, 5, 198, 17, 231, 230, 3],⟨areaIndex (0,1,8),true,(116503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[178, 193, 15, 18, 27, 225, 26],⟨areaIndex (0,5,8),true,(21363/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[179, 194, 16, 19, 29, 18, 12],⟨areaIndex (2,5,8),true,(225397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[180, 195, 17, 20, 23, 10, 194],⟨areaIndex (5,7,8),true,(24511/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(24511/200000)⟩, ⟨areaIndex (2,5,8),true,(225397/1000000)⟩, ⟨areaIndex (0,5,8),true,(21363/125000)⟩,
   ⟨areaIndex (0,1,8),true,(116503/1000000)⟩, ⟨areaIndex (0,5,7),true,(205521/1000000)⟩, ⟨areaIndex (2,4,7),true,(134251/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(29999/100000)⟩, ⟨areaIndex (0,1,7),true,(13633/125000)⟩, ⟨areaIndex (2,4,8),false,(237511/500000)⟩,
   ⟨areaIndex (4,7,8),true,(25009/250000)⟩, ⟨areaIndex (0,7,8),true,(124883/1000000)⟩, ⟨areaIndex (4,5,7),true,(48551/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.support 33 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [13, 188] ⟨areaIndex (1,2,4),true,(271881/1000000)⟩, .regular ⟨.polynomial 19,[209, 10],⟨areaIndex (2,3,4),true,(349943/500000)⟩⟩,
   .regular ⟨.polynomial 20,[210, 2],⟨areaIndex (2,3,5),true,(144481/200000)⟩⟩, .regular ⟨.polynomial 21,[232, 5, 206],⟨areaIndex (0,3,5),true,(44613/125000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 230, 199],⟨areaIndex (0,5,9),true,(391521/1000000)⟩⟩, .regular ⟨.polynomial 23,[15, 231, 199],⟨areaIndex (0,8,9),true,(310883/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[18, 226, 220],⟨areaIndex (1,2,3),true,(303917/1000000)⟩⟩, .regular ⟨.polynomial 25,[13, 224, 202],⟨areaIndex (1,5,9),true,(48599/100000)⟩⟩,
   .regular ⟨.polynomial 26,[169, 9, 211],⟨areaIndex (2,3,8),false,(588603/1000000)⟩⟩, .regular ⟨.polynomial 27,[14, 216, 206],⟨areaIndex (2,4,9),true,(320251/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[213, 212, 10],⟨areaIndex (3,5,7),true,(61711/200000)⟩⟩, .regular ⟨.polynomial 3,[8, 219, 225, 12, 2],⟨areaIndex (2,5,7),true,(149753/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(149753/1000000)⟩, ⟨areaIndex (3,5,7),true,(61711/200000)⟩, ⟨areaIndex (2,4,9),true,(320251/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(588603/1000000)⟩, ⟨areaIndex (1,5,9),true,(48599/100000)⟩, ⟨areaIndex (1,2,3),true,(303917/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(310883/1000000)⟩, ⟨areaIndex (0,5,9),true,(391521/1000000)⟩, ⟨areaIndex (0,3,5),true,(44613/125000)⟩,
   ⟨areaIndex (2,3,5),true,(144481/200000)⟩, ⟨areaIndex (2,3,4),true,(349943/500000)⟩, ⟨areaIndex (1,2,4),true,(271881/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 4,[10, 215, 225, 217, 173],⟨areaIndex (3,4,8),true,(10037/100000)⟩⟩, .regular ⟨.polynomial 30,[12, 218, 231, 11, 204],⟨areaIndex (2,4,5),true,(110957/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[247, 11, 10, 27, 204],⟨areaIndex (0,2,5),true,(88697/500000)⟩⟩, .regular ⟨.polynomial 5,[228, 211, 221, 2, 23],⟨areaIndex (3,8,9),true,(56787/500000)⟩⟩,
   .regular ⟨.polynomial 7,[212, 13, 222, 221, 6, 219, 196],⟨areaIndex (2,4,8),true,(149919/1000000)⟩⟩, .regular ⟨.polynomial 32,[10, 217, 238, 0, 30, 4, 178],⟨areaIndex (1,4,8),true,(165437/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 225, 213],⟨areaIndex (2,5,9),true,(335753/1000000)⟩⟩, .regular ⟨.polynomial 17,[12],⟨areaIndex (1,2,5),true,(303917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[213, 221, 246, 250, 256, 13, 243],⟨areaIndex (1,2,7),true,(58959/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[210, 222, 238, 241, 24, 250, 15],⟨areaIndex (0,7,8),true,(124887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[209, 217, 239, 28, 4, 222, 218],⟨areaIndex (4,7,8),true,(100037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[205, 217, 230, 231, 8, 25, 18],⟨areaIndex (0,5,7),true,(20701/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(20701/100000)⟩, ⟨areaIndex (4,7,8),true,(100037/1000000)⟩, ⟨areaIndex (0,7,8),true,(124887/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(58959/500000)⟩, ⟨areaIndex (1,2,5),true,(303917/1000000)⟩, ⟨areaIndex (2,5,9),true,(335753/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(165437/1000000)⟩, ⟨areaIndex (2,4,8),true,(149919/1000000)⟩, ⟨areaIndex (3,8,9),true,(56787/500000)⟩,
   ⟨areaIndex (0,2,5),true,(88697/500000)⟩, ⟨areaIndex (2,4,5),true,(110957/1000000)⟩, ⟨areaIndex (3,4,8),true,(10037/100000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[205, 220, 8, 11, 20, 252, 19],⟨areaIndex (0,5,8),true,(85769/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[206, 221, 9, 12, 246, 243, 17],⟨areaIndex (1,5,8),true,(2281/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[207, 222, 10, 13, 23, 12, 7],⟨areaIndex (2,5,8),true,(45081/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[208, 223, 11, 14, 16, 38, 222],⟨areaIndex (5,7,8),true,(30639/250000)⟩⟩,
   .support 33 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [8, 216] ⟨areaIndex (1,2,4),true,(67971/250000)⟩, .regular ⟨.polynomial 19,[237, 6],⟨areaIndex (2,3,4),true,(699887/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[238, 2],⟨areaIndex (2,3,5),true,(361203/500000)⟩⟩, .regular ⟨.polynomial 21,[260, 6, 234],⟨areaIndex (0,3,5),true,(178769/500000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 258, 227],⟨areaIndex (0,5,9),true,(39301/100000)⟩⟩, .regular ⟨.polynomial 23,[11, 259, 227],⟨areaIndex (0,8,9),true,(310887/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[13, 254, 248],⟨areaIndex (1,2,3),true,(151959/500000)⟩⟩, .regular ⟨.polynomial 26,[196, 8, 238],⟨areaIndex (2,3,8),false,(117719/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(117719/200000)⟩, ⟨areaIndex (1,2,3),true,(151959/500000)⟩, ⟨areaIndex (0,8,9),true,(310887/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(39301/100000)⟩, ⟨areaIndex (0,3,5),true,(178769/500000)⟩, ⟨areaIndex (2,3,5),true,(361203/500000)⟩,
   ⟨areaIndex (2,3,4),true,(699887/1000000)⟩, ⟨areaIndex (1,2,4),true,(67971/250000)⟩, ⟨areaIndex (5,7,8),true,(30639/250000)⟩,
   ⟨areaIndex (2,5,8),true,(45081/200000)⟩, ⟨areaIndex (1,5,8),true,(2281/10000)⟩, ⟨areaIndex (0,5,8),true,(85769/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 28,[239, 238, 8],⟨areaIndex (3,5,7),true,(77139/250000)⟩⟩, .regular ⟨.polynomial 2,[7, 245, 251, 20, 1],⟨areaIndex (2,4,7),true,(2098/15625)⟩⟩,
   .regular ⟨.polynomial 3,[7, 246, 252, 11, 2],⟨areaIndex (2,5,7),true,(149757/1000000)⟩⟩, .regular ⟨.polynomial 30,[10, 244, 257, 9, 230],⟨areaIndex (2,4,5),true,(55479/500000)⟩⟩,
   .regular ⟨.polynomial 31,[273, 9, 8, 20, 230],⟨areaIndex (0,2,5),true,(17759/100000)⟩⟩, .regular ⟨.polynomial 34,[3, 248, 238],⟨areaIndex (2,4,9),true,(20017/62500)⟩⟩,
   .regular ⟨.polynomial 14,[3, 249, 237],⟨areaIndex (2,5,9),true,(335757/1000000)⟩⟩, .regular ⟨.polynomial 17,[8],⟨areaIndex (1,2,5),true,(151959/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[8, 246, 252, 258, 0, 265, 18],⟨areaIndex (1,5,7),true,(60049/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[227, 239, 252, 253, 4, 20, 12],⟨areaIndex (0,5,7),true,(20771/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[227, 242, 30, 33, 14, 274, 13],⟨areaIndex (0,5,8),true,(85919/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[228, 243, 31, 34, 16, 7, 4],⟨areaIndex (2,5,8),true,(225407/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(225407/1000000)⟩, ⟨areaIndex (0,5,8),true,(85919/500000)⟩, ⟨areaIndex (0,5,7),true,(20771/100000)⟩,
   ⟨areaIndex (1,5,7),true,(60049/200000)⟩, ⟨areaIndex (1,2,5),true,(151959/500000)⟩, ⟨areaIndex (2,5,9),true,(335757/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(20017/62500)⟩, ⟨areaIndex (0,2,5),true,(17759/100000)⟩, ⟨areaIndex (2,4,5),true,(55479/500000)⟩,
   ⟨areaIndex (2,5,7),true,(149757/1000000)⟩, ⟨areaIndex (2,4,7),true,(2098/15625)⟩, ⟨areaIndex (3,5,7),true,(77139/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[229, 244, 32, 35, 11, 59, 243],⟨areaIndex (5,7,8),true,(122557/1000000)⟩⟩, .support 33 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [5, 237] ⟨areaIndex (1,2,4),true,(54377/200000)⟩,
   .regular ⟨.polynomial 20,[258, 1],⟨areaIndex (2,3,5),true,(722407/1000000)⟩⟩, .regular ⟨.polynomial 21,[280, 4, 254],⟨areaIndex (0,3,5),true,(178919/500000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 278, 247],⟨areaIndex (0,5,9),true,(39371/100000)⟩⟩, .regular ⟨.polynomial 26,[214, 5, 256],⟨areaIndex (2,3,8),false,(588593/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[287, 3, 2, 10, 244],⟨areaIndex (0,2,5),true,(177683/1000000)⟩⟩, .regular ⟨.polynomial 7,[251, 4, 261, 260, 13, 258, 235],⟨areaIndex (2,4,8),true,(74961/500000)⟩⟩,
   .regular ⟨.polynomial 32,[21, 256, 277, 0, 12, 43, 217],⟨areaIndex (1,4,8),true,(517/3125)⟩⟩, .regular ⟨.polynomial 18,[6],⟨areaIndex (3,4,5),false,(277593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[245, 253, 275, 13, 1, 258, 254],⟨areaIndex (4,7,8),true,(50019/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[5, 261, 267, 273, 9, 281, 2],⟨areaIndex (1,4,7),true,(66989/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(66989/250000)⟩, ⟨areaIndex (4,7,8),true,(50019/500000)⟩, ⟨areaIndex (3,4,5),false,(277593/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(517/3125)⟩, ⟨areaIndex (2,4,8),true,(74961/500000)⟩, ⟨areaIndex (0,2,5),true,(177683/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(588593/1000000)⟩, ⟨areaIndex (0,5,9),true,(39371/100000)⟩, ⟨areaIndex (0,3,5),true,(178919/500000)⟩,
   ⟨areaIndex (2,3,5),true,(722407/1000000)⟩, ⟨areaIndex (1,2,4),true,(54377/200000)⟩, ⟨areaIndex (5,7,8),true,(122557/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[6, 262, 268, 274, 30, 4],⟨areaIndex (2,4,7),true,(134273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[243, 255, 268, 269, 6, 14, 8],⟨areaIndex (0,5,7),true,(208041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[243, 258, 46, 49, 10, 290, 9],⟨areaIndex (0,5,8),true,(8599/50000)⟩⟩, .regular ⟨.polynomial 19,[271, 4],⟨areaIndex (2,3,4),true,(43743/62500)⟩⟩,
   .regular ⟨.polynomial 21,[293, 1, 267],⟨areaIndex (0,3,5),true,(17899/50000)⟩⟩, .regular ⟨.polynomial 22,[3, 291, 260],⟨areaIndex (0,5,9),true,(394041/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 269, 279, 271, 227],⟨areaIndex (3,4,8),true,(100371/1000000)⟩⟩, .regular ⟨.polynomial 31,[300, 16, 2, 23, 257],⟨areaIndex (0,2,5),true,(88863/500000)⟩⟩,
   .regular ⟨.polynomial 35,[1, 270, 9],⟨areaIndex (3,4,7),true,(293409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[251, 263, 276, 277, 1, 6, 3],⟨areaIndex (0,5,7),true,(208197/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[0, 296, 265],⟨areaIndex (0,5,9),true,(394197/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(394197/1000000)⟩, ⟨areaIndex (0,5,7),true,(208197/1000000)⟩, ⟨areaIndex (3,4,7),true,(293409/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(88863/500000)⟩, ⟨areaIndex (3,4,8),true,(100371/1000000)⟩, ⟨areaIndex (0,5,9),true,(394041/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(17899/50000)⟩, ⟨areaIndex (2,3,4),true,(43743/62500)⟩, ⟨areaIndex (0,5,8),true,(8599/50000)⟩,
   ⟨areaIndex (0,5,7),true,(208041/1000000)⟩, ⟨areaIndex (2,4,7),true,(134273/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(394197/1000000)⟩, ⟨areaIndex (0,8,9),true,(310887/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(151959/500000)⟩, ⟨areaIndex (1,2,7),true,(58959/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(66989/250000)⟩, ⟨areaIndex (2,3,4),true,(43743/62500)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(134273/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(74961/500000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (3,4,5),false,(277593/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(293409/1000000)⟩, ⟨areaIndex (3,4,8),true,(100371/1000000)⟩]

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
  have hsub : exported.all (state20.contains) = true := by decide +kernel
  intro e he
  exact hb21 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmpmpmpStage0
