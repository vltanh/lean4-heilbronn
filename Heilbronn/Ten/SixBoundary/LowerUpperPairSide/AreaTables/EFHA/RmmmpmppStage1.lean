module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmmmpmpp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((19181/125000),(60757/250000)), ((51597/200000),(445897/1000000)), ((619009/1000000),(169487/200000)), ((501337/1000000),(756767/1000000)), ((51597/200000),(445897/1000000)), ((129439/250000),(799967/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((455443/1000000),(90219/125000)), ((296883/500000),(814213/1000000)), ((84527/500000),(352897/1000000)), ((38327/100000),(316837/500000)), ((52487/62500),(1)), ((31133/200000),(26057/50000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (0,3,7) true, Bracket.fact (0,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) false,
   Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) true, Bracket.fact (1,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false, Bracket.fact (4,8,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (3,5,8) true, Bracket.fact (5,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(489565182843/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(1778547023/3125000000)⟩, ⟨areaIndex (2,3,7),false,(86797835241/200000000000)⟩,
   ⟨areaIndex (2,3,4),false,(5110953511/7812500000)⟩, ⟨areaIndex (1,5,9),false,(145606763281/200000000000)⟩, ⟨areaIndex (1,4,5),false,(445897/1000000)⟩,
   ⟨areaIndex (0,5,9),false,(646519/1000000)⟩, ⟨areaIndex (0,4,9),false,(169196009451/200000000000)⟩, ⟨areaIndex (0,4,5),false,(288280882543/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(646519/1000000)⟩, ⟨areaIndex (0,3,4),false,(151360371267/200000000000)⟩, ⟨areaIndex (0,1,4),false,(445897/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(139717106157/500000000000)⟩, ⟨areaIndex (2,3,5),true,(100768392947/200000000000)⟩, ⟨areaIndex (2,3,4),true,(176935428153/500000000000)⟩,
   ⟨areaIndex (1,8,9),true,(3308899633/20000000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(78779/200000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(510434817157/1000000000000)⟩, ⟨areaIndex (1,3,4),true,(554103/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(21639/125000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,4),true,(8301094677/15625000000)⟩, ⟨areaIndex (0,2,3),true,(368794422001/1000000000000)⟩, ⟨areaIndex (0,1,9),true,(129436355561/1000000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (489565182843/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (1778547023/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,7) true false
      [((1),[9]), ((-1),[2, 9]), ((-1),[3, 8]), ((1),[2, 3])] (86797835241/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (5110953511/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (145606763281/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (445897/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (646519/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (169196009451/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (288280882543/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (646519/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (151360371267/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (445897/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (139717106157/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (100768392947/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (176935428153/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false true
      [((1),[10, 13]), ((-1),[1, 13]), ((-1),[11, 12]), ((1),[1, 11])] (3308899633/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (78779/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (510434817157/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (554103/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (21639/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (8301094677/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (368794422001/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (129436355561/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,5,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (3,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,2,5,7,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,3,7,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,1,2,3,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 4 3 5 7 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 8 4 5 7 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 4 2 5 8 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 3 5 0 4 7 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 5 1 4 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 5 2 4 7 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 4 9 0 3 5 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 5 7 0 3 4 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 5 8 0 3 4 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 5 9 0 4 7 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 7 8 0 2 3 4

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 7 8 0 3 4 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,1,2,4)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,3,4,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,4,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,5,8,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,4,5,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,4,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,5,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (2,5,8,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,4,5,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (4,5,7,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (4,7,8,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def terms34 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((15203816/15874625),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((15203816/15874625),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-1),[(0,4,9),(0,1,4)]), ((105741/100000),[(0,4,9)]), ((-105741/100000),[(1,4,9)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 0 1 2 9 4 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms39 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms40 : SignedPoly := [((-1),[(0,4,7),(0,1,4)]), ((1023/1000),[(0,4,7)]), ((-1023/1000),[(1,4,7)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms41 : SignedPoly := [((1),[(2,5,7),(2,5,9)]), ((1023/1000),[(2,5,7)]), ((-1023/1000),[(5,7,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation45 : Relation := .fan (0,1,4) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (0,3,5) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (1,4,9) 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (2,4,9) 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (2,5,9) 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (3,4,8) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (4,5,9) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (4,8,9) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨0,1,2,3,8⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨0,4,7,8,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨8,0,2,5,9⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 4 8 0 1 2 3

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 4 9 2 3 5 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (0,1,2,3)

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (0,4,7,9)

def clause67 : Clause := [(relation67.index facts true).getD []]

def terms68 : SignedPoly := [((1),[(2,5,9),(2,5,7)]), ((1023/1000),[(2,5,9)]), ((-1023/1000),[(2,7,9)])]

def clause68 : Clause := [(terms68.index facts).getD []]

theorem clause68_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause68).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms68 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 7) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms68,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms69 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause69 : Clause := [(terms69.index facts).getD []]

theorem clause69_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause69).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms69 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms69,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation70 : Relation := .fan (0,5,7) 8

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .fan (2,4,5) 8

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .fan (2,5,7) 8

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨8,0,3,4,7⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨9,2,3,5,7⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 0 3 4 5 8 9

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 2 4 3 5 7 9

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .six 3 7 2 4 5 9

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 5 8 2 3 7 9

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .affine (2,3,4,7)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (3,4,7,8)

def clause85 : Clause := [(relation85.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   clause34_holds S hbox hs,
   clause35_holds S hbox hs,
   clause36_holds S hbox hs,
   clause37_holds S hbox hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   clause68_holds S hs,
   clause69_holds S hs,
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 44, 21],⟨areaIndex (0,3,7),false,(192401/500000)⟩⟩, .regular ⟨.polynomial 1,[32, 31, 13],⟨areaIndex (1,5,9),true,(87861/250000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 23, 21],⟨areaIndex (4,5,7),false,(151783/500000)⟩⟩, .regular ⟨.polynomial 3,[52, 23, 50, 29, 6],⟨areaIndex (0,3,9),true,(37771/250000)⟩⟩,
   .regular ⟨.polynomial 4,[51, 23, 50, 25, 4],⟨areaIndex (0,3,7),true,(36967/200000)⟩⟩, .regular ⟨.polynomial 5,[40, 24, 39, 26, 5],⟨areaIndex (1,3,7),true,(12639/62500)⟩⟩,
   .regular ⟨.polynomial 6,[34, 23, 32, 25, 8],⟨areaIndex (3,5,9),true,(127897/1000000)⟩⟩, .regular ⟨.polynomial 7,[55, 40, 50, 44, 18],⟨areaIndex (2,4,8),true,(146911/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[55, 22, 52, 28, 15],⟨areaIndex (3,4,7),true,(106963/1000000)⟩⟩, .regular ⟨.polynomial 9,[46, 0, 44, 34, 12],⟨areaIndex (1,4,7),true,(53537/500000)⟩⟩,
   .regular ⟨.polynomial 10,[54, 29, 51, 1, 9],⟨areaIndex (4,5,7),true,(72491/500000)⟩⟩, .regular ⟨.polynomial 11,[30, 53, 28, 56, 4, 55, 21],⟨areaIndex (5,7,9),true,(7193/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(7193/50000)⟩, ⟨areaIndex (4,5,7),true,(72491/500000)⟩, ⟨areaIndex (1,4,7),true,(53537/500000)⟩,
   ⟨areaIndex (3,4,7),true,(106963/1000000)⟩, ⟨areaIndex (2,4,8),true,(146911/1000000)⟩, ⟨areaIndex (3,5,9),true,(127897/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(12639/62500)⟩, ⟨areaIndex (0,3,7),true,(36967/200000)⟩, ⟨areaIndex (0,3,9),true,(37771/250000)⟩,
   ⟨areaIndex (4,5,7),false,(151783/500000)⟩, ⟨areaIndex (1,5,9),true,(87861/250000)⟩, ⟨areaIndex (0,3,7),false,(192401/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[0, 55, 26, 52, 27, 51, 9],⟨areaIndex (0,8,9),true,(79019/500000)⟩⟩, .regular ⟨.polynomial 13,[36, 45, 25, 50, 35, 46, 18],⟨areaIndex (2,8,9),true,(3529/20000)⟩⟩,
   .regular ⟨.polynomial 14,[58, 7, 28, 60, 56, 33, 14],⟨areaIndex (0,7,9),true,(257723/1000000)⟩⟩, .regular ⟨.polynomial 15,[5, 8, 29, 49, 47, 34, 15],⟨areaIndex (1,7,9),true,(199763/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[41, 9, 30, 44, 40, 35, 16],⟨areaIndex (2,7,9),true,(10813/62500)⟩⟩, .regular ⟨.polynomial 17,[63, 31, 36, 59, 58, 37, 16],⟨areaIndex (4,5,9),true,(151293/500000)⟩⟩,
   .regular ⟨.polynomial 18,[38, 59, 60, 37, 14, 7, 28],⟨areaIndex (5,7,9),true,(148511/1000000)⟩⟩, .regular ⟨.polynomial 19,[66, 31, 39, 59, 15, 35, 26],⟨areaIndex (3,5,8),true,(33/320)⟩⟩,
   .regular ⟨.polynomial 20,[64, 32, 59, 2, 63, 1, 26],⟨areaIndex (4,7,8),true,(52511/500000)⟩⟩, .regular ⟨.polynomial 21,[70, 0, 50, 60, 69, 39, 31],⟨areaIndex (2,7,8),true,(39987/250000)⟩⟩,
   .regular ⟨.polynomial 22,[42, 61, 64, 40, 18, 1, 32],⟨areaIndex (7,8,9),true,(29419/250000)⟩⟩, .regular ⟨.polynomial 23,[77, 34, 71],⟨areaIndex (1,2,4),true,(178373/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(178373/1000000)⟩, ⟨areaIndex (7,8,9),true,(29419/250000)⟩, ⟨areaIndex (2,7,8),true,(39987/250000)⟩,
   ⟨areaIndex (4,7,8),true,(52511/500000)⟩, ⟨areaIndex (3,5,8),true,(33/320)⟩, ⟨areaIndex (5,7,9),true,(148511/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(151293/500000)⟩, ⟨areaIndex (2,7,9),true,(10813/62500)⟩, ⟨areaIndex (1,7,9),true,(199763/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(257723/1000000)⟩, ⟨areaIndex (2,8,9),true,(3529/20000)⟩, ⟨areaIndex (0,8,9),true,(79019/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[34, 19, 15],⟨areaIndex (0,4,7),false,(116251/250000)⟩⟩, .regular ⟨.polynomial 25,[68, 64, 4],⟨areaIndex (0,4,7),true,(145511/500000)⟩⟩,
   .regular ⟨.polynomial 26,[66, 13, 38],⟨areaIndex (0,5,9),true,(172019/500000)⟩⟩, .regular ⟨.polynomial 27,[19, 50, 43],⟨areaIndex (2,4,5),true,(332911/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[53, 11, 42],⟨areaIndex (2,4,9),true,(11219/31250)⟩⟩, .regular ⟨.polynomial 29,[52, 7, 42],⟨areaIndex (2,5,7),true,(86487/250000)⟩⟩,
   .regular ⟨.polynomial 30,[53, 16, 42],⟨areaIndex (2,5,9),true,(7249/20000)⟩⟩, .regular ⟨.polynomial 31,[22, 50, 20],⟨areaIndex (3,4,5),true,(68989/200000)⟩⟩,
   .regular ⟨.polynomial 32,[21, 46, 13],⟨areaIndex (4,5,9),true,(386493/1000000)⟩⟩, .regular ⟨.polynomial 33,[12, 47, 10],⟨areaIndex (4,8,9),true,(157849/500000)⟩⟩,
   .regular ⟨.polynomial 34,[81],⟨areaIndex (0,1,3),false,(153/500)⟩⟩, .regular ⟨.polynomial 35,[88],⟨areaIndex (1,3,4),false,(721/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (4,8,9),true,(157849/500000)⟩,
   ⟨areaIndex (4,5,9),true,(386493/1000000)⟩, ⟨areaIndex (3,4,5),true,(68989/200000)⟩, ⟨areaIndex (2,5,9),true,(7249/20000)⟩,
   ⟨areaIndex (2,5,7),true,(86487/250000)⟩, ⟨areaIndex (2,4,9),true,(11219/31250)⟩, ⟨areaIndex (2,4,5),true,(332911/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(172019/500000)⟩, ⟨areaIndex (0,4,7),true,(145511/500000)⟩, ⟨areaIndex (0,4,7),false,(116251/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[7],⟨areaIndex (2,4,5),false,(37421/62500)⟩⟩, .regular ⟨.polynomial 37,[4],⟨areaIndex (2,5,9),false,(571251/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[7],⟨areaIndex (4,5,9),false,(297647/500000)⟩⟩, .support 38 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (105741/100000)⟩ [81, 50] ⟨areaIndex (1,4,9),true,(100337/250000)⟩,
   .support 39 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [36, 5] ⟨areaIndex (1,3,9),true,(105891/1000000)⟩, .support 40 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [15, 52] ⟨areaIndex (1,4,7),true,(164173/1000000)⟩,
   .support 41 ⟨areaIndex (2,5,7), areaIndex (2,5,9), areaIndex (5,7,9), (1023/1000)⟩ [12, 4] ⟨areaIndex (5,7,9),true,(152767/1000000)⟩, .regular ⟨.polynomial 42,[11],⟨areaIndex (2,3,5),false,(131011/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[55, 77, 87, 95, 92, 20],⟨areaIndex (2,4,8),true,(148009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, true⟩,[55, 36, 19, 40, 10, 9],⟨areaIndex (1,3,7),false,(96273/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,4,5, false⟩,[56, 37, 20, 41, 91, 14],⟨areaIndex (4,5,7),true,(14579/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[22, 26, 86, 90, 94, 42],⟨areaIndex (0,3,8),true,(35153/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(35153/200000)⟩, ⟨areaIndex (4,5,7),true,(14579/100000)⟩, ⟨areaIndex (1,3,7),false,(96273/250000)⟩,
   ⟨areaIndex (2,4,8),true,(148009/1000000)⟩, ⟨areaIndex (2,3,5),false,(131011/200000)⟩, ⟨areaIndex (5,7,9),true,(152767/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(164173/1000000)⟩, ⟨areaIndex (1,3,9),true,(105891/1000000)⟩, ⟨areaIndex (1,4,9),true,(100337/250000)⟩,
   ⟨areaIndex (4,5,9),false,(297647/500000)⟩, ⟨areaIndex (2,5,9),false,(571251/1000000)⟩, ⟨areaIndex (2,4,5),false,(37421/62500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[23, 27, 87, 91, 98, 8, 32],⟨areaIndex (1,8,9),true,(197883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,5, false⟩,[56, 63, 34, 23, 57, 55],⟨areaIndex (0,5,7),false,(466311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,3,4, false⟩,[57, 64, 35, 24, 97, 70],⟨areaIndex (3,4,7),true,(21657/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[1, 64, 90, 91, 47, 44, 68],⟨areaIndex (3,8,9),true,(111543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[57, 68, 83, 85, 88, 23, 21],⟨areaIndex (2,8,9),true,(204679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,7, false⟩,[57, 65, 4, 84, 47, 72, 70],⟨areaIndex (3,7,8),true,(13369/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[10, 34, 77, 81, 26, 22],⟨areaIndex (4,5,8),true,(50691/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[18, 0, 78, 10, 109, 108, 107],⟨areaIndex (0,1,8),true,(12189/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[57, 70, 39, 81, 19, 18],⟨areaIndex (2,5,7),false,(62051/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[19, 69, 4, 80, 19],⟨areaIndex (2,8,9),false,(385251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[58, 11, 77, 7, 68, 103],⟨areaIndex (0,4,7),false,(425073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,5, false⟩,[59, 12, 78, 8, 68, 67],⟨areaIndex (0,5,7),false,(217733/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(217733/500000)⟩, ⟨areaIndex (0,4,7),false,(425073/1000000)⟩, ⟨areaIndex (2,8,9),false,(385251/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(62051/125000)⟩, ⟨areaIndex (0,1,8),true,(12189/100000)⟩, ⟨areaIndex (4,5,8),true,(50691/500000)⟩,
   ⟨areaIndex (3,7,8),true,(13369/125000)⟩, ⟨areaIndex (2,8,9),true,(204679/1000000)⟩, ⟨areaIndex (3,8,9),true,(111543/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(21657/200000)⟩, ⟨areaIndex (0,5,7),false,(466311/1000000)⟩, ⟨areaIndex (1,8,9),true,(197883/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[60, 13, 79, 9, 56, 102, 33],⟨areaIndex (0,7,9),true,(296897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[61, 14, 80, 10, 20, 21, 59],⟨areaIndex (1,7,9),true,(21633/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[62, 15, 81, 11, 88, 33, 31],⟨areaIndex (2,7,9),true,(20313/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,8,9, false⟩,[63, 16, 82, 12, 11, 29, 75],⟨areaIndex (7,8,9),true,(70413/500000)⟩⟩,
   .regular ⟨.polynomial 43,[103, 10],⟨areaIndex (0,3,4),true,(353401/500000)⟩⟩, .regular ⟨.polynomial 44,[104, 1],⟨areaIndex (0,4,9),true,(185169/250000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 109, 99],⟨areaIndex (0,1,4),true,(30789/100000)⟩⟩, .regular ⟨.polynomial 0,[77, 41, 16],⟨areaIndex (0,3,7),false,(71499/200000)⟩⟩,
   .regular ⟨.polynomial 46,[20, 108, 48],⟨areaIndex (0,3,5),true,(37189/100000)⟩⟩, .regular ⟨.polynomial 47,[27, 7, 83],⟨areaIndex (1,4,9),true,(473503/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[95, 7, 84],⟨areaIndex (2,4,9),true,(38913/100000)⟩⟩, .regular ⟨.polynomial 49,[94, 18, 83],⟨areaIndex (2,5,9),true,(390679/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(390679/1000000)⟩, ⟨areaIndex (2,4,9),true,(38913/100000)⟩, ⟨areaIndex (1,4,9),true,(473503/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(37189/100000)⟩, ⟨areaIndex (0,3,7),false,(71499/200000)⟩, ⟨areaIndex (0,1,4),true,(30789/100000)⟩,
   ⟨areaIndex (0,4,9),true,(185169/250000)⟩, ⟨areaIndex (0,3,4),true,(353401/500000)⟩, ⟨areaIndex (7,8,9),true,(70413/500000)⟩,
   ⟨areaIndex (2,7,9),true,(20313/100000)⟩, ⟨areaIndex (1,7,9),true,(21633/100000)⟩, ⟨areaIndex (0,7,9),true,(296897/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 50,[21, 18, 51],⟨areaIndex (3,4,8),true,(320259/1000000)⟩⟩, .regular ⟨.polynomial 51,[26, 87, 30],⟨areaIndex (4,5,9),true,(391557/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[53, 88, 10],⟨areaIndex (4,8,9),true,(10589/31250)⟩⟩, .regular ⟨.polynomial 53,[129, 10, 8, 124, 40],⟨areaIndex (0,2,4),true,(146471/250000)⟩⟩,
   .regular ⟨.polynomial 54,[130, 7, 128, 125, 41],⟨areaIndex (0,2,5),true,(225109/1000000)⟩⟩, .regular ⟨.polynomial 55,[131, 29, 21, 126, 42],⟨areaIndex (0,2,8),true,(200321/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[121, 17, 12, 117, 19],⟨areaIndex (0,8,9),true,(113503/500000)⟩⟩, .regular ⟨.polynomial 57,[133, 114, 12, 117, 44],⟨areaIndex (1,2,4),true,(130989/500000)⟩⟩,
   .regular ⟨.polynomial 58,[134, 114, 132, 118, 45],⟨areaIndex (1,2,5),true,(45849/250000)⟩⟩, .regular ⟨.polynomial 59,[0, 107, 117, 109, 43],⟨areaIndex (1,2,3),true,(55941/500000)⟩⟩,
   .regular ⟨.polynomial 3,[131, 102, 17, 108, 85],⟨areaIndex (0,3,9),true,(19113/125000)⟩⟩, .regular ⟨.polynomial 60,[117, 100, 42, 102, 37],⟨areaIndex (3,5,9),true,(148843/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(148843/1000000)⟩, ⟨areaIndex (0,3,9),true,(19113/125000)⟩, ⟨areaIndex (1,2,3),true,(55941/500000)⟩,
   ⟨areaIndex (1,2,5),true,(45849/250000)⟩, ⟨areaIndex (1,2,4),true,(130989/500000)⟩, ⟨areaIndex (0,8,9),true,(113503/500000)⟩,
   ⟨areaIndex (0,2,8),true,(200321/1000000)⟩, ⟨areaIndex (0,2,5),true,(225109/1000000)⟩, ⟨areaIndex (0,2,4),true,(146471/250000)⟩,
   ⟨areaIndex (4,8,9),true,(10589/31250)⟩, ⟨areaIndex (4,5,9),true,(391557/1000000)⟩, ⟨areaIndex (3,4,8),true,(320259/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 7,[8, 117, 127, 4, 95],⟨areaIndex (2,4,8),true,(176837/1000000)⟩⟩, .regular ⟨.polynomial 61,[9, 105, 20, 14, 92],⟨areaIndex (2,3,4),true,(194759/500000)⟩⟩,
   .regular ⟨.polynomial 8,[21, 100, 60, 106, 93],⟨areaIndex (3,4,7),true,(27423/250000)⟩⟩, .regular ⟨.polynomial 10,[61, 106, 128, 0, 19],⟨areaIndex (4,5,7),true,(80657/500000)⟩⟩,
   .regular ⟨.polynomial 62,[10, 100, 9, 111, 30],⟨areaIndex (0,5,8),true,(103157/1000000)⟩⟩, .regular ⟨.polynomial 63,[4, 101, 112, 14, 31],⟨areaIndex (4,5,8),true,(62243/500000)⟩⟩,
   .regular ⟨.polynomial 11,[109, 24, 107, 135, 6, 64, 100],⟨areaIndex (5,7,9),true,(159683/1000000)⟩⟩, .regular ⟨.polynomial 13,[114, 21, 103, 11, 19, 124, 96],⟨areaIndex (2,8,9),true,(234881/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[66, 8, 106, 23, 26, 111, 92],⟨areaIndex (0,7,9),true,(299827/1000000)⟩⟩, .regular ⟨.polynomial 64,[147, 20, 11, 136, 142, 126, 58],⟨areaIndex (2,4,8),true,(243421/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[25, 108, 113, 28, 135, 114, 55],⟨areaIndex (0,3,7),true,(217397/1000000)⟩⟩, .regular ⟨.polynomial 65,[123, 109, 114, 24, 65, 115, 56],⟨areaIndex (2,3,7),true,(3871/20000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(3871/20000)⟩, ⟨areaIndex (0,3,7),true,(217397/1000000)⟩, ⟨areaIndex (2,4,8),true,(243421/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(299827/1000000)⟩, ⟨areaIndex (2,8,9),true,(234881/1000000)⟩, ⟨areaIndex (5,7,9),true,(159683/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(62243/500000)⟩, ⟨areaIndex (0,5,8),true,(103157/1000000)⟩, ⟨areaIndex (4,5,7),true,(80657/500000)⟩,
   ⟨areaIndex (3,4,7),true,(27423/250000)⟩, ⟨areaIndex (2,3,4),true,(194759/500000)⟩, ⟨areaIndex (2,4,8),true,(176837/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 19,[31, 108, 116, 7, 13, 6, 103],⟨areaIndex (3,5,8),true,(111539/1000000)⟩⟩, .regular ⟨.polynomial 20,[71, 109, 136, 23, 140, 6, 103],⟨areaIndex (4,7,8),true,(121157/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[147, 0, 12, 137, 22, 44, 108],⟨areaIndex (2,7,8),true,(23713/125000)⟩⟩, .regular ⟨.polynomial 66,[153, 64, 148],⟨areaIndex (1,2,3),true,(77897/500000)⟩⟩,
   .regular ⟨.polynomial 25,[143, 139, 2],⟨areaIndex (0,4,7),true,(307157/1000000)⟩⟩, .regular ⟨.polynomial 67,[0, 108, 115],⟨areaIndex (0,7,9),false,(6966/15625)⟩⟩,
   .regular ⟨.polynomial 26,[13, 23, 114],⟨areaIndex (0,5,9),true,(423163/1000000)⟩⟩, .regular ⟨.polynomial 27,[9, 126, 13],⟨areaIndex (2,4,5),true,(460907/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[127, 5, 117],⟨areaIndex (2,5,7),true,(46963/125000)⟩⟩, .regular ⟨.polynomial 30,[128, 13, 117],⟨areaIndex (2,5,9),true,(420881/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[19, 125, 18],⟨areaIndex (3,4,5),true,(182003/500000)⟩⟩, .regular ⟨.polynomial 32,[19, 121, 16],⟨areaIndex (4,5,9),true,(413997/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(413997/1000000)⟩, ⟨areaIndex (3,4,5),true,(182003/500000)⟩, ⟨areaIndex (2,5,9),true,(420881/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(46963/125000)⟩, ⟨areaIndex (2,4,5),true,(460907/1000000)⟩, ⟨areaIndex (0,5,9),true,(423163/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(6966/15625)⟩, ⟨areaIndex (0,4,7),true,(307157/1000000)⟩, ⟨areaIndex (1,2,3),true,(77897/500000)⟩,
   ⟨areaIndex (2,7,8),true,(23713/125000)⟩, ⟨areaIndex (4,7,8),true,(121157/1000000)⟩, ⟨areaIndex (3,5,8),true,(111539/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 33,[10, 122, 44],⟨areaIndex (4,8,9),true,(354983/1000000)⟩⟩, .regular ⟨.polynomial 34,[44],⟨areaIndex (0,1,3),false,(146599/500000)⟩⟩,
   .regular ⟨.polynomial 36,[6],⟨areaIndex (2,4,9),false,(496837/1000000)⟩⟩, .regular ⟨.polynomial 36,[40],⟨areaIndex (2,4,5),false,(284307/500000)⟩⟩,
   .regular ⟨.polynomial 37,[4],⟨areaIndex (2,5,9),false,(543747/1000000)⟩⟩, .regular ⟨.polynomial 37,[7],⟨areaIndex (4,5,9),false,(536863/1000000)⟩⟩,
   .support 68 ⟨areaIndex (2,5,9), areaIndex (2,5,7), areaIndex (2,7,9), (1023/1000)⟩ [8, 57] ⟨areaIndex (2,7,9),true,(216649/1000000)⟩, .support 41 ⟨areaIndex (2,5,7), areaIndex (2,5,9), areaIndex (5,7,9), (1023/1000)⟩ [10, 2] ⟨areaIndex (5,7,9),true,(176009/1000000)⟩,
   .regular ⟨.polynomial 42,[9],⟨areaIndex (2,3,5),false,(317997/500000)⟩⟩, .regular ⟨.polynomial 69,[13],⟨areaIndex (2,3,4),false,(539093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[59, 20, 157, 161, 53, 23],⟨areaIndex (0,3,8),true,(202201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[60, 21, 158, 162, 53, 26],⟨areaIndex (0,8,9),true,(227647/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(227647/1000000)⟩, ⟨areaIndex (0,3,8),true,(202201/1000000)⟩, ⟨areaIndex (2,3,4),false,(539093/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(317997/500000)⟩, ⟨areaIndex (5,7,9),true,(176009/1000000)⟩, ⟨areaIndex (2,7,9),true,(216649/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(536863/1000000)⟩, ⟨areaIndex (2,5,9),false,(543747/1000000)⟩, ⟨areaIndex (2,4,5),false,(284307/500000)⟩,
   ⟨areaIndex (2,4,9),false,(496837/1000000)⟩, ⟨areaIndex (0,1,3),false,(146599/500000)⟩, ⟨areaIndex (4,8,9),true,(354983/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,3,4, false⟩,[127, 134, 27, 19, 55, 140],⟨areaIndex (3,4,7),true,(55733/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[61, 134, 160, 32, 170, 149, 25],⟨areaIndex (2,3,8),true,(297243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[62, 135, 161, 33, 39, 38, 139],⟨areaIndex (3,8,9),true,(117719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,7, false⟩,[129, 135, 3, 34, 28, 142, 140],⟨areaIndex (3,7,8),true,(55447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[7, 27, 147, 2, 20, 17],⟨areaIndex (4,5,8),true,(6703/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[8, 28, 148, 3, 14, 145, 11],⟨areaIndex (4,8,9),false,(21887/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, false⟩,[14, 1, 149, 32, 55, 20],⟨areaIndex (2,8,9),true,(243821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[15, 2, 150, 33, 9, 127],⟨areaIndex (3,4,8),false,(429719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,9, true⟩,[17, 142, 13, 153, 17],⟨areaIndex (2,7,9),false,(310837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, false⟩,[18, 143, 14, 154, 25, 21],⟨areaIndex (4,5,7),true,(20471/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[17, 142, 3, 153, 53, 27],⟨areaIndex (0,5,8),true,(110877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[18, 143, 4, 154, 19, 60],⟨areaIndex (2,4,8),false,(307553/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(307553/1000000)⟩, ⟨areaIndex (0,5,8),true,(110877/1000000)⟩, ⟨areaIndex (4,5,7),true,(20471/125000)⟩,
   ⟨areaIndex (2,7,9),false,(310837/1000000)⟩, ⟨areaIndex (3,4,8),false,(429719/1000000)⟩, ⟨areaIndex (2,8,9),true,(243821/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(21887/50000)⟩, ⟨areaIndex (4,5,8),true,(6703/50000)⟩, ⟨areaIndex (3,7,8),true,(55447/500000)⟩,
   ⟨areaIndex (3,8,9),true,(117719/1000000)⟩, ⟨areaIndex (2,3,8),true,(297243/1000000)⟩, ⟨areaIndex (3,4,7),true,(55733/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[19, 144, 5, 155, 19],⟨areaIndex (2,8,9),false,(357747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[20, 145, 6, 156, 29, 25],⟨areaIndex (4,5,8),true,(149639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,5,7, true⟩,[21, 146, 7, 157, 29, 18],⟨areaIndex (5,7,8),true,(47181/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[135, 5, 154, 14, 161, 64, 29],⟨areaIndex (2,7,9),true,(223907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,8,9, false⟩,[136, 6, 155, 15, 13, 27, 148],⟨areaIndex (7,8,9),true,(37759/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[9, 39, 13, 16, 72, 18],⟨areaIndex (0,3,7),true,(234847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,4, false⟩,[24, 22, 152, 8, 183, 145],⟨areaIndex (0,4,7),false,(40597/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,8, true⟩,[25, 23, 153, 9, 5, 13],⟨areaIndex (4,7,8),false,(96239/500000)⟩⟩,
   .regular ⟨.polynomial 43,[179, 16],⟨areaIndex (0,3,4),true,(88843/125000)⟩⟩, .regular ⟨.polynomial 44,[180, 4],⟨areaIndex (0,4,9),true,(375443/500000)⟩⟩,
   .regular ⟨.polynomial 70,[11, 181, 7],⟨areaIndex (0,5,7),true,(298239/1000000)⟩⟩, .regular ⟨.polynomial 71,[49, 166, 9],⟨areaIndex (2,4,5),true,(24303/50000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(24303/50000)⟩, ⟨areaIndex (0,5,7),true,(298239/1000000)⟩, ⟨areaIndex (0,4,9),true,(375443/500000)⟩,
   ⟨areaIndex (0,3,4),true,(88843/125000)⟩, ⟨areaIndex (4,7,8),false,(96239/500000)⟩, ⟨areaIndex (0,4,7),false,(40597/100000)⟩,
   ⟨areaIndex (0,3,7),true,(234847/1000000)⟩, ⟨areaIndex (7,8,9),true,(37759/250000)⟩, ⟨areaIndex (2,7,9),true,(223907/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(47181/500000)⟩, ⟨areaIndex (4,5,8),true,(149639/1000000)⟩, ⟨areaIndex (2,8,9),false,(357747/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 48,[169, 8, 158],⟨areaIndex (2,4,9),true,(409907/1000000)⟩⟩, .regular ⟨.polynomial 72,[168, 46, 10],⟨areaIndex (2,5,7),true,(188533/500000)⟩⟩,
   .regular ⟨.polynomial 49,[169, 19, 158],⟨areaIndex (2,5,9),true,(429821/1000000)⟩⟩, .regular ⟨.polynomial 50,[26, 23, 49],⟨areaIndex (3,4,8),true,(343517/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[18, 162, 32],⟨areaIndex (4,5,9),true,(432777/1000000)⟩⟩, .regular ⟨.polynomial 52,[51, 163, 12],⟨areaIndex (4,8,9),true,(365193/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[9, 189, 12, 193, 11],⟨areaIndex (0,3,8),true,(27077/125000)⟩⟩, .regular ⟨.polynomial 3,[200, 171, 10, 177, 33],⟨areaIndex (0,3,9),true,(186233/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[11, 28, 1, 31, 24],⟨areaIndex (0,3,7),true,(59901/250000)⟩⟩, .regular ⟨.polynomial 75,[7, 165, 176, 37, 40],⟨areaIndex (5,7,8),true,(18919/200000)⟩⟩,
   .regular ⟨.polynomial 76,[1, 168, 53, 171, 52],⟨areaIndex (3,4,7),true,(22811/200000)⟩⟩, .regular ⟨.polynomial 77,[54, 39, 12, 169, 53],⟨areaIndex (4,5,7),true,(183477/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(183477/1000000)⟩, ⟨areaIndex (3,4,7),true,(22811/200000)⟩, ⟨areaIndex (5,7,8),true,(18919/200000)⟩,
   ⟨areaIndex (0,3,7),true,(59901/250000)⟩, ⟨areaIndex (0,3,9),true,(186233/1000000)⟩, ⟨areaIndex (0,3,8),true,(27077/125000)⟩,
   ⟨areaIndex (4,8,9),true,(365193/1000000)⟩, ⟨areaIndex (4,5,9),true,(432777/1000000)⟩, ⟨areaIndex (3,4,8),true,(343517/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(429821/1000000)⟩, ⟨areaIndex (2,5,7),true,(188533/500000)⟩, ⟨areaIndex (2,4,9),true,(409907/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 78,[199, 32, 195, 8, 16],⟨areaIndex (0,3,8),true,(109779/500000)⟩⟩, .regular ⟨.polynomial 63,[63, 169, 180, 7, 24],⟨areaIndex (4,5,8),true,(31643/200000)⟩⟩,
   .regular ⟨.polynomial 79,[184, 42, 11, 175, 29],⟨areaIndex (3,5,9),true,(181259/1000000)⟩⟩, .regular ⟨.polynomial 80,[1, 7, 171, 18, 10, 2, 33],⟨areaIndex (0,3,5),true,(435381/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[179, 15, 177, 16, 1, 185, 42],⟨areaIndex (5,7,9),true,(92917/500000)⟩⟩, .regular ⟨.polynomial 82,[17, 178, 14, 6, 16, 180, 47],⟨areaIndex (2,3,7),true,(246521/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[216, 14, 62, 205, 211, 195, 30],⟨areaIndex (0,1,3),true,(262503/1000000)⟩⟩, .regular ⟨.polynomial 64,[217, 15, 63, 206, 212, 196, 53],⟨areaIndex (2,4,8),true,(55071/200000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 178, 183, 22, 21, 184, 50],⟨areaIndex (0,3,7),true,(128579/500000)⟩⟩, .regular ⟨.polynomial 83,[3, 177, 182, 188, 191, 11, 36],⟨areaIndex (3,5,8),true,(32471/250000)⟩⟩,
   .regular ⟨.polynomial 20,[65, 178, 205, 17, 209, 5, 172],⟨areaIndex (4,7,8),true,(133169/1000000)⟩⟩, .regular ⟨.polynomial 25,[210, 206, 0],⟨areaIndex (0,4,7),true,(319169/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(319169/1000000)⟩, ⟨areaIndex (4,7,8),true,(133169/1000000)⟩, ⟨areaIndex (3,5,8),true,(32471/250000)⟩,
   ⟨areaIndex (0,3,7),true,(128579/500000)⟩, ⟨areaIndex (2,4,8),true,(55071/200000)⟩, ⟨areaIndex (0,1,3),true,(262503/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(246521/1000000)⟩, ⟨areaIndex (5,7,9),true,(92917/500000)⟩, ⟨areaIndex (0,3,5),true,(435381/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(181259/1000000)⟩, ⟨areaIndex (4,5,8),true,(31643/200000)⟩, ⟨areaIndex (0,3,8),true,(109779/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 84,[6, 193, 13],⟨areaIndex (2,3,4),true,(56697/125000)⟩⟩, .regular ⟨.polynomial 27,[5, 192, 11],⟨areaIndex (2,4,5),true,(52657/100000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 189, 14],⟨areaIndex (3,4,5),true,(97633/250000)⟩⟩, .regular ⟨.polynomial 85,[16, 47, 4],⟨areaIndex (3,4,8),true,(179059/500000)⟩⟩,
   .regular ⟨.polynomial 34,[9],⟨areaIndex (0,3,4),false,(737497/1000000)⟩⟩, .regular ⟨.polynomial 42,[2],⟨areaIndex (2,3,5),false,(152367/250000)⟩⟩,
   .regular ⟨.polynomial 69,[5],⟨areaIndex (2,4,5),false,(68303/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,4, false⟩,[2, 20, 7, 10, 2],⟨areaIndex (0,4,7),false,(91571/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[0, 9, 215, 219, 225, 7, 14],⟨areaIndex (2,3,8),true,(343547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[3, 11, 200, 0, 3],⟨areaIndex (2,3,8),false,(48323/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[4, 12, 201, 1, 8, 7],⟨areaIndex (4,5,8),true,(171809/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(171809/1000000)⟩, ⟨areaIndex (2,3,8),false,(48323/125000)⟩, ⟨areaIndex (2,3,8),true,(343547/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(91571/250000)⟩, ⟨areaIndex (2,4,5),false,(68303/125000)⟩, ⟨areaIndex (2,3,5),false,(152367/250000)⟩,
   ⟨areaIndex (0,3,4),false,(737497/1000000)⟩, ⟨areaIndex (3,4,8),true,(179059/500000)⟩, ⟨areaIndex (3,4,5),true,(97633/250000)⟩,
   ⟨areaIndex (2,4,5),true,(52657/100000)⟩, ⟨areaIndex (2,3,4),true,(56697/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def zeroTest : BaryTest := ⟨(2,4,5), 8,3,8, true⟩

def zeroInputs : List Endpoint := [⟨areaIndex (2,4,5),false,(68303/125000)⟩, ⟨areaIndex (4,5,8),true,(171809/1000000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(55071/200000)⟩, ⟨areaIndex (2,3,8),false,(48323/125000)⟩, ⟨areaIndex (3,4,8),true,(179059/500000)⟩,
   ⟨areaIndex (3,5,8),true,(32471/250000)⟩]

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hsub : zeroInputs.all (state14.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb15 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-57639131/136606000000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmppStage1
