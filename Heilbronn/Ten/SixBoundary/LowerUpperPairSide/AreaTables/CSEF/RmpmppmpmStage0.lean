module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmpmppmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmppmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(33361/50000)), ((105659/1000000),(147501/500000)), ((206633/500000),(881867/1000000)), ((606037/1000000),(907/1000)), ((105659/1000000),(147501/500000)), ((24549/40000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((35631/100000),(107493/125000)), ((119811/1000000),(618927/1000000)), ((68421/250000),(93181/125000)), ((345877/1000000),(216919/250000)), ((308151/500000),(1)), ((119813/1000000),(46781/62500))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,7,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(76696447357/125000000000)⟩, ⟨areaIndex (2,4,9),false,(51061038067/62500000000)⟩, ⟨areaIndex (2,3,5),false,(480783131/500000000)⟩,
   ⟨areaIndex (2,3,4),false,(865733549/1000000000)⟩, ⟨areaIndex (1,4,9),false,(894341/1000000)⟩, ⟨areaIndex (1,4,5),false,(147501/500000)⟩,
   ⟨areaIndex (1,3,9),false,(704013608767/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩,
   ⟨areaIndex (0,3,4),false,(414407423533/500000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(43933703463/50000000000)⟩,
   ⟨areaIndex (0,1,4),false,(147501/500000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,5),true,(105659/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(38216064039/62500000000)⟩, ⟨areaIndex (1,3,4),true,(352499/500000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(10401222873/50000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (76696447357/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (51061038067/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (480783131/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (865733549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (147501/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (440094394341/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (414407423533/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (43933703463/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (147501/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (38216064039/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (352499/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (10401222873/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (2,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,4,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,3,4,7,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,4,7,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,1,7,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,2,7,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,0,1,4,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨7,1,3,4,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,1,2,4,7⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 4 7 2 3 5 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 8 1 2 3 4

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,2,7,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (1,4,5,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,4,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,4,8,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,7,8,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (3,4,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def terms23 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms26 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,1,9) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,3,5) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,3,8) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,4,9) 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (2,8,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (3,4,7) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (4,7,9) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 1 5 0 2 4 9

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 1 7 2 3 4 5

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 1 9 2 4 7 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 2 7 0 1 4 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,1,4,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,4,7,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,3,5,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,3,5) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (1,4,9) 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 7 9 0 1 4 5

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (1,5,7,9)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (1,5,9) 7

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 8 9 0 2 4 5

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,4,8,9)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (1,3,7,9)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (3,5,8,9)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨2,1,3,5,8⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨9,0,1,3,5⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (1,7,8,9)

def clause61 : Clause := [(relation61.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 36, 16],⟨areaIndex (1,4,7),false,(522341/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 34, 31],⟨areaIndex (3,4,7),false,(339867/500000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 32, 28],⟨areaIndex (4,7,9),false,(630977/1000000)⟩⟩, .regular ⟨.polynomial 3,[57, 40, 56, 41, 15],⟨areaIndex (1,5,9),true,(39839/125000)⟩⟩,
   .regular ⟨.polynomial 4,[45, 40, 43, 41, 10],⟨areaIndex (1,4,7),true,(184807/1000000)⟩⟩, .regular ⟨.polynomial 5,[61, 40, 57, 49, 16],⟨areaIndex (1,2,4),true,(69753/500000)⟩⟩,
   .regular ⟨.polynomial 6,[35, 32, 34, 33, 6],⟨areaIndex (2,4,7),true,(59643/500000)⟩⟩, .regular ⟨.polynomial 7,[42, 30, 39, 32, 9],⟨areaIndex (3,4,8),true,(18821/200000)⟩⟩,
   .regular ⟨.polynomial 8,[63, 26, 56, 45, 16],⟨areaIndex (1,4,5),true,(53409/500000)⟩⟩, .regular ⟨.polynomial 9,[61, 27, 57, 37, 17],⟨areaIndex (2,4,5),true,(69633/500000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 25, 47, 27, 7],⟨areaIndex (1,4,8),true,(129527/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 26, 39, 28, 8],⟨areaIndex (2,4,8),true,(11987/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(11987/100000)⟩, ⟨areaIndex (1,4,8),true,(129527/1000000)⟩, ⟨areaIndex (2,4,5),true,(69633/500000)⟩,
   ⟨areaIndex (1,4,5),true,(53409/500000)⟩, ⟨areaIndex (3,4,8),true,(18821/200000)⟩, ⟨areaIndex (2,4,7),true,(59643/500000)⟩,
   ⟨areaIndex (1,2,4),true,(69753/500000)⟩, ⟨areaIndex (1,4,7),true,(184807/1000000)⟩, ⟨areaIndex (1,5,9),true,(39839/125000)⟩,
   ⟨areaIndex (4,7,9),false,(630977/1000000)⟩, ⟨areaIndex (3,4,7),false,(339867/500000)⟩, ⟨areaIndex (1,4,7),false,(522341/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[66, 30, 60, 8, 17],⟨areaIndex (0,5,9),true,(188429/1000000)⟩⟩, .regular ⟨.polynomial 13,[52, 29, 49, 37, 12],⟨areaIndex (3,7,9),true,(24837/250000)⟩⟩,
   .regular ⟨.polynomial 14,[56, 30, 50, 42, 18],⟨areaIndex (2,7,9),true,(101179/1000000)⟩⟩, .regular ⟨.polynomial 15,[49, 32, 38, 8, 47, 35, 13],⟨areaIndex (2,5,8),true,(37361/250000)⟩⟩,
   .regular ⟨.polynomial 16,[60, 33, 57, 43, 10, 38, 19],⟨areaIndex (1,7,8),true,(12069/100000)⟩⟩, .regular ⟨.polynomial 17,[68, 62, 2],⟨areaIndex (0,2,9),true,(287179/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[23, 22, 36],⟨areaIndex (1,5,9),false,(910343/1000000)⟩⟩, .regular ⟨.polynomial 19,[12, 20, 4],⟨areaIndex (4,7,9),false,(18641/31250)⟩⟩,
   .regular ⟨.polynomial 20,[8, 21, 35],⟨areaIndex (2,8,9),false,(604107/1000000)⟩⟩, .regular ⟨.polynomial 21,[48, 6, 34],⟨areaIndex (2,8,9),true,(287179/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 44, 39],⟨areaIndex (3,4,7),true,(56021/200000)⟩⟩, .regular ⟨.polynomial 23,[67],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(56021/200000)⟩, ⟨areaIndex (2,8,9),true,(287179/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(604107/1000000)⟩, ⟨areaIndex (4,7,9),false,(18641/31250)⟩, ⟨areaIndex (1,5,9),false,(910343/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(287179/1000000)⟩, ⟨areaIndex (1,7,8),true,(12069/100000)⟩, ⟨areaIndex (2,5,8),true,(37361/250000)⟩,
   ⟨areaIndex (2,7,9),true,(101179/1000000)⟩, ⟨areaIndex (3,7,9),true,(24837/250000)⟩, ⟨areaIndex (0,5,9),true,(188429/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[49],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 25,[60],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 25,[16],⟨areaIndex (2,3,4),false,(430367/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[37, 12, 72, 78, 76, 59, 48],⟨areaIndex (3,7,8),true,(4717/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[38, 13, 73, 79, 74, 12, 42],⟨areaIndex (5,7,8),true,(100563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[38, 21, 76, 78, 74, 15, 45],⟨areaIndex (7,8,9),true,(114583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[36, 16, 66, 69, 84, 80, 17],⟨areaIndex (0,5,7),true,(2034/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[4, 8, 24, 64, 4],⟨areaIndex (3,4,7),false,(10132/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[5, 24, 20, 64, 8, 72, 23],⟨areaIndex (1,5,8),true,(195921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[6, 25, 21, 65, 6],⟨areaIndex (2,3,8),false,(646759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[9, 57, 18, 66, 9],⟨areaIndex (2,5,8),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[10, 58, 19, 67, 70, 60],⟨areaIndex (3,4,8),true,(99767/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(99767/1000000)⟩, ⟨areaIndex (2,5,8),false,(107/200)⟩, ⟨areaIndex (2,3,8),false,(646759/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(195921/1000000)⟩, ⟨areaIndex (3,4,7),false,(10132/15625)⟩, ⟨areaIndex (0,5,7),true,(2034/15625)⟩,
   ⟨areaIndex (7,8,9),true,(114583/1000000)⟩, ⟨areaIndex (5,7,8),true,(100563/1000000)⟩, ⟨areaIndex (3,7,8),true,(4717/40000)⟩,
   ⟨areaIndex (2,3,4),false,(430367/500000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[2, 8, 63, 69, 12, 76, 3],⟨areaIndex (1,5,7),true,(13541/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[3, 9, 64, 70, 71, 21],⟨areaIndex (2,5,7),true,(60641/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,1, false⟩,[39, 53, 16, 26, 94, 93, 91],⟨areaIndex (0,1,8),true,(6237/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[40, 54, 17, 27, 81, 43],⟨areaIndex (1,8,9),false,(650727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[19, 10, 25, 67, 96, 1, 93],⟨areaIndex (0,1,7),true,(126949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[20, 11, 26, 68, 35, 30, 78],⟨areaIndex (1,4,7),true,(109159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[21, 12, 27, 69, 30, 70],⟨areaIndex (2,4,7),true,(25383/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[11, 60, 15, 7, 93, 91, 12],⟨areaIndex (0,5,8),true,(25079/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[12, 61, 16, 8, 78, 34, 6],⟨areaIndex (2,5,8),true,(206691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[25, 15, 60, 62, 100, 4, 98],⟨areaIndex (0,1,8),true,(136003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[26, 16, 61, 63, 3, 74],⟨areaIndex (2,4,8),true,(25597/200000)⟩⟩, .regular ⟨.polynomial 26,[30, 64],⟨areaIndex (1,4,9),true,(36027/50000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(36027/50000)⟩, ⟨areaIndex (2,4,8),true,(25597/200000)⟩, ⟨areaIndex (0,1,8),true,(136003/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(206691/1000000)⟩, ⟨areaIndex (0,5,8),true,(25079/200000)⟩, ⟨areaIndex (2,4,7),true,(25383/200000)⟩,
   ⟨areaIndex (1,4,7),true,(109159/500000)⟩, ⟨areaIndex (0,1,7),true,(126949/1000000)⟩, ⟨areaIndex (1,8,9),false,(650727/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(6237/50000)⟩, ⟨areaIndex (2,5,7),true,(60641/500000)⟩, ⟨areaIndex (1,5,7),true,(13541/50000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[75, 19],⟨areaIndex (2,3,5),true,(700413/1000000)⟩⟩, .regular ⟨.polynomial 28,[8, 94, 85],⟨areaIndex (0,1,9),true,(312949/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[99, 6, 73],⟨areaIndex (0,3,5),true,(62279/200000)⟩⟩, .regular ⟨.polynomial 0,[55, 9, 87],⟨areaIndex (4,7,9),false,(583023/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[85, 79, 24],⟨areaIndex (2,3,8),true,(12157/40000)⟩⟩, .regular ⟨.polynomial 31,[54, 6, 68],⟨areaIndex (2,8,9),false,(74499/125000)⟩⟩,
   .regular ⟨.polynomial 32,[81, 39, 24],⟨areaIndex (2,8,9),true,(154381/500000)⟩⟩, .regular ⟨.polynomial 33,[19, 27, 72],⟨areaIndex (3,4,7),true,(77673/250000)⟩⟩,
   .regular ⟨.polynomial 34,[73, 71, 26],⟨areaIndex (4,7,9),true,(300583/1000000)⟩⟩, .regular ⟨.polynomial 3,[111, 9, 7, 48, 38],⟨areaIndex (0,1,4),true,(11033/100000)⟩⟩,
   .regular ⟨.polynomial 35,[102, 48, 34, 93, 33],⟨areaIndex (1,2,4),true,(128159/500000)⟩⟩, .regular ⟨.polynomial 6,[12, 44, 87, 86, 5],⟨areaIndex (2,4,7),true,(6501/50000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(6501/50000)⟩, ⟨areaIndex (1,2,4),true,(128159/500000)⟩, ⟨areaIndex (0,1,4),true,(11033/100000)⟩,
   ⟨areaIndex (4,7,9),true,(300583/1000000)⟩, ⟨areaIndex (3,4,7),true,(77673/250000)⟩, ⟨areaIndex (2,8,9),true,(154381/500000)⟩,
   ⟨areaIndex (2,8,9),false,(74499/125000)⟩, ⟨areaIndex (2,3,8),true,(12157/40000)⟩, ⟨areaIndex (4,7,9),false,(583023/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(62279/200000)⟩, ⟨areaIndex (0,1,9),true,(312949/1000000)⟩, ⟨areaIndex (2,3,5),true,(700413/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 7,[95, 83, 7, 85, 35],⟨areaIndex (3,4,8),true,(102323/1000000)⟩⟩, .regular ⟨.polynomial 8,[3, 79, 109, 13, 69],⟨areaIndex (1,4,5),true,(111103/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[114, 81, 110, 15, 36],⟨areaIndex (0,4,8),true,(2553/25000)⟩⟩, .regular ⟨.polynomial 9,[115, 81, 111, 91, 37],⟨areaIndex (0,4,9),true,(40059/100000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 82, 2, 92, 68],⟨areaIndex (2,4,5),true,(5193/31250)⟩⟩, .regular ⟨.polynomial 37,[69, 39, 6, 83, 93],⟨areaIndex (1,4,5),false,(291291/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[24, 81, 18, 83, 14],⟨areaIndex (1,4,8),true,(468/3125)⟩⟩, .regular ⟨.polynomial 11,[7, 82, 95, 84, 15],⟨areaIndex (2,4,8),true,(65721/500000)⟩⟩,
   .regular ⟨.polynomial 38,[122, 19, 17, 44, 75],⟨areaIndex (0,2,5),true,(76763/500000)⟩⟩, .regular ⟨.polynomial 13,[108, 12, 105, 13, 68],⟨areaIndex (3,7,9),true,(54417/500000)⟩⟩,
   .regular ⟨.polynomial 39,[17, 84, 15, 93, 35],⟨areaIndex (3,8,9),true,(13313/125000)⟩⟩, .regular ⟨.polynomial 14,[113, 14, 107, 99, 75],⟨areaIndex (2,7,9),true,(103423/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(103423/1000000)⟩, ⟨areaIndex (3,8,9),true,(13313/125000)⟩, ⟨areaIndex (3,7,9),true,(54417/500000)⟩,
   ⟨areaIndex (0,2,5),true,(76763/500000)⟩, ⟨areaIndex (2,4,8),true,(65721/500000)⟩, ⟨areaIndex (1,4,8),true,(468/3125)⟩,
   ⟨areaIndex (1,4,5),false,(291291/1000000)⟩, ⟨areaIndex (2,4,5),true,(5193/31250)⟩, ⟨areaIndex (0,4,9),true,(40059/100000)⟩,
   ⟨areaIndex (0,4,8),true,(2553/25000)⟩, ⟨areaIndex (1,4,5),true,(111103/1000000)⟩, ⟨areaIndex (3,4,8),true,(102323/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 40,[100, 126, 8, 48, 54, 10, 53],⟨areaIndex (0,2,4),true,(228719/1000000)⟩⟩, .regular ⟨.polynomial 41,[108, 36, 98, 116, 8, 112, 48],⟨areaIndex (1,4,7),true,(46759/200000)⟩⟩,
   .regular ⟨.polynomial 42,[91, 116, 101, 26, 6, 110, 34],⟨areaIndex (2,4,7),true,(67527/500000)⟩⟩, .regular ⟨.polynomial 43,[17, 3, 11, 118, 25, 0, 79],⟨areaIndex (0,2,7),true,(101673/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[120, 93, 117, 103, 17, 48, 49],⟨areaIndex (1,7,8),true,(28287/200000)⟩⟩, .regular ⟨.polynomial 44,[89, 27, 81],⟨areaIndex (0,4,9),false,(438197/500000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 123, 6],⟨areaIndex (0,2,9),true,(18631/62500)⟩⟩, .regular ⟨.polynomial 18,[13, 83, 97],⟨areaIndex (1,5,9),false,(113329/125000)⟩⟩,
   .regular ⟨.polynomial 45,[84, 116, 23],⟨areaIndex (1,4,7),false,(250379/500000)⟩⟩, .regular ⟨.polynomial 45,[7, 85, 117],⟨areaIndex (4,7,9),false,(283773/500000)⟩⟩,
   .regular ⟨.polynomial 46,[57, 29, 105],⟨areaIndex (2,5,8),false,(20403/40000)⟩⟩, .regular ⟨.polynomial 20,[15, 84, 98],⟨areaIndex (2,8,9),false,(118507/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(118507/200000)⟩, ⟨areaIndex (2,5,8),false,(20403/40000)⟩, ⟨areaIndex (4,7,9),false,(283773/500000)⟩,
   ⟨areaIndex (1,4,7),false,(250379/500000)⟩, ⟨areaIndex (1,5,9),false,(113329/125000)⟩, ⟨areaIndex (0,2,9),true,(18631/62500)⟩,
   ⟨areaIndex (0,4,9),false,(438197/500000)⟩, ⟨areaIndex (1,7,8),true,(28287/200000)⟩, ⟨areaIndex (0,2,7),true,(101673/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(67527/500000)⟩, ⟨areaIndex (1,4,7),true,(46759/200000)⟩, ⟨areaIndex (0,2,4),true,(228719/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 21,[111, 12, 54],⟨areaIndex (2,8,9),true,(155503/500000)⟩⟩, .regular ⟨.polynomial 22,[24, 57, 102],⟨areaIndex (3,4,7),true,(9789/31250)⟩⟩,
   .regular ⟨.polynomial 25,[21],⟨areaIndex (2,3,4),false,(26057/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[97, 15, 132, 11, 136, 34, 16],⟨areaIndex (3,7,8),true,(123243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[98, 16, 133, 12, 44, 43, 102],⟨areaIndex (5,7,8),true,(56531/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[98, 28, 26, 138, 134, 19, 32],⟨areaIndex (7,8,9),true,(118243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[3, 4, 15, 123, 3],⟨areaIndex (3,4,7),false,(60577/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[4, 30, 23, 38, 22, 40, 139],⟨areaIndex (0,5,8),true,(67427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[5, 31, 24, 39, 5],⟨areaIndex (2,3,8),false,(600059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[0, 5, 120, 126, 24, 42, 1],⟨areaIndex (0,5,7),true,(3321/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[1, 6, 121, 127, 45, 49],⟨areaIndex (2,5,7),true,(140587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[96, 110, 10, 27, 137, 99],⟨areaIndex (1,8,9),false,(638059/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(638059/1000000)⟩, ⟨areaIndex (2,5,7),true,(140587/1000000)⟩, ⟨areaIndex (0,5,7),true,(3321/20000)⟩,
   ⟨areaIndex (2,3,8),false,(600059/1000000)⟩, ⟨areaIndex (0,5,8),true,(67427/500000)⟩, ⟨areaIndex (3,4,7),false,(60577/100000)⟩,
   ⟨areaIndex (7,8,9),true,(118243/1000000)⟩, ⟨areaIndex (5,7,8),true,(56531/500000)⟩, ⟨areaIndex (3,7,8),true,(123243/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(26057/31250)⟩, ⟨areaIndex (3,4,7),true,(9789/31250)⟩, ⟨areaIndex (2,8,9),true,(155503/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[12, 6, 24, 123, 152, 50, 46],⟨areaIndex (0,1,7),true,(135027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[13, 7, 25, 124, 38, 30, 49],⟨areaIndex (1,4,7),true,(260609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[7, 115, 10, 37, 47, 146, 4],⟨areaIndex (0,5,8),true,(138867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[8, 116, 11, 38, 50, 34, 4],⟨areaIndex (2,5,8),true,(231739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[18, 10, 115, 117, 42, 3, 50],⟨areaIndex (0,1,8),true,(73789/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[19, 11, 116, 118, 26, 129],⟨areaIndex (2,4,8),true,(135851/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[25, 119],⟨areaIndex (1,4,9),true,(148257/200000)⟩⟩, .regular ⟨.polynomial 27,[130, 14],⟨areaIndex (2,3,5),true,(44557/62500)⟩⟩,
   .regular ⟨.polynomial 28,[7, 149, 140],⟨areaIndex (0,1,9),true,(321027/1000000)⟩⟩, .regular ⟨.polynomial 29,[154, 6, 128],⟨areaIndex (0,3,5),true,(324867/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[110, 8, 142],⟨areaIndex (4,7,9),false,(135183/250000)⟩⟩, .regular ⟨.polynomial 47,[82, 7, 130],⟨areaIndex (2,3,8),false,(582261/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(582261/1000000)⟩, ⟨areaIndex (4,7,9),false,(135183/250000)⟩, ⟨areaIndex (0,3,5),true,(324867/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(321027/1000000)⟩, ⟨areaIndex (2,3,5),true,(44557/62500)⟩, ⟨areaIndex (1,4,9),true,(148257/200000)⟩,
   ⟨areaIndex (2,4,8),true,(135851/1000000)⟩, ⟨areaIndex (0,1,8),true,(73789/500000)⟩, ⟨areaIndex (2,5,8),true,(231739/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(138867/1000000)⟩, ⟨areaIndex (1,4,7),true,(260609/1000000)⟩, ⟨areaIndex (0,1,7),true,(135027/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 30,[141, 135, 20],⟨areaIndex (2,3,8),true,(309243/1000000)⟩⟩, .regular ⟨.polynomial 32,[136, 37, 19],⟨areaIndex (2,8,9),true,(157333/500000)⟩⟩,
   .regular ⟨.polynomial 33,[49, 22, 127],⟨areaIndex (3,4,7),true,(159283/500000)⟩⟩, .regular ⟨.polynomial 34,[128, 126, 21],⟨areaIndex (4,7,9),true,(304243/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[166, 9, 7, 50, 32],⟨areaIndex (0,1,4),true,(115379/1000000)⟩⟩, .regular ⟨.polynomial 35,[157, 48, 89, 148, 88],⟨areaIndex (1,2,4),true,(66149/250000)⟩⟩,
   .regular ⟨.polynomial 48,[10, 141, 147, 14, 6],⟨areaIndex (2,5,7),true,(150881/1000000)⟩⟩, .regular ⟨.polynomial 7,[150, 138, 6, 140, 90],⟨areaIndex (3,4,8),true,(25717/250000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 134, 164, 13, 38],⟨areaIndex (1,4,5),true,(115393/1000000)⟩⟩, .regular ⟨.polynomial 36,[44, 136, 165, 15, 91],⟨areaIndex (0,4,8),true,(277/2500)⟩⟩,
   .regular ⟨.polynomial 9,[45, 136, 166, 146, 92],⟨areaIndex (0,4,9),true,(419459/1000000)⟩⟩, .regular ⟨.polynomial 37,[5, 137, 2, 147, 123],⟨areaIndex (2,4,5),true,(172087/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(172087/1000000)⟩, ⟨areaIndex (0,4,9),true,(419459/1000000)⟩, ⟨areaIndex (0,4,8),true,(277/2500)⟩,
   ⟨areaIndex (1,4,5),true,(115393/1000000)⟩, ⟨areaIndex (3,4,8),true,(25717/250000)⟩, ⟨areaIndex (2,5,7),true,(150881/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(66149/250000)⟩, ⟨areaIndex (0,1,4),true,(115379/1000000)⟩, ⟨areaIndex (4,7,9),true,(304243/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(159283/500000)⟩, ⟨areaIndex (2,8,9),true,(157333/500000)⟩, ⟨areaIndex (2,3,8),true,(309243/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 37,[124, 94, 6, 138, 148],⟨areaIndex (1,4,5),false,(287963/1000000)⟩⟩, .regular ⟨.polynomial 10,[23, 136, 18, 138, 14],⟨areaIndex (1,4,8),true,(86157/500000)⟩⟩,
   .regular ⟨.polynomial 11,[47, 137, 150, 139, 15],⟨areaIndex (2,4,8),true,(35647/250000)⟩⟩, .regular ⟨.polynomial 38,[177, 19, 17, 99, 130],⟨areaIndex (0,2,5),true,(4953/31250)⟩⟩,
   .regular ⟨.polynomial 13,[163, 12, 160, 13, 43],⟨areaIndex (3,7,9),true,(115667/1000000)⟩⟩, .regular ⟨.polynomial 39,[16, 139, 15, 148, 42],⟨areaIndex (3,8,9),true,(56877/500000)⟩⟩,
   .regular ⟨.polynomial 14,[168, 14, 162, 154, 130],⟨areaIndex (2,7,9),true,(25951/250000)⟩⟩, .regular ⟨.polynomial 40,[155, 181, 8, 103, 48, 10, 47],⟨areaIndex (0,2,4),true,(23821/100000)⟩⟩,
   .regular ⟨.polynomial 42,[145, 170, 155, 25, 5, 164, 32],⟨areaIndex (2,4,7),true,(142383/1000000)⟩⟩, .regular ⟨.polynomial 43,[16, 2, 10, 172, 24, 0, 133],⟨areaIndex (0,2,7),true,(108119/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[174, 147, 171, 157, 16, 42, 43],⟨areaIndex (1,7,8),true,(74429/500000)⟩⟩, .regular ⟨.polynomial 44,[143, 26, 135],⟨areaIndex (0,4,9),false,(217079/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,9),false,(217079/250000)⟩, ⟨areaIndex (1,7,8),true,(74429/500000)⟩, ⟨areaIndex (0,2,7),true,(108119/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(142383/1000000)⟩, ⟨areaIndex (0,2,4),true,(23821/100000)⟩, ⟨areaIndex (2,7,9),true,(25951/250000)⟩,
   ⟨areaIndex (3,8,9),true,(56877/500000)⟩, ⟨areaIndex (3,7,9),true,(115667/1000000)⟩, ⟨areaIndex (0,2,5),true,(4953/31250)⟩,
   ⟨areaIndex (2,4,8),true,(35647/250000)⟩, ⟨areaIndex (1,4,8),true,(86157/500000)⟩, ⟨areaIndex (1,4,5),false,(287963/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 17,[2, 177, 5],⟨areaIndex (0,2,9),true,(304923/1000000)⟩⟩, .regular ⟨.polynomial 18,[12, 137, 151],⟨areaIndex (1,5,9),false,(112913/125000)⟩⟩,
   .regular ⟨.polynomial 45,[138, 170, 22],⟨areaIndex (1,4,7),false,(248549/500000)⟩⟩, .regular ⟨.polynomial 46,[110, 26, 158],⟨areaIndex (2,5,8),false,(504757/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 137, 151],⟨areaIndex (2,8,9),false,(581389/1000000)⟩⟩, .regular ⟨.polynomial 22,[21, 49, 154],⟨areaIndex (3,4,7),true,(319111/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[18],⟨areaIndex (2,3,4),false,(827913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[149, 12, 184, 9, 188, 30, 13],⟨areaIndex (3,7,8),true,(125211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[150, 13, 185, 10, 41, 40, 154],⟨areaIndex (5,7,8),true,(29613/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[150, 25, 23, 190, 186, 16, 29],⟨areaIndex (7,8,9),true,(119733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[3, 4, 13, 175, 3],⟨areaIndex (3,4,7),false,(59253/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[4, 27, 20, 34, 19, 37, 191],⟨areaIndex (0,5,8),true,(141071/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(141071/1000000)⟩, ⟨areaIndex (3,4,7),false,(59253/100000)⟩, ⟨areaIndex (7,8,9),true,(119733/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(29613/250000)⟩, ⟨areaIndex (3,7,8),true,(125211/1000000)⟩, ⟨areaIndex (2,3,4),false,(827913/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(319111/1000000)⟩, ⟨areaIndex (2,8,9),false,(581389/1000000)⟩, ⟨areaIndex (2,5,8),false,(504757/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(248549/500000)⟩, ⟨areaIndex (1,5,9),false,(112913/125000)⟩, ⟨areaIndex (0,2,9),true,(304923/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[36, 4, 171, 177, 20, 38, 0],⟨areaIndex (0,5,7),true,(87087/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[8, 3, 18, 172, 201, 44, 40],⟨areaIndex (0,1,7),true,(6961/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[9, 4, 19, 173, 32, 24, 43],⟨areaIndex (1,4,7),true,(70583/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 164, 7, 31, 41, 195, 2],⟨areaIndex (0,5,8),true,(35871/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[5, 165, 8, 32, 44, 28, 33],⟨areaIndex (2,5,8),true,(9743/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[42, 7, 164, 166, 36, 3, 44],⟨areaIndex (0,1,8),true,(4839/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[43, 8, 165, 167, 3, 47],⟨areaIndex (1,4,8),true,(3521/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[44, 9, 166, 168, 22, 179],⟨areaIndex (2,4,8),true,(17981/125000)⟩⟩,
   .regular ⟨.polynomial 26,[21, 169],⟨areaIndex (1,4,9),true,(187177/250000)⟩⟩, .regular ⟨.polynomial 27,[180, 12],⟨areaIndex (2,3,5),true,(359151/500000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 199, 190],⟨areaIndex (0,1,9),true,(16261/50000)⟩⟩, .regular ⟨.polynomial 29,[204, 7, 178],⟨areaIndex (0,3,5),true,(82371/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(82371/250000)⟩, ⟨areaIndex (0,1,9),true,(16261/50000)⟩, ⟨areaIndex (2,3,5),true,(359151/500000)⟩,
   ⟨areaIndex (1,4,9),true,(187177/250000)⟩, ⟨areaIndex (2,4,8),true,(17981/125000)⟩, ⟨areaIndex (1,4,8),true,(3521/20000)⟩,
   ⟨areaIndex (0,1,8),true,(4839/31250)⟩, ⟨areaIndex (2,5,8),true,(9743/40000)⟩, ⟨areaIndex (0,5,8),true,(35871/250000)⟩,
   ⟨areaIndex (1,4,7),true,(70583/250000)⟩, ⟨areaIndex (0,1,7),true,(6961/50000)⟩, ⟨areaIndex (0,5,7),true,(87087/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 0,[160, 9, 192],⟨areaIndex (4,7,9),false,(519009/1000000)⟩⟩, .regular ⟨.polynomial 49,[161, 6, 172],⟨areaIndex (1,8,9),false,(625291/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[133, 9, 181],⟨areaIndex (2,3,8),false,(22817/40000)⟩⟩, .regular ⟨.polynomial 30,[192, 186, 19],⟨areaIndex (2,3,8),true,(311211/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[187, 33, 18],⟨areaIndex (2,8,9),true,(316537/1000000)⟩⟩, .regular ⟨.polynomial 33,[45, 21, 178],⟨areaIndex (3,4,7),true,(321079/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[179, 177, 20],⟨areaIndex (4,7,9),true,(305733/1000000)⟩⟩, .regular ⟨.polynomial 3,[217, 10, 8, 46, 29],⟨areaIndex (0,1,4),true,(29657/250000)⟩⟩,
   .regular ⟨.polynomial 35,[208, 44, 140, 199, 139],⟨areaIndex (1,2,4),true,(133207/500000)⟩⟩, .regular ⟨.polynomial 48,[11, 192, 198, 16, 6],⟨areaIndex (2,5,7),true,(7841/50000)⟩⟩,
   .regular ⟨.polynomial 7,[201, 189, 6, 191, 141],⟨areaIndex (3,4,8),true,(10307/100000)⟩⟩, .regular ⟨.polynomial 8,[3, 185, 215, 14, 35],⟨areaIndex (1,4,5),true,(59153/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(59153/500000)⟩, ⟨areaIndex (3,4,8),true,(10307/100000)⟩, ⟨areaIndex (2,5,7),true,(7841/50000)⟩,
   ⟨areaIndex (1,2,4),true,(133207/500000)⟩, ⟨areaIndex (0,1,4),true,(29657/250000)⟩, ⟨areaIndex (4,7,9),true,(305733/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(321079/1000000)⟩, ⟨areaIndex (2,8,9),true,(316537/1000000)⟩, ⟨areaIndex (2,3,8),true,(311211/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(22817/40000)⟩, ⟨areaIndex (1,8,9),false,(625291/1000000)⟩, ⟨areaIndex (4,7,9),false,(519009/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 36,[40, 187, 216, 16, 142],⟨areaIndex (0,4,8),true,(23223/200000)⟩⟩, .regular ⟨.polynomial 9,[41, 187, 217, 197, 143],⟨areaIndex (0,4,9),true,(428113/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 188, 2, 198, 174],⟨areaIndex (2,4,5),true,(34983/200000)⟩⟩, .regular ⟨.polynomial 37,[175, 145, 6, 189, 199],⟨areaIndex (1,4,5),false,(4488/15625)⟩⟩,
   .regular ⟨.polynomial 10,[25, 187, 19, 189, 15],⟨areaIndex (1,4,8),true,(184749/1000000)⟩⟩, .regular ⟨.polynomial 11,[44, 188, 201, 190, 16],⟨areaIndex (2,4,8),true,(149869/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[228, 20, 18, 150, 181],⟨areaIndex (0,2,5),true,(160303/1000000)⟩⟩, .regular ⟨.polynomial 13,[214, 12, 211, 13, 40],⟨areaIndex (3,7,9),true,(117267/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 190, 15, 199, 40],⟨areaIndex (3,8,9),true,(5783/50000)⟩⟩, .regular ⟨.polynomial 14,[219, 14, 213, 205, 181],⟨areaIndex (2,7,9),true,(103959/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[206, 232, 8, 154, 45, 10, 44],⟨areaIndex (0,2,4),true,(7613/31250)⟩⟩, .regular ⟨.polynomial 42,[196, 221, 206, 26, 5, 215, 21],⟨areaIndex (2,4,7),true,(147477/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(147477/1000000)⟩, ⟨areaIndex (0,2,4),true,(7613/31250)⟩, ⟨areaIndex (2,7,9),true,(103959/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(5783/50000)⟩, ⟨areaIndex (3,7,9),true,(117267/1000000)⟩, ⟨areaIndex (0,2,5),true,(160303/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(149869/1000000)⟩, ⟨areaIndex (1,4,8),true,(184749/1000000)⟩, ⟨areaIndex (1,4,5),false,(4488/15625)⟩,
   ⟨areaIndex (2,4,5),true,(34983/200000)⟩, ⟨areaIndex (0,4,9),true,(428113/1000000)⟩, ⟨areaIndex (0,4,8),true,(23223/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 43,[16, 2, 10, 223, 25, 0, 184],⟨areaIndex (0,2,7),true,(1749/15625)⟩⟩, .regular ⟨.polynomial 16,[225, 198, 222, 208, 16, 41, 42],⟨areaIndex (1,7,8),true,(18853/125000)⟩⟩,
   .regular ⟨.polynomial 44,[194, 27, 186],⟨areaIndex (0,4,9),false,(864123/1000000)⟩⟩, .regular ⟨.polynomial 17,[2, 228, 5],⟨areaIndex (0,2,9),true,(61779/200000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 188, 202],⟨areaIndex (1,5,9),false,(902573/1000000)⟩⟩, .regular ⟨.polynomial 45,[189, 221, 22],⟨areaIndex (1,4,7),false,(61951/125000)⟩⟩,
   .regular ⟨.polynomial 46,[161, 26, 209],⟨areaIndex (2,5,8),false,(502789/1000000)⟩⟩, .regular ⟨.polynomial 20,[13, 188, 202],⟨areaIndex (2,8,9),false,(143527/250000)⟩⟩,
   .regular ⟨.polynomial 21,[215, 10, 46],⟨areaIndex (2,8,9),true,(79173/250000)⟩⟩, .regular ⟨.polynomial 22,[22, 49, 206],⟨areaIndex (3,4,7),true,(321281/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[19],⟨areaIndex (2,3,4),false,(165017/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[201, 13, 236, 10, 240, 31, 14],⟨areaIndex (3,7,8),true,(15737/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(15737/125000)⟩, ⟨areaIndex (2,3,4),false,(165017/200000)⟩, ⟨areaIndex (3,4,7),true,(321281/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(79173/250000)⟩, ⟨areaIndex (2,8,9),false,(143527/250000)⟩, ⟨areaIndex (2,5,8),false,(502789/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(61951/125000)⟩, ⟨areaIndex (1,5,9),false,(902573/1000000)⟩, ⟨areaIndex (0,2,9),true,(61779/200000)⟩,
   ⟨areaIndex (0,4,9),false,(864123/1000000)⟩, ⟨areaIndex (1,7,8),true,(18853/125000)⟩, ⟨areaIndex (0,2,7),true,(1749/15625)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[202, 14, 237, 11, 44, 43, 206],⟨areaIndex (5,7,8),true,(6037/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[202, 26, 24, 242, 238, 17, 30],⟨areaIndex (7,8,9),true,(12027/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[3, 4, 14, 227, 3],⟨areaIndex (3,4,7),false,(18269/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[4, 28, 21, 35, 20, 39, 243],⟨areaIndex (0,5,8),true,(72181/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[5, 29, 22, 36, 172, 236, 28],⟨areaIndex (1,5,8),true,(56989/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[38, 5, 224, 230, 22, 41, 1],⟨areaIndex (0,5,7),true,(178061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[39, 6, 225, 231, 174, 238, 1],⟨areaIndex (1,5,7),true,(150873/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[200, 214, 10, 25, 8, 230],⟨areaIndex (2,3,8),false,(281373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[12, 6, 22, 227, 256, 50, 45],⟨areaIndex (0,1,7),true,(17727/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[13, 7, 23, 228, 36, 28, 48],⟨areaIndex (1,4,7),true,(73303/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[7, 219, 10, 35, 46, 250, 4],⟨areaIndex (0,5,8),true,(9101/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[8, 220, 11, 36, 49, 32, 37],⟨areaIndex (2,5,8),true,(250037/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(250037/1000000)⟩, ⟨areaIndex (0,5,8),true,(9101/62500)⟩, ⟨areaIndex (1,4,7),true,(73303/250000)⟩,
   ⟨areaIndex (0,1,7),true,(17727/125000)⟩, ⟨areaIndex (2,3,8),false,(281373/500000)⟩, ⟨areaIndex (1,5,7),true,(150873/500000)⟩,
   ⟨areaIndex (0,5,7),true,(178061/1000000)⟩, ⟨areaIndex (1,5,8),true,(56989/250000)⟩, ⟨areaIndex (0,5,8),true,(72181/500000)⟩,
   ⟨areaIndex (3,4,7),false,(18269/31250)⟩, ⟨areaIndex (7,8,9),true,(12027/100000)⟩, ⟨areaIndex (5,7,8),true,(6037/50000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[47, 10, 219, 221, 40, 3, 49],⟨areaIndex (0,1,8),true,(159801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[48, 11, 220, 222, 3, 52],⟨areaIndex (1,4,8),true,(186699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[49, 12, 221, 223, 26, 234],⟨areaIndex (2,4,8),true,(75391/500000)⟩⟩, .regular ⟨.polynomial 26,[25, 224],⟨areaIndex (1,4,9),true,(375337/500000)⟩⟩,
   .regular ⟨.polynomial 27,[235, 15],⟨areaIndex (2,3,5),true,(72059/100000)⟩⟩, .regular ⟨.polynomial 28,[8, 254, 245],⟨areaIndex (0,1,9),true,(40977/125000)⟩⟩,
   .regular ⟨.polynomial 29,[259, 7, 233],⟨areaIndex (0,3,5),true,(10363/31250)⟩⟩, .regular ⟨.polynomial 0,[215, 9, 247],⟨areaIndex (4,7,9),false,(508129/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[216, 6, 227],⟨areaIndex (1,8,9),false,(307321/500000)⟩⟩, .regular ⟨.polynomial 30,[246, 240, 21],⟨areaIndex (2,3,8),true,(38987/125000)⟩⟩,
   .regular ⟨.polynomial 32,[241, 36, 20],⟨areaIndex (2,8,9),true,(317229/1000000)⟩⟩, .regular ⟨.polynomial 33,[48, 23, 232],⟨areaIndex (3,4,7),true,(160983/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(160983/500000)⟩, ⟨areaIndex (2,8,9),true,(317229/1000000)⟩, ⟨areaIndex (2,3,8),true,(38987/125000)⟩,
   ⟨areaIndex (1,8,9),false,(307321/500000)⟩, ⟨areaIndex (4,7,9),false,(508129/1000000)⟩, ⟨areaIndex (0,3,5),true,(10363/31250)⟩,
   ⟨areaIndex (0,1,9),true,(40977/125000)⟩, ⟨areaIndex (2,3,5),true,(72059/100000)⟩, ⟨areaIndex (1,4,9),true,(375337/500000)⟩,
   ⟨areaIndex (2,4,8),true,(75391/500000)⟩, ⟨areaIndex (1,4,8),true,(186699/1000000)⟩, ⟨areaIndex (0,1,8),true,(159801/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 34,[233, 231, 22],⟨areaIndex (4,7,9),true,(30627/100000)⟩⟩, .regular ⟨.polynomial 3,[271, 9, 7, 49, 32],⟨areaIndex (0,1,4),true,(120317/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[262, 47, 194, 253, 193],⟨areaIndex (1,2,4),true,(66821/250000)⟩⟩, .regular ⟨.polynomial 48,[10, 246, 252, 15, 19],⟨areaIndex (2,5,7),true,(80203/500000)⟩⟩,
   .regular ⟨.polynomial 7,[255, 243, 6, 245, 195],⟨areaIndex (3,4,8),true,(5157/50000)⟩⟩, .regular ⟨.polynomial 8,[3, 239, 269, 13, 38],⟨areaIndex (1,4,5),true,(119637/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[43, 241, 270, 15, 196],⟨areaIndex (0,4,8),true,(59933/500000)⟩⟩, .regular ⟨.polynomial 9,[44, 241, 271, 251, 197],⟨areaIndex (0,4,9),true,(216521/500000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 242, 2, 252, 228],⟨areaIndex (2,4,5),true,(176219/1000000)⟩⟩, .regular ⟨.polynomial 37,[229, 199, 6, 243, 253],⟨areaIndex (1,4,5),false,(286883/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[24, 241, 18, 243, 14],⟨areaIndex (1,4,8),true,(11941/62500)⟩⟩, .regular ⟨.polynomial 11,[47, 242, 255, 244, 15],⟨areaIndex (2,4,8),true,(15401/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(15401/100000)⟩, ⟨areaIndex (1,4,8),true,(11941/62500)⟩, ⟨areaIndex (1,4,5),false,(286883/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(176219/1000000)⟩, ⟨areaIndex (0,4,9),true,(216521/500000)⟩, ⟨areaIndex (0,4,8),true,(59933/500000)⟩,
   ⟨areaIndex (1,4,5),true,(119637/1000000)⟩, ⟨areaIndex (3,4,8),true,(5157/50000)⟩, ⟨areaIndex (2,5,7),true,(80203/500000)⟩,
   ⟨areaIndex (1,2,4),true,(66821/250000)⟩, ⟨areaIndex (0,1,4),true,(120317/1000000)⟩, ⟨areaIndex (4,7,9),true,(30627/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 38,[282, 19, 17, 204, 235],⟨areaIndex (0,2,5),true,(80559/500000)⟩⟩, .regular ⟨.polynomial 13,[268, 12, 265, 13, 43],⟨areaIndex (3,7,9),true,(117887/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 244, 15, 253, 43],⟨areaIndex (3,8,9),true,(7273/62500)⟩⟩, .regular ⟨.polynomial 14,[273, 14, 267, 259, 235],⟨areaIndex (2,7,9),true,(20803/200000)⟩⟩,
   .regular ⟨.polynomial 40,[260, 286, 8, 208, 48, 10, 47],⟨areaIndex (0,2,4),true,(246313/1000000)⟩⟩, .regular ⟨.polynomial 42,[250, 275, 260, 25, 5, 269, 20],⟨areaIndex (2,4,7),true,(150957/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[16, 2, 10, 277, 24, 0, 238],⟨areaIndex (0,2,7),true,(28589/250000)⟩⟩, .regular ⟨.polynomial 16,[279, 252, 276, 262, 16, 43, 44],⟨areaIndex (1,7,8),true,(30339/200000)⟩⟩,
   .regular ⟨.polynomial 50,[14, 281, 284, 272, 290, 19, 248],⟨areaIndex (5,7,9),true,(81793/500000)⟩⟩, .regular ⟨.polynomial 44,[249, 27, 241],⟨areaIndex (0,4,9),false,(861527/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 283, 6],⟨areaIndex (0,2,9),true,(311371/1000000)⟩⟩, .regular ⟨.polynomial 18,[13, 243, 257],⟨areaIndex (1,5,9),false,(56389/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,5,9),false,(56389/62500)⟩, ⟨areaIndex (0,2,9),true,(311371/1000000)⟩, ⟨areaIndex (0,4,9),false,(861527/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(81793/500000)⟩, ⟨areaIndex (1,7,8),true,(30339/200000)⟩, ⟨areaIndex (0,2,7),true,(28589/250000)⟩,
   ⟨areaIndex (2,4,7),true,(150957/1000000)⟩, ⟨areaIndex (0,2,4),true,(246313/1000000)⟩, ⟨areaIndex (2,7,9),true,(20803/200000)⟩,
   ⟨areaIndex (3,8,9),true,(7273/62500)⟩, ⟨areaIndex (3,7,9),true,(117887/1000000)⟩, ⟨areaIndex (0,2,5),true,(80559/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 45,[244, 276, 23],⟨areaIndex (1,4,7),false,(495071/1000000)⟩⟩, .regular ⟨.polynomial 51,[42, 277, 4],⟨areaIndex (1,5,9),true,(139583/250000)⟩⟩,
   .regular ⟨.polynomial 46,[217, 28, 265],⟨areaIndex (2,5,8),false,(62763/125000)⟩⟩, .regular ⟨.polynomial 20,[15, 244, 258],⟨areaIndex (2,8,9),false,(569967/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[271, 12, 50],⟨areaIndex (2,8,9),true,(63457/200000)⟩⟩, .regular ⟨.polynomial 22,[24, 53, 262],⟨areaIndex (3,4,7),true,(80509/250000)⟩⟩,
   .regular ⟨.polynomial 25,[21],⟨areaIndex (2,3,4),false,(823781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[257, 15, 292, 12, 296, 33, 16],⟨areaIndex (3,7,8),true,(126183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[258, 16, 293, 13, 45, 44, 262],⟨areaIndex (5,7,8),true,(121929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[258, 28, 26, 298, 294, 19, 32],⟨areaIndex (7,8,9),true,(120529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[3, 4, 16, 283, 3],⟨areaIndex (3,4,7),false,(36239/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[4, 30, 23, 37, 22, 40, 299],⟨areaIndex (0,5,8),true,(146139/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(146139/1000000)⟩, ⟨areaIndex (3,4,7),false,(36239/62500)⟩, ⟨areaIndex (7,8,9),true,(120529/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(121929/1000000)⟩, ⟨areaIndex (3,7,8),true,(126183/1000000)⟩, ⟨areaIndex (2,3,4),false,(823781/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(80509/250000)⟩, ⟨areaIndex (2,8,9),true,(63457/200000)⟩, ⟨areaIndex (2,8,9),false,(569967/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(62763/125000)⟩, ⟨areaIndex (1,5,9),true,(139583/250000)⟩, ⟨areaIndex (1,4,7),false,(495071/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[5, 31, 24, 38, 228, 292, 30],⟨areaIndex (1,5,8),true,(231537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[53, 5, 280, 286, 24, 42, 1],⟨areaIndex (0,5,7),true,(180149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[54, 6, 281, 287, 230, 294, 1],⟨areaIndex (1,5,7),true,(60993/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[256, 270, 10, 27, 8, 286],⟨areaIndex (2,3,8),false,(557183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[12, 6, 24, 283, 312, 51, 46],⟨areaIndex (0,1,7),true,(28701/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[13, 7, 25, 284, 38, 30, 49],⟨areaIndex (1,4,7),true,(298487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[7, 275, 10, 37, 47, 306, 4],⟨areaIndex (0,5,8),true,(73387/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[8, 276, 11, 38, 50, 34, 39],⟨areaIndex (2,5,8),true,(253697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[48, 10, 275, 277, 42, 3, 50],⟨areaIndex (0,1,8),true,(81269/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[49, 11, 276, 278, 3, 53],⟨areaIndex (1,4,8),true,(96011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,5, true⟩,[50, 12, 277, 279, 40, 7, 20],⟨areaIndex (1,5,8),true,(29231/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[51, 13, 278, 280, 29, 291],⟨areaIndex (2,4,8),true,(154647/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(154647/1000000)⟩, ⟨areaIndex (1,5,8),true,(29231/125000)⟩, ⟨areaIndex (1,4,8),true,(96011/500000)⟩,
   ⟨areaIndex (0,1,8),true,(81269/500000)⟩, ⟨areaIndex (2,5,8),true,(253697/1000000)⟩, ⟨areaIndex (0,5,8),true,(73387/500000)⟩,
   ⟨areaIndex (1,4,7),true,(298487/1000000)⟩, ⟨areaIndex (0,1,7),true,(28701/200000)⟩, ⟨areaIndex (2,3,8),false,(557183/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(60993/200000)⟩, ⟨areaIndex (0,5,7),true,(180149/1000000)⟩, ⟨areaIndex (1,5,8),true,(231537/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 26,[28, 281],⟨areaIndex (1,4,9),true,(150309/200000)⟩⟩, .regular ⟨.polynomial 27,[292, 16],⟨areaIndex (2,3,5),true,(721779/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 311, 302],⟨areaIndex (0,1,9),true,(65901/200000)⟩⟩, .regular ⟨.polynomial 29,[316, 8, 290],⟨areaIndex (0,3,5),true,(166387/500000)⟩⟩,
   .regular ⟨.polynomial 0,[272, 10, 304],⟨areaIndex (4,7,9),false,(251427/500000)⟩⟩, .regular ⟨.polynomial 49,[273, 7, 284],⟨areaIndex (1,8,9),false,(609319/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[303, 297, 22],⟨areaIndex (2,3,8),true,(312183/1000000)⟩⟩, .regular ⟨.polynomial 32,[298, 39, 21],⟨areaIndex (2,8,9),true,(39693/125000)⟩⟩,
   .regular ⟨.polynomial 33,[51, 24, 289],⟨areaIndex (3,4,7),true,(322323/1000000)⟩⟩, .regular ⟨.polynomial 34,[290, 288, 23],⟨areaIndex (4,7,9),true,(306529/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[328, 9, 7, 52, 34],⟨areaIndex (0,1,4),true,(121161/1000000)⟩⟩, .regular ⟨.polynomial 35,[319, 50, 251, 310, 250],⟨areaIndex (1,2,4),true,(53537/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(53537/200000)⟩, ⟨areaIndex (0,1,4),true,(121161/1000000)⟩, ⟨areaIndex (4,7,9),true,(306529/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(322323/1000000)⟩, ⟨areaIndex (2,8,9),true,(39693/125000)⟩, ⟨areaIndex (2,3,8),true,(312183/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(609319/1000000)⟩, ⟨areaIndex (4,7,9),false,(251427/500000)⟩, ⟨areaIndex (0,3,5),true,(166387/500000)⟩,
   ⟨areaIndex (0,1,9),true,(65901/200000)⟩, ⟨areaIndex (2,3,5),true,(721779/1000000)⟩, ⟨areaIndex (1,4,9),true,(150309/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 48,[10, 303, 309, 16, 20],⟨areaIndex (2,5,7),true,(162817/1000000)⟩⟩, .regular ⟨.polynomial 7,[312, 300, 6, 302, 252],⟨areaIndex (3,4,8),true,(103169/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 296, 326, 13, 40],⟨areaIndex (1,4,5),true,(30091/250000)⟩⟩, .regular ⟨.polynomial 36,[46, 298, 327, 15, 253],⟨areaIndex (0,4,8),true,(6093/50000)⟩⟩,
   .regular ⟨.polynomial 9,[47, 298, 328, 308, 254],⟨areaIndex (0,4,9),true,(435501/1000000)⟩⟩, .regular ⟨.polynomial 37,[5, 299, 2, 309, 285],⟨areaIndex (2,4,5),true,(44227/250000)⟩⟩,
   .regular ⟨.polynomial 37,[286, 256, 6, 300, 310],⟨areaIndex (1,4,5),false,(286721/1000000)⟩⟩, .regular ⟨.polynomial 10,[25, 298, 18, 300, 14],⟨areaIndex (1,4,8),true,(194197/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[50, 299, 312, 301, 15],⟨areaIndex (2,4,8),true,(15627/100000)⟩⟩, .regular ⟨.polynomial 38,[339, 19, 17, 261, 292],⟨areaIndex (0,2,5),true,(40389/250000)⟩⟩,
   .regular ⟨.polynomial 13,[325, 12, 322, 13, 45],⟨areaIndex (3,7,9),true,(118131/1000000)⟩⟩, .regular ⟨.polynomial 39,[16, 301, 15, 310, 44],⟨areaIndex (3,8,9),true,(58319/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(58319/500000)⟩, ⟨areaIndex (3,7,9),true,(118131/1000000)⟩, ⟨areaIndex (0,2,5),true,(40389/250000)⟩,
   ⟨areaIndex (2,4,8),true,(15627/100000)⟩, ⟨areaIndex (1,4,8),true,(194197/1000000)⟩, ⟨areaIndex (1,4,5),false,(286721/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(44227/250000)⟩, ⟨areaIndex (0,4,9),true,(435501/1000000)⟩, ⟨areaIndex (0,4,8),true,(6093/50000)⟩,
   ⟨areaIndex (1,4,5),true,(30091/250000)⟩, ⟨areaIndex (3,4,8),true,(103169/1000000)⟩, ⟨areaIndex (2,5,7),true,(162817/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 14,[330, 14, 324, 316, 292],⟨areaIndex (2,7,9),true,(52021/500000)⟩⟩, .regular ⟨.polynomial 40,[317, 343, 8, 265, 50, 10, 49],⟨areaIndex (0,2,4),true,(61937/250000)⟩⟩,
   .regular ⟨.polynomial 42,[307, 332, 317, 25, 5, 326, 20],⟨areaIndex (2,4,7),true,(152753/1000000)⟩⟩, .regular ⟨.polynomial 43,[16, 2, 10, 334, 24, 0, 295],⟨areaIndex (0,2,7),true,(5783/50000)⟩⟩,
   .regular ⟨.polynomial 16,[336, 309, 333, 319, 16, 44, 45],⟨areaIndex (1,7,8),true,(15209/100000)⟩⟩, .regular ⟨.polynomial 50,[14, 338, 341, 329, 347, 19, 305],⟨areaIndex (5,7,9),true,(163897/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[306, 27, 298],⟨areaIndex (0,4,9),false,(429919/500000)⟩⟩, .regular ⟨.polynomial 17,[3, 340, 6],⟨areaIndex (0,2,9),true,(156351/500000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 300, 314],⟨areaIndex (1,5,9),false,(451031/500000)⟩⟩, .regular ⟨.polynomial 45,[301, 333, 23],⟨areaIndex (1,4,7),false,(123703/250000)⟩⟩,
   .regular ⟨.polynomial 51,[43, 334, 4],⟨areaIndex (1,5,9),true,(280931/500000)⟩⟩, .regular ⟨.polynomial 46,[274, 28, 322],⟨areaIndex (2,5,8),false,(501817/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(501817/1000000)⟩, ⟨areaIndex (1,5,9),true,(280931/500000)⟩, ⟨areaIndex (1,4,7),false,(123703/250000)⟩,
   ⟨areaIndex (1,5,9),false,(451031/500000)⟩, ⟨areaIndex (0,2,9),true,(156351/500000)⟩, ⟨areaIndex (0,4,9),false,(429919/500000)⟩,
   ⟨areaIndex (5,7,9),true,(163897/1000000)⟩, ⟨areaIndex (1,7,8),true,(15209/100000)⟩, ⟨areaIndex (0,2,7),true,(5783/50000)⟩,
   ⟨areaIndex (2,4,7),true,(152753/1000000)⟩, ⟨areaIndex (0,2,4),true,(61937/250000)⟩, ⟨areaIndex (2,7,9),true,(52021/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 20,[15, 301, 315],⟨areaIndex (2,8,9),false,(567707/1000000)⟩⟩, .regular ⟨.polynomial 21,[328, 12, 51],⟨areaIndex (2,8,9),true,(317571/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[24, 54, 319],⟨areaIndex (3,4,7),true,(20147/62500)⟩⟩, .regular ⟨.polynomial 25,[21],⟨areaIndex (2,3,4),false,(205773/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[314, 15, 349, 12, 353, 33, 16],⟨areaIndex (3,7,8),true,(126311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[315, 16, 350, 13, 46, 45, 319],⟨areaIndex (5,7,8),true,(24519/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[315, 28, 26, 355, 351, 19, 32],⟨areaIndex (7,8,9),true,(60327/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[3, 4, 16, 340, 3],⟨areaIndex (3,4,7),false,(577339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[4, 30, 23, 37, 22, 40, 356],⟨areaIndex (0,5,8),true,(29423/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[53, 4, 336, 342, 23, 41, 0],⟨areaIndex (0,5,7),true,(181377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[54, 5, 337, 343, 286, 350, 47],⟨areaIndex (1,5,7),true,(30711/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[312, 326, 9, 26, 7, 342],⟨areaIndex (2,3,8),false,(69271/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(69271/125000)⟩, ⟨areaIndex (1,5,7),true,(30711/100000)⟩, ⟨areaIndex (0,5,7),true,(181377/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(29423/200000)⟩, ⟨areaIndex (3,4,7),false,(577339/1000000)⟩, ⟨areaIndex (7,8,9),true,(60327/500000)⟩,
   ⟨areaIndex (5,7,8),true,(24519/200000)⟩, ⟨areaIndex (3,7,8),true,(126311/1000000)⟩, ⟨areaIndex (2,3,4),false,(205773/250000)⟩,
   ⟨areaIndex (3,4,7),true,(20147/62500)⟩, ⟨areaIndex (2,8,9),true,(317571/1000000)⟩, ⟨areaIndex (2,8,9),false,(567707/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[11, 5, 23, 339, 368, 51, 45],⟨areaIndex (0,1,7),true,(144487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[12, 6, 24, 340, 37, 29, 48],⟨areaIndex (1,4,7),true,(150559/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[6, 331, 9, 36, 46, 362, 4],⟨areaIndex (0,5,8),true,(18427/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[7, 332, 10, 37, 49, 33, 38],⟨areaIndex (2,5,8),true,(255939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[47, 9, 331, 333, 41, 3, 49],⟨areaIndex (0,1,8),true,(164007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[48, 10, 332, 334, 3, 52],⟨areaIndex (1,4,8),true,(48671/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,5, true⟩,[49, 11, 333, 335, 39, 7, 19],⟨areaIndex (1,5,8),true,(118277/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[50, 12, 334, 336, 28, 347],⟨areaIndex (2,4,8),true,(78301/500000)⟩⟩,
   .regular ⟨.polynomial 26,[27, 337],⟨areaIndex (1,4,9),true,(37597/50000)⟩⟩, .regular ⟨.polynomial 27,[348, 15],⟨areaIndex (2,3,5),true,(144489/200000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 367, 358],⟨areaIndex (0,1,9),true,(330487/1000000)⟩⟩, .regular ⟨.polynomial 29,[372, 8, 346],⟨areaIndex (0,3,5),true,(41677/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(41677/125000)⟩, ⟨areaIndex (0,1,9),true,(330487/1000000)⟩, ⟨areaIndex (2,3,5),true,(144489/200000)⟩,
   ⟨areaIndex (1,4,9),true,(37597/50000)⟩, ⟨areaIndex (2,4,8),true,(78301/500000)⟩, ⟨areaIndex (1,5,8),true,(118277/500000)⟩,
   ⟨areaIndex (1,4,8),true,(48671/250000)⟩, ⟨areaIndex (0,1,8),true,(164007/1000000)⟩, ⟨areaIndex (2,5,8),true,(255939/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(18427/125000)⟩, ⟨areaIndex (1,4,7),true,(150559/500000)⟩, ⟨areaIndex (0,1,7),true,(144487/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 0,[328, 10, 360],⟨areaIndex (4,7,9),false,(500223/1000000)⟩⟩, .regular ⟨.polynomial 49,[329, 7, 340],⟨areaIndex (1,8,9),false,(606657/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[359, 353, 21],⟨areaIndex (2,3,8),true,(312311/1000000)⟩⟩, .regular ⟨.polynomial 32,[354, 38, 20],⟨areaIndex (2,8,9),true,(4964/15625)⟩⟩,
   .regular ⟨.polynomial 33,[50, 23, 345],⟨areaIndex (3,4,7),true,(4031/12500)⟩⟩, .regular ⟨.polynomial 34,[346, 344, 22],⟨areaIndex (4,7,9),true,(153327/500000)⟩⟩,
   .regular ⟨.polynomial 3,[384, 9, 7, 51, 33],⟨areaIndex (0,1,4),true,(6081/50000)⟩⟩, .regular ⟨.polynomial 35,[375, 49, 307, 366, 306],⟨areaIndex (1,2,4),true,(267897/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[10, 359, 365, 16, 20],⟨areaIndex (2,5,7),true,(164191/1000000)⟩⟩, .regular ⟨.polynomial 7,[368, 356, 6, 358, 308],⟨areaIndex (3,4,8),true,(51591/500000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 352, 382, 13, 39],⟨areaIndex (1,4,5),true,(15099/125000)⟩⟩, .regular ⟨.polynomial 36,[45, 354, 383, 15, 309],⟨areaIndex (0,4,8),true,(12289/100000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(12289/100000)⟩, ⟨areaIndex (1,4,5),true,(15099/125000)⟩, ⟨areaIndex (3,4,8),true,(51591/500000)⟩,
   ⟨areaIndex (2,5,7),true,(164191/1000000)⟩, ⟨areaIndex (1,2,4),true,(267897/1000000)⟩, ⟨areaIndex (0,1,4),true,(6081/50000)⟩,
   ⟨areaIndex (4,7,9),true,(153327/500000)⟩, ⟨areaIndex (3,4,7),true,(4031/12500)⟩, ⟨areaIndex (2,8,9),true,(4964/15625)⟩,
   ⟨areaIndex (2,3,8),true,(312311/1000000)⟩, ⟨areaIndex (1,8,9),false,(606657/1000000)⟩, ⟨areaIndex (4,7,9),false,(500223/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 9,[46, 354, 384, 364, 310],⟨areaIndex (0,4,9),true,(436809/1000000)⟩⟩, .regular ⟨.polynomial 37,[5, 355, 2, 365, 341],⟨areaIndex (2,4,5),true,(88653/500000)⟩⟩,
   .regular ⟨.polynomial 37,[342, 312, 6, 356, 366],⟨areaIndex (1,4,5),false,(71659/250000)⟩⟩, .regular ⟨.polynomial 10,[25, 354, 18, 356, 14],⟨areaIndex (1,4,8),true,(195781/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[49, 355, 368, 357, 15],⟨areaIndex (2,4,8),true,(6297/40000)⟩⟩, .regular ⟨.polynomial 38,[395, 19, 17, 317, 348],⟨areaIndex (0,2,5),true,(809/5000)⟩⟩,
   .regular ⟨.polynomial 13,[381, 12, 378, 13, 44],⟨areaIndex (3,7,9),true,(23649/200000)⟩⟩, .regular ⟨.polynomial 39,[16, 357, 15, 366, 43],⟨areaIndex (3,8,9),true,(116757/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[386, 14, 380, 372, 348],⟨areaIndex (2,7,9),true,(20811/200000)⟩⟩, .regular ⟨.polynomial 40,[373, 399, 8, 321, 49, 10, 48],⟨areaIndex (0,2,4),true,(248523/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[363, 388, 373, 25, 5, 382, 20],⟨areaIndex (2,4,7),true,(153661/1000000)⟩⟩, .regular ⟨.polynomial 43,[16, 2, 10, 390, 24, 0, 351],⟨areaIndex (0,2,7),true,(23271/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(23271/200000)⟩, ⟨areaIndex (2,4,7),true,(153661/1000000)⟩, ⟨areaIndex (0,2,4),true,(248523/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(20811/200000)⟩, ⟨areaIndex (3,8,9),true,(116757/1000000)⟩, ⟨areaIndex (3,7,9),true,(23649/200000)⟩,
   ⟨areaIndex (0,2,5),true,(809/5000)⟩, ⟨areaIndex (2,4,8),true,(6297/40000)⟩, ⟨areaIndex (1,4,8),true,(195781/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(71659/250000)⟩, ⟨areaIndex (2,4,5),true,(88653/500000)⟩, ⟨areaIndex (0,4,9),true,(436809/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 16,[392, 365, 389, 375, 16, 43, 44],⟨areaIndex (1,7,8),true,(152291/1000000)⟩⟩, .regular ⟨.polynomial 50,[14, 394, 397, 385, 403, 19, 361],⟨areaIndex (5,7,9),true,(164071/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[362, 27, 354],⟨areaIndex (0,4,9),false,(107357/125000)⟩⟩, .regular ⟨.polynomial 17,[3, 396, 6],⟨areaIndex (0,2,9),true,(31341/100000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 356, 370],⟨areaIndex (1,5,9),false,(901977/1000000)⟩⟩, .regular ⟨.polynomial 45,[357, 389, 23],⟨areaIndex (1,4,7),false,(494687/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[43, 390, 4],⟨areaIndex (1,5,9),true,(564181/1000000)⟩⟩, .regular ⟨.polynomial 46,[330, 28, 378],⟨areaIndex (2,5,8),false,(501689/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 357, 371],⟨areaIndex (2,8,9),false,(70819/125000)⟩⟩, .regular ⟨.polynomial 21,[384, 12, 50],⟨areaIndex (2,8,9),true,(317709/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[24, 53, 375],⟨areaIndex (3,4,7),true,(322493/1000000)⟩⟩, .regular ⟨.polynomial 25,[21],⟨areaIndex (2,3,4),false,(411347/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(411347/500000)⟩, ⟨areaIndex (3,4,7),true,(322493/1000000)⟩, ⟨areaIndex (2,8,9),true,(317709/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(70819/125000)⟩, ⟨areaIndex (2,5,8),false,(501689/1000000)⟩, ⟨areaIndex (1,5,9),true,(564181/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(494687/1000000)⟩, ⟨areaIndex (1,5,9),false,(901977/1000000)⟩, ⟨areaIndex (0,2,9),true,(31341/100000)⟩,
   ⟨areaIndex (0,4,9),false,(107357/125000)⟩, ⟨areaIndex (5,7,9),true,(164071/1000000)⟩, ⟨areaIndex (1,7,8),true,(152291/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[370, 15, 405, 12, 409, 33, 16],⟨areaIndex (3,7,8),true,(31593/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[371, 16, 406, 13, 46, 45, 375],⟨areaIndex (5,7,8),true,(122993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[371, 28, 26, 411, 407, 19, 32],⟨areaIndex (7,8,9),true,(30179/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[3, 4, 16, 396, 3],⟨areaIndex (3,4,7),false,(576033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[4, 30, 23, 37, 22, 40, 412],⟨areaIndex (0,5,8),true,(147633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[53, 4, 392, 398, 23, 41, 0],⟨areaIndex (0,5,7),true,(182041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[54, 5, 393, 399, 342, 406, 47],⟨areaIndex (1,5,7),true,(309149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[368, 382, 9, 26, 7, 398],⟨areaIndex (2,3,8),false,(552597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[11, 5, 23, 395, 424, 51, 45],⟨areaIndex (0,1,7),true,(5801/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[12, 6, 24, 396, 37, 29, 48],⟨areaIndex (1,4,7),true,(7561/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[6, 387, 9, 36, 46, 418, 4],⟨areaIndex (0,5,8),true,(36941/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[7, 388, 10, 37, 49, 33, 38],⟨areaIndex (2,5,8),true,(257197/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(257197/1000000)⟩, ⟨areaIndex (0,5,8),true,(36941/250000)⟩, ⟨areaIndex (1,4,7),true,(7561/25000)⟩,
   ⟨areaIndex (0,1,7),true,(5801/40000)⟩, ⟨areaIndex (2,3,8),false,(552597/1000000)⟩, ⟨areaIndex (1,5,7),true,(309149/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(182041/1000000)⟩, ⟨areaIndex (0,5,8),true,(147633/1000000)⟩, ⟨areaIndex (3,4,7),false,(576033/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(30179/250000)⟩, ⟨areaIndex (5,7,8),true,(122993/1000000)⟩, ⟨areaIndex (3,7,8),true,(31593/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[47, 9, 387, 389, 41, 3, 49],⟨areaIndex (0,1,8),true,(164803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[48, 10, 388, 390, 3, 52],⟨areaIndex (1,4,8),true,(196027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,5, true⟩,[49, 11, 389, 391, 39, 7, 19],⟨areaIndex (1,5,8),true,(59561/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[50, 12, 390, 392, 28, 403],⟨areaIndex (2,4,8),true,(78797/500000)⟩⟩,
   .regular ⟨.polynomial 26,[27, 393],⟨areaIndex (1,4,9),true,(752141/1000000)⟩⟩, .regular ⟨.polynomial 27,[404, 15],⟨areaIndex (2,3,5),true,(722843/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 423, 414],⟨areaIndex (0,1,9),true,(13241/40000)⟩⟩, .regular ⟨.polynomial 29,[428, 8, 402],⟨areaIndex (0,3,5),true,(83441/250000)⟩⟩,
   .regular ⟨.polynomial 0,[384, 10, 416],⟨areaIndex (4,7,9),false,(498901/1000000)⟩⟩, .regular ⟨.polynomial 49,[385, 7, 396],⟨areaIndex (1,8,9),false,(302657/500000)⟩⟩,
   .regular ⟨.polynomial 30,[415, 409, 21],⟨areaIndex (2,3,8),true,(78093/250000)⟩⟩, .regular ⟨.polynomial 32,[410, 38, 20],⟨areaIndex (2,8,9),true,(317771/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(317771/1000000)⟩, ⟨areaIndex (2,3,8),true,(78093/250000)⟩, ⟨areaIndex (1,8,9),false,(302657/500000)⟩,
   ⟨areaIndex (4,7,9),false,(498901/1000000)⟩, ⟨areaIndex (0,3,5),true,(83441/250000)⟩, ⟨areaIndex (0,1,9),true,(13241/40000)⟩,
   ⟨areaIndex (2,3,5),true,(722843/1000000)⟩, ⟨areaIndex (1,4,9),true,(752141/1000000)⟩, ⟨areaIndex (2,4,8),true,(78797/500000)⟩,
   ⟨areaIndex (1,5,8),true,(59561/250000)⟩, ⟨areaIndex (1,4,8),true,(196027/1000000)⟩, ⟨areaIndex (0,1,8),true,(164803/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 33,[50, 23, 401],⟨areaIndex (3,4,7),true,(161277/500000)⟩⟩, .regular ⟨.polynomial 34,[402, 400, 22],⟨areaIndex (4,7,9),true,(76679/250000)⟩⟩,
   .regular ⟨.polynomial 3,[440, 9, 7, 51, 33],⟨areaIndex (0,1,4),true,(121881/1000000)⟩⟩, .regular ⟨.polynomial 35,[431, 49, 363, 422, 362],⟨areaIndex (1,2,4),true,(13401/50000)⟩⟩,
   .regular ⟨.polynomial 48,[10, 415, 421, 16, 20],⟨areaIndex (2,5,7),true,(164937/1000000)⟩⟩, .regular ⟨.polynomial 7,[424, 412, 6, 414, 364],⟨areaIndex (3,4,8),true,(103189/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 408, 438, 13, 39],⟨areaIndex (1,4,5),true,(121037/1000000)⟩⟩, .regular ⟨.polynomial 36,[45, 410, 439, 15, 365],⟨areaIndex (0,4,8),true,(123427/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[46, 410, 440, 420, 366],⟨areaIndex (0,4,9),true,(109379/250000)⟩⟩, .regular ⟨.polynomial 37,[5, 411, 2, 421, 397],⟨areaIndex (2,4,5),true,(35507/200000)⟩⟩,
   .regular ⟨.polynomial 37,[398, 368, 6, 412, 422],⟨areaIndex (1,4,5),false,(286587/1000000)⟩⟩, .regular ⟨.polynomial 10,[25, 410, 18, 412, 14],⟨areaIndex (1,4,8),true,(24573/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(24573/125000)⟩, ⟨areaIndex (1,4,5),false,(286587/1000000)⟩, ⟨areaIndex (2,4,5),true,(35507/200000)⟩,
   ⟨areaIndex (0,4,9),true,(109379/250000)⟩, ⟨areaIndex (0,4,8),true,(123427/1000000)⟩, ⟨areaIndex (1,4,5),true,(121037/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(103189/1000000)⟩, ⟨areaIndex (2,5,7),true,(164937/1000000)⟩, ⟨areaIndex (1,2,4),true,(13401/50000)⟩,
   ⟨areaIndex (0,1,4),true,(121881/1000000)⟩, ⟨areaIndex (4,7,9),true,(76679/250000)⟩, ⟨areaIndex (3,4,7),true,(161277/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 11,[49, 411, 424, 413, 15],⟨areaIndex (2,4,8),true,(39503/250000)⟩⟩, .regular ⟨.polynomial 38,[451, 19, 17, 373, 404],⟨areaIndex (0,2,5),true,(32387/200000)⟩⟩,
   .regular ⟨.polynomial 13,[437, 12, 434, 13, 44],⟨areaIndex (3,7,9),true,(118301/1000000)⟩⟩, .regular ⟨.polynomial 39,[16, 413, 15, 422, 43],⟨areaIndex (3,8,9),true,(29203/250000)⟩⟩,
   .regular ⟨.polynomial 14,[442, 14, 436, 428, 404],⟨areaIndex (2,7,9),true,(104061/1000000)⟩⟩, .regular ⟨.polynomial 40,[429, 455, 8, 377, 49, 10, 48],⟨areaIndex (0,2,4),true,(49789/200000)⟩⟩,
   .regular ⟨.polynomial 42,[419, 444, 429, 25, 5, 438, 20],⟨areaIndex (2,4,7),true,(154123/1000000)⟩⟩, .regular ⟨.polynomial 43,[16, 2, 10, 446, 24, 0, 407],⟨areaIndex (0,2,7),true,(116723/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[448, 421, 445, 431, 16, 43, 44],⟨areaIndex (1,7,8),true,(38101/250000)⟩⟩, .regular ⟨.polynomial 50,[14, 450, 453, 441, 459, 19, 417],⟨areaIndex (5,7,9),true,(20521/125000)⟩⟩,
   .regular ⟨.polynomial 44,[418, 27, 410],⟨areaIndex (0,4,9),false,(429159/500000)⟩⟩, .regular ⟨.polynomial 17,[3, 452, 6],⟨areaIndex (0,2,9),true,(39223/125000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(39223/125000)⟩, ⟨areaIndex (0,4,9),false,(429159/500000)⟩, ⟨areaIndex (5,7,9),true,(20521/125000)⟩,
   ⟨areaIndex (1,7,8),true,(38101/250000)⟩, ⟨areaIndex (0,2,7),true,(116723/1000000)⟩, ⟨areaIndex (2,4,7),true,(154123/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(49789/200000)⟩, ⟨areaIndex (2,7,9),true,(104061/1000000)⟩, ⟨areaIndex (3,8,9),true,(29203/250000)⟩,
   ⟨areaIndex (3,7,9),true,(118301/1000000)⟩, ⟨areaIndex (0,2,5),true,(32387/200000)⟩, ⟨areaIndex (2,4,8),true,(39503/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 18,[13, 412, 426],⟨areaIndex (1,5,9),false,(112741/125000)⟩⟩, .regular ⟨.polynomial 45,[413, 445, 23],⟨areaIndex (1,4,7),false,(3957/8000)⟩⟩,
   .regular ⟨.polynomial 46,[385, 27, 433],⟨areaIndex (2,5,8),false,(125407/250000)⟩⟩, .regular ⟨.polynomial 20,[14, 412, 426],⟨areaIndex (2,8,9),false,(113193/200000)⟩⟩,
   .regular ⟨.polynomial 21,[439, 11, 49],⟨areaIndex (2,8,9),true,(317777/1000000)⟩⟩, .regular ⟨.polynomial 22,[23, 52, 430],⟨areaIndex (3,4,7),true,(322561/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[20],⟨areaIndex (2,3,4),false,(164493/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[425, 14, 460, 11, 464, 32, 15],⟨areaIndex (3,7,8),true,(63201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[426, 15, 461, 12, 45, 44, 430],⟨areaIndex (5,7,8),true,(61607/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[426, 27, 25, 466, 462, 18, 31],⟨areaIndex (7,8,9),true,(30187/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[3, 4, 15, 451, 3],⟨areaIndex (3,4,7),false,(287671/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[4, 29, 22, 36, 21, 39, 467],⟨areaIndex (0,5,8),true,(2311/15625)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(2311/15625)⟩, ⟨areaIndex (3,4,7),false,(287671/500000)⟩, ⟨areaIndex (7,8,9),true,(30187/250000)⟩,
   ⟨areaIndex (5,7,8),true,(61607/500000)⟩, ⟨areaIndex (3,7,8),true,(63201/500000)⟩, ⟨areaIndex (2,3,4),false,(164493/200000)⟩,
   ⟨areaIndex (3,4,7),true,(322561/1000000)⟩, ⟨areaIndex (2,8,9),true,(317777/1000000)⟩, ⟨areaIndex (2,8,9),false,(113193/200000)⟩,
   ⟨areaIndex (2,5,8),false,(125407/250000)⟩, ⟨areaIndex (1,4,7),false,(3957/8000)⟩, ⟨areaIndex (1,5,9),false,(112741/125000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[52, 4, 447, 453, 22, 40, 0],⟨areaIndex (0,5,7),true,(182393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[53, 5, 448, 454, 397, 461, 46],⟨areaIndex (1,5,7),true,(38797/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[423, 437, 9, 25, 7, 453],⟨areaIndex (2,3,8),false,(27589/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[11, 5, 22, 450, 479, 50, 44],⟨areaIndex (0,1,7),true,(72657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[12, 6, 23, 451, 36, 28, 47],⟨areaIndex (1,4,7),true,(151557/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[6, 442, 9, 35, 45, 473, 4],⟨areaIndex (0,5,8),true,(2959/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[7, 443, 10, 36, 48, 32, 37],⟨areaIndex (2,5,8),true,(128943/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[46, 9, 442, 444, 40, 3, 48],⟨areaIndex (0,1,8),true,(33047/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[47, 10, 443, 445, 3, 51],⟨areaIndex (1,4,8),true,(196709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[48, 11, 444, 446, 26, 457],⟨areaIndex (2,4,8),true,(79049/500000)⟩⟩,
   .regular ⟨.polynomial 26,[25, 447],⟨areaIndex (1,4,9),true,(376127/500000)⟩⟩, .regular ⟨.polynomial 27,[458, 14],⟨areaIndex (2,3,5),true,(90383/125000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(90383/125000)⟩, ⟨areaIndex (1,4,9),true,(376127/500000)⟩, ⟨areaIndex (2,4,8),true,(79049/500000)⟩,
   ⟨areaIndex (1,4,8),true,(196709/1000000)⟩, ⟨areaIndex (0,1,8),true,(33047/200000)⟩, ⟨areaIndex (2,5,8),true,(128943/500000)⟩,
   ⟨areaIndex (0,5,8),true,(2959/20000)⟩, ⟨areaIndex (1,4,7),true,(151557/500000)⟩, ⟨areaIndex (0,1,7),true,(72657/500000)⟩,
   ⟨areaIndex (2,3,8),false,(27589/50000)⟩, ⟨areaIndex (1,5,7),true,(38797/125000)⟩, ⟨areaIndex (0,5,7),true,(182393/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 28,[8, 477, 468],⟨areaIndex (0,1,9),true,(165657/500000)⟩⟩, .regular ⟨.polynomial 29,[482, 7, 456],⟨areaIndex (0,3,5),true,(6679/20000)⟩⟩,
   .regular ⟨.polynomial 0,[438, 9, 470],⟨areaIndex (4,7,9),false,(498227/1000000)⟩⟩, .regular ⟨.polynomial 49,[439, 6, 450],⟨areaIndex (1,8,9),false,(75579/125000)⟩⟩,
   .regular ⟨.polynomial 52,[14, 472, 30],⟨areaIndex (1,5,9),true,(70943/125000)⟩⟩, .regular ⟨.polynomial 30,[470, 464, 21],⟨areaIndex (2,3,8),true,(156201/500000)⟩⟩,
   .regular ⟨.polynomial 32,[465, 37, 20],⟨areaIndex (2,8,9),true,(317809/1000000)⟩⟩, .regular ⟨.polynomial 33,[49, 23, 456],⟨areaIndex (3,4,7),true,(322591/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[457, 455, 22],⟨areaIndex (4,7,9),true,(76687/250000)⟩⟩, .regular ⟨.polynomial 3,[495, 10, 8, 50, 32],⟨areaIndex (0,1,4),true,(30507/250000)⟩⟩,
   .regular ⟨.polynomial 35,[486, 48, 418, 477, 417],⟨areaIndex (1,2,4),true,(26809/100000)⟩⟩, .regular ⟨.polynomial 48,[11, 470, 476, 16, 20],⟨areaIndex (2,5,7),true,(82667/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(82667/500000)⟩, ⟨areaIndex (1,2,4),true,(26809/100000)⟩, ⟨areaIndex (0,1,4),true,(30507/250000)⟩,
   ⟨areaIndex (4,7,9),true,(76687/250000)⟩, ⟨areaIndex (3,4,7),true,(322591/1000000)⟩, ⟨areaIndex (2,8,9),true,(317809/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(156201/500000)⟩, ⟨areaIndex (1,5,9),true,(70943/125000)⟩, ⟨areaIndex (1,8,9),false,(75579/125000)⟩,
   ⟨areaIndex (4,7,9),false,(498227/1000000)⟩, ⟨areaIndex (0,3,5),true,(6679/20000)⟩, ⟨areaIndex (0,1,9),true,(165657/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 7,[479, 467, 6, 469, 419],⟨areaIndex (3,4,8),true,(12899/125000)⟩⟩, .regular ⟨.polynomial 8,[3, 463, 493, 14, 38],⟨areaIndex (1,4,5),true,(121173/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[44, 465, 494, 16, 420],⟨areaIndex (0,4,8),true,(123709/1000000)⟩⟩, .regular ⟨.polynomial 9,[45, 465, 495, 475, 421],⟨areaIndex (0,4,9),true,(4379/10000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 466, 2, 476, 452],⟨areaIndex (2,4,5),true,(88831/500000)⟩⟩, .regular ⟨.polynomial 37,[453, 423, 6, 467, 477],⟨areaIndex (1,4,5),false,(143279/500000)⟩⟩,
   .regular ⟨.polynomial 10,[25, 465, 19, 467, 15],⟨areaIndex (1,4,8),true,(49249/250000)⟩⟩, .regular ⟨.polynomial 11,[48, 466, 479, 468, 16],⟨areaIndex (2,4,8),true,(19789/125000)⟩⟩,
   .regular ⟨.polynomial 38,[506, 20, 18, 428, 459],⟨areaIndex (0,2,5),true,(20251/125000)⟩⟩, .regular ⟨.polynomial 13,[492, 12, 489, 13, 43],⟨areaIndex (3,7,9),true,(118329/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 468, 15, 477, 43],⟨areaIndex (3,8,9),true,(58419/500000)⟩⟩, .regular ⟨.polynomial 53,[497, 473, 18, 483, 459],⟨areaIndex (2,5,9),true,(469421/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(469421/1000000)⟩, ⟨areaIndex (3,8,9),true,(58419/500000)⟩, ⟨areaIndex (3,7,9),true,(118329/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(20251/125000)⟩, ⟨areaIndex (2,4,8),true,(19789/125000)⟩, ⟨areaIndex (1,4,8),true,(49249/250000)⟩,
   ⟨areaIndex (1,4,5),false,(143279/500000)⟩, ⟨areaIndex (2,4,5),true,(88831/500000)⟩, ⟨areaIndex (0,4,9),true,(4379/10000)⟩,
   ⟨areaIndex (0,4,8),true,(123709/1000000)⟩, ⟨areaIndex (1,4,5),true,(121173/1000000)⟩, ⟨areaIndex (3,4,8),true,(12899/125000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 14,[498, 15, 492, 484, 460],⟨areaIndex (2,7,9),true,(1626/15625)⟩⟩, .regular ⟨.polynomial 40,[485, 511, 9, 433, 49, 11, 48],⟨areaIndex (0,2,4),true,(9967/40000)⟩⟩,
   .regular ⟨.polynomial 42,[475, 500, 485, 27, 6, 494, 22],⟨areaIndex (2,4,7),true,(154361/1000000)⟩⟩, .regular ⟨.polynomial 43,[17, 2, 11, 502, 26, 0, 463],⟨areaIndex (0,2,7),true,(58459/500000)⟩⟩,
   .regular ⟨.polynomial 16,[504, 477, 501, 487, 17, 44, 45],⟨areaIndex (1,7,8),true,(152467/1000000)⟩⟩, .regular ⟨.polynomial 54,[3, 475, 509, 22, 8, 476, 435],⟨areaIndex (0,8,9),true,(55389/250000)⟩⟩,
   .regular ⟨.polynomial 44,[474, 29, 466],⟨areaIndex (0,4,9),false,(858029/1000000)⟩⟩, .regular ⟨.polynomial 55,[16, 1, 478],⟨areaIndex (0,4,9),true,(87653/200000)⟩⟩,
   .regular ⟨.polynomial 56,[503, 500, 10],⟨areaIndex (1,3,9),true,(304329/1000000)⟩⟩, .regular ⟨.polynomial 18,[15, 469, 483],⟨areaIndex (1,5,9),false,(901899/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[470, 502, 25],⟨areaIndex (1,4,7),false,(494593/1000000)⟩⟩, .regular ⟨.polynomial 46,[442, 29, 490],⟨areaIndex (2,5,8),false,(250799/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(250799/500000)⟩, ⟨areaIndex (1,4,7),false,(494593/1000000)⟩, ⟨areaIndex (1,5,9),false,(901899/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(304329/1000000)⟩, ⟨areaIndex (0,4,9),true,(87653/200000)⟩, ⟨areaIndex (0,4,9),false,(858029/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(55389/250000)⟩, ⟨areaIndex (1,7,8),true,(152467/1000000)⟩, ⟨areaIndex (0,2,7),true,(58459/500000)⟩,
   ⟨areaIndex (2,4,7),true,(154361/1000000)⟩, ⟨areaIndex (0,2,4),true,(9967/40000)⟩, ⟨areaIndex (2,7,9),true,(1626/15625)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 20,[16, 469, 483],⟨areaIndex (2,8,9),false,(113133/200000)⟩⟩, .regular ⟨.polynomial 21,[496, 12, 51],⟨areaIndex (2,8,9),true,(79453/250000)⟩⟩,
   .regular ⟨.polynomial 22,[25, 54, 487],⟨areaIndex (3,4,7),true,(161297/500000)⟩⟩, .regular ⟨.polynomial 57,[494, 16, 485],⟨areaIndex (3,5,9),true,(151419/500000)⟩⟩,
   .regular ⟨.polynomial 25,[23],⟨areaIndex (2,3,4),false,(411169/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[483, 16, 518, 13, 522, 35, 18],⟨areaIndex (3,7,8),true,(126417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[484, 17, 519, 14, 48, 47, 488],⟨areaIndex (5,7,8),true,(24667/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[484, 30, 28, 524, 520, 21, 34],⟨areaIndex (7,8,9),true,(30191/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[3, 5, 17, 509, 3],⟨areaIndex (3,4,7),false,(574977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[4, 32, 25, 39, 24, 43, 525],⟨areaIndex (0,5,8),true,(29609/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[55, 4, 505, 511, 25, 44, 0],⟨areaIndex (0,5,7),true,(182577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[480, 494, 9, 27, 6, 510],⟨areaIndex (2,3,8),false,(137839/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(137839/250000)⟩, ⟨areaIndex (0,5,7),true,(182577/1000000)⟩, ⟨areaIndex (0,5,8),true,(29609/200000)⟩,
   ⟨areaIndex (3,4,7),false,(574977/1000000)⟩, ⟨areaIndex (7,8,9),true,(30191/250000)⟩, ⟨areaIndex (5,7,8),true,(24667/200000)⟩,
   ⟨areaIndex (3,7,8),true,(126417/1000000)⟩, ⟨areaIndex (2,3,4),false,(411169/500000)⟩, ⟨areaIndex (3,5,9),true,(151419/500000)⟩,
   ⟨areaIndex (3,4,7),true,(161297/500000)⟩, ⟨areaIndex (2,8,9),true,(79453/250000)⟩, ⟨areaIndex (2,8,9),false,(113133/200000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[11, 4, 23, 507, 536, 52, 47],⟨areaIndex (0,1,7),true,(145469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[12, 5, 24, 508, 38, 30, 50],⟨areaIndex (1,4,7),true,(151731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[5, 499, 8, 37, 48, 530, 3],⟨areaIndex (0,5,8),true,(148049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[6, 500, 9, 38, 51, 34, 39],⟨areaIndex (2,5,8),true,(129127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[49, 8, 499, 501, 2, 53],⟨areaIndex (1,4,8),true,(197061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[50, 9, 500, 502, 26, 513],⟨areaIndex (2,4,8),true,(39589/250000)⟩⟩,
   .regular ⟨.polynomial 26,[25, 503],⟨areaIndex (1,4,9),true,(752317/1000000)⟩⟩, .regular ⟨.polynomial 27,[514, 12],⟨areaIndex (2,3,5),true,(144637/200000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 533, 524],⟨areaIndex (0,1,9),true,(331469/1000000)⟩⟩, .regular ⟨.polynomial 29,[538, 6, 512],⟨areaIndex (0,3,5),true,(334049/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[494, 8, 526],⟨areaIndex (4,7,9),false,(497879/1000000)⟩⟩, .regular ⟨.polynomial 49,[495, 6, 506],⟨areaIndex (1,8,9),false,(15107/25000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(15107/25000)⟩, ⟨areaIndex (4,7,9),false,(497879/1000000)⟩, ⟨areaIndex (0,3,5),true,(334049/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(331469/1000000)⟩, ⟨areaIndex (2,3,5),true,(144637/200000)⟩, ⟨areaIndex (1,4,9),true,(752317/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(39589/250000)⟩, ⟨areaIndex (1,4,8),true,(197061/1000000)⟩, ⟨areaIndex (2,5,8),true,(129127/500000)⟩,
   ⟨areaIndex (0,5,8),true,(148049/1000000)⟩, ⟨areaIndex (1,4,7),true,(151731/500000)⟩, ⟨areaIndex (0,1,7),true,(145469/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 30,[525, 519, 18],⟨areaIndex (2,3,8),true,(312417/1000000)⟩⟩, .regular ⟨.polynomial 32,[520, 36, 17],⟨areaIndex (2,8,9),true,(79457/250000)⟩⟩,
   .regular ⟨.polynomial 33,[49, 20, 511],⟨areaIndex (3,4,7),true,(322609/1000000)⟩⟩, .regular ⟨.polynomial 34,[512, 510, 19],⟨areaIndex (4,7,9),true,(76691/250000)⟩⟩,
   .regular ⟨.polynomial 3,[550, 9, 7, 50, 30],⟨areaIndex (0,1,4),true,(122109/1000000)⟩⟩, .regular ⟨.polynomial 35,[541, 48, 473, 532, 472],⟨areaIndex (1,2,4),true,(268129/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[542, 14, 474, 5, 473],⟨areaIndex (1,2,8),true,(87771/500000)⟩⟩, .regular ⟨.polynomial 7,[534, 522, 6, 524, 474],⟨areaIndex (3,4,8),true,(103193/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 518, 548, 13, 37],⟨areaIndex (1,4,5),true,(121247/1000000)⟩⟩, .regular ⟨.polynomial 36,[43, 520, 549, 15, 475],⟨areaIndex (0,4,8),true,(123857/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 520, 1, 530, 506],⟨areaIndex (2,4,5),true,(44433/250000)⟩⟩, .regular ⟨.polynomial 10,[21, 518, 16, 520, 12],⟨areaIndex (1,4,8),true,(197211/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(197211/1000000)⟩, ⟨areaIndex (2,4,5),true,(44433/250000)⟩, ⟨areaIndex (0,4,8),true,(123857/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(121247/1000000)⟩, ⟨areaIndex (3,4,8),true,(103193/1000000)⟩, ⟨areaIndex (1,2,8),true,(87771/500000)⟩,
   ⟨areaIndex (1,2,4),true,(268129/1000000)⟩, ⟨areaIndex (0,1,4),true,(122109/1000000)⟩, ⟨areaIndex (4,7,9),true,(76691/250000)⟩,
   ⟨areaIndex (3,4,7),true,(322609/1000000)⟩, ⟨areaIndex (2,8,9),true,(79457/250000)⟩, ⟨areaIndex (2,3,8),true,(312417/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 11,[45, 519, 532, 521, 13],⟨areaIndex (2,4,8),true,(158467/1000000)⟩⟩, .regular ⟨.polynomial 38,[559, 17, 15, 481, 512],⟨areaIndex (0,2,5),true,(2532/15625)⟩⟩,
   .regular ⟨.polynomial 59,[0, 524, 554, 50, 480],⟨areaIndex (0,5,9),true,(18151/62500)⟩⟩, .regular ⟨.polynomial 13,[546, 11, 543, 12, 40],⟨areaIndex (3,7,9),true,(118343/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 522, 14, 531, 40],⟨areaIndex (3,8,9),true,(29213/250000)⟩⟩, .regular ⟨.polynomial 60,[20, 37, 2, 44, 43],⟨areaIndex (0,3,9),true,(41859/200000)⟩⟩,
   .regular ⟨.polynomial 14,[552, 14, 546, 538, 514],⟨areaIndex (2,7,9),true,(52033/500000)⟩⟩, .regular ⟨.polynomial 42,[528, 553, 538, 24, 6, 547, 19],⟨areaIndex (2,4,7),true,(38621/250000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 1, 48, 555, 23, 0, 516],⟨areaIndex (0,2,7),true,(58519/500000)⟩⟩, .regular ⟨.polynomial 16,[557, 530, 554, 540, 15, 39, 40],⟨areaIndex (1,7,8),true,(152501/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[553, 550, 6],⟨areaIndex (1,3,9),true,(304343/1000000)⟩⟩, .regular ⟨.polynomial 45,[519, 551, 19],⟨areaIndex (1,4,7),false,(494577/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(494577/1000000)⟩, ⟨areaIndex (1,3,9),true,(304343/1000000)⟩, ⟨areaIndex (1,7,8),true,(152501/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(58519/500000)⟩, ⟨areaIndex (2,4,7),true,(38621/250000)⟩, ⟨areaIndex (2,7,9),true,(52033/500000)⟩,
   ⟨areaIndex (0,3,9),true,(41859/200000)⟩, ⟨areaIndex (3,8,9),true,(29213/250000)⟩, ⟨areaIndex (3,7,9),true,(118343/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(18151/62500)⟩, ⟨areaIndex (0,2,5),true,(2532/15625)⟩, ⟨areaIndex (2,4,8),true,(158467/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 61,[2, 552, 40],⟨areaIndex (1,8,9),true,(73253/200000)⟩⟩, .regular ⟨.polynomial 20,[12, 518, 532],⟨areaIndex (2,8,9),false,(56551/100000)⟩⟩,
   .regular ⟨.polynomial 22,[18, 44, 535],⟨areaIndex (3,4,7),true,(32261/100000)⟩⟩, .regular ⟨.polynomial 57,[542, 10, 533],⟨areaIndex (3,5,9),true,(75713/250000)⟩⟩,
   .regular ⟨.polynomial 24,[32],⟨areaIndex (3,4,5),false,(55363/200000)⟩⟩, .regular ⟨.polynomial 25,[18],⟨areaIndex (2,3,4),false,(205567/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[532, 11, 567, 9, 571, 29, 13],⟨areaIndex (3,7,8),true,(5057/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[532, 23, 21, 572, 568, 15, 27],⟨areaIndex (7,8,9),true,(120773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[528, 539, 7, 20, 528],⟨areaIndex (1,4,8),false,(108769/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[3, 25, 20, 32, 19, 35, 573],⟨areaIndex (0,5,8),true,(3703/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[46, 3, 553, 559, 20, 36, 0],⟨areaIndex (0,5,7),true,(7307/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[9, 3, 16, 554, 29, 23, 40],⟨areaIndex (1,4,7),true,(60729/200000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(60729/200000)⟩, ⟨areaIndex (0,5,7),true,(7307/40000)⟩, ⟨areaIndex (0,5,8),true,(3703/25000)⟩,
   ⟨areaIndex (1,4,8),false,(108769/250000)⟩, ⟨areaIndex (7,8,9),true,(120773/1000000)⟩, ⟨areaIndex (3,7,8),true,(5057/40000)⟩,
   ⟨areaIndex (2,3,4),false,(205567/250000)⟩, ⟨areaIndex (3,4,5),false,(55363/200000)⟩, ⟨areaIndex (3,5,9),true,(75713/250000)⟩,
   ⟨areaIndex (3,4,7),true,(32261/100000)⟩, ⟨areaIndex (2,8,9),false,(56551/100000)⟩, ⟨areaIndex (1,8,9),true,(73253/200000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[37, 4, 543, 545, 16, 556],⟨areaIndex (2,4,8),true,(15849/100000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(15849/100000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(331469/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(334049/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(41859/200000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(7307/40000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(87771/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(304343/1000000)⟩, ⟨areaIndex (1,4,7),true,(60729/200000)⟩, ⟨areaIndex (1,4,7),false,(494577/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(108769/250000)⟩, ⟨areaIndex (1,4,9),true,(752317/1000000)⟩, ⟨areaIndex (2,3,8),true,(312417/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(38621/250000)⟩, ⟨areaIndex (2,4,8),true,(15849/100000)⟩,
   ⟨areaIndex (2,4,9),true,(347/500)⟩, ⟨areaIndex (3,4,5),false,(55363/200000)⟩, ⟨areaIndex (3,4,7),true,(32261/100000)⟩,
   ⟨areaIndex (3,4,8),true,(103193/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(75713/250000)⟩,
   ⟨areaIndex (3,7,9),true,(118343/1000000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state44.contains) = true := by decide +kernel
  intro e he
  exact hb45 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmppmpmStage0
