module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmpmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(34153/50000)), ((105659/1000000),(589857/1000000)), ((93/250),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(881867/1000000)), ((436751/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(788867/1000000)), ((119811/1000000),(355587/500000)), ((229099/1000000),(907/1000)), ((140327/500000),(442847/500000)), ((557493/1000000),(1)), ((119813/1000000),(119149/157000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) false, Bracket.fact (0,2,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(828340151/1000000000)⟩, ⟨areaIndex (2,4,5),false,(881867/1000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩, ⟨areaIndex (1,4,5),false,(881867/1000000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,5),false,(880189/1000000)⟩, ⟨areaIndex (0,2,3),false,(44027264799/50000000000)⟩,
   ⟨areaIndex (0,1,8),false,(369530251669/500000000000)⟩, ⟨areaIndex (0,1,5),false,(519185642973/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(3946586753/5000000000)⟩,
   ⟨areaIndex (0,1,3),false,(40757628829/50000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (828340151/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881867/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (869571287/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881867/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880189/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (44027264799/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (369530251669/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (519185642973/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (3946586753/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (40757628829/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 0 2 1 3 5 9

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 0 3 1 4 5 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 1 4 2 3 5 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 5 1 3 4 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 4 7 1 2 3 5

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 4 8 1 3 5 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 4 8 2 3 5 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 8 9 2 3 4 5

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (0,1,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,2,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,4,5,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,5,7,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,5,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,5,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def terms19 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-105741/100000),[(1,3,5)]), ((-105741/100000),[(1,5,9)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 5 1 2 9 3 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,2,8) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,3,5) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,3,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (0,8,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (1,3,4) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,4,5) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 2 4 3 5 7 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,3,4) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,4,5) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[41, 29, 38, 30, 6],⟨areaIndex (2,5,9),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 1,[60, 21, 52, 31, 8],⟨areaIndex (2,3,8),true,(51403/500000)⟩⟩,
   .regular ⟨.polynomial 2,[45, 21, 38, 31, 4],⟨areaIndex (1,3,9),true,(93731/1000000)⟩⟩, .regular ⟨.polynomial 3,[44, 24, 39, 30, 5],⟨areaIndex (1,5,7),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[40, 59, 23, 67, 1, 62, 12],⟨areaIndex (1,5,9),true,(14083/125000)⟩⟩, .regular ⟨.polynomial 5,[40, 57, 1, 59, 39, 58, 17],⟨areaIndex (4,5,7),true,(47871/500000)⟩⟩,
   .regular ⟨.polynomial 6,[36, 40, 27, 48, 33, 43, 10],⟨areaIndex (2,3,7),true,(132033/1000000)⟩⟩, .regular ⟨.polynomial 7,[44, 34, 31, 48, 41, 37, 8],⟨areaIndex (1,3,7),true,(132033/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[51, 2, 38, 42, 49, 32, 13],⟨areaIndex (2,4,7),true,(100379/1000000)⟩⟩, .regular ⟨.polynomial 9,[45, 23, 4, 32, 6, 25, 9],⟨areaIndex (1,4,8),true,(101089/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[40, 24, 9, 33, 39, 26, 10],⟨areaIndex (2,4,8),true,(100199/1000000)⟩⟩, .regular ⟨.polynomial 11,[36, 37, 39, 28, 41, 25, 14],⟨areaIndex (5,8,9),true,(114007/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(114007/1000000)⟩, ⟨areaIndex (2,4,8),true,(100199/1000000)⟩, ⟨areaIndex (1,4,8),true,(101089/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(100379/1000000)⟩, ⟨areaIndex (1,3,7),true,(132033/1000000)⟩, ⟨areaIndex (2,3,7),true,(132033/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(47871/500000)⟩, ⟨areaIndex (1,5,9),true,(14083/125000)⟩, ⟨areaIndex (1,5,7),true,(93731/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(93731/1000000)⟩, ⟨areaIndex (2,3,8),true,(51403/500000)⟩, ⟨areaIndex (2,5,9),true,(52731/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[72, 64, 4],⟨areaIndex (0,1,3),true,(318033/1000000)⟩⟩, .regular ⟨.polynomial 13,[70, 65, 6],⟨areaIndex (0,2,3),true,(318033/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[48, 10, 8],⟨areaIndex (1,4,5),true,(282473/1000000)⟩⟩, .regular ⟨.polynomial 15,[11, 48, 28],⟨areaIndex (1,5,8),true,(279731/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[14, 5, 39],⟨areaIndex (2,3,4),true,(59201/200000)⟩⟩, .regular ⟨.polynomial 17,[8, 44, 11],⟨areaIndex (2,4,5),true,(289121/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[38, 35, 6],⟨areaIndex (3,5,9),true,(300007/1000000)⟩⟩, .support 19 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (105741/100000)⟩ [55, 19] ⟨areaIndex (1,5,9),true,(150343/1000000)⟩,
   .regular ⟨.polynomial 20,[45],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 20,[51],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (2,4,5),false,(140799/200000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (2,3,4),false,(710879/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(710879/1000000)⟩, ⟨areaIndex (2,4,5),false,(140799/200000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,5,9),true,(150343/1000000)⟩, ⟨areaIndex (3,5,9),true,(300007/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(289121/1000000)⟩, ⟨areaIndex (2,3,4),true,(59201/200000)⟩, ⟨areaIndex (1,5,8),true,(279731/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(282473/1000000)⟩, ⟨areaIndex (0,2,3),true,(318033/1000000)⟩, ⟨areaIndex (0,1,3),true,(318033/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[35, 58, 73, 84, 80, 63, 13],⟨areaIndex (2,7,8),true,(115763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[36, 59, 74, 85, 69, 56, 39],⟨areaIndex (7,8,9),true,(22983/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[35, 59, 72, 86, 76, 11, 42],⟨areaIndex (4,5,7),true,(58421/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[34, 47, 74, 78, 39, 37],⟨areaIndex (0,1,8),false,(697753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[35, 48, 75, 79, 15, 64],⟨areaIndex (1,3,8),true,(10693/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[36, 49, 76, 80, 90, 34],⟨areaIndex (1,5,8),false,(385553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[37, 50, 77, 81, 16, 60],⟨areaIndex (2,3,8),true,(10693/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[36, 51, 15, 2, 69, 60, 30],⟨areaIndex (2,8,9),true,(18869/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[36, 5, 28, 66, 75, 15, 62],⟨areaIndex (2,3,7),true,(177957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[3, 46, 66, 29, 71, 32, 1],⟨areaIndex (2,7,9),true,(47333/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[10, 57, 23, 3, 74, 26, 68],⟨areaIndex (1,7,8),true,(98501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[14, 56, 62, 2, 11, 13],⟨areaIndex (3,4,7),false,(11171/20000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(11171/20000)⟩, ⟨areaIndex (1,7,8),true,(98501/1000000)⟩, ⟨areaIndex (2,7,9),true,(47333/500000)⟩,
   ⟨areaIndex (2,3,7),true,(177957/1000000)⟩, ⟨areaIndex (2,8,9),true,(18869/200000)⟩, ⟨areaIndex (2,3,8),true,(10693/100000)⟩,
   ⟨areaIndex (1,5,8),false,(385553/500000)⟩, ⟨areaIndex (1,3,8),true,(10693/100000)⟩, ⟨areaIndex (0,1,8),false,(697753/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(58421/500000)⟩, ⟨areaIndex (7,8,9),true,(22983/200000)⟩, ⟨areaIndex (2,7,8),true,(115763/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[15, 57, 63, 3, 15],⟨areaIndex (3,5,7),false,(636043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[14, 10, 64, 28, 100, 99, 98],⟨areaIndex (0,1,7),true,(117571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 11, 65, 29, 67, 60, 19],⟨areaIndex (3,7,9),true,(147087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 54, 57, 62, 92, 89, 87],⟨areaIndex (0,5,8),true,(123969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[3, 53, 58, 60, 76, 32],⟨areaIndex (1,3,8),true,(120779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[4, 54, 59, 61, 38, 21, 73],⟨areaIndex (1,8,9),true,(101491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 55, 60, 62, 71, 41, 8],⟨areaIndex (2,8,9),true,(19013/200000)⟩⟩, .regular ⟨.polynomial 22,[8, 61],⟨areaIndex (1,3,5),true,(698351/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[19, 62],⟨areaIndex (2,3,5),true,(715613/1000000)⟩⟩, .regular ⟨.polynomial 24,[102, 91, 20],⟨areaIndex (0,2,8),true,(301763/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[97, 6, 66],⟨areaIndex (0,3,5),true,(309969/1000000)⟩⟩, .regular ⟨.polynomial 26,[99, 92, 8],⟨areaIndex (0,3,9),true,(333087/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(333087/1000000)⟩, ⟨areaIndex (0,3,5),true,(309969/1000000)⟩, ⟨areaIndex (0,2,8),true,(301763/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(715613/1000000)⟩, ⟨areaIndex (1,3,5),true,(698351/1000000)⟩, ⟨areaIndex (2,8,9),true,(19013/200000)⟩,
   ⟨areaIndex (1,8,9),true,(101491/1000000)⟩, ⟨areaIndex (1,3,8),true,(120779/1000000)⟩, ⟨areaIndex (0,5,8),true,(123969/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(147087/1000000)⟩, ⟨areaIndex (0,1,7),true,(117571/1000000)⟩, ⟨areaIndex (3,5,7),false,(636043/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[94, 93, 22],⟨areaIndex (0,8,9),true,(60183/200000)⟩⟩, .regular ⟨.polynomial 28,[8, 39, 72],⟨areaIndex (1,3,4),true,(78717/250000)⟩⟩,
   .regular ⟨.polynomial 29,[41, 77, 23],⟨areaIndex (2,4,5),true,(310221/1000000)⟩⟩, .regular ⟨.polynomial 0,[92, 80, 89, 6, 57],⟨areaIndex (2,5,9),true,(54179/500000)⟩⟩,
   .regular ⟨.polynomial 2,[95, 33, 8, 81, 31],⟨areaIndex (1,3,9),true,(102367/1000000)⟩⟩, .regular ⟨.polynomial 30,[8, 71, 20, 73, 16],⟨areaIndex (2,3,8),true,(65327/500000)⟩⟩,
   .regular ⟨.polynomial 3,[95, 75, 10, 81, 33],⟨areaIndex (1,5,7),true,(100213/1000000)⟩⟩, .regular ⟨.polynomial 31,[76, 44, 73, 4, 75, 46, 31],⟨areaIndex (5,7,8),true,(93041/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[6, 83, 80, 97, 90, 11, 33],⟨areaIndex (1,3,7),true,(86493/500000)⟩⟩, .regular ⟨.polynomial 8,[100, 30, 12, 91, 98, 81, 62],⟨areaIndex (2,4,7),true,(104391/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[14, 72, 38, 81, 5, 74, 58],⟨areaIndex (1,4,8),true,(53389/500000)⟩⟩, .regular ⟨.polynomial 10,[14, 73, 7, 82, 88, 75, 59],⟨areaIndex (2,4,8),true,(2059/20000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(2059/20000)⟩, ⟨areaIndex (1,4,8),true,(53389/500000)⟩, ⟨areaIndex (2,4,7),true,(104391/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(86493/500000)⟩, ⟨areaIndex (5,7,8),true,(93041/1000000)⟩, ⟨areaIndex (1,5,7),true,(100213/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(65327/500000)⟩, ⟨areaIndex (1,3,9),true,(102367/1000000)⟩, ⟨areaIndex (2,5,9),true,(54179/500000)⟩,
   ⟨areaIndex (2,4,5),true,(310221/1000000)⟩, ⟨areaIndex (1,3,4),true,(78717/250000)⟩, ⟨areaIndex (0,8,9),true,(60183/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 11,[85, 17, 9, 77, 15, 74, 36],⟨areaIndex (5,8,9),true,(1833/12500)⟩⟩, .regular ⟨.polynomial 12,[23, 113, 4],⟨areaIndex (0,1,3),true,(383557/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[96, 7, 35],⟨areaIndex (1,4,5),true,(62011/200000)⟩⟩, .regular ⟨.polynomial 16,[9, 3, 86],⟨areaIndex (2,3,4),true,(81651/250000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 91, 37],⟨areaIndex (2,4,5),true,(314233/1000000)⟩⟩, .regular ⟨.polynomial 32,[85, 83, 9],⟨areaIndex (3,5,7),true,(279041/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[86, 83, 5],⟨areaIndex (3,5,9),true,(2079/6250)⟩⟩, .support 19 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (105741/100000)⟩ [23, 67] ⟨areaIndex (1,5,9),true,(30257/200000)⟩,
   .regular ⟨.polynomial 20,[23],⟨areaIndex (3,4,5),false,(284387/1000000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (2,4,5),false,(168349/250000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (2,3,4),false,(685767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[82, 105, 120, 33, 25, 110, 11],⟨areaIndex (2,7,8),true,(119079/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(119079/1000000)⟩, ⟨areaIndex (2,3,4),false,(685767/1000000)⟩, ⟨areaIndex (2,4,5),false,(168349/250000)⟩,
   ⟨areaIndex (3,4,5),false,(284387/1000000)⟩, ⟨areaIndex (1,5,9),true,(30257/200000)⟩, ⟨areaIndex (3,5,9),true,(2079/6250)⟩,
   ⟨areaIndex (3,5,7),true,(279041/1000000)⟩, ⟨areaIndex (2,4,5),true,(314233/1000000)⟩, ⟨areaIndex (2,3,4),true,(81651/250000)⟩,
   ⟨areaIndex (1,4,5),true,(62011/200000)⟩, ⟨areaIndex (0,1,3),true,(383557/1000000)⟩, ⟨areaIndex (5,8,9),true,(1833/12500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[83, 106, 121, 34, 24, 19, 94],⟨areaIndex (3,7,9),true,(155861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[84, 107, 122, 35, 24, 31, 87],⟨areaIndex (7,8,9),true,(118497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[46, 39, 120, 36, 124, 11, 90],⟨areaIndex (4,5,7),true,(12193/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[80, 9, 20, 18, 113, 104, 23],⟨areaIndex (2,7,9),true,(95683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[80, 1, 21, 110, 119, 12, 31],⟨areaIndex (2,3,7),true,(37041/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 100, 17, 23, 117, 20, 111],⟨areaIndex (1,7,8),true,(105007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[57, 12, 105, 1, 141, 16, 139],⟨areaIndex (0,1,7),true,(15349/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 4, 106, 21, 8, 10],⟨areaIndex (3,4,7),false,(132209/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 5, 107, 22, 59, 105],⟨areaIndex (3,5,7),false,(62829/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 96, 99, 104, 34, 131, 129],⟨areaIndex (0,5,8),true,(26231/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[1, 26, 100, 102, 38, 25],⟨areaIndex (1,3,8),true,(8061/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[2, 27, 101, 103, 30, 15, 115],⟨areaIndex (1,8,9),true,(51507/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(51507/500000)⟩, ⟨areaIndex (1,3,8),true,(8061/62500)⟩, ⟨areaIndex (0,5,8),true,(26231/200000)⟩,
   ⟨areaIndex (3,5,7),false,(62829/100000)⟩, ⟨areaIndex (3,4,7),false,(132209/250000)⟩, ⟨areaIndex (0,1,7),true,(15349/125000)⟩,
   ⟨areaIndex (1,7,8),true,(105007/1000000)⟩, ⟨areaIndex (2,3,7),true,(37041/200000)⟩, ⟨areaIndex (2,7,9),true,(95683/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(12193/100000)⟩, ⟨areaIndex (7,8,9),true,(118497/1000000)⟩, ⟨areaIndex (3,7,9),true,(155861/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 28, 102, 104, 113, 32, 8],⟨areaIndex (2,8,9),true,(9567/100000)⟩⟩, .regular ⟨.polynomial 22,[7, 103],⟨areaIndex (1,3,5),true,(704857/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[14, 104],⟨areaIndex (2,3,5),true,(718929/1000000)⟩⟩, .regular ⟨.polynomial 24,[144, 133, 15],⟨areaIndex (0,2,8),true,(305079/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[139, 6, 108],⟨areaIndex (0,3,5),true,(63431/200000)⟩⟩, .regular ⟨.polynomial 26,[141, 134, 16],⟨areaIndex (0,3,9),true,(341861/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[136, 135, 16],⟨areaIndex (0,8,9),true,(304497/1000000)⟩⟩, .regular ⟨.polynomial 28,[8, 32, 114],⟨areaIndex (1,3,4),true,(164377/500000)⟩⟩,
   .regular ⟨.polynomial 29,[34, 119, 17],⟨areaIndex (2,4,5),true,(319321/1000000)⟩⟩, .regular ⟨.polynomial 0,[134, 122, 131, 6, 99],⟨areaIndex (2,5,9),true,(108803/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[137, 27, 8, 123, 73],⟨areaIndex (1,3,9),true,(5319/50000)⟩⟩, .regular ⟨.polynomial 30,[8, 113, 18, 115, 14],⟨areaIndex (2,3,8),true,(13383/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(13383/100000)⟩, ⟨areaIndex (1,3,9),true,(5319/50000)⟩, ⟨areaIndex (2,5,9),true,(108803/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(319321/1000000)⟩, ⟨areaIndex (1,3,4),true,(164377/500000)⟩, ⟨areaIndex (0,8,9),true,(304497/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(341861/1000000)⟩, ⟨areaIndex (0,3,5),true,(63431/200000)⟩, ⟨areaIndex (0,2,8),true,(305079/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(718929/1000000)⟩, ⟨areaIndex (1,3,5),true,(704857/1000000)⟩, ⟨areaIndex (2,8,9),true,(9567/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 3,[137, 30, 10, 123, 75],⟨areaIndex (1,5,7),true,(25221/250000)⟩⟩, .regular ⟨.polynomial 31,[31, 37, 115, 4, 117, 39, 26],⟨areaIndex (5,7,8),true,(12419/125000)⟩⟩,
   .regular ⟨.polynomial 7,[6, 125, 122, 139, 132, 11, 28],⟨areaIndex (1,3,7),true,(91611/500000)⟩⟩, .regular ⟨.polynomial 8,[142, 24, 12, 133, 140, 123, 104],⟨areaIndex (2,4,7),true,(5259/50000)⟩⟩,
   .regular ⟨.polynomial 9,[14, 114, 32, 123, 5, 116, 100],⟨areaIndex (1,4,8),true,(3377/31250)⟩⟩, .regular ⟨.polynomial 10,[14, 115, 7, 124, 130, 117, 101],⟨areaIndex (2,4,8),true,(103373/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[127, 17, 9, 119, 15, 116, 31],⟨areaIndex (5,8,9),true,(9611/62500)⟩⟩, .regular ⟨.polynomial 12,[24, 155, 4],⟨areaIndex (0,1,3),true,(199507/500000)⟩⟩,
   .regular ⟨.polynomial 14,[138, 7, 29],⟨areaIndex (1,4,5),true,(157907/500000)⟩⟩, .regular ⟨.polynomial 16,[9, 3, 128],⟨areaIndex (2,3,4),true,(330203/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 133, 31],⟨areaIndex (2,4,5),true,(32011/100000)⟩⟩, .regular ⟨.polynomial 32,[127, 125, 9],⟨areaIndex (3,5,7),true,(35669/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(35669/125000)⟩, ⟨areaIndex (2,4,5),true,(32011/100000)⟩, ⟨areaIndex (2,3,4),true,(330203/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(157907/500000)⟩, ⟨areaIndex (0,1,3),true,(199507/500000)⟩, ⟨areaIndex (5,8,9),true,(9611/62500)⟩,
   ⟨areaIndex (2,4,8),true,(103373/1000000)⟩, ⟨areaIndex (1,4,8),true,(3377/31250)⟩, ⟨areaIndex (2,4,7),true,(5259/50000)⟩,
   ⟨areaIndex (1,3,7),true,(91611/500000)⟩, ⟨areaIndex (5,7,8),true,(12419/125000)⟩, ⟨areaIndex (1,5,7),true,(25221/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 18,[128, 125, 5],⟨areaIndex (3,5,9),true,(5309/15625)⟩⟩, .support 19 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (105741/100000)⟩ [23, 109] ⟨areaIndex (1,5,9),true,(30539/200000)⟩,
   .regular ⟨.polynomial 20,[23],⟨areaIndex (3,4,5),false,(281071/1000000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (2,4,5),false,(669797/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (2,3,4),false,(67989/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[124, 147, 162, 34, 25, 152, 11],⟨areaIndex (2,7,8),true,(119601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[125, 148, 163, 35, 24, 19, 136],⟨areaIndex (3,7,9),true,(160979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[126, 149, 164, 36, 24, 31, 129],⟨areaIndex (7,8,9),true,(119099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[88, 38, 162, 37, 166, 11, 132],⟨areaIndex (4,5,7),true,(122697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[122, 9, 20, 18, 155, 146, 23],⟨areaIndex (2,7,9),true,(23981/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[122, 1, 21, 152, 161, 12, 31],⟨areaIndex (2,3,7),true,(5817/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 142, 17, 23, 159, 20, 153],⟨areaIndex (1,7,8),true,(106717/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(106717/1000000)⟩, ⟨areaIndex (2,3,7),true,(5817/31250)⟩, ⟨areaIndex (2,7,9),true,(23981/250000)⟩,
   ⟨areaIndex (4,5,7),true,(122697/1000000)⟩, ⟨areaIndex (7,8,9),true,(119099/1000000)⟩, ⟨areaIndex (3,7,9),true,(160979/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(119601/1000000)⟩, ⟨areaIndex (2,3,4),false,(67989/100000)⟩, ⟨areaIndex (2,4,5),false,(669797/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(281071/1000000)⟩, ⟨areaIndex (1,5,9),true,(30539/200000)⟩, ⟨areaIndex (3,5,9),true,(5309/15625)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[99, 12, 147, 1, 183, 16, 181],⟨areaIndex (0,1,7),true,(124377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 4, 148, 21, 8, 10],⟨areaIndex (3,4,7),false,(261431/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 5, 149, 22, 101, 147],⟨areaIndex (3,5,7),false,(156431/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 138, 141, 146, 34, 173, 171],⟨areaIndex (0,5,8),true,(132869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[1, 26, 142, 144, 38, 25],⟨areaIndex (1,3,8),true,(131993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[2, 27, 143, 145, 30, 15, 157],⟨areaIndex (1,8,9),true,(25999/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 28, 144, 146, 155, 32, 8],⟨areaIndex (2,8,9),true,(95783/1000000)⟩⟩, .regular ⟨.polynomial 22,[7, 145],⟨areaIndex (1,3,5),true,(706567/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[14, 146],⟨areaIndex (2,3,5),true,(719451/1000000)⟩⟩, .regular ⟨.polynomial 24,[186, 175, 15],⟨areaIndex (0,2,8),true,(305601/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[181, 6, 150],⟨areaIndex (0,3,5),true,(318869/1000000)⟩⟩, .regular ⟨.polynomial 26,[183, 176, 16],⟨areaIndex (0,3,9),true,(346979/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(346979/1000000)⟩, ⟨areaIndex (0,3,5),true,(318869/1000000)⟩, ⟨areaIndex (0,2,8),true,(305601/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(719451/1000000)⟩, ⟨areaIndex (1,3,5),true,(706567/1000000)⟩, ⟨areaIndex (2,8,9),true,(95783/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(25999/250000)⟩, ⟨areaIndex (1,3,8),true,(131993/1000000)⟩, ⟨areaIndex (0,5,8),true,(132869/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(156431/250000)⟩, ⟨areaIndex (3,4,7),false,(261431/500000)⟩, ⟨areaIndex (0,1,7),true,(124377/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 27,[178, 177, 16],⟨areaIndex (0,8,9),true,(305099/1000000)⟩⟩, .regular ⟨.polynomial 28,[8, 32, 156],⟨areaIndex (1,3,4),true,(333057/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[34, 161, 17],⟨areaIndex (2,4,5),true,(320877/1000000)⟩⟩, .regular ⟨.polynomial 0,[176, 164, 173, 6, 141],⟨areaIndex (2,5,9),true,(108873/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[179, 27, 8, 165, 115],⟨areaIndex (1,3,9),true,(107287/1000000)⟩⟩, .regular ⟨.polynomial 30,[8, 155, 18, 157, 14],⟨areaIndex (2,3,8),true,(33649/250000)⟩⟩,
   .regular ⟨.polynomial 3,[179, 30, 10, 165, 117],⟨areaIndex (1,5,7),true,(101707/1000000)⟩⟩, .regular ⟨.polynomial 31,[31, 37, 157, 4, 159, 39, 26],⟨areaIndex (5,7,8),true,(3177/31250)⟩⟩,
   .regular ⟨.polynomial 7,[6, 167, 164, 181, 174, 11, 28],⟨areaIndex (1,3,7),true,(184877/1000000)⟩⟩, .regular ⟨.polynomial 8,[184, 24, 12, 175, 182, 165, 146],⟨areaIndex (2,4,7),true,(105301/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[14, 156, 32, 165, 5, 158, 142],⟨areaIndex (1,4,8),true,(108517/1000000)⟩⟩, .regular ⟨.polynomial 10,[14, 157, 7, 166, 172, 159, 143],⟨areaIndex (2,4,8),true,(103439/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(103439/1000000)⟩, ⟨areaIndex (1,4,8),true,(108517/1000000)⟩, ⟨areaIndex (2,4,7),true,(105301/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(184877/1000000)⟩, ⟨areaIndex (5,7,8),true,(3177/31250)⟩, ⟨areaIndex (1,5,7),true,(101707/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(33649/250000)⟩, ⟨areaIndex (1,3,9),true,(107287/1000000)⟩, ⟨areaIndex (2,5,9),true,(108873/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(320877/1000000)⟩, ⟨areaIndex (1,3,4),true,(333057/1000000)⟩, ⟨areaIndex (0,8,9),true,(305099/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 11,[169, 17, 9, 161, 15, 158, 31],⟨areaIndex (5,8,9),true,(31081/200000)⟩⟩, .regular ⟨.polynomial 12,[24, 197, 4],⟨areaIndex (0,1,3),true,(201127/500000)⟩⟩,
   .regular ⟨.polynomial 14,[180, 7, 29],⟨areaIndex (1,4,5),true,(79351/250000)⟩⟩, .regular ⟨.polynomial 16,[9, 3, 170],⟨areaIndex (2,3,4),true,(66207/200000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 175, 31],⟨areaIndex (2,4,5),true,(160499/500000)⟩⟩, .regular ⟨.polynomial 32,[169, 167, 9],⟨areaIndex (3,5,7),true,(17979/62500)⟩⟩,
   .regular ⟨.polynomial 18,[170, 167, 5],⟨areaIndex (3,5,9),true,(68281/200000)⟩⟩, .support 19 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (105741/100000)⟩ [23, 151] ⟨areaIndex (1,5,9),true,(30613/200000)⟩,
   .regular ⟨.polynomial 20,[23],⟨areaIndex (3,4,5),false,(280549/1000000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (2,4,5),false,(133793/200000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (2,3,4),false,(339501/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[166, 189, 204, 34, 25, 194, 11],⟨areaIndex (2,7,8),true,(59847/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(59847/500000)⟩, ⟨areaIndex (2,3,4),false,(339501/500000)⟩, ⟨areaIndex (2,4,5),false,(133793/200000)⟩,
   ⟨areaIndex (3,4,5),false,(280549/1000000)⟩, ⟨areaIndex (1,5,9),true,(30613/200000)⟩, ⟨areaIndex (3,5,9),true,(68281/200000)⟩,
   ⟨areaIndex (3,5,7),true,(17979/62500)⟩, ⟨areaIndex (2,4,5),true,(160499/500000)⟩, ⟨areaIndex (2,3,4),true,(66207/200000)⟩,
   ⟨areaIndex (1,4,5),true,(79351/250000)⟩, ⟨areaIndex (0,1,3),true,(201127/500000)⟩, ⟨areaIndex (5,8,9),true,(31081/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[167, 190, 205, 35, 24, 19, 178],⟨areaIndex (3,7,9),true,(81293/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[168, 191, 206, 36, 24, 31, 171],⟨areaIndex (7,8,9),true,(23857/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[130, 38, 204, 37, 208, 11, 174],⟨areaIndex (4,5,7),true,(122909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[164, 9, 20, 18, 197, 188, 23],⟨areaIndex (2,7,9),true,(95963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[164, 1, 21, 194, 203, 12, 31],⟨areaIndex (2,3,7),true,(186517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 184, 17, 23, 201, 20, 195],⟨areaIndex (1,7,8),true,(26749/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[141, 12, 189, 1, 225, 16, 223],⟨areaIndex (0,1,7),true,(124709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 4, 190, 21, 8, 10],⟨areaIndex (3,4,7),false,(521887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 5, 191, 22, 143, 189],⟨areaIndex (3,5,7),false,(62521/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 180, 183, 188, 34, 215, 213],⟨areaIndex (0,5,8),true,(133249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[1, 26, 184, 186, 38, 25],⟨areaIndex (1,3,8),true,(66301/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[2, 27, 185, 187, 30, 15, 199],⟨areaIndex (1,8,9),true,(104257/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(104257/1000000)⟩, ⟨areaIndex (1,3,8),true,(66301/500000)⟩, ⟨areaIndex (0,5,8),true,(133249/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(62521/100000)⟩, ⟨areaIndex (3,4,7),false,(521887/1000000)⟩, ⟨areaIndex (0,1,7),true,(124709/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(26749/250000)⟩, ⟨areaIndex (2,3,7),true,(186517/1000000)⟩, ⟨areaIndex (2,7,9),true,(95963/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(122909/1000000)⟩, ⟨areaIndex (7,8,9),true,(23857/200000)⟩, ⟨areaIndex (3,7,9),true,(81293/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 28, 186, 188, 197, 32, 8],⟨areaIndex (2,8,9),true,(95801/1000000)⟩⟩, .regular ⟨.polynomial 22,[7, 187],⟨areaIndex (1,3,5),true,(353423/500000)⟩⟩,
   .regular ⟨.polynomial 23,[14, 188],⟨areaIndex (2,3,5),true,(89943/125000)⟩⟩, .regular ⟨.polynomial 24,[228, 217, 15],⟨areaIndex (0,2,8),true,(152847/500000)⟩⟩,
   .regular ⟨.polynomial 25,[223, 6, 192],⟨areaIndex (0,3,5),true,(319249/1000000)⟩⟩, .regular ⟨.polynomial 26,[225, 218, 16],⟨areaIndex (0,3,9),true,(174293/500000)⟩⟩,
   .regular ⟨.polynomial 27,[220, 219, 16],⟨areaIndex (0,8,9),true,(61057/200000)⟩⟩, .regular ⟨.polynomial 28,[8, 32, 198],⟨areaIndex (1,3,4),true,(334119/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[34, 203, 17],⟨areaIndex (2,4,5),true,(32121/100000)⟩⟩, .regular ⟨.polynomial 0,[218, 206, 215, 6, 183],⟨areaIndex (2,5,9),true,(21777/200000)⟩⟩,
   .regular ⟨.polynomial 2,[221, 27, 8, 207, 157],⟨areaIndex (1,3,9),true,(107483/1000000)⟩⟩, .regular ⟨.polynomial 30,[8, 197, 18, 199, 14],⟨areaIndex (2,3,8),true,(16847/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(16847/125000)⟩, ⟨areaIndex (1,3,9),true,(107483/1000000)⟩, ⟨areaIndex (2,5,9),true,(21777/200000)⟩,
   ⟨areaIndex (2,4,5),true,(32121/100000)⟩, ⟨areaIndex (1,3,4),true,(334119/1000000)⟩, ⟨areaIndex (0,8,9),true,(61057/200000)⟩,
   ⟨areaIndex (0,3,9),true,(174293/500000)⟩, ⟨areaIndex (0,3,5),true,(319249/1000000)⟩, ⟨areaIndex (0,2,8),true,(152847/500000)⟩,
   ⟨areaIndex (2,3,5),true,(89943/125000)⟩, ⟨areaIndex (1,3,5),true,(353423/500000)⟩, ⟨areaIndex (2,8,9),true,(95801/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 3,[221, 30, 10, 207, 159],⟨areaIndex (1,5,7),true,(25493/250000)⟩⟩, .regular ⟨.polynomial 31,[31, 37, 199, 4, 201, 39, 26],⟨areaIndex (5,7,8),true,(639/6250)⟩⟩,
   .regular ⟨.polynomial 7,[6, 209, 206, 223, 216, 11, 28],⟨areaIndex (1,3,7),true,(185267/1000000)⟩⟩, .regular ⟨.polynomial 8,[226, 24, 12, 217, 224, 207, 188],⟨areaIndex (2,4,7),true,(10533/100000)⟩⟩,
   .regular ⟨.polynomial 9,[14, 198, 32, 207, 5, 200, 184],⟨areaIndex (1,4,8),true,(108611/1000000)⟩⟩, .regular ⟨.polynomial 10,[14, 199, 7, 208, 214, 201, 185],⟨areaIndex (2,4,8),true,(103451/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[211, 17, 9, 203, 15, 200, 31],⟨areaIndex (5,8,9),true,(155669/1000000)⟩⟩, .regular ⟨.polynomial 12,[24, 239, 4],⟨areaIndex (0,1,3),true,(12593/31250)⟩⟩,
   .regular ⟨.polynomial 14,[222, 7, 29],⟨areaIndex (1,4,5),true,(317881/1000000)⟩⟩, .regular ⟨.polynomial 16,[9, 3, 212],⟨areaIndex (2,3,4),true,(331227/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 217, 31],⟨areaIndex (2,4,5),true,(321239/1000000)⟩⟩, .regular ⟨.polynomial 32,[211, 209, 9],⟨areaIndex (3,5,7),true,(3603/12500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(3603/12500)⟩, ⟨areaIndex (2,4,5),true,(321239/1000000)⟩, ⟨areaIndex (2,3,4),true,(331227/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(317881/1000000)⟩, ⟨areaIndex (0,1,3),true,(12593/31250)⟩, ⟨areaIndex (5,8,9),true,(155669/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(103451/1000000)⟩, ⟨areaIndex (1,4,8),true,(108611/1000000)⟩, ⟨areaIndex (2,4,7),true,(10533/100000)⟩,
   ⟨areaIndex (1,3,7),true,(185267/1000000)⟩, ⟨areaIndex (5,7,8),true,(639/6250)⟩, ⟨areaIndex (1,5,7),true,(25493/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 18,[212, 209, 5],⟨areaIndex (3,5,9),true,(341669/1000000)⟩⟩, .support 19 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (105741/100000)⟩ [23, 193] ⟨areaIndex (1,5,9),true,(76563/500000)⟩,
   .regular ⟨.polynomial 20,[23],⟨areaIndex (3,4,5),false,(35057/125000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (2,4,5),false,(668773/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (2,3,4),false,(678761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[208, 231, 246, 34, 25, 236, 11],⟨areaIndex (2,7,8),true,(119711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[209, 232, 247, 35, 24, 19, 220],⟨areaIndex (3,7,9),true,(162989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[210, 233, 248, 36, 24, 31, 213],⟨areaIndex (7,8,9),true,(59669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[172, 38, 246, 37, 250, 11, 216],⟨areaIndex (4,5,7),true,(122973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[206, 9, 20, 18, 239, 230, 23],⟨areaIndex (2,7,9),true,(23993/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[206, 1, 21, 236, 245, 12, 31],⟨areaIndex (2,3,7),true,(9331/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 226, 17, 23, 243, 20, 237],⟨areaIndex (1,7,8),true,(53531/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(53531/500000)⟩, ⟨areaIndex (2,3,7),true,(9331/50000)⟩, ⟨areaIndex (2,7,9),true,(23993/250000)⟩,
   ⟨areaIndex (4,5,7),true,(122973/1000000)⟩, ⟨areaIndex (7,8,9),true,(59669/500000)⟩, ⟨areaIndex (3,7,9),true,(162989/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(119711/1000000)⟩, ⟨areaIndex (2,3,4),false,(678761/1000000)⟩, ⟨areaIndex (2,4,5),false,(668773/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(35057/125000)⟩, ⟨areaIndex (1,5,9),true,(76563/500000)⟩, ⟨areaIndex (3,5,9),true,(341669/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[183, 12, 231, 1, 267, 16, 265],⟨areaIndex (0,1,7),true,(124783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 4, 232, 21, 8, 10],⟨areaIndex (3,4,7),false,(521641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 5, 233, 22, 185, 231],⟨areaIndex (3,5,7),false,(62509/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 222, 225, 230, 34, 257, 255],⟨areaIndex (0,5,8),true,(16667/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[1, 26, 226, 228, 38, 25],⟨areaIndex (1,3,8),true,(132727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[2, 27, 227, 229, 30, 15, 241],⟨areaIndex (1,8,9),true,(52157/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 28, 228, 230, 239, 32, 8],⟨areaIndex (2,8,9),true,(19161/200000)⟩⟩, .regular ⟨.polynomial 22,[7, 229],⟨areaIndex (1,3,5),true,(22091/31250)⟩⟩,
   .regular ⟨.polynomial 23,[14, 230],⟨areaIndex (2,3,5),true,(719561/1000000)⟩⟩, .regular ⟨.polynomial 24,[270, 259, 15],⟨areaIndex (0,2,8),true,(305711/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[265, 6, 234],⟨areaIndex (0,3,5),true,(39917/125000)⟩⟩, .regular ⟨.polynomial 26,[267, 260, 16],⟨areaIndex (0,3,9),true,(348989/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(348989/1000000)⟩, ⟨areaIndex (0,3,5),true,(39917/125000)⟩, ⟨areaIndex (0,2,8),true,(305711/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(719561/1000000)⟩, ⟨areaIndex (1,3,5),true,(22091/31250)⟩, ⟨areaIndex (2,8,9),true,(19161/200000)⟩,
   ⟨areaIndex (1,8,9),true,(52157/500000)⟩, ⟨areaIndex (1,3,8),true,(132727/1000000)⟩, ⟨areaIndex (0,5,8),true,(16667/125000)⟩,
   ⟨areaIndex (3,5,7),false,(62509/100000)⟩, ⟨areaIndex (3,4,7),false,(521641/1000000)⟩, ⟨areaIndex (0,1,7),true,(124783/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 27,[262, 261, 16],⟨areaIndex (0,8,9),true,(152669/500000)⟩⟩, .regular ⟨.polynomial 28,[8, 32, 240],⟨areaIndex (1,3,4),true,(167169/500000)⟩⟩,
   .regular ⟨.polynomial 29,[34, 245, 17],⟨areaIndex (2,4,5),true,(321303/1000000)⟩⟩, .regular ⟨.polynomial 0,[260, 248, 257, 6, 225],⟨areaIndex (2,5,9),true,(108887/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[263, 27, 8, 249, 199],⟨areaIndex (1,3,9),true,(107517/1000000)⟩⟩, .regular ⟨.polynomial 30,[8, 239, 18, 241, 14],⟨areaIndex (2,3,8),true,(6741/50000)⟩⟩,
   .regular ⟨.polynomial 3,[263, 30, 10, 249, 201],⟨areaIndex (1,5,7),true,(51019/500000)⟩⟩, .regular ⟨.polynomial 31,[31, 37, 241, 4, 243, 39, 26],⟨areaIndex (5,7,8),true,(20477/200000)⟩⟩,
   .regular ⟨.polynomial 7,[6, 251, 248, 265, 258, 11, 28],⟨areaIndex (1,3,7),true,(185353/1000000)⟩⟩, .regular ⟨.polynomial 8,[268, 24, 12, 259, 266, 249, 230],⟨areaIndex (2,4,7),true,(105337/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[14, 240, 32, 249, 5, 242, 226],⟨areaIndex (1,4,8),true,(10863/100000)⟩⟩, .regular ⟨.polynomial 10,[14, 241, 7, 250, 256, 243, 227],⟨areaIndex (2,4,8),true,(103453/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(103453/1000000)⟩, ⟨areaIndex (1,4,8),true,(10863/100000)⟩, ⟨areaIndex (2,4,7),true,(105337/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(185353/1000000)⟩, ⟨areaIndex (5,7,8),true,(20477/200000)⟩, ⟨areaIndex (1,5,7),true,(51019/500000)⟩,
   ⟨areaIndex (2,3,8),true,(6741/50000)⟩, ⟨areaIndex (1,3,9),true,(107517/1000000)⟩, ⟨areaIndex (2,5,9),true,(108887/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(321303/1000000)⟩, ⟨areaIndex (1,3,4),true,(167169/500000)⟩, ⟨areaIndex (0,8,9),true,(152669/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 11,[253, 17, 9, 245, 15, 242, 31],⟨areaIndex (5,8,9),true,(155739/1000000)⟩⟩, .regular ⟨.polynomial 12,[24, 281, 4],⟨areaIndex (0,1,3),true,(6299/15625)⟩⟩,
   .regular ⟨.polynomial 14,[264, 7, 29],⟨areaIndex (1,4,5),true,(318011/1000000)⟩⟩, .regular ⟨.polynomial 16,[9, 3, 254],⟨areaIndex (2,3,4),true,(331273/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 259, 31],⟨areaIndex (2,4,5),true,(32131/100000)⟩⟩, .regular ⟨.polynomial 32,[253, 251, 9],⟨areaIndex (3,5,7),true,(57677/200000)⟩⟩,
   .regular ⟨.polynomial 18,[254, 251, 5],⟨areaIndex (3,5,9),true,(341739/1000000)⟩⟩, .support 19 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (105741/100000)⟩ [23, 235] ⟨areaIndex (1,5,9),true,(7657/50000)⟩,
   .regular ⟨.polynomial 20,[23],⟨areaIndex (3,4,5),false,(280439/1000000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (2,4,5),false,(668727/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (2,3,4),false,(67869/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[250, 273, 288, 34, 25, 278, 11],⟨areaIndex (2,7,8),true,(59857/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(59857/500000)⟩, ⟨areaIndex (2,3,4),false,(67869/100000)⟩, ⟨areaIndex (2,4,5),false,(668727/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(280439/1000000)⟩, ⟨areaIndex (1,5,9),true,(7657/50000)⟩, ⟨areaIndex (3,5,9),true,(341739/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(57677/200000)⟩, ⟨areaIndex (2,4,5),true,(32131/100000)⟩, ⟨areaIndex (2,3,4),true,(331273/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(318011/1000000)⟩, ⟨areaIndex (0,1,3),true,(6299/15625)⟩, ⟨areaIndex (5,8,9),true,(155739/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[251, 274, 289, 35, 24, 19, 262],⟨areaIndex (3,7,9),true,(163077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[252, 275, 290, 36, 24, 31, 255],⟨areaIndex (7,8,9),true,(119351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[214, 38, 288, 37, 292, 11, 258],⟨areaIndex (4,5,7),true,(12299/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[248, 9, 20, 18, 281, 272, 23],⟨areaIndex (2,7,9),true,(95973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[248, 1, 21, 278, 287, 12, 31],⟨areaIndex (2,3,7),true,(37329/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 268, 17, 23, 285, 20, 279],⟨areaIndex (1,7,8),true,(107077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[225, 12, 273, 1, 309, 16, 307],⟨areaIndex (0,1,7),true,(78/625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 4, 274, 21, 8, 10],⟨areaIndex (3,4,7),false,(521573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 5, 275, 22, 227, 273],⟨areaIndex (3,5,7),false,(625061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 264, 267, 272, 34, 299, 297],⟨areaIndex (0,5,8),true,(133357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[1, 26, 268, 270, 38, 25],⟨areaIndex (1,3,8),true,(33189/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[2, 27, 269, 271, 30, 15, 283],⟨areaIndex (1,8,9),true,(4173/40000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(4173/40000)⟩, ⟨areaIndex (1,3,8),true,(33189/250000)⟩, ⟨areaIndex (0,5,8),true,(133357/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(625061/1000000)⟩, ⟨areaIndex (3,4,7),false,(521573/1000000)⟩, ⟨areaIndex (0,1,7),true,(78/625)⟩,
   ⟨areaIndex (1,7,8),true,(107077/1000000)⟩, ⟨areaIndex (2,3,7),true,(37329/200000)⟩, ⟨areaIndex (2,7,9),true,(95973/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(12299/100000)⟩, ⟨areaIndex (7,8,9),true,(119351/1000000)⟩, ⟨areaIndex (3,7,9),true,(163077/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 28, 270, 272, 39, 7],⟨areaIndex (2,3,8),true,(13483/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 29, 271, 273, 282, 33, 9],⟨areaIndex (2,8,9),true,(47903/500000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 272],⟨areaIndex (1,3,5),true,(706927/1000000)⟩⟩, .regular ⟨.polynomial 23,[15, 273],⟨areaIndex (2,3,5),true,(179891/250000)⟩⟩,
   .regular ⟨.polynomial 24,[313, 302, 16],⟨areaIndex (0,2,8),true,(152857/500000)⟩⟩, .regular ⟨.polynomial 25,[308, 7, 277],⟨areaIndex (0,3,5),true,(319357/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[310, 303, 17],⟨areaIndex (0,3,9),true,(349077/1000000)⟩⟩, .regular ⟨.polynomial 27,[305, 304, 17],⟨areaIndex (0,8,9),true,(305351/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 33, 283],⟨areaIndex (1,3,4),true,(167193/500000)⟩⟩, .regular ⟨.polynomial 33,[8, 33, 284],⟨areaIndex (2,3,4),true,(331283/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[36, 289, 19],⟨areaIndex (2,4,5),true,(321327/1000000)⟩⟩, .regular ⟨.polynomial 0,[304, 292, 301, 7, 269],⟨areaIndex (2,5,9),true,(13611/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(13611/125000)⟩, ⟨areaIndex (2,4,5),true,(321327/1000000)⟩, ⟨areaIndex (2,3,4),true,(331283/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(167193/500000)⟩, ⟨areaIndex (0,8,9),true,(305351/1000000)⟩, ⟨areaIndex (0,3,9),true,(349077/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(319357/1000000)⟩, ⟨areaIndex (0,2,8),true,(152857/500000)⟩, ⟨areaIndex (2,3,5),true,(179891/250000)⟩,
   ⟨areaIndex (1,3,5),true,(706927/1000000)⟩, ⟨areaIndex (2,8,9),true,(47903/500000)⟩, ⟨areaIndex (2,3,8),true,(13483/100000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 2,[307, 29, 9, 293, 243],⟨areaIndex (1,3,9),true,(4301/40000)⟩⟩, .regular ⟨.polynomial 3,[306, 31, 10, 292, 244],⟨areaIndex (1,5,7),true,(20411/200000)⟩⟩,
   .regular ⟨.polynomial 31,[32, 38, 284, 3, 286, 40, 27],⟨areaIndex (5,7,8),true,(102423/1000000)⟩⟩, .regular ⟨.polynomial 7,[6, 294, 291, 308, 301, 11, 29],⟨areaIndex (1,3,7),true,(185373/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[311, 25, 12, 302, 309, 292, 273],⟨areaIndex (2,4,7),true,(105339/1000000)⟩⟩, .regular ⟨.polynomial 9,[14, 283, 33, 292, 4, 285, 269],⟨areaIndex (1,4,8),true,(54317/500000)⟩⟩,
   .regular ⟨.polynomial 11,[295, 16, 7, 287, 14, 284, 31],⟨areaIndex (5,8,9),true,(1947/12500)⟩⟩, .regular ⟨.polynomial 12,[24, 323, 3],⟨areaIndex (0,1,3),true,(403173/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[306, 6, 29],⟨areaIndex (1,4,5),true,(63609/200000)⟩⟩, .regular ⟨.polynomial 17,[4, 300, 30],⟨areaIndex (2,4,5),true,(321329/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[294, 292, 7],⟨areaIndex (3,5,7),true,(288423/1000000)⟩⟩, .regular ⟨.polynomial 18,[295, 292, 4],⟨areaIndex (3,5,9),true,(1068/3125)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(1068/3125)⟩, ⟨areaIndex (3,5,7),true,(288423/1000000)⟩, ⟨areaIndex (2,4,5),true,(321329/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(63609/200000)⟩, ⟨areaIndex (0,1,3),true,(403173/1000000)⟩, ⟨areaIndex (5,8,9),true,(1947/12500)⟩,
   ⟨areaIndex (1,4,8),true,(54317/500000)⟩, ⟨areaIndex (2,4,7),true,(105339/1000000)⟩, ⟨areaIndex (1,3,7),true,(185373/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(102423/1000000)⟩, ⟨areaIndex (1,5,7),true,(20411/200000)⟩, ⟨areaIndex (1,3,9),true,(4301/40000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 20,[20],⟨areaIndex (3,4,5),false,(70109/250000)⟩⟩, .regular ⟨.polynomial 21,[15],⟨areaIndex (2,4,5),false,(668717/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,3,4),false,(678671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[290, 313, 328, 32, 22, 318, 51],⟨areaIndex (2,7,8),true,(23943/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[291, 314, 329, 33, 21, 15, 302],⟨areaIndex (3,7,9),true,(163097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[292, 315, 330, 34, 21, 29, 295],⟨areaIndex (7,8,9),true,(59677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[254, 36, 328, 35, 332, 9, 298],⟨areaIndex (4,5,7),true,(24599/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[287, 0, 17, 317, 326, 21, 27],⟨areaIndex (2,3,7),true,(186651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[5, 307, 56, 31, 324, 16, 318],⟨areaIndex (1,7,8),true,(2677/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[264, 10, 312, 1, 348, 13, 346],⟨areaIndex (0,1,7),true,(124803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[265, 11, 313, 2, 327, 31],⟨areaIndex (1,5,7),true,(102059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 4, 314, 18, 8, 10],⟨areaIndex (3,4,7),false,(130389/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(130389/250000)⟩, ⟨areaIndex (1,5,7),true,(102059/1000000)⟩, ⟨areaIndex (0,1,7),true,(124803/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(2677/25000)⟩, ⟨areaIndex (2,3,7),true,(186651/1000000)⟩, ⟨areaIndex (4,5,7),true,(24599/200000)⟩,
   ⟨areaIndex (7,8,9),true,(59677/500000)⟩, ⟨areaIndex (3,7,9),true,(163097/1000000)⟩, ⟨areaIndex (2,7,8),true,(23943/200000)⟩,
   ⟨areaIndex (2,3,4),false,(678671/1000000)⟩, ⟨areaIndex (2,4,5),false,(668717/1000000)⟩, ⟨areaIndex (3,4,5),false,(70109/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 5, 315, 19, 267, 313],⟨areaIndex (3,5,7),false,(312527/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 304, 307, 312, 31, 339, 337],⟨areaIndex (0,5,8),true,(66681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[1, 23, 308, 310, 35, 22],⟨areaIndex (1,3,8),true,(66381/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 24, 309, 311, 35, 7],⟨areaIndex (2,3,8),true,(134833/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 310],⟨areaIndex (1,3,5),true,(70693/100000)⟩⟩, .regular ⟨.polynomial 23,[13, 311],⟨areaIndex (2,3,5),true,(143913/200000)⟩⟩,
   .regular ⟨.polynomial 25,[345, 4, 314],⟨areaIndex (0,3,5),true,(159681/500000)⟩⟩, .regular ⟨.polynomial 26,[347, 340, 14],⟨areaIndex (0,3,9),true,(349097/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[342, 341, 14],⟨areaIndex (0,8,9),true,(152677/500000)⟩⟩, .regular ⟨.polynomial 28,[6, 27, 320],⟨areaIndex (1,3,4),true,(83599/250000)⟩⟩,
   .regular ⟨.polynomial 34,[332, 11, 15],⟨areaIndex (1,4,5),true,(159027/500000)⟩⟩, .regular ⟨.polynomial 29,[30, 326, 16],⟨areaIndex (2,4,5),true,(160667/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(160667/500000)⟩, ⟨areaIndex (1,4,5),true,(159027/500000)⟩, ⟨areaIndex (1,3,4),true,(83599/250000)⟩,
   ⟨areaIndex (0,8,9),true,(152677/500000)⟩, ⟨areaIndex (0,3,9),true,(349097/1000000)⟩, ⟨areaIndex (0,3,5),true,(159681/500000)⟩,
   ⟨areaIndex (2,3,5),true,(143913/200000)⟩, ⟨areaIndex (1,3,5),true,(70693/100000)⟩, ⟨areaIndex (2,3,8),true,(134833/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(66381/500000)⟩, ⟨areaIndex (0,5,8),true,(66681/500000)⟩, ⟨areaIndex (3,5,7),false,(312527/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 2,[343, 24, 7, 329, 279],⟨areaIndex (1,3,9),true,(13441/125000)⟩⟩, .regular ⟨.polynomial 31,[26, 73, 319, 1, 321, 32, 22],⟨areaIndex (5,7,8),true,(102433/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 329, 326, 343, 336, 8, 24],⟨areaIndex (1,3,7),true,(185377/1000000)⟩⟩, .regular ⟨.polynomial 8,[346, 20, 9, 337, 344, 327, 308],⟨areaIndex (2,4,7),true,(5267/50000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 318, 40, 327, 333, 320, 304],⟨areaIndex (2,4,8),true,(51727/500000)⟩⟩, .regular ⟨.polynomial 12,[19, 357, 2],⟨areaIndex (0,1,3),true,(20159/50000)⟩⟩,
   .regular ⟨.polynomial 16,[14, 1, 329],⟨areaIndex (2,3,4),true,(331287/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 334, 24],⟨areaIndex (2,4,5),true,(64267/200000)⟩⟩,
   .regular ⟨.polynomial 32,[328, 326, 6],⟨areaIndex (3,5,7),true,(288433/1000000)⟩⟩, .support 19 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (105741/100000)⟩ [16, 309] ⟨areaIndex (1,5,9),true,(19143/125000)⟩,
   .regular ⟨.polynomial 20,[16],⟨areaIndex (3,4,5),false,(56087/200000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(668713/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(668713/1000000)⟩, ⟨areaIndex (3,4,5),false,(56087/200000)⟩, ⟨areaIndex (1,5,9),true,(19143/125000)⟩,
   ⟨areaIndex (3,5,7),true,(288433/1000000)⟩, ⟨areaIndex (2,4,5),true,(64267/200000)⟩, ⟨areaIndex (2,3,4),true,(331287/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(20159/50000)⟩, ⟨areaIndex (2,4,8),true,(51727/500000)⟩, ⟨areaIndex (2,4,7),true,(5267/50000)⟩,
   ⟨areaIndex (1,3,7),true,(185377/1000000)⟩, ⟨areaIndex (5,7,8),true,(102433/1000000)⟩, ⟨areaIndex (1,3,9),true,(13441/125000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 21,[4],⟨areaIndex (2,3,4),false,(135733/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[324, 347, 362, 27, 17, 12, 335],⟨areaIndex (3,7,9),true,(81551/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[286, 29, 360, 28, 364, 15, 330],⟨areaIndex (4,5,7),true,(30749/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[319, 0, 28, 349, 358, 8, 21],⟨areaIndex (2,3,7),true,(186653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[295, 7, 343, 0, 379, 10, 377],⟨areaIndex (0,1,7),true,(31201/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[5, 2, 344, 13, 4, 6],⟨areaIndex (3,4,7),false,(10431/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[6, 3, 345, 14, 297, 343],⟨areaIndex (3,5,7),false,(625051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 334, 337, 342, 24, 369, 367],⟨areaIndex (0,5,8),true,(133363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[1, 18, 338, 340, 19, 10, 352],⟨areaIndex (1,8,9),true,(104329/1000000)⟩⟩, .regular ⟨.polynomial 25,[372, 1, 341],⟨areaIndex (0,3,5),true,(319363/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[374, 367, 8],⟨areaIndex (0,3,9),true,(174551/500000)⟩⟩, .regular ⟨.polynomial 29,[19, 350, 8],⟨areaIndex (2,4,5),true,(40167/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(40167/125000)⟩, ⟨areaIndex (0,3,9),true,(174551/500000)⟩, ⟨areaIndex (0,3,5),true,(319363/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(104329/1000000)⟩, ⟨areaIndex (0,5,8),true,(133363/1000000)⟩, ⟨areaIndex (3,5,7),false,(625051/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(10431/20000)⟩, ⟨areaIndex (0,1,7),true,(31201/250000)⟩, ⟨areaIndex (2,3,7),true,(186653/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(30749/250000)⟩, ⟨areaIndex (3,7,9),true,(81551/500000)⟩, ⟨areaIndex (2,3,4),false,(135733/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 31,[15, 19, 342, 0, 344, 20, 11],⟨areaIndex (5,7,8),true,(102437/1000000)⟩⟩, .regular ⟨.polynomial 32,[345, 343, 0],⟨areaIndex (3,5,7),true,(288437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[337, 360, 375, 9, 3, 25, 348],⟨areaIndex (3,7,9),true,(163103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[338, 361, 376, 10, 30, 6, 341],⟨areaIndex (7,8,9),true,(23871/200000)⟩⟩,
   .regular ⟨.polynomial 26,[380, 373, 1],⟨areaIndex (0,3,9),true,(349103/1000000)⟩⟩, .regular ⟨.polynomial 27,[375, 374, 1],⟨areaIndex (0,8,9),true,(61071/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(61071/200000)⟩, ⟨areaIndex (0,3,9),true,(349103/1000000)⟩, ⟨areaIndex (7,8,9),true,(23871/200000)⟩,
   ⟨areaIndex (3,7,9),true,(163103/1000000)⟩, ⟨areaIndex (3,5,7),true,(288437/1000000)⟩, ⟨areaIndex (5,7,8),true,(102437/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(319363/1000000)⟩, ⟨areaIndex (0,3,9),true,(349103/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(61071/200000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(5267/50000)⟩,
   ⟨areaIndex (2,4,8),true,(51727/500000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,5,7),true,(288437/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state27.contains) = true := by decide +kernel
  intro e he
  exact hb28 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmpmStage0
