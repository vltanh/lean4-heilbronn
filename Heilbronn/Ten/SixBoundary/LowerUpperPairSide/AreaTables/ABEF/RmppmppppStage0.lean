module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmpppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmppppStage0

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
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,4,5),false,(881867/1000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (1,4,5),false,(881867/1000000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (0,3,5),false,(880189/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,1,4),false,(3946586753/5000000000)⟩,
   ⟨areaIndex (0,1,3),false,(40757628829/50000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (35729857/39250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .six 0 3 1 4 5 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .six 1 4 2 3 5 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .six 2 5 1 3 4 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 4 7 1 2 3 5

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 7 9 0 1 3 5

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .affine (0,2,3,7)

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (1,5,7,9)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (2,3,4,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (2,4,5,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,5,7,9)

def clause11 : Clause := [(relation11.index facts true).getD []]

def terms12 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation16 : Relation := .fan (0,2,8) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (0,2,9) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (0,3,5) 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (1,3,4) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (1,4,9) 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .fan (2,4,9) 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .fan (2,5,9) 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (3,4,7) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (3,5,7) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (4,7,9) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 0 7 2 3 5 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 2 5 1 4 7 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,1,3,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,1,7,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,2,4,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,3,5,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def terms34 : SignedPoly := [((1),[(0,2,8),(0,2,9)]), ((-1023/1000),[(0,2,8)]), ((-1023/1000),[(0,8,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 8) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation35 : Relation := .fan (0,4,9) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (2,4,5) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 0 8 2 3 4 9

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 2 4 3 5 7 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 2 5 0 4 7 9

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 3 5 0 2 4 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (0,4,8,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (3,5,7,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨3,1,5,7,8⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (1,3,5,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   clause12_holds S hs,
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[57, 17, 49, 28, 5],⟨areaIndex (2,3,8),true,(51403/500000)⟩⟩, .regular ⟨.polynomial 1,[40, 19, 35, 25, 3],⟨areaIndex (1,5,7),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[34, 52, 0, 54, 33, 53, 11],⟨areaIndex (4,5,7),true,(47871/500000)⟩⟩, .regular ⟨.polynomial 3,[31, 34, 21, 43, 27, 38, 6],⟨areaIndex (2,3,7),true,(132033/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[39, 28, 25, 43, 35, 32, 5],⟨areaIndex (1,3,7),true,(132033/1000000)⟩⟩, .regular ⟨.polynomial 5,[46, 2, 33, 36, 44, 26, 9],⟨areaIndex (2,4,7),true,(100379/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[40, 48, 57, 35, 67, 22, 15],⟨areaIndex (5,7,9),true,(60809/500000)⟩⟩, .regular ⟨.polynomial 7,[62, 57, 3],⟨areaIndex (0,2,3),true,(318033/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 37, 1],⟨areaIndex (1,5,9),true,(308349/1000000)⟩⟩, .regular ⟨.polynomial 9,[8, 35, 29],⟨areaIndex (2,3,4),true,(144403/500000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 34, 7],⟨areaIndex (2,4,5),true,(289121/1000000)⟩⟩, .regular ⟨.polynomial 11,[35, 34, 4],⟨areaIndex (2,5,9),true,(153809/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(153809/500000)⟩, ⟨areaIndex (2,4,5),true,(289121/1000000)⟩, ⟨areaIndex (2,3,4),true,(144403/500000)⟩,
   ⟨areaIndex (1,5,9),true,(308349/1000000)⟩, ⟨areaIndex (0,2,3),true,(318033/1000000)⟩, ⟨areaIndex (5,7,9),true,(60809/500000)⟩,
   ⟨areaIndex (2,4,7),true,(100379/1000000)⟩, ⟨areaIndex (1,3,7),true,(132033/1000000)⟩, ⟨areaIndex (2,3,7),true,(132033/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(47871/500000)⟩, ⟨areaIndex (1,5,7),true,(93731/1000000)⟩, ⟨areaIndex (2,3,8),true,(51403/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[34],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 12,[41],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 13,[4],⟨areaIndex (2,4,5),false,(355597/500000)⟩⟩, .regular ⟨.polynomial 13,[4],⟨areaIndex (2,3,4),false,(710879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[24, 47, 63, 76, 70, 53, 42],⟨areaIndex (2,7,8),true,(22983/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[25, 48, 64, 77, 70, 53, 42],⟨areaIndex (2,7,9),true,(13683/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[25, 0, 60, 73, 67, 17, 33],⟨areaIndex (3,7,8),true,(47157/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[26, 1, 61, 74, 67, 8, 33],⟨areaIndex (4,5,7),true,(119281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[26, 40, 66, 69, 62, 36, 32],⟨areaIndex (7,8,9),true,(3543/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[26, 38, 65, 70, 79, 54, 12],⟨areaIndex (1,8,9),true,(67703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[27, 39, 66, 71, 14, 50],⟨areaIndex (2,3,8),true,(10693/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[28, 40, 67, 72, 79, 10],⟨areaIndex (2,5,8),false,(705509/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(705509/1000000)⟩, ⟨areaIndex (2,3,8),true,(10693/100000)⟩, ⟨areaIndex (1,8,9),true,(67703/500000)⟩,
   ⟨areaIndex (7,8,9),true,(3543/31250)⟩, ⟨areaIndex (4,5,7),true,(119281/1000000)⟩, ⟨areaIndex (3,7,8),true,(47157/500000)⟩,
   ⟨areaIndex (2,7,9),true,(13683/100000)⟩, ⟨areaIndex (2,7,8),true,(22983/200000)⟩, ⟨areaIndex (2,3,4),false,(710879/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(355597/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[29, 41, 68, 73, 77, 51, 12],⟨areaIndex (2,8,9),true,(4229/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[28, 5, 23, 56, 66, 15, 53],⟨areaIndex (2,3,7),true,(177191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[10, 46, 52, 3, 64, 21, 57],⟨areaIndex (1,7,8),true,(49053/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[14, 45, 51, 1, 11, 13],⟨areaIndex (3,4,7),false,(139723/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[15, 46, 52, 2, 15],⟨areaIndex (3,5,7),false,(636809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[5, 39, 12, 53, 91, 90, 88],⟨areaIndex (0,1,7),true,(58759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 43, 11, 50, 81, 78, 75],⟨areaIndex (0,5,8),true,(2479/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[2, 41, 12, 48, 65, 26],⟨areaIndex (1,3,8),true,(61033/500000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 13],⟨areaIndex (1,3,5),true,(69927/100000)⟩⟩, .regular ⟨.polynomial 15,[16, 14],⟨areaIndex (2,3,5),true,(716079/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[89, 77, 17],⟨areaIndex (0,2,8),true,(60183/200000)⟩⟩, .regular ⟨.polynomial 17,[90, 77, 17],⟨areaIndex (0,2,9),true,(32283/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(32283/100000)⟩, ⟨areaIndex (0,2,8),true,(60183/200000)⟩, ⟨areaIndex (2,3,5),true,(716079/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(69927/100000)⟩, ⟨areaIndex (1,3,8),true,(61033/500000)⟩, ⟨areaIndex (0,5,8),true,(2479/20000)⟩,
   ⟨areaIndex (0,1,7),true,(58759/500000)⟩, ⟨areaIndex (3,5,7),false,(636809/1000000)⟩, ⟨areaIndex (3,4,7),false,(139723/250000)⟩,
   ⟨areaIndex (1,7,8),true,(49053/500000)⟩, ⟨areaIndex (2,3,7),true,(177191/1000000)⟩, ⟨areaIndex (2,8,9),true,(4229/31250)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 18,[85, 5, 53],⟨areaIndex (0,3,5),true,(6199/20000)⟩⟩, .regular ⟨.polynomial 19,[5, 67, 57],⟨areaIndex (1,3,4),true,(154033/500000)⟩⟩,
   .regular ⟨.polynomial 20,[68, 16, 49],⟨areaIndex (1,4,9),true,(160703/500000)⟩⟩, .regular ⟨.polynomial 21,[65, 14, 50],⟨areaIndex (2,4,9),true,(20083/62500)⟩⟩,
   .regular ⟨.polynomial 22,[64, 22, 33],⟨areaIndex (2,5,9),true,(43931/125000)⟩⟩, .regular ⟨.polynomial 23,[61, 22, 54],⟨areaIndex (3,4,7),true,(140157/500000)⟩⟩,
   .regular ⟨.polynomial 24,[59, 23, 52],⟨areaIndex (3,5,7),true,(140157/500000)⟩⟩, .regular ⟨.polynomial 25,[56, 54, 22],⟨areaIndex (4,7,9),true,(18711/62500)⟩⟩,
   .regular ⟨.polynomial 26,[10, 63, 71, 66, 28],⟨areaIndex (3,5,9),true,(52923/500000)⟩⟩, .regular ⟨.polynomial 27,[11, 26, 19, 62, 16],⟨areaIndex (2,3,8),true,(131931/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[85, 3, 13, 70, 33],⟨areaIndex (1,5,7),true,(50221/500000)⟩⟩, .regular ⟨.polynomial 28,[13, 89, 2, 102, 74, 92, 47],⟨areaIndex (0,3,7),true,(9347/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(9347/100000)⟩, ⟨areaIndex (1,5,7),true,(50221/500000)⟩, ⟨areaIndex (2,3,8),true,(131931/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(52923/500000)⟩, ⟨areaIndex (4,7,9),true,(18711/62500)⟩, ⟨areaIndex (3,5,7),true,(140157/500000)⟩,
   ⟨areaIndex (3,4,7),true,(140157/500000)⟩, ⟨areaIndex (2,5,9),true,(43931/125000)⟩, ⟨areaIndex (2,4,9),true,(20083/62500)⟩,
   ⟨areaIndex (1,4,9),true,(160703/500000)⟩, ⟨areaIndex (1,3,4),true,(154033/500000)⟩, ⟨areaIndex (0,3,5),true,(6199/20000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 4,[10, 72, 6, 87, 79, 14, 33],⟨areaIndex (1,3,7),true,(85289/500000)⟩⟩, .regular ⟨.polynomial 29,[80, 8, 5, 88, 10, 73, 34],⟨areaIndex (1,7,9),true,(63567/500000)⟩⟩,
   .regular ⟨.polynomial 5,[91, 30, 16, 81, 89, 8, 54],⟨areaIndex (2,4,7),true,(104787/1000000)⟩⟩, .regular ⟨.polynomial 6,[18, 93, 14, 1, 112, 67, 60],⟨areaIndex (5,7,9),true,(13873/100000)⟩⟩,
   .regular ⟨.polynomial 30,[22, 4, 3],⟨areaIndex (0,1,3),true,(190783/500000)⟩⟩, .regular ⟨.polynomial 31,[23, 95, 3],⟨areaIndex (0,1,9),true,(84413/250000)⟩⟩,
   .regular ⟨.polynomial 32,[109, 101, 3],⟨areaIndex (0,2,4),true,(290787/1000000)⟩⟩, .regular ⟨.polynomial 8,[8, 5, 3],⟨areaIndex (1,5,9),true,(183153/500000)⟩⟩,
   .regular ⟨.polynomial 9,[10, 82, 76],⟨areaIndex (2,3,4),true,(317931/1000000)⟩⟩, .regular ⟨.polynomial 33,[44, 11, 74],⟨areaIndex (2,5,8),false,(682069/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 82, 38],⟨areaIndex (2,4,5),true,(79267/250000)⟩⟩, .regular ⟨.polynomial 11,[83, 41, 7],⟨areaIndex (2,5,9),true,(4607/12500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(4607/12500)⟩, ⟨areaIndex (2,4,5),true,(79267/250000)⟩, ⟨areaIndex (2,5,8),false,(682069/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(317931/1000000)⟩, ⟨areaIndex (1,5,9),true,(183153/500000)⟩, ⟨areaIndex (0,2,4),true,(290787/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(84413/250000)⟩, ⟨areaIndex (0,1,3),true,(190783/500000)⟩, ⟨areaIndex (5,7,9),true,(13873/100000)⟩,
   ⟨areaIndex (2,4,7),true,(104787/1000000)⟩, ⟨areaIndex (1,7,9),true,(63567/500000)⟩, ⟨areaIndex (1,3,7),true,(85289/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.support 34 ⟨areaIndex (0,2,8), areaIndex (0,2,9), areaIndex (0,8,9), (1023/1000)⟩ [25, 67] ⟨areaIndex (0,8,9),true,(3871/40000)⟩, .regular ⟨.polynomial 12,[27],⟨areaIndex (3,4,5),false,(283921/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[5],⟨areaIndex (2,4,5),false,(682069/1000000)⟩⟩, .regular ⟨.polynomial 13,[4],⟨areaIndex (2,3,4),false,(170733/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[72, 95, 111, 34, 29, 101, 90],⟨areaIndex (2,7,8),true,(117497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[73, 96, 112, 35, 29, 101, 25],⟨areaIndex (2,7,9),true,(77037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[73, 0, 108, 121, 115, 20, 81],⟨areaIndex (3,7,8),true,(12277/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[74, 1, 109, 122, 115, 8, 81],⟨areaIndex (4,5,7),true,(61513/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[74, 88, 114, 117, 110, 84, 24],⟨areaIndex (7,8,9),true,(115609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[74, 86, 38, 118, 15, 102, 13],⟨areaIndex (1,8,9),true,(73863/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[75, 87, 39, 119, 34, 97, 10],⟨areaIndex (2,8,9),true,(146399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[74, 3, 24, 102, 112, 14, 37],⟨areaIndex (2,3,7),true,(184327/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(184327/1000000)⟩, ⟨areaIndex (2,8,9),true,(146399/1000000)⟩, ⟨areaIndex (1,8,9),true,(73863/500000)⟩,
   ⟨areaIndex (7,8,9),true,(115609/1000000)⟩, ⟨areaIndex (4,5,7),true,(61513/500000)⟩, ⟨areaIndex (3,7,8),true,(12277/125000)⟩,
   ⟨areaIndex (2,7,9),true,(77037/500000)⟩, ⟨areaIndex (2,7,8),true,(117497/1000000)⟩, ⟨areaIndex (2,3,4),false,(170733/250000)⟩,
   ⟨areaIndex (2,4,5),false,(682069/1000000)⟩, ⟨areaIndex (3,4,5),false,(283921/1000000)⟩, ⟨areaIndex (0,8,9),true,(3871/40000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 92, 98, 26, 110, 23, 103],⟨areaIndex (1,7,8),true,(25891/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[60, 30, 97, 1, 135, 20, 134],⟨areaIndex (0,1,7),true,(30647/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[61, 31, 98, 2, 61],⟨areaIndex (3,5,7),false,(629673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 7, 99, 24, 11, 13],⟨areaIndex (3,4,7),false,(264257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[18, 86, 11, 100, 103, 31, 91],⟨areaIndex (3,7,9),true,(23803/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 90, 10, 97, 40, 125, 122],⟨areaIndex (0,5,8),true,(5247/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[3, 88, 11, 95, 45, 29],⟨areaIndex (1,3,8),true,(26853/200000)⟩⟩, .regular ⟨.polynomial 14,[6, 12],⟨areaIndex (1,3,5),true,(70863/100000)⟩⟩,
   .regular ⟨.polynomial 15,[15, 13],⟨areaIndex (2,3,5),true,(722563/1000000)⟩⟩, .regular ⟨.polynomial 16,[136, 124, 16],⟨areaIndex (0,2,8),true,(303497/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[137, 124, 16],⟨areaIndex (0,2,9),true,(170037/500000)⟩⟩, .regular ⟨.polynomial 18,[132, 5, 100],⟨areaIndex (0,3,5),true,(12687/40000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(12687/40000)⟩, ⟨areaIndex (0,2,9),true,(170037/500000)⟩, ⟨areaIndex (0,2,8),true,(303497/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(722563/1000000)⟩, ⟨areaIndex (1,3,5),true,(70863/100000)⟩, ⟨areaIndex (1,3,8),true,(26853/200000)⟩,
   ⟨areaIndex (0,5,8),true,(5247/40000)⟩, ⟨areaIndex (3,7,9),true,(23803/250000)⟩, ⟨areaIndex (3,4,7),false,(264257/500000)⟩,
   ⟨areaIndex (3,5,7),false,(629673/1000000)⟩, ⟨areaIndex (0,1,7),true,(30647/250000)⟩, ⟨areaIndex (1,7,8),true,(25891/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 35,[130, 23, 95],⟨areaIndex (0,4,9),true,(11311/40000)⟩⟩, .regular ⟨.polynomial 19,[6, 115, 105],⟨areaIndex (1,3,4),true,(64053/200000)⟩⟩,
   .regular ⟨.polynomial 20,[116, 16, 97],⟨areaIndex (1,4,9),true,(166863/500000)⟩⟩, .regular ⟨.polynomial 36,[36, 111, 19],⟨areaIndex (2,4,5),true,(320813/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[114, 17, 99],⟨areaIndex (2,4,9),true,(332399/1000000)⟩⟩, .regular ⟨.polynomial 22,[113, 23, 37],⟨areaIndex (2,5,9),true,(96451/250000)⟩⟩,
   .regular ⟨.polynomial 23,[110, 23, 103],⟨areaIndex (3,4,7),true,(35527/125000)⟩⟩, .regular ⟨.polynomial 24,[108, 24, 101],⟨areaIndex (3,5,7),true,(35527/125000)⟩⟩,
   .regular ⟨.polynomial 25,[105, 103, 23],⟨areaIndex (4,7,9),true,(301609/1000000)⟩⟩, .regular ⟨.polynomial 26,[12, 112, 120, 115, 29],⟨areaIndex (3,5,9),true,(111061/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 27, 22, 111, 19],⟨areaIndex (2,3,8),true,(139929/1000000)⟩⟩, .regular ⟨.polynomial 37,[156, 14, 11, 134, 99],⟨areaIndex (0,2,5),true,(19531/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(19531/200000)⟩, ⟨areaIndex (2,3,8),true,(139929/1000000)⟩, ⟨areaIndex (3,5,9),true,(111061/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(301609/1000000)⟩, ⟨areaIndex (3,5,7),true,(35527/125000)⟩, ⟨areaIndex (3,4,7),true,(35527/125000)⟩,
   ⟨areaIndex (2,5,9),true,(96451/250000)⟩, ⟨areaIndex (2,4,9),true,(332399/1000000)⟩, ⟨areaIndex (2,4,5),true,(320813/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(166863/500000)⟩, ⟨areaIndex (1,3,4),true,(64053/200000)⟩, ⟨areaIndex (0,4,9),true,(11311/40000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 1,[135, 4, 16, 120, 83],⟨areaIndex (1,5,7),true,(50901/500000)⟩⟩, .regular ⟨.polynomial 28,[16, 139, 3, 152, 124, 142, 97],⟨areaIndex (0,3,7),true,(47333/500000)⟩⟩,
   .regular ⟨.polynomial 38,[117, 16, 9, 147, 125, 144, 34],⟨areaIndex (0,8,9),true,(99259/1000000)⟩⟩, .regular ⟨.polynomial 39,[7, 125, 32, 11, 116, 48, 35],⟨areaIndex (5,7,8),true,(99111/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 4, 142, 12, 15, 124, 100],⟨areaIndex (0,4,7),true,(94019/1000000)⟩⟩, .regular ⟨.polynomial 4,[15, 125, 10, 140, 132, 20, 38],⟨areaIndex (1,3,7),true,(90471/500000)⟩⟩,
   .regular ⟨.polynomial 29,[133, 12, 9, 141, 15, 126, 39],⟨areaIndex (1,7,9),true,(4351/31250)⟩⟩, .regular ⟨.polynomial 41,[48, 120, 129, 19, 21, 125, 90],⟨areaIndex (0,4,8),true,(93457/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[145, 36, 23, 135, 143, 13, 108],⟨areaIndex (2,4,7),true,(53057/500000)⟩⟩, .regular ⟨.polynomial 6,[25, 147, 21, 2, 166, 28, 114],⟨areaIndex (5,7,9),true,(36471/250000)⟩⟩,
   .regular ⟨.polynomial 30,[32, 8, 4],⟨areaIndex (0,1,3),true,(99549/250000)⟩⟩, .regular ⟨.polynomial 31,[33, 149, 4],⟨areaIndex (0,1,9),true,(17741/50000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(17741/50000)⟩, ⟨areaIndex (0,1,3),true,(99549/250000)⟩, ⟨areaIndex (5,7,9),true,(36471/250000)⟩,
   ⟨areaIndex (2,4,7),true,(53057/500000)⟩, ⟨areaIndex (0,4,8),true,(93457/1000000)⟩, ⟨areaIndex (1,7,9),true,(4351/31250)⟩,
   ⟨areaIndex (1,3,7),true,(90471/500000)⟩, ⟨areaIndex (0,4,7),true,(94019/1000000)⟩, ⟨areaIndex (5,7,8),true,(99111/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(99259/1000000)⟩, ⟨areaIndex (0,3,7),true,(47333/500000)⟩, ⟨areaIndex (1,5,7),true,(50901/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 32,[163, 7, 3],⟨areaIndex (0,2,4),true,(293133/1000000)⟩⟩, .regular ⟨.polynomial 42,[5, 10, 120],⟨areaIndex (0,4,9),true,(71429/250000)⟩⟩,
   .regular ⟨.polynomial 8,[13, 7, 4],⟨areaIndex (1,5,9),true,(193459/500000)⟩⟩, .regular ⟨.polynomial 9,[16, 137, 131],⟨areaIndex (2,3,4),true,(325929/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[99, 17, 129],⟨areaIndex (2,5,8),false,(674071/1000000)⟩⟩, .regular ⟨.polynomial 10,[8, 137, 45],⟨areaIndex (2,4,5),true,(16107/50000)⟩⟩,
   .regular ⟨.polynomial 11,[138, 48, 8],⟨areaIndex (2,5,9),true,(196479/500000)⟩⟩, .regular ⟨.polynomial 43,[132, 48, 15],⟨areaIndex (3,5,7),true,(290327/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[35],⟨areaIndex (3,4,5),false,(277437/1000000)⟩⟩, .regular ⟨.polynomial 13,[5],⟨areaIndex (2,4,5),false,(674071/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[4],⟨areaIndex (2,3,4),false,(33893/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[127, 150, 18, 45, 37, 156, 145],⟨areaIndex (2,7,8),true,(117801/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(117801/1000000)⟩, ⟨areaIndex (2,3,4),false,(33893/50000)⟩, ⟨areaIndex (2,4,5),false,(674071/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(277437/1000000)⟩, ⟨areaIndex (3,5,7),true,(290327/1000000)⟩, ⟨areaIndex (2,5,9),true,(196479/500000)⟩,
   ⟨areaIndex (2,4,5),true,(16107/50000)⟩, ⟨areaIndex (2,5,8),false,(674071/1000000)⟩, ⟨areaIndex (2,3,4),true,(325929/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(193459/500000)⟩, ⟨areaIndex (0,4,9),true,(71429/250000)⟩, ⟨areaIndex (0,2,4),true,(293133/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[128, 151, 19, 46, 37, 156, 31],⟨areaIndex (2,7,9),true,(159291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[128, 0, 163, 176, 170, 26, 136],⟨areaIndex (3,7,8),true,(12411/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[129, 1, 164, 177, 170, 8, 136],⟨areaIndex (4,5,7),true,(61853/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[129, 143, 19, 172, 165, 46, 30],⟨areaIndex (7,8,9),true,(116097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[129, 141, 46, 173, 16, 157, 13],⟨areaIndex (1,8,9),true,(75859/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[130, 142, 47, 174, 42, 152, 10],⟨areaIndex (2,8,9),true,(75399/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[129, 3, 29, 157, 167, 14, 45],⟨areaIndex (2,3,7),true,(186281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 147, 153, 32, 165, 25, 158],⟨areaIndex (1,7,8),true,(21013/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[115, 12, 152, 1, 190, 21, 189],⟨areaIndex (0,1,7),true,(124293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 6, 153, 24, 10, 12],⟨areaIndex (3,4,7),false,(260651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[12, 7, 154, 25, 117, 152],⟨areaIndex (3,5,7),false,(626251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[18, 31, 11, 155, 158, 37, 146],⟨areaIndex (3,7,9),true,(24039/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(24039/250000)⟩, ⟨areaIndex (3,5,7),false,(626251/1000000)⟩, ⟨areaIndex (3,4,7),false,(260651/500000)⟩,
   ⟨areaIndex (0,1,7),true,(124293/1000000)⟩, ⟨areaIndex (1,7,8),true,(21013/200000)⟩, ⟨areaIndex (2,3,7),true,(186281/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(75399/500000)⟩, ⟨areaIndex (1,8,9),true,(75859/500000)⟩, ⟨areaIndex (7,8,9),true,(116097/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(61853/500000)⟩, ⟨areaIndex (3,7,8),true,(12411/125000)⟩, ⟨areaIndex (2,7,9),true,(159291/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 145, 10, 152, 48, 180, 177],⟨areaIndex (0,5,8),true,(2078/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[2, 33, 11, 150, 53, 31],⟨areaIndex (1,3,8),true,(139219/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 12],⟨areaIndex (1,3,5),true,(711203/1000000)⟩⟩, .regular ⟨.polynomial 15,[15, 13],⟨areaIndex (2,3,5),true,(723939/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[191, 179, 16],⟨areaIndex (0,2,8),true,(303801/1000000)⟩⟩, .regular ⟨.polynomial 17,[192, 179, 16],⟨areaIndex (0,2,9),true,(345291/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[187, 5, 155],⟨areaIndex (0,3,5),true,(19937/62500)⟩⟩, .regular ⟨.polynomial 19,[5, 169, 159],⟨areaIndex (1,3,4),true,(325219/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[170, 15, 151],⟨areaIndex (1,4,9),true,(168859/500000)⟩⟩, .regular ⟨.polynomial 36,[36, 165, 18],⟨areaIndex (2,4,5),true,(16141/50000)⟩⟩,
   .regular ⟨.polynomial 21,[168, 16, 153],⟨areaIndex (2,4,9),true,(168399/500000)⟩⟩, .regular ⟨.polynomial 22,[167, 22, 37],⟨areaIndex (2,5,9),true,(15927/40000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(15927/40000)⟩, ⟨areaIndex (2,4,9),true,(168399/500000)⟩, ⟨areaIndex (2,4,5),true,(16141/50000)⟩,
   ⟨areaIndex (1,4,9),true,(168859/500000)⟩, ⟨areaIndex (1,3,4),true,(325219/1000000)⟩, ⟨areaIndex (0,3,5),true,(19937/62500)⟩,
   ⟨areaIndex (0,2,9),true,(345291/1000000)⟩, ⟨areaIndex (0,2,8),true,(303801/1000000)⟩, ⟨areaIndex (2,3,5),true,(723939/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(711203/1000000)⟩, ⟨areaIndex (1,3,8),true,(139219/1000000)⟩, ⟨areaIndex (0,5,8),true,(2078/15625)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 23,[164, 22, 157],⟨areaIndex (3,4,7),true,(35661/125000)⟩⟩, .regular ⟨.polynomial 24,[162, 23, 45],⟨areaIndex (3,5,7),true,(291399/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[159, 157, 22],⟨areaIndex (4,7,9),true,(302097/1000000)⟩⟩, .regular ⟨.polynomial 44,[12, 25, 45, 164, 16],⟨areaIndex (1,3,8),true,(69813/500000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 167, 175, 170, 29],⟨areaIndex (3,5,9),true,(112081/1000000)⟩⟩, .regular ⟨.polynomial 27,[13, 27, 22, 166, 18],⟨areaIndex (2,3,8),true,(142439/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[211, 14, 11, 189, 154],⟨areaIndex (0,2,5),true,(19591/200000)⟩⟩, .regular ⟨.polynomial 1,[190, 5, 16, 175, 138],⟨areaIndex (1,5,7),true,(51401/500000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 194, 3, 207, 179, 197, 152],⟨areaIndex (0,3,7),true,(9491/100000)⟩⟩, .regular ⟨.polynomial 38,[172, 16, 10, 202, 180, 49, 34],⟨areaIndex (0,8,9),true,(100709/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 180, 32, 12, 171, 49, 35],⟨areaIndex (5,7,8),true,(101821/1000000)⟩⟩, .regular ⟨.polynomial 40,[8, 4, 197, 13, 45, 179, 155],⟨areaIndex (0,4,7),true,(23669/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(23669/250000)⟩, ⟨areaIndex (5,7,8),true,(101821/1000000)⟩, ⟨areaIndex (0,8,9),true,(100709/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(9491/100000)⟩, ⟨areaIndex (1,5,7),true,(51401/500000)⟩, ⟨areaIndex (0,2,5),true,(19591/200000)⟩,
   ⟨areaIndex (2,3,8),true,(142439/1000000)⟩, ⟨areaIndex (3,5,9),true,(112081/1000000)⟩, ⟨areaIndex (1,3,8),true,(69813/500000)⟩,
   ⟨areaIndex (4,7,9),true,(302097/1000000)⟩, ⟨areaIndex (3,5,7),true,(291399/1000000)⟩, ⟨areaIndex (3,4,7),true,(35661/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 4,[16, 180, 11, 195, 187, 20, 38],⟨areaIndex (1,3,7),true,(18411/100000)⟩⟩, .regular ⟨.polynomial 29,[188, 13, 10, 196, 16, 181, 39],⟨areaIndex (1,7,9),true,(143209/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[49, 175, 184, 19, 21, 180, 145],⟨areaIndex (0,4,8),true,(18783/200000)⟩⟩, .regular ⟨.polynomial 5,[200, 36, 23, 190, 198, 14, 163],⟨areaIndex (2,4,7),true,(13301/125000)⟩⟩,
   .regular ⟨.polynomial 6,[25, 202, 21, 2, 221, 28, 169],⟨areaIndex (5,7,9),true,(18519/125000)⟩⟩, .regular ⟨.polynomial 30,[32, 8, 4],⟨areaIndex (0,1,3),true,(403313/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[33, 204, 4],⟨areaIndex (0,1,9),true,(180251/500000)⟩⟩, .regular ⟨.polynomial 32,[218, 7, 3],⟨areaIndex (0,2,4),true,(73521/250000)⟩⟩,
   .regular ⟨.polynomial 42,[5, 10, 175],⟨areaIndex (0,4,9),true,(35953/125000)⟩⟩, .regular ⟨.polynomial 45,[169, 17, 182],⟨areaIndex (1,5,8),false,(189387/250000)⟩⟩,
   .regular ⟨.polynomial 8,[14, 8, 5],⟨areaIndex (1,5,9),true,(394163/1000000)⟩⟩, .regular ⟨.polynomial 9,[17, 193, 187],⟨areaIndex (2,3,4),true,(328439/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(328439/1000000)⟩, ⟨areaIndex (1,5,9),true,(394163/1000000)⟩, ⟨areaIndex (1,5,8),false,(189387/250000)⟩,
   ⟨areaIndex (0,4,9),true,(35953/125000)⟩, ⟨areaIndex (0,2,4),true,(73521/250000)⟩, ⟨areaIndex (0,1,9),true,(180251/500000)⟩,
   ⟨areaIndex (0,1,3),true,(403313/1000000)⟩, ⟨areaIndex (5,7,9),true,(18519/125000)⟩, ⟨areaIndex (2,4,7),true,(13301/125000)⟩,
   ⟨areaIndex (0,4,8),true,(18783/200000)⟩, ⟨areaIndex (1,7,9),true,(143209/1000000)⟩, ⟨areaIndex (1,3,7),true,(18411/100000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 33,[155, 18, 185],⟨areaIndex (2,5,8),false,(671561/1000000)⟩⟩, .regular ⟨.polynomial 10,[9, 193, 46],⟨areaIndex (2,4,5),true,(161557/500000)⟩⟩,
   .regular ⟨.polynomial 11,[194, 49, 9],⟨areaIndex (2,5,9),true,(400443/1000000)⟩⟩, .regular ⟨.polynomial 43,[188, 49, 16],⟨areaIndex (3,5,7),true,(294109/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[36],⟨areaIndex (3,4,5),false,(276061/1000000)⟩⟩, .regular ⟨.polynomial 13,[5],⟨areaIndex (2,4,5),false,(671561/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[4],⟨areaIndex (2,3,4),false,(338443/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[183, 206, 19, 46, 38, 212, 201],⟨areaIndex (2,7,8),true,(117837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[184, 207, 20, 47, 38, 212, 33],⟨areaIndex (2,7,9),true,(40279/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[184, 0, 219, 232, 226, 27, 192],⟨areaIndex (3,7,8),true,(797/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[185, 1, 220, 233, 226, 8, 192],⟨areaIndex (4,5,7),true,(30959/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[185, 199, 20, 228, 221, 47, 32],⟨areaIndex (7,8,9),true,(3633/31250)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(3633/31250)⟩, ⟨areaIndex (4,5,7),true,(30959/250000)⟩, ⟨areaIndex (3,7,8),true,(797/8000)⟩,
   ⟨areaIndex (2,7,9),true,(40279/250000)⟩, ⟨areaIndex (2,7,8),true,(117837/1000000)⟩, ⟨areaIndex (2,3,4),false,(338443/500000)⟩,
   ⟨areaIndex (2,4,5),false,(671561/1000000)⟩, ⟨areaIndex (3,4,5),false,(276061/1000000)⟩, ⟨areaIndex (3,5,7),true,(294109/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(400443/1000000)⟩, ⟨areaIndex (2,4,5),true,(161557/500000)⟩, ⟨areaIndex (2,5,8),false,(671561/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[185, 197, 47, 229, 17, 213, 13],⟨areaIndex (1,8,9),true,(38271/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[15, 26, 53, 29, 222, 45, 31],⟨areaIndex (2,3,7),true,(93607/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 202, 208, 32, 220, 25, 213],⟨areaIndex (1,7,8),true,(105517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[170, 11, 207, 1, 245, 21, 244],⟨areaIndex (0,1,7),true,(62409/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 5, 208, 24, 9, 11],⟨areaIndex (3,4,7),false,(519639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 6, 209, 25, 172, 207],⟨areaIndex (3,5,7),false,(156201/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[17, 31, 10, 210, 213, 37, 201],⟨areaIndex (3,7,9),true,(24087/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 200, 9, 207, 48, 235, 232],⟨areaIndex (0,5,8),true,(26689/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[2, 33, 10, 205, 53, 31],⟨areaIndex (1,3,8),true,(28161/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 34, 11, 206, 216, 18, 12],⟨areaIndex (2,8,9),true,(951/6250)⟩⟩,
   .regular ⟨.polynomial 14,[7, 12],⟨areaIndex (1,3,5),true,(88999/125000)⟩⟩, .regular ⟨.polynomial 15,[15, 13],⟨areaIndex (2,3,5),true,(90539/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(90539/125000)⟩, ⟨areaIndex (1,3,5),true,(88999/125000)⟩, ⟨areaIndex (2,8,9),true,(951/6250)⟩,
   ⟨areaIndex (1,3,8),true,(28161/200000)⟩, ⟨areaIndex (0,5,8),true,(26689/200000)⟩, ⟨areaIndex (3,7,9),true,(24087/250000)⟩,
   ⟨areaIndex (3,5,7),false,(156201/250000)⟩, ⟨areaIndex (3,4,7),false,(519639/1000000)⟩, ⟨areaIndex (0,1,7),true,(62409/500000)⟩,
   ⟨areaIndex (1,7,8),true,(105517/1000000)⟩, ⟨areaIndex (2,3,7),true,(93607/500000)⟩, ⟨areaIndex (1,8,9),true,(38271/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 16,[247, 235, 16],⟨areaIndex (0,2,8),true,(303837/1000000)⟩⟩, .regular ⟨.polynomial 17,[248, 235, 16],⟨areaIndex (0,2,9),true,(86779/250000)⟩⟩,
   .regular ⟨.polynomial 18,[243, 6, 211],⟨areaIndex (0,3,5),true,(63889/200000)⟩⟩, .regular ⟨.polynomial 19,[6, 225, 215],⟨areaIndex (1,3,4),true,(65361/200000)⟩⟩,
   .regular ⟨.polynomial 20,[226, 15, 207],⟨areaIndex (1,4,9),true,(84771/250000)⟩⟩, .regular ⟨.polynomial 36,[37, 221, 18],⟨areaIndex (2,4,5),true,(80811/250000)⟩⟩,
   .regular ⟨.polynomial 21,[224, 8, 209],⟨areaIndex (2,4,9),true,(4227/12500)⟩⟩, .regular ⟨.polynomial 22,[223, 22, 38],⟨areaIndex (2,5,9),true,(100567/250000)⟩⟩,
   .regular ⟨.polynomial 23,[220, 22, 213],⟨areaIndex (3,4,7),true,(457/1600)⟩⟩, .regular ⟨.polynomial 24,[218, 23, 46],⟨areaIndex (3,5,7),true,(147223/500000)⟩⟩,
   .regular ⟨.polynomial 25,[215, 213, 22],⟨areaIndex (4,7,9),true,(18891/62500)⟩⟩, .regular ⟨.polynomial 44,[12, 25, 46, 220, 17],⟨areaIndex (1,3,8),true,(140931/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(140931/1000000)⟩, ⟨areaIndex (4,7,9),true,(18891/62500)⟩, ⟨areaIndex (3,5,7),true,(147223/500000)⟩,
   ⟨areaIndex (3,4,7),true,(457/1600)⟩, ⟨areaIndex (2,5,9),true,(100567/250000)⟩, ⟨areaIndex (2,4,9),true,(4227/12500)⟩,
   ⟨areaIndex (2,4,5),true,(80811/250000)⟩, ⟨areaIndex (1,4,9),true,(84771/250000)⟩, ⟨areaIndex (1,3,4),true,(65361/200000)⟩,
   ⟨areaIndex (0,3,5),true,(63889/200000)⟩, ⟨areaIndex (0,2,9),true,(86779/250000)⟩, ⟨areaIndex (0,2,8),true,(303837/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 26,[12, 223, 231, 226, 29],⟨areaIndex (3,5,9),true,(112293/1000000)⟩⟩, .regular ⟨.polynomial 27,[13, 27, 23, 222, 19],⟨areaIndex (2,3,8),true,(143357/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[267, 14, 11, 245, 210],⟨areaIndex (0,2,5),true,(6127/62500)⟩⟩, .regular ⟨.polynomial 1,[246, 5, 16, 231, 194],⟨areaIndex (1,5,7),true,(20639/200000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 250, 3, 263, 235, 253, 208],⟨areaIndex (0,3,7),true,(9497/100000)⟩⟩, .regular ⟨.polynomial 38,[228, 16, 10, 258, 236, 50, 34],⟨areaIndex (0,8,9),true,(101109/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 236, 32, 12, 227, 50, 35],⟨areaIndex (5,7,8),true,(2053/20000)⟩⟩, .regular ⟨.polynomial 40,[8, 4, 253, 13, 46, 235, 211],⟨areaIndex (0,4,7),true,(94957/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[16, 236, 11, 251, 243, 20, 38],⟨areaIndex (1,3,7),true,(46279/250000)⟩⟩, .regular ⟨.polynomial 29,[244, 13, 10, 252, 16, 237, 39],⟨areaIndex (1,7,9),true,(72261/500000)⟩⟩,
   .regular ⟨.polynomial 41,[50, 231, 240, 19, 21, 236, 201],⟨areaIndex (0,4,8),true,(47031/500000)⟩⟩, .regular ⟨.polynomial 5,[256, 36, 23, 246, 254, 14, 219],⟨areaIndex (2,4,7),true,(106487/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(106487/1000000)⟩, ⟨areaIndex (0,4,8),true,(47031/500000)⟩, ⟨areaIndex (1,7,9),true,(72261/500000)⟩,
   ⟨areaIndex (1,3,7),true,(46279/250000)⟩, ⟨areaIndex (0,4,7),true,(94957/1000000)⟩, ⟨areaIndex (5,7,8),true,(2053/20000)⟩,
   ⟨areaIndex (0,8,9),true,(101109/1000000)⟩, ⟨areaIndex (0,3,7),true,(9497/100000)⟩, ⟨areaIndex (1,5,7),true,(20639/200000)⟩,
   ⟨areaIndex (0,2,5),true,(6127/62500)⟩, ⟨areaIndex (2,3,8),true,(143357/1000000)⟩, ⟨areaIndex (3,5,9),true,(112293/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 6,[25, 258, 21, 2, 277, 29, 225],⟨areaIndex (5,7,9),true,(74429/500000)⟩⟩, .regular ⟨.polynomial 30,[33, 8, 4],⟨areaIndex (0,1,3),true,(50613/125000)⟩⟩,
   .regular ⟨.polynomial 31,[34, 260, 4],⟨areaIndex (0,1,9),true,(18117/50000)⟩⟩, .regular ⟨.polynomial 32,[274, 7, 3],⟨areaIndex (0,2,4),true,(73611/250000)⟩⟩,
   .regular ⟨.polynomial 42,[5, 10, 231],⟨areaIndex (0,4,9),true,(288171/1000000)⟩⟩, .regular ⟨.polynomial 45,[225, 17, 238],⟨areaIndex (1,5,8),false,(756243/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[14, 8, 5],⟨areaIndex (1,5,9),true,(15863/40000)⟩⟩, .regular ⟨.polynomial 9,[17, 249, 243],⟨areaIndex (2,3,4),true,(329357/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[211, 18, 241],⟨areaIndex (2,5,8),false,(670643/1000000)⟩⟩, .regular ⟨.polynomial 10,[9, 249, 46],⟨areaIndex (2,4,5),true,(323323/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[250, 49, 9],⟨areaIndex (2,5,9),true,(201487/500000)⟩⟩, .regular ⟨.polynomial 43,[244, 49, 16],⟨areaIndex (3,5,7),true,(11811/40000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(11811/40000)⟩, ⟨areaIndex (2,5,9),true,(201487/500000)⟩, ⟨areaIndex (2,4,5),true,(323323/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(670643/1000000)⟩, ⟨areaIndex (2,3,4),true,(329357/1000000)⟩, ⟨areaIndex (1,5,9),true,(15863/40000)⟩,
   ⟨areaIndex (1,5,8),false,(756243/1000000)⟩, ⟨areaIndex (0,4,9),true,(288171/1000000)⟩, ⟨areaIndex (0,2,4),true,(73611/250000)⟩,
   ⟨areaIndex (0,1,9),true,(18117/50000)⟩, ⟨areaIndex (0,1,3),true,(50613/125000)⟩, ⟨areaIndex (5,7,9),true,(74429/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 12,[36],⟨areaIndex (3,4,5),false,(34461/125000)⟩⟩, .regular ⟨.polynomial 13,[5],⟨areaIndex (2,4,5),false,(670643/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[4],⟨areaIndex (2,3,4),false,(676677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[239, 262, 19, 47, 38, 268, 257],⟨areaIndex (2,7,8),true,(117841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[240, 263, 20, 48, 38, 268, 33],⟨areaIndex (2,7,9),true,(40427/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[240, 0, 275, 288, 282, 27, 248],⟨areaIndex (3,7,8),true,(24937/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[241, 1, 276, 289, 282, 8, 248],⟨areaIndex (4,5,7),true,(15483/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[241, 255, 20, 284, 277, 48, 32],⟨areaIndex (7,8,9),true,(23259/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[241, 253, 48, 285, 17, 269, 13],⟨areaIndex (1,8,9),true,(153533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[15, 26, 54, 29, 278, 45, 31],⟨areaIndex (2,3,7),true,(187957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 258, 264, 32, 276, 25, 269],⟨areaIndex (1,7,8),true,(5283/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[226, 11, 263, 1, 301, 21, 300],⟨areaIndex (0,1,7),true,(124981/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(124981/1000000)⟩, ⟨areaIndex (1,7,8),true,(5283/50000)⟩, ⟨areaIndex (2,3,7),true,(187957/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(153533/1000000)⟩, ⟨areaIndex (7,8,9),true,(23259/200000)⟩, ⟨areaIndex (4,5,7),true,(15483/125000)⟩,
   ⟨areaIndex (3,7,8),true,(24937/250000)⟩, ⟨areaIndex (2,7,9),true,(40427/250000)⟩, ⟨areaIndex (2,7,8),true,(117841/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(676677/1000000)⟩, ⟨areaIndex (2,4,5),false,(670643/1000000)⟩, ⟨areaIndex (3,4,5),false,(34461/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 5, 264, 24, 9, 11],⟨areaIndex (3,4,7),false,(51917/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 6, 265, 25, 228, 263],⟨areaIndex (3,5,7),false,(624311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[17, 31, 10, 266, 269, 37, 257],⟨areaIndex (3,7,9),true,(9639/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 256, 9, 263, 48, 291, 288],⟨areaIndex (0,5,8),true,(133563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[2, 33, 10, 261, 53, 31],⟨areaIndex (1,3,8),true,(35333/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 34, 11, 262, 272, 18, 12],⟨areaIndex (2,8,9),true,(3819/25000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 12],⟨areaIndex (1,3,5),true,(356129/500000)⟩⟩, .regular ⟨.polynomial 15,[15, 13],⟨areaIndex (2,3,5),true,(724439/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[303, 291, 16],⟨areaIndex (0,2,8),true,(303841/1000000)⟩⟩, .regular ⟨.polynomial 17,[304, 291, 16],⟨areaIndex (0,2,9),true,(86927/250000)⟩⟩,
   .regular ⟨.polynomial 18,[299, 6, 267],⟨areaIndex (0,3,5),true,(319563/1000000)⟩⟩, .regular ⟨.polynomial 19,[6, 281, 271],⟨areaIndex (1,3,4),true,(81833/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(81833/250000)⟩, ⟨areaIndex (0,3,5),true,(319563/1000000)⟩, ⟨areaIndex (0,2,9),true,(86927/250000)⟩,
   ⟨areaIndex (0,2,8),true,(303841/1000000)⟩, ⟨areaIndex (2,3,5),true,(724439/1000000)⟩, ⟨areaIndex (1,3,5),true,(356129/500000)⟩,
   ⟨areaIndex (2,8,9),true,(3819/25000)⟩, ⟨areaIndex (1,3,8),true,(35333/250000)⟩, ⟨areaIndex (0,5,8),true,(133563/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(9639/100000)⟩, ⟨areaIndex (3,5,7),false,(624311/1000000)⟩, ⟨areaIndex (3,4,7),false,(51917/100000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 20,[282, 15, 263],⟨areaIndex (1,4,9),true,(339533/1000000)⟩⟩, .regular ⟨.polynomial 36,[37, 277, 18],⟨areaIndex (2,4,5),true,(323351/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[280, 8, 265],⟨areaIndex (2,4,9),true,(8469/25000)⟩⟩, .regular ⟨.polynomial 22,[279, 22, 38],⟨areaIndex (2,5,9),true,(201783/500000)⟩⟩,
   .regular ⟨.polynomial 23,[276, 22, 269],⟨areaIndex (3,4,7),true,(71437/250000)⟩⟩, .regular ⟨.polynomial 24,[274, 23, 46],⟨areaIndex (3,5,7),true,(147699/500000)⟩⟩,
   .regular ⟨.polynomial 25,[271, 269, 22],⟨areaIndex (4,7,9),true,(60459/200000)⟩⟩, .regular ⟨.polynomial 44,[12, 25, 46, 276, 17],⟨areaIndex (1,3,8),true,(1131/8000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 279, 287, 282, 29],⟨areaIndex (3,5,9),true,(22469/200000)⟩⟩, .regular ⟨.polynomial 27,[13, 27, 23, 278, 19],⟨areaIndex (2,3,8),true,(2246/15625)⟩⟩,
   .regular ⟨.polynomial 37,[323, 14, 11, 301, 266],⟨areaIndex (0,2,5),true,(19611/200000)⟩⟩, .regular ⟨.polynomial 1,[302, 5, 16, 287, 250],⟨areaIndex (1,5,7),true,(2583/25000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(2583/25000)⟩, ⟨areaIndex (0,2,5),true,(19611/200000)⟩, ⟨areaIndex (2,3,8),true,(2246/15625)⟩,
   ⟨areaIndex (3,5,9),true,(22469/200000)⟩, ⟨areaIndex (1,3,8),true,(1131/8000)⟩, ⟨areaIndex (4,7,9),true,(60459/200000)⟩,
   ⟨areaIndex (3,5,7),true,(147699/500000)⟩, ⟨areaIndex (3,4,7),true,(71437/250000)⟩, ⟨areaIndex (2,5,9),true,(201783/500000)⟩,
   ⟨areaIndex (2,4,9),true,(8469/25000)⟩, ⟨areaIndex (2,4,5),true,(323351/1000000)⟩, ⟨areaIndex (1,4,9),true,(339533/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 28,[16, 306, 3, 319, 291, 309, 264],⟨areaIndex (0,3,7),true,(94989/1000000)⟩⟩, .regular ⟨.polynomial 38,[284, 16, 10, 314, 292, 50, 34],⟨areaIndex (0,8,9),true,(25311/250000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 292, 32, 12, 283, 50, 35],⟨areaIndex (5,7,8),true,(51449/500000)⟩⟩, .regular ⟨.polynomial 40,[8, 4, 309, 13, 46, 291, 267],⟨areaIndex (0,4,7),true,(23759/250000)⟩⟩,
   .regular ⟨.polynomial 4,[16, 292, 11, 307, 299, 20, 38],⟨areaIndex (1,3,7),true,(185477/1000000)⟩⟩, .regular ⟨.polynomial 29,[300, 13, 10, 308, 16, 293, 39],⟨areaIndex (1,7,9),true,(144967/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[50, 287, 296, 19, 21, 292, 257],⟨areaIndex (0,4,8),true,(2941/31250)⟩⟩, .regular ⟨.polynomial 5,[312, 36, 23, 302, 310, 14, 275],⟨areaIndex (2,4,7),true,(106513/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[25, 314, 21, 2, 333, 29, 281],⟨areaIndex (5,7,9),true,(149089/1000000)⟩⟩, .regular ⟨.polynomial 30,[33, 8, 4],⟨areaIndex (0,1,3),true,(405447/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[34, 316, 4],⟨areaIndex (0,1,9),true,(90737/250000)⟩⟩, .regular ⟨.polynomial 32,[330, 7, 3],⟨areaIndex (0,2,4),true,(294549/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(294549/1000000)⟩, ⟨areaIndex (0,1,9),true,(90737/250000)⟩, ⟨areaIndex (0,1,3),true,(405447/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(149089/1000000)⟩, ⟨areaIndex (2,4,7),true,(106513/1000000)⟩, ⟨areaIndex (0,4,8),true,(2941/31250)⟩,
   ⟨areaIndex (1,7,9),true,(144967/1000000)⟩, ⟨areaIndex (1,3,7),true,(185477/1000000)⟩, ⟨areaIndex (0,4,7),true,(23759/250000)⟩,
   ⟨areaIndex (5,7,8),true,(51449/500000)⟩, ⟨areaIndex (0,8,9),true,(25311/250000)⟩, ⟨areaIndex (0,3,7),true,(94989/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 42,[5, 10, 287],⟨areaIndex (0,4,9),true,(72089/250000)⟩⟩, .regular ⟨.polynomial 45,[281, 17, 294],⟨areaIndex (1,5,8),false,(755799/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[14, 8, 5],⟨areaIndex (1,5,9),true,(6209/15625)⟩⟩, .regular ⟨.polynomial 9,[17, 305, 299],⟨areaIndex (2,3,4),true,(20609/62500)⟩⟩,
   .regular ⟨.polynomial 33,[267, 18, 297],⟨areaIndex (2,5,8),false,(41891/62500)⟩⟩, .regular ⟨.polynomial 10,[9, 305, 46],⟨areaIndex (2,4,5),true,(323377/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[306, 49, 9],⟨areaIndex (2,5,9),true,(403797/1000000)⟩⟩, .regular ⟨.polynomial 43,[300, 49, 16],⟨areaIndex (3,5,7),true,(147823/500000)⟩⟩,
   .regular ⟨.polynomial 12,[36],⟨areaIndex (3,4,5),false,(275561/1000000)⟩⟩, .regular ⟨.polynomial 13,[5],⟨areaIndex (2,4,5),false,(41891/62500)⟩⟩,
   .regular ⟨.polynomial 13,[4],⟨areaIndex (2,3,4),false,(676623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[295, 318, 19, 47, 37, 323, 32],⟨areaIndex (2,7,9),true,(40481/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(40481/250000)⟩, ⟨areaIndex (2,3,4),false,(676623/1000000)⟩, ⟨areaIndex (2,4,5),false,(41891/62500)⟩,
   ⟨areaIndex (3,4,5),false,(275561/1000000)⟩, ⟨areaIndex (3,5,7),true,(147823/500000)⟩, ⟨areaIndex (2,5,9),true,(403797/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(323377/1000000)⟩, ⟨areaIndex (2,5,8),false,(41891/62500)⟩, ⟨areaIndex (2,3,4),true,(20609/62500)⟩,
   ⟨areaIndex (1,5,9),true,(6209/15625)⟩, ⟨areaIndex (1,5,8),false,(755799/1000000)⟩, ⟨areaIndex (0,4,9),true,(72089/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[295, 0, 330, 343, 337, 26, 303],⟨areaIndex (3,7,8),true,(99799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[296, 1, 331, 344, 337, 7, 303],⟨areaIndex (4,5,7),true,(123871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[296, 310, 19, 339, 332, 47, 31],⟨areaIndex (7,8,9),true,(7269/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[296, 308, 47, 340, 16, 324, 12],⟨areaIndex (1,8,9),true,(76841/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[14, 25, 53, 28, 333, 44, 30],⟨areaIndex (2,3,7),true,(188211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 313, 319, 31, 331, 24, 324],⟨areaIndex (1,7,8),true,(10571/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[281, 10, 318, 1, 356, 20, 355],⟨areaIndex (0,1,7),true,(125037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 5, 319, 23, 8, 10],⟨areaIndex (3,4,7),false,(259503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 6, 320, 24, 283, 318],⟨areaIndex (3,5,7),false,(624113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[16, 30, 65, 321, 324, 36, 312],⟨areaIndex (3,7,9),true,(96401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 311, 9, 318, 47, 346, 343],⟨areaIndex (0,5,8),true,(133597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[2, 32, 10, 316, 52, 30],⟨areaIndex (1,3,8),true,(35383/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(35383/250000)⟩, ⟨areaIndex (0,5,8),true,(133597/1000000)⟩, ⟨areaIndex (3,7,9),true,(96401/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(624113/1000000)⟩, ⟨areaIndex (3,4,7),false,(259503/500000)⟩, ⟨areaIndex (0,1,7),true,(125037/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(10571/100000)⟩, ⟨areaIndex (2,3,7),true,(188211/1000000)⟩, ⟨areaIndex (1,8,9),true,(76841/500000)⟩,
   ⟨areaIndex (7,8,9),true,(7269/62500)⟩, ⟨areaIndex (4,5,7),true,(123871/1000000)⟩, ⟨areaIndex (3,7,8),true,(99799/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 33, 11, 317, 327, 17, 12],⟨areaIndex (2,8,9),true,(19121/125000)⟩⟩, .regular ⟨.polynomial 14,[7, 12],⟨areaIndex (1,3,5),true,(712359/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[70, 13],⟨areaIndex (2,3,5),true,(72449/100000)⟩⟩, .regular ⟨.polynomial 17,[358, 345, 15],⟨areaIndex (0,2,9),true,(86981/250000)⟩⟩,
   .regular ⟨.polynomial 18,[353, 5, 321],⟨areaIndex (0,3,5),true,(319597/1000000)⟩⟩, .regular ⟨.polynomial 19,[5, 335, 325],⟨areaIndex (1,3,4),true,(81883/250000)⟩⟩,
   .regular ⟨.polynomial 20,[336, 14, 317],⟨areaIndex (1,4,9),true,(169841/500000)⟩⟩, .regular ⟨.polynomial 36,[35, 331, 17],⟨areaIndex (2,4,5),true,(40423/125000)⟩⟩,
   .regular ⟨.polynomial 21,[334, 7, 319],⟨areaIndex (2,4,9),true,(42371/125000)⟩⟩, .regular ⟨.polynomial 22,[333, 21, 36],⟨areaIndex (2,5,9),true,(404013/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[330, 21, 323],⟨areaIndex (3,4,7),true,(285799/1000000)⟩⟩, .regular ⟨.polynomial 24,[328, 22, 44],⟨areaIndex (3,5,7),true,(295697/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(295697/1000000)⟩, ⟨areaIndex (3,4,7),true,(285799/1000000)⟩, ⟨areaIndex (2,5,9),true,(404013/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(42371/125000)⟩, ⟨areaIndex (2,4,5),true,(40423/125000)⟩, ⟨areaIndex (1,4,9),true,(169841/500000)⟩,
   ⟨areaIndex (1,3,4),true,(81883/250000)⟩, ⟨areaIndex (0,3,5),true,(319597/1000000)⟩, ⟨areaIndex (0,2,9),true,(86981/250000)⟩,
   ⟨areaIndex (2,3,5),true,(72449/100000)⟩, ⟨areaIndex (1,3,5),true,(712359/1000000)⟩, ⟨areaIndex (2,8,9),true,(19121/125000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 25,[325, 323, 21],⟨areaIndex (4,7,9),true,(9447/31250)⟩⟩, .regular ⟨.polynomial 44,[11, 24, 44, 330, 16],⟨areaIndex (1,3,8),true,(35387/250000)⟩⟩,
   .regular ⟨.polynomial 26,[11, 333, 341, 336, 27],⟨areaIndex (3,5,9),true,(112361/1000000)⟩⟩, .regular ⟨.polynomial 27,[12, 26, 22, 332, 18],⟨areaIndex (2,3,8),true,(28779/200000)⟩⟩,
   .regular ⟨.polynomial 37,[377, 13, 11, 355, 320],⟨areaIndex (0,2,5),true,(98063/1000000)⟩⟩, .regular ⟨.polynomial 1,[356, 5, 15, 341, 304],⟨areaIndex (1,5,7),true,(103361/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 360, 3, 373, 345, 363, 318],⟨areaIndex (0,3,7),true,(18999/200000)⟩⟩, .regular ⟨.polynomial 38,[338, 70, 10, 368, 346, 48, 32],⟨areaIndex (0,8,9),true,(101287/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 346, 31, 12, 337, 48, 33],⟨areaIndex (5,7,8),true,(5149/50000)⟩⟩, .regular ⟨.polynomial 40,[8, 4, 363, 13, 44, 345, 321],⟨areaIndex (0,4,7),true,(47531/500000)⟩⟩,
   .regular ⟨.polynomial 4,[16, 346, 11, 361, 353, 19, 36],⟨areaIndex (1,3,7),true,(92813/500000)⟩⟩, .regular ⟨.polynomial 29,[354, 13, 10, 362, 16, 347, 37],⟨areaIndex (1,7,9),true,(29027/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(29027/200000)⟩, ⟨areaIndex (1,3,7),true,(92813/500000)⟩, ⟨areaIndex (0,4,7),true,(47531/500000)⟩,
   ⟨areaIndex (5,7,8),true,(5149/50000)⟩, ⟨areaIndex (0,8,9),true,(101287/1000000)⟩, ⟨areaIndex (0,3,7),true,(18999/200000)⟩,
   ⟨areaIndex (1,5,7),true,(103361/1000000)⟩, ⟨areaIndex (0,2,5),true,(98063/1000000)⟩, ⟨areaIndex (2,3,8),true,(28779/200000)⟩,
   ⟨areaIndex (3,5,9),true,(112361/1000000)⟩, ⟨areaIndex (1,3,8),true,(35387/250000)⟩, ⟨areaIndex (4,7,9),true,(9447/31250)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 41,[48, 341, 350, 19, 75, 346, 311],⟨areaIndex (0,4,8),true,(47063/500000)⟩⟩, .regular ⟨.polynomial 5,[366, 35, 22, 356, 364, 14, 329],⟨areaIndex (2,4,7),true,(106523/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[24, 368, 21, 2, 387, 28, 335],⟨areaIndex (5,7,9),true,(149173/1000000)⟩⟩, .regular ⟨.polynomial 30,[32, 8, 4],⟨areaIndex (0,1,3),true,(202829/500000)⟩⟩,
   .regular ⟨.polynomial 31,[33, 370, 4],⟨areaIndex (0,1,9),true,(90793/250000)⟩⟩, .regular ⟨.polynomial 32,[384, 7, 3],⟨areaIndex (0,2,4),true,(58917/200000)⟩⟩,
   .regular ⟨.polynomial 42,[5, 10, 341],⟨areaIndex (0,4,9),true,(288413/1000000)⟩⟩, .regular ⟨.polynomial 45,[335, 17, 348],⟨areaIndex (1,5,8),false,(377813/500000)⟩⟩,
   .regular ⟨.polynomial 8,[14, 8, 5],⟨areaIndex (1,5,9),true,(397669/1000000)⟩⟩, .regular ⟨.polynomial 9,[17, 359, 353],⟨areaIndex (2,3,4),true,(65979/200000)⟩⟩,
   .regular ⟨.polynomial 33,[321, 18, 351],⟨areaIndex (2,5,8),false,(134021/200000)⟩⟩, .regular ⟨.polynomial 10,[9, 359, 45],⟨areaIndex (2,4,5),true,(161697/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(161697/500000)⟩, ⟨areaIndex (2,5,8),false,(134021/200000)⟩, ⟨areaIndex (2,3,4),true,(65979/200000)⟩,
   ⟨areaIndex (1,5,9),true,(397669/1000000)⟩, ⟨areaIndex (1,5,8),false,(377813/500000)⟩, ⟨areaIndex (0,4,9),true,(288413/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(58917/200000)⟩, ⟨areaIndex (0,1,9),true,(90793/250000)⟩, ⟨areaIndex (0,1,3),true,(202829/500000)⟩,
   ⟨areaIndex (5,7,9),true,(149173/1000000)⟩, ⟨areaIndex (2,4,7),true,(106523/1000000)⟩, ⟨areaIndex (0,4,8),true,(47063/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 11,[360, 48, 9],⟨areaIndex (2,5,9),true,(404097/1000000)⟩⟩, .regular ⟨.polynomial 43,[354, 48, 16],⟨areaIndex (3,5,7),true,(295779/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[35],⟨areaIndex (3,4,5),false,(27551/100000)⟩⟩, .regular ⟨.polynomial 13,[5],⟨areaIndex (2,4,5),false,(134021/200000)⟩⟩,
   .regular ⟨.polynomial 13,[4],⟨areaIndex (2,3,4),false,(338303/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[349, 372, 19, 46, 37, 377, 32],⟨areaIndex (2,7,9),true,(81/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[349, 0, 384, 397, 391, 26, 357],⟨areaIndex (3,7,8),true,(4991/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[350, 1, 385, 398, 391, 7, 357],⟨areaIndex (4,5,7),true,(61937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[350, 364, 19, 393, 386, 46, 31],⟨areaIndex (7,8,9),true,(116307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[350, 362, 46, 394, 16, 378, 12],⟨areaIndex (1,8,9),true,(153737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[14, 25, 52, 28, 387, 43, 30],⟨areaIndex (2,3,7),true,(37661/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 367, 373, 31, 385, 24, 378],⟨areaIndex (1,7,8),true,(105731/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(105731/1000000)⟩, ⟨areaIndex (2,3,7),true,(37661/200000)⟩, ⟨areaIndex (1,8,9),true,(153737/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(116307/1000000)⟩, ⟨areaIndex (4,5,7),true,(61937/500000)⟩, ⟨areaIndex (3,7,8),true,(4991/50000)⟩,
   ⟨areaIndex (2,7,9),true,(81/500)⟩, ⟨areaIndex (2,3,4),false,(338303/500000)⟩, ⟨areaIndex (2,4,5),false,(134021/200000)⟩,
   ⟨areaIndex (3,4,5),false,(27551/100000)⟩, ⟨areaIndex (3,5,7),true,(295779/1000000)⟩, ⟨areaIndex (2,5,9),true,(404097/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[335, 10, 372, 1, 410, 20, 409],⟨areaIndex (0,1,7),true,(62529/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 5, 373, 23, 8, 10],⟨areaIndex (3,4,7),false,(16217/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 6, 374, 24, 337, 372],⟨areaIndex (3,5,7),false,(124807/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[16, 30, 119, 375, 378, 36, 366],⟨areaIndex (3,7,9),true,(24101/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 365, 9, 372, 47, 400, 397],⟨areaIndex (0,5,8),true,(16701/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[2, 32, 10, 370, 51, 30],⟨areaIndex (1,3,8),true,(35403/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 33, 11, 371, 381, 17, 12],⟨areaIndex (2,8,9),true,(30609/200000)⟩⟩, .regular ⟨.polynomial 14,[7, 12],⟨areaIndex (1,3,5),true,(712401/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[124, 13],⟨areaIndex (2,3,5),true,(724511/1000000)⟩⟩, .regular ⟨.polynomial 17,[412, 399, 15],⟨areaIndex (0,2,9),true,(87/250)⟩⟩,
   .regular ⟨.polynomial 18,[407, 5, 375],⟨areaIndex (0,3,5),true,(39951/125000)⟩⟩, .regular ⟨.polynomial 19,[5, 389, 379],⟨areaIndex (1,3,4),true,(81903/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(81903/250000)⟩, ⟨areaIndex (0,3,5),true,(39951/125000)⟩, ⟨areaIndex (0,2,9),true,(87/250)⟩,
   ⟨areaIndex (2,3,5),true,(724511/1000000)⟩, ⟨areaIndex (1,3,5),true,(712401/1000000)⟩, ⟨areaIndex (2,8,9),true,(30609/200000)⟩,
   ⟨areaIndex (1,3,8),true,(35403/250000)⟩, ⟨areaIndex (0,5,8),true,(16701/125000)⟩, ⟨areaIndex (3,7,9),true,(24101/250000)⟩,
   ⟨areaIndex (3,5,7),false,(124807/200000)⟩, ⟨areaIndex (3,4,7),false,(16217/31250)⟩, ⟨areaIndex (0,1,7),true,(62529/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 20,[390, 14, 371],⟨areaIndex (1,4,9),true,(339737/1000000)⟩⟩, .regular ⟨.polynomial 36,[35, 385, 17],⟨areaIndex (2,4,5),true,(323397/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[388, 7, 373],⟨areaIndex (2,4,9),true,(67809/200000)⟩⟩, .regular ⟨.polynomial 22,[387, 21, 36],⟨areaIndex (2,5,9),true,(404173/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[384, 21, 377],⟨areaIndex (3,4,7),true,(14291/50000)⟩⟩, .regular ⟨.polynomial 24,[382, 22, 44],⟨areaIndex (3,5,7),true,(1479/5000)⟩⟩,
   .regular ⟨.polynomial 25,[379, 377, 21],⟨areaIndex (4,7,9),true,(302307/1000000)⟩⟩, .regular ⟨.polynomial 44,[11, 24, 44, 384, 16],⟨areaIndex (1,3,8),true,(70809/500000)⟩⟩,
   .regular ⟨.polynomial 26,[11, 387, 395, 390, 27],⟨areaIndex (3,5,9),true,(112367/1000000)⟩⟩, .regular ⟨.polynomial 27,[12, 26, 22, 386, 18],⟨areaIndex (2,3,8),true,(28791/200000)⟩⟩,
   .regular ⟨.polynomial 37,[431, 13, 11, 409, 374],⟨areaIndex (0,2,5),true,(49033/500000)⟩⟩, .regular ⟨.polynomial 1,[410, 5, 15, 395, 358],⟨areaIndex (1,5,7),true,(6461/62500)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(6461/62500)⟩, ⟨areaIndex (0,2,5),true,(49033/500000)⟩, ⟨areaIndex (2,3,8),true,(28791/200000)⟩,
   ⟨areaIndex (3,5,9),true,(112367/1000000)⟩, ⟨areaIndex (1,3,8),true,(70809/500000)⟩, ⟨areaIndex (4,7,9),true,(302307/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(1479/5000)⟩, ⟨areaIndex (3,4,7),true,(14291/50000)⟩, ⟨areaIndex (2,5,9),true,(404173/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(67809/200000)⟩, ⟨areaIndex (2,4,5),true,(323397/1000000)⟩, ⟨areaIndex (1,4,9),true,(339737/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 28,[15, 414, 3, 427, 399, 417, 372],⟨areaIndex (0,3,7),true,(47499/500000)⟩⟩, .regular ⟨.polynomial 38,[392, 124, 10, 422, 400, 48, 32],⟨areaIndex (0,8,9),true,(50651/500000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 400, 31, 12, 391, 48, 33],⟨areaIndex (5,7,8),true,(10301/100000)⟩⟩, .regular ⟨.polynomial 40,[8, 4, 417, 13, 44, 399, 375],⟨areaIndex (0,4,7),true,(9507/100000)⟩⟩,
   .regular ⟨.polynomial 4,[16, 400, 11, 415, 407, 19, 36],⟨areaIndex (1,3,7),true,(37137/200000)⟩⟩, .regular ⟨.polynomial 29,[408, 13, 10, 416, 16, 401, 37],⟨areaIndex (1,7,9),true,(72599/500000)⟩⟩,
   .regular ⟨.polynomial 41,[48, 395, 404, 19, 129, 400, 365],⟨areaIndex (0,4,8),true,(94131/1000000)⟩⟩, .regular ⟨.polynomial 5,[420, 35, 22, 410, 418, 14, 383],⟨areaIndex (2,4,7),true,(106527/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[24, 422, 21, 2, 441, 28, 389],⟨areaIndex (5,7,9),true,(29841/200000)⟩⟩, .regular ⟨.polynomial 30,[32, 8, 4],⟨areaIndex (0,1,3),true,(405741/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[3, 8, 393],⟨areaIndex (0,4,9),true,(288433/1000000)⟩⟩, .regular ⟨.polynomial 45,[387, 15, 400],⟨areaIndex (1,5,8),false,(188889/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(188889/250000)⟩, ⟨areaIndex (0,4,9),true,(288433/1000000)⟩, ⟨areaIndex (0,1,3),true,(405741/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(29841/200000)⟩, ⟨areaIndex (2,4,7),true,(106527/1000000)⟩, ⟨areaIndex (0,4,8),true,(94131/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(72599/500000)⟩, ⟨areaIndex (1,3,7),true,(37137/200000)⟩, ⟨areaIndex (0,4,7),true,(9507/100000)⟩,
   ⟨areaIndex (5,7,8),true,(10301/100000)⟩, ⟨areaIndex (0,8,9),true,(50651/500000)⟩, ⟨areaIndex (0,3,7),true,(47499/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 9,[14, 410, 404],⟨areaIndex (2,3,4),true,(65991/200000)⟩⟩, .regular ⟨.polynomial 10,[5, 409, 41],⟨areaIndex (2,4,5),true,(323401/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[410, 44, 5],⟨areaIndex (2,5,9),true,(80841/200000)⟩⟩, .regular ⟨.polynomial 43,[404, 44, 12],⟨areaIndex (3,5,7),true,(29583/100000)⟩⟩,
   .regular ⟨.polynomial 12,[31],⟨areaIndex (3,4,5),false,(275489/1000000)⟩⟩, .regular ⟨.polynomial 13,[4],⟨areaIndex (2,4,5),false,(134009/200000)⟩⟩,
   .regular ⟨.polynomial 13,[4],⟨areaIndex (2,3,4),false,(676599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[399, 422, 15, 42, 33, 427, 28],⟨areaIndex (2,7,9),true,(162027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[399, 0, 434, 447, 441, 22, 407],⟨areaIndex (3,7,8),true,(24957/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[400, 1, 435, 448, 441, 7, 407],⟨areaIndex (4,5,7),true,(991/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[10, 19, 46, 22, 435, 37, 24],⟨areaIndex (2,3,7),true,(23543/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[382, 7, 419, 0, 457, 13, 456],⟨areaIndex (0,1,7),true,(125067/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(125067/1000000)⟩, ⟨areaIndex (2,3,7),true,(23543/125000)⟩, ⟨areaIndex (4,5,7),true,(991/8000)⟩,
   ⟨areaIndex (3,7,8),true,(24957/250000)⟩, ⟨areaIndex (2,7,9),true,(162027/1000000)⟩, ⟨areaIndex (2,3,4),false,(676599/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(134009/200000)⟩, ⟨areaIndex (3,4,5),false,(275489/1000000)⟩, ⟨areaIndex (3,5,7),true,(29583/100000)⟩,
   ⟨areaIndex (2,5,9),true,(80841/200000)⟩, ⟨areaIndex (2,4,5),true,(323401/1000000)⟩, ⟨areaIndex (2,3,4),true,(65991/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[6, 2, 420, 16, 5, 7],⟨areaIndex (3,4,7),false,(518919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[7, 3, 421, 17, 384, 419],⟨areaIndex (3,5,7),false,(124801/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 411, 5, 418, 39, 446, 443],⟨areaIndex (0,5,8),true,(33403/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[1, 24, 6, 416, 426, 12, 7],⟨areaIndex (2,8,9),true,(76537/500000)⟩⟩,
   .regular ⟨.polynomial 15,[168, 7],⟨areaIndex (2,3,5),true,(724519/1000000)⟩⟩, .regular ⟨.polynomial 17,[456, 443, 9],⟨areaIndex (0,2,9),true,(348027/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[451, 3, 419],⟨areaIndex (0,3,5),true,(79903/250000)⟩⟩, .regular ⟨.polynomial 36,[23, 427, 9],⟨areaIndex (2,4,5),true,(161701/500000)⟩⟩,
   .regular ⟨.polynomial 21,[430, 4, 415],⟨areaIndex (2,4,9),true,(169537/500000)⟩⟩, .regular ⟨.polynomial 23,[425, 12, 418],⟨areaIndex (3,4,7),true,(71457/250000)⟩⟩,
   .regular ⟨.polynomial 24,[423, 13, 31],⟨areaIndex (3,5,7),true,(147919/500000)⟩⟩, .regular ⟨.polynomial 27,[6, 14, 12, 424, 9],⟨areaIndex (2,3,8),true,(71989/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(71989/500000)⟩, ⟨areaIndex (3,5,7),true,(147919/500000)⟩, ⟨areaIndex (3,4,7),true,(71457/250000)⟩,
   ⟨areaIndex (2,4,9),true,(169537/500000)⟩, ⟨areaIndex (2,4,5),true,(161701/500000)⟩, ⟨areaIndex (0,3,5),true,(79903/250000)⟩,
   ⟨areaIndex (0,2,9),true,(348027/1000000)⟩, ⟨areaIndex (2,3,5),true,(724519/1000000)⟩, ⟨areaIndex (2,8,9),true,(76537/500000)⟩,
   ⟨areaIndex (0,5,8),true,(33403/250000)⟩, ⟨areaIndex (3,5,7),false,(124801/200000)⟩, ⟨areaIndex (3,4,7),false,(518919/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 37,[469, 7, 5, 447, 412],⟨areaIndex (0,2,5),true,(98067/1000000)⟩⟩, .regular ⟨.polynomial 39,[2, 435, 16, 5, 426, 29, 18],⟨areaIndex (5,7,8),true,(103021/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[43, 1, 452, 6, 27, 434, 410],⟨areaIndex (0,4,7),true,(95073/1000000)⟩⟩, .regular ⟨.polynomial 5,[452, 17, 10, 442, 450, 5, 415],⟨areaIndex (2,4,7),true,(106529/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[4, 438, 432],⟨areaIndex (2,3,4),true,(164989/500000)⟩⟩, .regular ⟨.polynomial 10,[1, 437, 19],⟨areaIndex (2,4,5),true,(80851/250000)⟩⟩,
   .regular ⟨.polynomial 12,[13],⟨areaIndex (3,4,5),false,(275481/1000000)⟩⟩, .regular ⟨.polynomial 13,[2],⟨areaIndex (2,4,5),false,(335011/500000)⟩⟩,
   .regular ⟨.polynomial 13,[2],⟨areaIndex (2,3,4),false,(169149/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[425, 448, 6, 21, 15, 453, 12],⟨areaIndex (2,7,9),true,(81019/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[425, 0, 460, 473, 467, 10, 433],⟨areaIndex (3,7,8),true,(99831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[3, 25, 443, 7, 2, 4],⟨areaIndex (3,4,7),false,(518909/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(518909/1000000)⟩, ⟨areaIndex (3,7,8),true,(99831/1000000)⟩, ⟨areaIndex (2,7,9),true,(81019/500000)⟩,
   ⟨areaIndex (2,3,4),false,(169149/250000)⟩, ⟨areaIndex (2,4,5),false,(335011/500000)⟩, ⟨areaIndex (3,4,5),false,(275481/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(80851/250000)⟩, ⟨areaIndex (2,3,4),true,(164989/500000)⟩, ⟨areaIndex (2,4,7),true,(106529/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(95073/1000000)⟩, ⟨areaIndex (5,7,8),true,(103021/1000000)⟩, ⟨areaIndex (0,2,5),true,(98067/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 433, 1, 440, 17, 468, 465],⟨areaIndex (0,5,8),true,(133613/1000000)⟩⟩, .regular ⟨.polynomial 18,[470, 0, 438],⟨areaIndex (0,3,5),true,(319613/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[439, 3, 12],⟨areaIndex (3,5,7),true,(73963/250000)⟩⟩, .regular ⟨.polynomial 39,[0, 449, 4, 9, 440, 11, 6],⟨areaIndex (5,7,8),true,(51513/500000)⟩⟩,
   .regular ⟨.polynomial 43,[441, 5, 0],⟨areaIndex (3,5,7),true,(295857/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(295857/1000000)⟩, ⟨areaIndex (5,7,8),true,(51513/500000)⟩, ⟨areaIndex (3,5,7),true,(73963/250000)⟩,
   ⟨areaIndex (0,3,5),true,(319613/1000000)⟩, ⟨areaIndex (0,5,8),true,(133613/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(319613/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(106529/1000000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(295857/1000000)⟩]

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
  have hsub : exported.all (state35.contains) = true := by decide +kernel
  intro e he
  exact hb36 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmppppStage0
