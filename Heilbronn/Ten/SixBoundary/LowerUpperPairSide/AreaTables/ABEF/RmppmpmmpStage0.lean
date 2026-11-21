module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmpStage0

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
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,5,9),false,(153000701191/157000000000)⟩, ⟨areaIndex (1,4,9),false,(894341/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (1,2,4),false,(48513/62500)⟩,
   ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩, ⟨areaIndex (0,3,5),false,(880189/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,8),false,(399115828839/500000000000)⟩, ⟨areaIndex (0,2,4),false,(881867/1000000)⟩, ⟨areaIndex (0,1,9),false,(5713238963653/7850000000000)⟩,
   ⟨areaIndex (0,1,8),false,(369530251669/500000000000)⟩, ⟨areaIndex (0,1,4),false,(3946586753/5000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(105659/1000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (153000701191/157000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (48513/62500) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (399115828839/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881867/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (5713238963653/7850000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (3946586753/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (1,3,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (1,4,9) 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨8,1,3,4,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,0,1,4,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 5 1 3 4 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 7 1 4 8 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 2 0 4 8 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 8 2 3 5 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 4 9 0 1 3 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,2,3,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,4,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,4,8,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,3,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,4,8,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,5,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,4,8,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (3,4,7,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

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

def terms31 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,1,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,3,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,3,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (1,2,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,5,8) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (2,4,5) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,4,9) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 4 9 1 3 7 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,3,4,5)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 0 7 1 2 4 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 7 8 1 3 4 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (0,7,8,9)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (4,7,8,9)

def clause48 : Clause := [(relation48.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 46],⟨areaIndex (4,7,8),false,(280339/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 46, 17],⟨areaIndex (0,4,7),false,(508189/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 46, 17],⟨areaIndex (0,4,8),false,(508189/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 41, 24],⟨areaIndex (1,5,8),false,(402087/500000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 39, 19],⟨areaIndex (1,8,9),false,(522341/1000000)⟩⟩, .regular ⟨.polynomial 5,[64, 39, 62, 46, 10],⟨areaIndex (0,1,9),true,(95809/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 43, 47, 46, 8],⟨areaIndex (1,2,3),true,(101179/1000000)⟩⟩, .regular ⟨.polynomial 7,[64, 22, 54, 42, 9],⟨areaIndex (0,4,8),true,(7109/31250)⟩⟩,
   .regular ⟨.polynomial 8,[48, 23, 43, 31, 10],⟨areaIndex (3,4,8),true,(101179/1000000)⟩⟩, .regular ⟨.polynomial 9,[51, 31, 48, 36, 9],⟨areaIndex (1,5,7),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[60, 26, 55, 34, 8],⟨areaIndex (3,7,9),true,(20423/200000)⟩⟩, .regular ⟨.polynomial 11,[63, 26, 55, 39, 8],⟨areaIndex (2,8,9),true,(20423/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(20423/200000)⟩, ⟨areaIndex (3,7,9),true,(20423/200000)⟩, ⟨areaIndex (1,5,7),true,(93731/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(101179/1000000)⟩, ⟨areaIndex (0,4,8),true,(7109/31250)⟩, ⟨areaIndex (1,2,3),true,(101179/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(95809/1000000)⟩, ⟨areaIndex (1,8,9),false,(522341/1000000)⟩, ⟨areaIndex (1,5,8),false,(402087/500000)⟩,
   ⟨areaIndex (0,4,8),false,(508189/1000000)⟩, ⟨areaIndex (0,4,7),false,(508189/1000000)⟩, ⟨areaIndex (4,7,8),false,(280339/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[47, 32, 45, 3, 11],⟨areaIndex (1,3,8),true,(126121/1000000)⟩⟩, .regular ⟨.polynomial 13,[7, 28, 57, 47, 19],⟨areaIndex (1,8,9),true,(46021/200000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 70, 49, 65, 1, 62, 18],⟨areaIndex (0,5,8),true,(110673/1000000)⟩⟩, .regular ⟨.polynomial 15,[50, 60, 30, 70, 49, 61, 10],⟨areaIndex (0,4,7),true,(37959/200000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 57, 31, 75, 60, 59, 22],⟨areaIndex (1,2,8),true,(122299/1000000)⟩⟩, .regular ⟨.polynomial 17,[49, 50, 39, 0, 44, 4, 13],⟨areaIndex (2,3,7),true,(68637/500000)⟩⟩,
   .regular ⟨.polynomial 18,[76, 33, 67, 52, 72, 41, 24],⟨areaIndex (1,3,8),true,(26457/200000)⟩⟩, .regular ⟨.polynomial 19,[72, 69, 1],⟨areaIndex (0,2,3),true,(161637/500000)⟩⟩,
   .regular ⟨.polynomial 20,[69, 5, 41],⟨areaIndex (0,3,5),true,(296673/1000000)⟩⟩, .regular ⟨.polynomial 21,[71, 66, 10],⟨areaIndex (0,3,9),true,(57623/200000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 28, 67],⟨areaIndex (4,7,9),false,(298697/500000)⟩⟩, .regular ⟨.polynomial 23,[15, 29, 38],⟨areaIndex (0,8,9),false,(559701/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(559701/1000000)⟩, ⟨areaIndex (4,7,9),false,(298697/500000)⟩, ⟨areaIndex (0,3,9),true,(57623/200000)⟩,
   ⟨areaIndex (0,3,5),true,(296673/1000000)⟩, ⟨areaIndex (0,2,3),true,(161637/500000)⟩, ⟨areaIndex (1,3,8),true,(26457/200000)⟩,
   ⟨areaIndex (2,3,7),true,(68637/500000)⟩, ⟨areaIndex (1,2,8),true,(122299/1000000)⟩, ⟨areaIndex (0,4,7),true,(37959/200000)⟩,
   ⟨areaIndex (0,5,8),true,(110673/1000000)⟩, ⟨areaIndex (1,8,9),true,(46021/200000)⟩, ⟨areaIndex (1,3,8),true,(126121/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[27, 5, 45],⟨areaIndex (1,5,8),false,(764889/1000000)⟩⟩, .regular ⟨.polynomial 25,[27, 11, 40],⟨areaIndex (1,4,8),false,(142809/250000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 59, 40],⟨areaIndex (1,5,8),true,(279731/1000000)⟩⟩, .regular ⟨.polynomial 27,[55, 15, 42],⟨areaIndex (2,4,9),true,(57623/200000)⟩⟩,
   .regular ⟨.polynomial 28,[19, 48, 45],⟨areaIndex (3,4,7),true,(287179/1000000)⟩⟩, .support 29 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [83, 5] ⟨areaIndex (0,1,9),true,(63177/500000)⟩,
   .support 30 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [84, 4] ⟨areaIndex (0,1,4),true,(15401/125000)⟩, .regular ⟨.polynomial 31,[24],⟨areaIndex (1,2,5),true,(101179/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 32,[65],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 33,[64],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[47, 68, 81, 90, 13, 72, 54],⟨areaIndex (3,7,9),true,(7347/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(7347/62500)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(101179/1000000)⟩, ⟨areaIndex (0,1,4),true,(15401/125000)⟩,
   ⟨areaIndex (0,1,9),true,(63177/500000)⟩, ⟨areaIndex (3,4,7),true,(287179/1000000)⟩, ⟨areaIndex (2,4,9),true,(57623/200000)⟩,
   ⟨areaIndex (1,5,8),true,(279731/1000000)⟩, ⟨areaIndex (1,4,8),false,(142809/250000)⟩, ⟨areaIndex (1,5,8),false,(764889/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[45, 62, 82, 89, 84, 66, 54],⟨areaIndex (4,5,7),true,(11467/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[44, 58, 22, 86, 17, 69],⟨areaIndex (2,3,8),true,(26871/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[44, 54, 83, 22, 97, 81, 79],⟨areaIndex (1,2,7),true,(28163/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[45, 54, 83, 31, 8, 41],⟨areaIndex (1,4,8),false,(251671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[46, 55, 84, 32, 10, 74],⟨areaIndex (1,8,9),true,(58333/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[45, 32, 76, 22, 97, 20, 89],⟨areaIndex (0,5,8),true,(78269/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[46, 33, 77, 23, 83, 73, 14],⟨areaIndex (2,8,9),true,(6093/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[46, 64, 16, 24, 11, 10],⟨areaIndex (2,5,8),false,(10799/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[4, 61, 77, 80, 84, 25],⟨areaIndex (1,3,7),true,(38167/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[5, 62, 78, 81, 86, 17, 2],⟨areaIndex (2,7,9),true,(67191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[48, 61, 5, 81, 59, 57],⟨areaIndex (0,1,8),false,(43003/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[49, 62, 6, 82, 106, 57, 55],⟨areaIndex (0,2,8),false,(721887/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(721887/1000000)⟩, ⟨areaIndex (0,1,8),false,(43003/62500)⟩, ⟨areaIndex (2,7,9),true,(67191/500000)⟩,
   ⟨areaIndex (1,3,7),true,(38167/250000)⟩, ⟨areaIndex (2,5,8),false,(10799/15625)⟩, ⟨areaIndex (2,8,9),true,(6093/50000)⟩,
   ⟨areaIndex (0,5,8),true,(78269/500000)⟩, ⟨areaIndex (1,8,9),true,(58333/250000)⟩, ⟨areaIndex (1,4,8),false,(251671/500000)⟩,
   ⟨areaIndex (1,2,7),true,(28163/250000)⟩, ⟨areaIndex (2,3,8),true,(26871/250000)⟩, ⟨areaIndex (4,5,7),true,(11467/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[50, 63, 7, 83, 17, 95],⟨areaIndex (0,4,8),true,(229313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[51, 64, 8, 84, 19, 55],⟨areaIndex (0,8,9),false,(500937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[25, 64, 83, 40, 43, 82, 12],⟨areaIndex (2,3,7),true,(17403/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[18, 73, 78, 0, 19, 90],⟨areaIndex (1,5,7),true,(102283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[19, 74, 79, 1, 17, 18],⟨areaIndex (3,4,7),false,(141861/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[20, 75, 80, 2, 20],⟨areaIndex (3,5,7),false,(63997/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[10, 68, 80, 81, 113, 110, 108],⟨areaIndex (0,1,7),true,(29507/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 72, 75, 46, 95, 10],⟨areaIndex (1,3,8),true,(140963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 73, 76, 47, 87, 28, 10],⟨areaIndex (2,8,9),true,(33089/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 71, 77, 78, 89, 6],⟨areaIndex (2,3,8),true,(126141/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 104, 91],⟨areaIndex (0,1,8),true,(76007/250000)⟩⟩, .regular ⟨.polynomial 35,[108, 17, 80],⟨areaIndex (0,3,5),true,(171269/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(171269/500000)⟩, ⟨areaIndex (0,1,8),true,(76007/250000)⟩, ⟨areaIndex (2,3,8),true,(126141/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(33089/250000)⟩, ⟨areaIndex (1,3,8),true,(140963/1000000)⟩, ⟨areaIndex (0,1,7),true,(29507/250000)⟩,
   ⟨areaIndex (3,5,7),false,(63997/100000)⟩, ⟨areaIndex (3,4,7),false,(141861/250000)⟩, ⟨areaIndex (1,5,7),true,(102283/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(17403/100000)⟩, ⟨areaIndex (0,8,9),false,(500937/1000000)⟩, ⟨areaIndex (0,4,8),true,(229313/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[110, 105, 24],⟨areaIndex (0,3,9),true,(4743/15625)⟩⟩, .regular ⟨.polynomial 37,[22, 97, 90],⟨areaIndex (1,2,4),true,(74663/250000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 95, 76],⟨areaIndex (1,5,8),true,(288283/1000000)⟩⟩, .regular ⟨.polynomial 39,[92, 90, 26],⟨areaIndex (2,4,5),true,(30067/100000)⟩⟩,
   .regular ⟨.polynomial 40,[92, 7, 79],⟨areaIndex (2,4,9),true,(79589/250000)⟩⟩, .regular ⟨.polynomial 6,[3, 102, 106, 105, 67],⟨areaIndex (1,2,3),true,(103223/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[106, 99, 10, 102, 26],⟨areaIndex (1,3,7),true,(154271/1000000)⟩⟩, .regular ⟨.polynomial 42,[1, 90, 107, 98, 32],⟨areaIndex (1,3,9),true,(102831/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[103, 113, 83, 13, 102, 114, 63],⟨areaIndex (0,4,7),true,(194251/1000000)⟩⟩, .regular ⟨.polynomial 43,[2, 84, 89, 103, 102, 92, 46],⟨areaIndex (1,3,8),true,(146533/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[1, 76, 115],⟨areaIndex (4,7,9),false,(296469/500000)⟩⟩, .regular ⟨.polynomial 44,[111, 74, 37],⟨areaIndex (1,4,5),false,(301087/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,5),false,(301087/500000)⟩, ⟨areaIndex (4,7,9),false,(296469/500000)⟩, ⟨areaIndex (1,3,8),true,(146533/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(194251/1000000)⟩, ⟨areaIndex (1,3,9),true,(102831/1000000)⟩, ⟨areaIndex (1,3,7),true,(154271/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(103223/1000000)⟩, ⟨areaIndex (2,4,9),true,(79589/250000)⟩, ⟨areaIndex (2,4,5),true,(30067/100000)⟩,
   ⟨areaIndex (1,5,8),true,(288283/1000000)⟩, ⟨areaIndex (1,2,4),true,(74663/250000)⟩, ⟨areaIndex (0,3,9),true,(4743/15625)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.support 29 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [13, 22] ⟨areaIndex (0,1,9),true,(155153/1000000)⟩, .support 30 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [14, 33] ⟨areaIndex (0,1,4),true,(77219/500000)⟩,
   .regular ⟨.polynomial 31,[8],⟨areaIndex (1,2,5),true,(103223/1000000)⟩⟩, .regular ⟨.polynomial 33,[11],⟨areaIndex (2,3,4),false,(69933/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[29, 109, 122, 21, 15, 8, 95],⟨areaIndex (3,7,9),true,(30697/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[29, 103, 123, 130, 125, 13, 95],⟨areaIndex (4,5,7),true,(119753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[84, 94, 123, 9, 137, 16, 119],⟨areaIndex (1,2,7),true,(114729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[85, 94, 123, 30, 5, 81],⟨areaIndex (1,4,8),false,(250021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[86, 95, 124, 31, 136, 8, 81],⟨areaIndex (1,5,8),false,(371853/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[87, 96, 125, 32, 8, 115],⟨areaIndex (1,8,9),true,(1891/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[86, 73, 117, 12, 138, 22, 130],⟨areaIndex (0,5,8),true,(85423/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[86, 104, 20, 13, 8, 50],⟨areaIndex (2,5,8),false,(677893/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(677893/1000000)⟩, ⟨areaIndex (0,5,8),true,(85423/500000)⟩, ⟨areaIndex (1,8,9),true,(1891/8000)⟩,
   ⟨areaIndex (1,5,8),false,(371853/500000)⟩, ⟨areaIndex (1,4,8),false,(250021/500000)⟩, ⟨areaIndex (1,2,7),true,(114729/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(119753/1000000)⟩, ⟨areaIndex (3,7,9),true,(30697/250000)⟩, ⟨areaIndex (2,3,4),false,(69933/100000)⟩,
   ⟨areaIndex (1,2,5),true,(103223/1000000)⟩, ⟨areaIndex (0,1,4),true,(77219/500000)⟩, ⟨areaIndex (0,1,9),true,(155153/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[4, 101, 117, 120, 124, 14],⟨areaIndex (1,3,7),true,(78163/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[5, 102, 118, 121, 126, 20, 28],⟨areaIndex (2,7,9),true,(17779/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[88, 101, 4, 121, 12, 133],⟨areaIndex (0,4,8),true,(2907/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[89, 102, 5, 122, 14, 93],⟨areaIndex (0,8,9),false,(248971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[7, 102, 121, 36, 22, 120, 30],⟨areaIndex (2,3,7),true,(180251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[56, 111, 116, 0, 14, 128],⟨areaIndex (1,5,7),true,(1608/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[57, 112, 117, 1, 14, 56],⟨areaIndex (3,4,7),false,(34341/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[58, 113, 118, 2, 58],⟨areaIndex (3,5,7),false,(633749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 106, 118, 119, 151, 148, 33],⟨areaIndex (0,1,7),true,(2439/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 110, 113, 84, 124, 28, 7],⟨areaIndex (2,8,9),true,(140209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 108, 114, 115, 126, 5],⟨areaIndex (2,3,8),true,(32073/250000)⟩⟩, .regular ⟨.polynomial 34,[2, 141, 128],⟨areaIndex (0,1,8),true,(6159/20000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(6159/20000)⟩, ⟨areaIndex (2,3,8),true,(32073/250000)⟩, ⟨areaIndex (2,8,9),true,(140209/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(2439/20000)⟩, ⟨areaIndex (3,5,7),false,(633749/1000000)⟩, ⟨areaIndex (3,4,7),false,(34341/62500)⟩,
   ⟨areaIndex (1,5,7),true,(1608/15625)⟩, ⟨areaIndex (2,3,7),true,(180251/1000000)⟩, ⟨areaIndex (0,8,9),false,(248971/500000)⟩,
   ⟨areaIndex (0,4,8),true,(2907/12500)⟩, ⟨areaIndex (2,7,9),true,(17779/125000)⟩, ⟨areaIndex (1,3,7),true,(78163/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 35,[145, 13, 117],⟨areaIndex (0,3,5),true,(178423/500000)⟩⟩, .regular ⟨.polynomial 36,[147, 142, 20],⟨areaIndex (0,3,9),true,(77197/250000)⟩⟩,
   .regular ⟨.polynomial 37,[19, 134, 127],⟨areaIndex (1,2,4),true,(300729/1000000)⟩⟩, .regular ⟨.polynomial 38,[9, 132, 113],⟨areaIndex (1,5,8),true,(18057/62500)⟩⟩,
   .regular ⟨.polynomial 39,[129, 127, 22],⟨areaIndex (2,4,5),true,(305753/1000000)⟩⟩, .regular ⟨.polynomial 40,[129, 7, 116],⟨areaIndex (2,4,9),true,(326209/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 34, 143, 142, 104],⟨areaIndex (1,2,3),true,(13343/125000)⟩⟩, .regular ⟨.polynomial 42,[0, 126, 143, 134, 27],⟨areaIndex (1,3,9),true,(53243/500000)⟩⟩,
   .regular ⟨.polynomial 45,[5, 149, 2, 11, 145, 35, 106],⟨areaIndex (0,2,7),true,(5997/62500)⟩⟩, .regular ⟨.polynomial 15,[140, 150, 120, 12, 139, 151, 100],⟨areaIndex (0,4,7),true,(194949/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[21, 121, 126, 140, 139, 129, 35],⟨areaIndex (1,3,8),true,(36989/250000)⟩⟩, .regular ⟨.polynomial 22,[1, 113, 152],⟨areaIndex (4,7,9),false,(7403/12500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(7403/12500)⟩, ⟨areaIndex (1,3,8),true,(36989/250000)⟩, ⟨areaIndex (0,4,7),true,(194949/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(5997/62500)⟩, ⟨areaIndex (1,3,9),true,(53243/500000)⟩, ⟨areaIndex (1,2,3),true,(13343/125000)⟩,
   ⟨areaIndex (2,4,9),true,(326209/1000000)⟩, ⟨areaIndex (2,4,5),true,(305753/1000000)⟩, ⟨areaIndex (1,5,8),true,(18057/62500)⟩,
   ⟨areaIndex (1,2,4),true,(300729/1000000)⟩, ⟨areaIndex (0,3,9),true,(77197/250000)⟩, ⟨areaIndex (0,3,5),true,(178423/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.support 29 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [12, 20] ⟨areaIndex (0,1,9),true,(19757/125000)⟩, .support 30 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [13, 29] ⟨areaIndex (0,1,4),true,(9839/62500)⟩,
   .regular ⟨.polynomial 31,[7],⟨areaIndex (1,2,5),true,(13343/125000)⟩⟩, .regular ⟨.polynomial 33,[10],⟨areaIndex (2,3,4),false,(694247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[65, 145, 158, 19, 14, 8, 131],⟨areaIndex (3,7,9),true,(123989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[65, 139, 159, 8, 161, 12, 131],⟨areaIndex (4,5,7),true,(15051/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[120, 130, 159, 8, 173, 15, 155],⟨areaIndex (1,2,7),true,(28737/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[121, 130, 159, 28, 5, 117],⟨areaIndex (1,4,8),false,(499727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[122, 131, 160, 29, 7, 150],⟨areaIndex (1,8,9),true,(118341/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[121, 108, 152, 10, 173, 20, 165],⟨areaIndex (0,5,8),true,(175309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[121, 139, 18, 11, 7, 85],⟨areaIndex (2,5,8),false,(676259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[3, 136, 152, 155, 159, 12],⟨areaIndex (1,3,7),true,(156689/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(156689/1000000)⟩, ⟨areaIndex (2,5,8),false,(676259/1000000)⟩, ⟨areaIndex (0,5,8),true,(175309/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(118341/500000)⟩, ⟨areaIndex (1,4,8),false,(499727/1000000)⟩, ⟨areaIndex (1,2,7),true,(28737/250000)⟩,
   ⟨areaIndex (4,5,7),true,(15051/125000)⟩, ⟨areaIndex (3,7,9),true,(123989/1000000)⟩, ⟨areaIndex (2,3,4),false,(694247/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(13343/125000)⟩, ⟨areaIndex (0,1,4),true,(9839/62500)⟩, ⟨areaIndex (0,1,9),true,(19757/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[4, 137, 153, 156, 161, 18, 26],⟨areaIndex (2,7,9),true,(72593/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[123, 136, 4, 156, 11, 168],⟨areaIndex (0,4,8),true,(232871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[124, 137, 5, 157, 13, 128],⟨areaIndex (0,8,9),false,(12441/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[42, 137, 156, 33, 20, 155, 28],⟨areaIndex (2,3,7),true,(183161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[91, 146, 151, 0, 13, 163],⟨areaIndex (1,5,7),true,(20799/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[92, 147, 152, 1, 13, 91],⟨areaIndex (3,4,7),false,(544659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[93, 148, 153, 2, 93],⟨areaIndex (3,5,7),false,(630839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 141, 153, 154, 186, 183, 31],⟨areaIndex (0,1,7),true,(383/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 145, 148, 119, 159, 26, 7],⟨areaIndex (2,8,9),true,(71257/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 143, 149, 150, 161, 5],⟨areaIndex (2,3,8),true,(129313/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 176, 163],⟨areaIndex (0,1,8),true,(3857/12500)⟩⟩, .regular ⟨.polynomial 35,[180, 13, 152],⟨areaIndex (0,3,5),true,(361309/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(361309/1000000)⟩, ⟨areaIndex (0,1,8),true,(3857/12500)⟩, ⟨areaIndex (2,3,8),true,(129313/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(71257/500000)⟩, ⟨areaIndex (0,1,7),true,(383/3125)⟩, ⟨areaIndex (3,5,7),false,(630839/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(544659/1000000)⟩, ⟨areaIndex (1,5,7),true,(20799/200000)⟩, ⟨areaIndex (2,3,7),true,(183161/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(12441/25000)⟩, ⟨areaIndex (0,4,8),true,(232871/1000000)⟩, ⟨areaIndex (2,7,9),true,(72593/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 36,[182, 177, 19],⟨areaIndex (0,3,9),true,(309989/1000000)⟩⟩, .regular ⟨.polynomial 37,[18, 169, 162],⟨areaIndex (1,2,4),true,(75237/250000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 167, 148],⟨areaIndex (1,5,8),true,(57999/200000)⟩⟩, .regular ⟨.polynomial 39,[164, 162, 21],⟨areaIndex (2,4,5),true,(38301/125000)⟩⟩,
   .regular ⟨.polynomial 40,[164, 7, 151],⟨areaIndex (2,4,9),true,(164257/500000)⟩⟩, .regular ⟨.polynomial 6,[3, 33, 178, 177, 139],⟨areaIndex (1,2,3),true,(107999/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[0, 161, 178, 169, 26],⟨areaIndex (1,3,9),true,(53717/500000)⟩⟩, .regular ⟨.polynomial 45,[5, 184, 2, 11, 180, 33, 141],⟨areaIndex (0,2,7),true,(48293/500000)⟩⟩,
   .regular ⟨.polynomial 15,[175, 185, 155, 12, 174, 186, 135],⟨areaIndex (0,4,7),true,(97529/500000)⟩⟩, .regular ⟨.polynomial 43,[21, 156, 161, 175, 174, 164, 33],⟨areaIndex (1,3,8),true,(37047/250000)⟩⟩,
   .regular ⟨.polynomial 46,[165, 175, 176, 162, 3, 159, 146],⟨areaIndex (7,8,9),true,(93009/1000000)⟩⟩, .regular ⟨.polynomial 22,[2, 149, 188],⟨areaIndex (4,7,9),false,(592131/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(592131/1000000)⟩, ⟨areaIndex (7,8,9),true,(93009/1000000)⟩, ⟨areaIndex (1,3,8),true,(37047/250000)⟩,
   ⟨areaIndex (0,4,7),true,(97529/500000)⟩, ⟨areaIndex (0,2,7),true,(48293/500000)⟩, ⟨areaIndex (1,3,9),true,(53717/500000)⟩,
   ⟨areaIndex (1,2,3),true,(107999/1000000)⟩, ⟨areaIndex (2,4,9),true,(164257/500000)⟩, ⟨areaIndex (2,4,5),true,(38301/125000)⟩,
   ⟨areaIndex (1,5,8),true,(57999/200000)⟩, ⟨areaIndex (1,2,4),true,(75237/250000)⟩, ⟨areaIndex (0,3,9),true,(309989/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 47,[190, 189, 1],⟨areaIndex (0,8,9),true,(279009/1000000)⟩⟩, .regular ⟨.polynomial 48,[162, 160, 2],⟨areaIndex (4,7,9),true,(279009/1000000)⟩⟩,
   .support 29 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [15, 23] ⟨areaIndex (0,1,9),true,(7923/50000)⟩, .support 30 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [16, 31] ⟨areaIndex (0,1,4),true,(157831/1000000)⟩,
   .regular ⟨.polynomial 31,[10],⟨areaIndex (1,2,5),true,(107999/1000000)⟩⟩, .regular ⟨.polynomial 33,[13],⟨areaIndex (2,3,4),false,(86699/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[103, 183, 196, 22, 17, 11, 169],⟨areaIndex (3,7,9),true,(3107/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[103, 177, 197, 11, 199, 15, 169],⟨areaIndex (4,5,7),true,(120493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[158, 6, 197, 11, 211, 18, 193],⟨areaIndex (1,2,7),true,(114971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[159, 168, 8, 31, 5, 155],⟨areaIndex (1,4,8),false,(19987/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[160, 169, 9, 32, 210, 82, 155],⟨areaIndex (1,5,8),false,(371851/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[161, 170, 10, 33, 8, 189],⟨areaIndex (1,8,9),true,(59183/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(59183/250000)⟩, ⟨areaIndex (1,5,8),false,(371851/500000)⟩, ⟨areaIndex (1,4,8),false,(19987/40000)⟩,
   ⟨areaIndex (1,2,7),true,(114971/1000000)⟩, ⟨areaIndex (4,5,7),true,(120493/1000000)⟩, ⟨areaIndex (3,7,9),true,(3107/25000)⟩,
   ⟨areaIndex (2,3,4),false,(86699/125000)⟩, ⟨areaIndex (1,2,5),true,(107999/1000000)⟩, ⟨areaIndex (0,1,4),true,(157831/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(7923/50000)⟩, ⟨areaIndex (4,7,9),true,(279009/1000000)⟩, ⟨areaIndex (0,8,9),true,(279009/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[160, 147, 191, 14, 212, 24, 204],⟨areaIndex (0,5,8),true,(88351/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[160, 178, 22, 15, 8, 124],⟨areaIndex (2,5,8),false,(84491/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[4, 175, 191, 194, 198, 16],⟨areaIndex (1,3,7),true,(39187/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[5, 176, 192, 195, 200, 22, 30],⟨areaIndex (2,7,9),true,(146049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[162, 175, 4, 195, 12, 207],⟨areaIndex (0,4,8),true,(232913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[163, 176, 5, 196, 14, 167],⟨areaIndex (0,8,9),false,(248799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[7, 176, 195, 37, 24, 194, 32],⟨areaIndex (2,3,7),true,(92129/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[130, 185, 190, 0, 14, 202],⟨areaIndex (1,5,7),true,(104381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[131, 186, 191, 1, 14, 130],⟨areaIndex (3,4,7),false,(108747/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[132, 187, 192, 2, 132],⟨areaIndex (3,5,7),false,(314871/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 180, 192, 193, 225, 222, 35],⟨areaIndex (0,1,7),true,(61329/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 184, 187, 158, 198, 30, 7],⟨areaIndex (2,8,9),true,(143153/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(143153/1000000)⟩, ⟨areaIndex (0,1,7),true,(61329/500000)⟩, ⟨areaIndex (3,5,7),false,(314871/500000)⟩,
   ⟨areaIndex (3,4,7),false,(108747/200000)⟩, ⟨areaIndex (1,5,7),true,(104381/1000000)⟩, ⟨areaIndex (2,3,7),true,(92129/500000)⟩,
   ⟨areaIndex (0,8,9),false,(248799/500000)⟩, ⟨areaIndex (0,4,8),true,(232913/1000000)⟩, ⟨areaIndex (2,7,9),true,(146049/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(39187/250000)⟩, ⟨areaIndex (2,5,8),false,(84491/125000)⟩, ⟨areaIndex (0,5,8),true,(88351/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 182, 188, 189, 200, 5],⟨areaIndex (2,3,8),true,(1297/10000)⟩⟩, .regular ⟨.polynomial 34,[2, 215, 202],⟨areaIndex (0,1,8),true,(154329/500000)⟩⟩,
   .regular ⟨.polynomial 35,[219, 13, 191],⟨areaIndex (0,3,5),true,(181351/500000)⟩⟩, .regular ⟨.polynomial 36,[221, 216, 20],⟨areaIndex (0,3,9),true,(7757/25000)⟩⟩,
   .regular ⟨.polynomial 37,[19, 208, 201],⟨areaIndex (1,2,4),true,(300971/1000000)⟩⟩, .regular ⟨.polynomial 38,[9, 206, 187],⟨areaIndex (1,5,8),true,(290381/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[203, 201, 22],⟨areaIndex (2,4,5),true,(306493/1000000)⟩⟩, .regular ⟨.polynomial 40,[203, 7, 190],⟨areaIndex (2,4,9),true,(329153/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 37, 217, 216, 178],⟨areaIndex (1,2,3),true,(108321/1000000)⟩⟩, .regular ⟨.polynomial 42,[0, 200, 217, 208, 27],⟨areaIndex (1,3,9),true,(53789/500000)⟩⟩,
   .regular ⟨.polynomial 45,[5, 223, 2, 11, 219, 37, 180],⟨areaIndex (0,2,7),true,(96723/1000000)⟩⟩, .regular ⟨.polynomial 15,[214, 224, 194, 12, 213, 225, 174],⟨areaIndex (0,4,7),true,(48769/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(48769/250000)⟩, ⟨areaIndex (0,2,7),true,(96723/1000000)⟩, ⟨areaIndex (1,3,9),true,(53789/500000)⟩,
   ⟨areaIndex (1,2,3),true,(108321/1000000)⟩, ⟨areaIndex (2,4,9),true,(329153/1000000)⟩, ⟨areaIndex (2,4,5),true,(306493/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(290381/1000000)⟩, ⟨areaIndex (1,2,4),true,(300971/1000000)⟩, ⟨areaIndex (0,3,9),true,(7757/25000)⟩,
   ⟨areaIndex (0,3,5),true,(181351/500000)⟩, ⟨areaIndex (0,1,8),true,(154329/500000)⟩, ⟨areaIndex (2,3,8),true,(1297/10000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 43,[21, 195, 200, 214, 213, 203, 36],⟨areaIndex (1,3,8),true,(2316/15625)⟩⟩, .regular ⟨.polynomial 46,[204, 214, 215, 201, 3, 198, 185],⟨areaIndex (7,8,9),true,(2907/31250)⟩⟩,
   .regular ⟨.polynomial 22,[2, 188, 227],⟨areaIndex (4,7,9),false,(592113/1000000)⟩⟩, .regular ⟨.polynomial 47,[229, 228, 1],⟨areaIndex (0,8,9),true,(17439/62500)⟩⟩,
   .regular ⟨.polynomial 48,[201, 199, 2],⟨areaIndex (4,7,9),true,(17439/62500)⟩⟩, .support 29 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [15, 23] ⟨areaIndex (0,1,9),true,(158523/1000000)⟩,
   .support 30 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [16, 32] ⟨areaIndex (0,1,4),true,(19737/125000)⟩, .regular ⟨.polynomial 31,[10],⟨areaIndex (1,2,5),true,(108321/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[13],⟨areaIndex (2,3,4),false,(693507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[142, 222, 235, 22, 17, 11, 208],⟨areaIndex (3,7,9),true,(124339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[142, 216, 236, 11, 238, 15, 208],⟨areaIndex (4,5,7),true,(15063/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[197, 6, 236, 11, 250, 18, 232],⟨areaIndex (1,2,7),true,(57487/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(57487/500000)⟩, ⟨areaIndex (4,5,7),true,(15063/125000)⟩, ⟨areaIndex (3,7,9),true,(124339/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(693507/1000000)⟩, ⟨areaIndex (1,2,5),true,(108321/1000000)⟩, ⟨areaIndex (0,1,4),true,(19737/125000)⟩,
   ⟨areaIndex (0,1,9),true,(158523/1000000)⟩, ⟨areaIndex (4,7,9),true,(17439/62500)⟩, ⟨areaIndex (0,8,9),true,(17439/62500)⟩,
   ⟨areaIndex (4,7,9),false,(592113/1000000)⟩, ⟨areaIndex (7,8,9),true,(2907/31250)⟩, ⟨areaIndex (1,3,8),true,(2316/15625)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[198, 207, 8, 31, 5, 194],⟨areaIndex (1,4,8),false,(499653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[199, 208, 9, 32, 249, 121, 194],⟨areaIndex (1,5,8),false,(46481/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[200, 209, 10, 33, 8, 228],⟨areaIndex (1,8,9),true,(947/4000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[199, 186, 230, 14, 251, 24, 243],⟨areaIndex (0,5,8),true,(11071/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[199, 217, 22, 15, 8, 163],⟨areaIndex (2,5,8),false,(135173/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[4, 214, 230, 233, 237, 16],⟨areaIndex (1,3,7),true,(78381/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[200, 213, 3, 233, 11, 245],⟨areaIndex (0,4,8),true,(5823/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[5, 213, 232, 35, 22, 231, 30],⟨areaIndex (2,3,7),true,(184561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[167, 222, 227, 0, 12, 239],⟨areaIndex (1,5,7),true,(653/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[4, 215, 227, 228, 260, 257, 31],⟨areaIndex (0,1,7),true,(61337/500000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 248, 235],⟨areaIndex (0,1,8),true,(154337/500000)⟩⟩, .regular ⟨.polynomial 35,[252, 7, 224],⟨areaIndex (0,3,5),true,(5674/15625)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(5674/15625)⟩, ⟨areaIndex (0,1,8),true,(154337/500000)⟩, ⟨areaIndex (0,1,7),true,(61337/500000)⟩,
   ⟨areaIndex (1,5,7),true,(653/6250)⟩, ⟨areaIndex (2,3,7),true,(184561/1000000)⟩, ⟨areaIndex (0,4,8),true,(5823/25000)⟩,
   ⟨areaIndex (1,3,7),true,(78381/500000)⟩, ⟨areaIndex (2,5,8),false,(135173/200000)⟩, ⟨areaIndex (0,5,8),true,(11071/62500)⟩,
   ⟨areaIndex (1,8,9),true,(947/4000)⟩, ⟨areaIndex (1,5,8),false,(46481/62500)⟩, ⟨areaIndex (1,4,8),false,(499653/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 36,[254, 249, 14],⟨areaIndex (0,3,9),true,(310339/1000000)⟩⟩, .regular ⟨.polynomial 37,[13, 241, 234],⟨areaIndex (1,2,4),true,(150487/500000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 239, 220],⟨areaIndex (1,5,8),true,(3631/12500)⟩⟩, .regular ⟨.polynomial 39,[236, 234, 16],⟨areaIndex (2,4,5),true,(38313/125000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 30, 249, 248, 210],⟨areaIndex (1,2,3),true,(10837/100000)⟩⟩, .regular ⟨.polynomial 42,[0, 232, 249, 240, 20],⟨areaIndex (1,3,9),true,(53799/500000)⟩⟩,
   .regular ⟨.polynomial 15,[245, 255, 225, 8, 244, 256, 205],⟨areaIndex (0,4,7),true,(97539/500000)⟩⟩, .regular ⟨.polynomial 43,[13, 226, 231, 245, 244, 234, 28],⟨areaIndex (1,3,8),true,(148231/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[235, 245, 246, 232, 2, 229, 216],⟨areaIndex (7,8,9),true,(46513/500000)⟩⟩, .regular ⟨.polynomial 22,[2, 219, 258],⟨areaIndex (4,7,9),false,(592111/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[260, 259, 1],⟨areaIndex (0,8,9),true,(139513/500000)⟩⟩, .support 30 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [12, 22] ⟨areaIndex (0,1,4),true,(157911/1000000)⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(157911/1000000)⟩, ⟨areaIndex (0,8,9),true,(139513/500000)⟩, ⟨areaIndex (4,7,9),false,(592111/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(46513/500000)⟩, ⟨areaIndex (1,3,8),true,(148231/1000000)⟩, ⟨areaIndex (0,4,7),true,(97539/500000)⟩,
   ⟨areaIndex (1,3,9),true,(53799/500000)⟩, ⟨areaIndex (1,2,3),true,(10837/100000)⟩, ⟨areaIndex (2,4,5),true,(38313/125000)⟩,
   ⟨areaIndex (1,5,8),true,(3631/12500)⟩, ⟨areaIndex (1,2,4),true,(150487/500000)⟩, ⟨areaIndex (0,3,9),true,(310339/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 31,[7],⟨areaIndex (1,2,5),true,(10837/100000)⟩⟩, .regular ⟨.polynomial 33,[9],⟨areaIndex (2,3,4),false,(86687/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[171, 251, 264, 16, 13, 8, 237],⟨areaIndex (3,7,9),true,(124349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[225, 234, 4, 20, 3, 221],⟨areaIndex (1,4,8),false,(499649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[224, 211, 255, 8, 276, 16, 268],⟨areaIndex (0,5,8),true,(22159/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[224, 242, 14, 9, 4, 188],⟨areaIndex (2,5,8),false,(337927/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[2, 239, 255, 258, 262, 10],⟨areaIndex (1,3,7),true,(31353/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[1, 237, 249, 250, 282, 279, 20],⟨areaIndex (0,1,7),true,(122677/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[273, 3, 245],⟨areaIndex (0,3,5),true,(45409/125000)⟩⟩, .regular ⟨.polynomial 36,[275, 270, 6],⟨areaIndex (0,3,9),true,(310349/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[20, 16, 267, 266, 228],⟨areaIndex (1,2,3),true,(108377/1000000)⟩⟩, .regular ⟨.polynomial 42,[0, 250, 267, 258, 9],⟨areaIndex (1,3,9),true,(107601/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(107601/1000000)⟩, ⟨areaIndex (1,2,3),true,(108377/1000000)⟩, ⟨areaIndex (0,3,9),true,(310349/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(45409/125000)⟩, ⟨areaIndex (0,1,7),true,(122677/1000000)⟩, ⟨areaIndex (1,3,7),true,(31353/200000)⟩,
   ⟨areaIndex (2,5,8),false,(337927/500000)⟩, ⟨areaIndex (0,5,8),true,(22159/125000)⟩, ⟨areaIndex (1,4,8),false,(499649/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(124349/1000000)⟩, ⟨areaIndex (2,3,4),false,(86687/125000)⟩, ⟨areaIndex (1,2,5),true,(10837/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 43,[5, 243, 248, 262, 261, 251, 14],⟨areaIndex (1,3,8),true,(18529/125000)⟩⟩, .regular ⟨.polynomial 46,[252, 262, 263, 249, 1, 246, 233],⟨areaIndex (7,8,9),true,(93027/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[276, 275, 0],⟨areaIndex (0,8,9),true,(279027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[184, 264, 277, 7, 5, 3, 250],⟨areaIndex (3,7,9),true,(124351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[236, 223, 267, 3, 288, 7, 280],⟨areaIndex (0,5,8),true,(88657/500000)⟩⟩, .regular ⟨.polynomial 35,[282, 0, 254],⟨areaIndex (0,3,5),true,(181657/500000)⟩⟩,
   .regular ⟨.polynomial 36,[284, 279, 2],⟨areaIndex (0,3,9),true,(310351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[239, 226, 270, 6, 291, 1, 283],⟨areaIndex (0,5,8),true,(177327/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[285, 0, 257],⟨areaIndex (0,3,5),true,(363327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[241, 208, 273, 14, 293, 0, 285],⟨areaIndex (0,5,7),true,(12111/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[242, 229, 273, 9, 294, 1, 286],⟨areaIndex (0,5,8),true,(177331/1000000)⟩⟩, .regular ⟨.polynomial 35,[288, 0, 260],⟨areaIndex (0,3,5),true,(363331/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(363331/1000000)⟩, ⟨areaIndex (0,5,8),true,(177331/1000000)⟩, ⟨areaIndex (0,5,7),true,(12111/100000)⟩,
   ⟨areaIndex (0,3,5),true,(363327/1000000)⟩, ⟨areaIndex (0,5,8),true,(177327/1000000)⟩, ⟨areaIndex (0,3,9),true,(310351/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(181657/500000)⟩, ⟨areaIndex (0,5,8),true,(88657/500000)⟩, ⟨areaIndex (3,7,9),true,(124351/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(279027/1000000)⟩, ⟨areaIndex (7,8,9),true,(93027/1000000)⟩, ⟨areaIndex (1,3,8),true,(18529/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(363331/1000000)⟩, ⟨areaIndex (0,3,9),true,(310351/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,5,7),true,(12111/100000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279027/1000000)⟩, ⟨areaIndex (1,2,4),true,(150487/500000)⟩, ⟨areaIndex (1,2,7),true,(57487/500000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state19.contains) = true := by decide +kernel
  intro e he
  exact hb20 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmpStage0
