module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rppmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RppmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(838053/1000000)), ((105659/1000000),(28713/50000)), ((206633/500000),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(881867/1000000)), ((415943/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((198659/1000000),(907/1000)), ((119811/1000000),(333687/500000)), ((198659/1000000),(907/1000)), ((179717/500000),(907/1000)), ((148327/250000),(1)), ((119813/1000000),(748499/1000000))]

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
   Bracket.fact (0,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (3,5,8) true, Bracket.fact (4,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (0,7,9) false, Bracket.fact (5,8,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (0,3,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(206252339/250000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,3,5),false,(480783131/500000000)⟩,
   ⟨areaIndex (2,3,4),false,(865733549/1000000000)⟩, ⟨areaIndex (1,4,9),false,(894341/1000000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (1,2,8),false,(44001291/62500000)⟩, ⟨areaIndex (1,2,4),false,(48513/62500)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,5),false,(880189/1000000)⟩, ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(105659/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(30274035889/125000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(37775002747/250000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (206252339/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (44001291/62500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (30274035889/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,3,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (2,3,5) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,0,4,5,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 3 1 2 7 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 0 3 1 4 7 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 3 4 5 8 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 7 2 3 5 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 8 0 3 4 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 7 0 1 3 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 2 7 0 3 5 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 3 5 0 4 8 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 3 5 1 4 8 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 4 8 2 3 5 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 7 8 0 1 2 5

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 7 8 0 1 3 4

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 7 8 0 3 4 5

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,3,5,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,3,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (1,2,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (1,3,4,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,3,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (2,3,4,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,5,7,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (3,4,7,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (3,4,8,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (3,5,7,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (3,5,8,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def terms42 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation48 : Relation := .fan (0,2,4) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (1,2,4) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (1,2,8) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (1,3,8) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (1,8,9) 7

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (2,3,4) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (2,4,5) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (2,5,8) 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (3,4,7) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (3,4,9) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨4,0,3,7,8⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 0 3 1 7 8 9

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 1 8 0 3 7 9

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 2 4 0 3 5 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 2 4 1 3 5 8

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 2 4 1 3 7 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 2 4 1 5 7 8

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 8 9 2 3 4 5

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (0,2,4,7)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (1,2,4,7)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (1,7,8,9)

def clause72 : Clause := [(relation72.index facts false).getD []]

def terms73 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause73 : Clause := [(terms73.index facts).getD []]

theorem clause73_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause73).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms73 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms73,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation74 : Relation := .fan (0,8,9) 7

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 0 7 1 2 3 8

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 0 7 2 3 5 8

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 1 8 0 2 3 7

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 2 4 3 5 7 8

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 4 8 1 2 3 9

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .affine (1,3,5,8)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .fan (0,3,5) 7

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .fan (1,3,5) 8

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 3 5 1 4 7 8

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .six 3 7 0 1 2 5

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .six 4 8 0 2 3 9

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .fan (0,2,8) 7

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨3,0,1,2,5⟩

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .six 1 8 0 3 5 7

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .affine (1,2,5,8)

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .six 3 5 0 4 7 8

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .affine (2,4,5,7)

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .affine (0,2,3,8)

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .fan (1,3,4) 7

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .plucker ⟨7,1,3,8,9⟩

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .affine (1,2,3,8)

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .fan (0,3,8) 7

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .plucker ⟨8,1,3,4,7⟩

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .six 4 8 2 3 7 9

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .six 7 8 0 1 3 5

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .affine (0,2,3,7)

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .affine (1,2,3,7)

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .plucker ⟨4,2,3,7,9⟩

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .plucker ⟨7,0,1,3,5⟩

def clause111 : Clause := [(relation111.index facts false).getD []]

def relation112 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .affine (0,1,3,7)

def clause114 : Clause := [(relation114.index facts false).getD []]

def relation115 : Relation := .affine (0,1,4,7)

def clause115 : Clause := [(relation115.index facts false).getD []]

def relation116 : Relation := .affine (0,4,7,9)

def clause116 : Clause := [(relation116.index facts true).getD []]

def relation117 : Relation := .affine (1,3,4,7)

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .affine (1,4,7,9)

def clause118 : Clause := [(relation118.index facts true).getD []]

def relation119 : Relation := .affine (2,3,5,8)

def clause119 : Clause := [(relation119.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   clause73_holds S hs,
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 14],⟨areaIndex (0,7,8),false,(4981/20000)⟩⟩, .regular ⟨.polynomial 1,[12, 46, 21],⟨areaIndex (0,3,8),false,(6629/10000)⟩⟩,
   .regular ⟨.polynomial 1,[13, 49, 22],⟨areaIndex (0,4,8),false,(4769/10000)⟩⟩, .regular ⟨.polynomial 2,[13, 50, 20],⟨areaIndex (0,5,8),false,(508189/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[10, 38, 24],⟨areaIndex (1,3,8),false,(708341/1000000)⟩⟩, .regular ⟨.polynomial 4,[7, 29, 22],⟨areaIndex (2,3,8),false,(589567/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[48, 42, 45, 44, 10],⟨areaIndex (1,2,3),true,(101179/1000000)⟩⟩, .regular ⟨.polynomial 6,[48, 36, 46, 37, 16],⟨areaIndex (2,5,9),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 7,[65, 29, 56, 46, 19],⟨areaIndex (1,3,7),true,(12569/100000)⟩⟩, .regular ⟨.polynomial 8,[61, 28, 59, 38, 12],⟨areaIndex (0,3,9),true,(152603/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[62, 28, 58, 40, 20],⟨areaIndex (2,3,7),true,(9381/62500)⟩⟩, .regular ⟨.polynomial 10,[63, 28, 58, 41, 21],⟨areaIndex (2,3,8),true,(61393/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(61393/250000)⟩, ⟨areaIndex (2,3,7),true,(9381/62500)⟩, ⟨areaIndex (0,3,9),true,(152603/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(12569/100000)⟩, ⟨areaIndex (2,5,9),true,(52731/500000)⟩, ⟨areaIndex (1,2,3),true,(101179/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(589567/1000000)⟩, ⟨areaIndex (1,3,8),false,(708341/1000000)⟩, ⟨areaIndex (0,5,8),false,(508189/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(4769/10000)⟩, ⟨areaIndex (0,3,8),false,(6629/10000)⟩, ⟨areaIndex (0,7,8),false,(4981/20000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[62, 29, 59, 34, 22],⟨areaIndex (3,4,8),true,(51403/500000)⟩⟩, .regular ⟨.polynomial 12,[6, 32, 51, 42, 16],⟨areaIndex (1,3,9),true,(53579/500000)⟩⟩,
   .regular ⟨.polynomial 13,[52, 27, 47, 1, 15],⟨areaIndex (1,4,8),true,(134329/1000000)⟩⟩, .regular ⟨.polynomial 14,[43, 34, 41, 37, 18],⟨areaIndex (4,5,9),true,(99903/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[71, 46, 65, 57, 21],⟨areaIndex (0,2,5),true,(26073/200000)⟩⟩, .regular ⟨.polynomial 16,[0, 34, 66, 41, 19],⟨areaIndex (0,5,8),true,(213973/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[65, 31, 61, 5, 15],⟨areaIndex (3,8,9),true,(14319/125000)⟩⟩, .regular ⟨.polynomial 18,[42, 76, 51, 71, 59, 67, 17],⟨areaIndex (1,2,7),true,(94317/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[34, 77, 52, 70, 5, 68, 18],⟨areaIndex (1,4,7),true,(68703/500000)⟩⟩, .regular ⟨.polynomial 20,[36, 11, 34, 70, 5, 68, 32],⟨areaIndex (5,8,9),true,(62791/500000)⟩⟩,
   .regular ⟨.polynomial 21,[52, 54, 39, 2, 46, 13, 16],⟨areaIndex (1,5,7),true,(183831/1000000)⟩⟩, .regular ⟨.polynomial 22,[73, 55, 44, 77, 71, 8, 18],⟨areaIndex (0,4,7),true,(18173/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(18173/125000)⟩, ⟨areaIndex (1,5,7),true,(183831/1000000)⟩, ⟨areaIndex (5,8,9),true,(62791/500000)⟩,
   ⟨areaIndex (1,4,7),true,(68703/500000)⟩, ⟨areaIndex (1,2,7),true,(94317/1000000)⟩, ⟨areaIndex (3,8,9),true,(14319/125000)⟩,
   ⟨areaIndex (0,5,8),true,(213973/1000000)⟩, ⟨areaIndex (0,2,5),true,(26073/200000)⟩, ⟨areaIndex (4,5,9),true,(99903/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(134329/1000000)⟩, ⟨areaIndex (1,3,9),true,(53579/500000)⟩, ⟨areaIndex (3,4,8),true,(51403/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[81, 49, 73, 4, 79, 13, 29],⟨areaIndex (0,2,7),true,(47197/500000)⟩⟩, .regular ⟨.polynomial 24,[74, 48, 42, 0, 72, 50, 21],⟨areaIndex (2,3,7),true,(24417/125000)⟩⟩,
   .regular ⟨.polynomial 25,[39, 75, 69, 48, 70, 43, 26],⟨areaIndex (0,4,8),true,(35283/250000)⟩⟩, .regular ⟨.polynomial 26,[40, 64, 58, 49, 60, 44, 27],⟨areaIndex (1,4,8),true,(35283/250000)⟩⟩,
   .regular ⟨.polynomial 27,[58, 41, 20, 15, 57, 43, 28],⟨areaIndex (2,4,8),true,(101857/1000000)⟩⟩, .regular ⟨.polynomial 28,[87, 41, 12, 61, 84, 52, 28],⟨areaIndex (1,2,5),true,(14767/125000)⟩⟩,
   .regular ⟨.polynomial 29,[87, 44, 80, 62, 86, 46, 36],⟨areaIndex (0,7,8),true,(49433/500000)⟩⟩, .regular ⟨.polynomial 30,[53, 0, 77, 47, 80, 45, 42],⟨areaIndex (5,7,8),true,(97049/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[42, 14, 49],⟨areaIndex (0,3,8),false,(17913/31250)⟩⟩, .regular ⟨.polynomial 32,[81, 2, 49],⟨areaIndex (0,3,8),true,(142433/500000)⟩⟩,
   .regular ⟨.polynomial 33,[14, 66, 57],⟨areaIndex (1,2,8),true,(280317/1000000)⟩⟩, .regular ⟨.polynomial 34,[41, 7, 22],⟨areaIndex (1,3,8),false,(650403/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(650403/1000000)⟩, ⟨areaIndex (1,2,8),true,(280317/1000000)⟩, ⟨areaIndex (0,3,8),true,(142433/500000)⟩,
   ⟨areaIndex (0,3,8),false,(17913/31250)⟩, ⟨areaIndex (5,7,8),true,(97049/1000000)⟩, ⟨areaIndex (0,7,8),true,(49433/500000)⟩,
   ⟨areaIndex (1,2,5),true,(14767/125000)⟩, ⟨areaIndex (2,4,8),true,(101857/1000000)⟩, ⟨areaIndex (1,4,8),true,(35283/250000)⟩,
   ⟨areaIndex (0,4,8),true,(35283/250000)⟩, ⟨areaIndex (2,3,7),true,(24417/125000)⟩, ⟨areaIndex (0,2,7),true,(47197/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[27, 68, 52],⟨areaIndex (1,3,8),true,(31169/100000)⟩⟩, .regular ⟨.polynomial 36,[25, 8, 24],⟨areaIndex (2,3,4),true,(90047/200000)⟩⟩,
   .regular ⟨.polynomial 37,[63, 61, 6],⟨areaIndex (2,5,8),true,(283049/1000000)⟩⟩, .regular ⟨.polynomial 38,[26, 55, 53],⟨areaIndex (3,4,7),true,(144403/500000)⟩⟩,
   .regular ⟨.polynomial 39,[27, 21, 53],⟨areaIndex (3,4,9),true,(155179/500000)⟩⟩, .regular ⟨.polynomial 40,[58, 57, 9],⟨areaIndex (3,5,7),true,(283049/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[59, 23, 20],⟨areaIndex (3,5,9),true,(166567/500000)⟩⟩, .support 42 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [8, 7] ⟨areaIndex (1,2,3),true,(102097/1000000)⟩,
   .regular ⟨.polynomial 43,[66],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 43,[75],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 44,[8],⟨areaIndex (2,4,5),false,(109953/200000)⟩⟩, .regular ⟨.polynomial 44,[75],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(109953/200000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,3),true,(102097/1000000)⟩, ⟨areaIndex (3,5,9),true,(166567/500000)⟩,
   ⟨areaIndex (3,5,7),true,(283049/1000000)⟩, ⟨areaIndex (3,4,9),true,(155179/500000)⟩, ⟨areaIndex (3,4,7),true,(144403/500000)⟩,
   ⟨areaIndex (2,5,8),true,(283049/1000000)⟩, ⟨areaIndex (2,3,4),true,(90047/200000)⟩, ⟨areaIndex (1,3,8),true,(31169/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[59, 8, 24, 96, 105, 86],⟨areaIndex (1,3,7),true,(31859/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[59, 66, 31, 15, 59],⟨areaIndex (0,5,8),false,(502323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[60, 67, 32, 16, 106, 56, 85],⟨areaIndex (1,4,8),false,(465041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[61, 68, 33, 17, 103, 81],⟨areaIndex (2,3,8),true,(250197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[62, 69, 34, 18, 103, 81, 44],⟨areaIndex (2,8,9),true,(97033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[63, 70, 35, 19, 103, 75],⟨areaIndex (3,4,8),true,(51713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[64, 71, 36, 20, 44, 11],⟨areaIndex (3,8,9),true,(6197/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[22, 71, 24, 103, 113, 11, 20],⟨areaIndex (1,2,7),true,(124959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[23, 72, 25, 104, 109, 42, 87],⟨areaIndex (1,7,9),true,(125619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[65, 84, 36, 1, 88, 4, 70],⟨areaIndex (7,8,9),true,(115999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[65, 81, 90, 2, 93, 86, 73],⟨areaIndex (4,5,7),true,(59621/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[65, 5, 31, 22, 65],⟨areaIndex (1,3,8),false,(649783/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(649783/1000000)⟩, ⟨areaIndex (4,5,7),true,(59621/500000)⟩, ⟨areaIndex (7,8,9),true,(115999/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(125619/1000000)⟩, ⟨areaIndex (1,2,7),true,(124959/1000000)⟩, ⟨areaIndex (3,8,9),true,(6197/50000)⟩,
   ⟨areaIndex (3,4,8),true,(51713/500000)⟩, ⟨areaIndex (2,8,9),true,(97033/1000000)⟩, ⟨areaIndex (2,3,8),true,(250197/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(465041/1000000)⟩, ⟨areaIndex (0,5,8),false,(502323/1000000)⟩, ⟨areaIndex (1,3,7),true,(31859/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[65, 18, 37, 11, 99, 89, 52],⟨areaIndex (2,7,9),true,(94603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[1, 77, 93, 12, 117, 111, 34],⟨areaIndex (0,4,7),true,(98411/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[14, 8, 33, 10, 71, 70],⟨areaIndex (1,2,8),false,(653249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[18, 21, 88, 37, 121, 120, 118],⟨areaIndex (0,1,7),true,(98957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[19, 81, 25, 12, 122, 121, 119],⟨areaIndex (0,1,8),true,(111131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[20, 82, 26, 13, 117, 75],⟨areaIndex (0,3,8),false,(490423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[21, 83, 27, 14, 22, 71],⟨areaIndex (1,3,8),false,(142293/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[20, 8, 92, 94, 19, 21],⟨areaIndex (3,4,7),false,(528831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[21, 9, 93, 95, 97, 27, 25],⟨areaIndex (3,7,9),true,(17039/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[1, 83, 85, 15, 107, 48],⟨areaIndex (1,4,8),true,(148919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,3, true⟩,[71, 83, 15, 16, 22, 99],⟨areaIndex (2,3,8),false,(503073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[72, 84, 16, 17, 45, 98, 10],⟨areaIndex (2,7,8),true,(13369/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(13369/125000)⟩, ⟨areaIndex (2,3,8),false,(503073/1000000)⟩, ⟨areaIndex (1,4,8),true,(148919/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(17039/100000)⟩, ⟨areaIndex (3,4,7),false,(528831/1000000)⟩, ⟨areaIndex (1,3,8),false,(142293/250000)⟩,
   ⟨areaIndex (0,3,8),false,(490423/1000000)⟩, ⟨areaIndex (0,1,8),true,(111131/1000000)⟩, ⟨areaIndex (0,1,7),true,(98957/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(653249/1000000)⟩, ⟨areaIndex (0,4,7),true,(98411/500000)⟩, ⟨areaIndex (2,7,9),true,(94603/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 0,[41, 86],⟨areaIndex (0,3,4),true,(174679/250000)⟩⟩, .regular ⟨.polynomial 45,[42, 41],⟨areaIndex (0,3,5),true,(140553/200000)⟩⟩,
   .regular ⟨.polynomial 46,[106, 42],⟨areaIndex (1,3,5),true,(696899/1000000)⟩⟩, .regular ⟨.polynomial 47,[3, 91],⟨areaIndex (2,3,5),true,(353401/500000)⟩⟩,
   .regular ⟨.polynomial 48,[51, 14, 103],⟨areaIndex (0,2,4),true,(48027/125000)⟩⟩, .regular ⟨.polynomial 49,[21, 56, 104],⟨areaIndex (1,2,4),true,(71073/200000)⟩⟩,
   .regular ⟨.polynomial 50,[22, 110, 6],⟨areaIndex (1,2,8),true,(324911/1000000)⟩⟩, .regular ⟨.polynomial 51,[30, 111, 95],⟨areaIndex (1,3,8),true,(78359/250000)⟩⟩,
   .regular ⟨.polynomial 52,[112, 23, 22],⟨areaIndex (1,8,9),true,(167309/500000)⟩⟩, .regular ⟨.polynomial 53,[29, 52, 27],⟨areaIndex (2,3,4),true,(11387/25000)⟩⟩,
   .regular ⟨.polynomial 54,[109, 107, 23],⟨areaIndex (2,4,5),true,(152621/500000)⟩⟩, .regular ⟨.polynomial 55,[108, 11, 51],⟨areaIndex (2,5,8),true,(297001/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(297001/1000000)⟩, ⟨areaIndex (2,4,5),true,(152621/500000)⟩, ⟨areaIndex (2,3,4),true,(11387/25000)⟩,
   ⟨areaIndex (1,8,9),true,(167309/500000)⟩, ⟨areaIndex (1,3,8),true,(78359/250000)⟩, ⟨areaIndex (1,2,8),true,(324911/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(71073/200000)⟩, ⟨areaIndex (0,2,4),true,(48027/125000)⟩, ⟨areaIndex (2,3,5),true,(353401/500000)⟩,
   ⟨areaIndex (1,3,5),true,(696899/1000000)⟩, ⟨areaIndex (0,3,5),true,(140553/200000)⟩, ⟨areaIndex (0,3,4),true,(174679/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 56,[30, 100, 98],⟨areaIndex (3,4,7),true,(144713/500000)⟩⟩, .regular ⟨.polynomial 57,[31, 30, 98],⟨areaIndex (3,4,9),true,(160183/500000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 72, 125, 124, 90],⟨areaIndex (1,2,3),true,(57373/500000)⟩⟩, .regular ⟨.polynomial 58,[125, 119, 38, 17, 20],⟨areaIndex (1,4,7),true,(73369/500000)⟩⟩,
   .regular ⟨.polynomial 6,[58, 117, 127, 12, 97],⟨areaIndex (2,5,9),true,(55273/500000)⟩⟩, .regular ⟨.polynomial 59,[7, 114, 13, 116, 42],⟨areaIndex (2,3,7),true,(39323/200000)⟩⟩,
   .regular ⟨.polynomial 7,[147, 5, 138, 128, 101],⟨areaIndex (1,3,7),true,(63773/500000)⟩⟩, .regular ⟨.polynomial 8,[143, 5, 18, 120, 43],⟨areaIndex (0,3,9),true,(9887/50000)⟩⟩,
   .regular ⟨.polynomial 10,[144, 109, 58, 16, 102],⟨areaIndex (2,3,8),true,(12717/50000)⟩⟩, .regular ⟨.polynomial 11,[20, 110, 59, 115, 103],⟨areaIndex (3,4,8),true,(25981/250000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 8, 132, 123, 46],⟨areaIndex (1,3,9),true,(140503/1000000)⟩⟩, .regular ⟨.polynomial 60,[22, 109, 33, 1, 27],⟨areaIndex (0,4,8),true,(80777/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(80777/500000)⟩, ⟨areaIndex (1,3,9),true,(140503/1000000)⟩, ⟨areaIndex (3,4,8),true,(25981/250000)⟩,
   ⟨areaIndex (2,3,8),true,(12717/50000)⟩, ⟨areaIndex (0,3,9),true,(9887/50000)⟩, ⟨areaIndex (1,3,7),true,(63773/500000)⟩,
   ⟨areaIndex (2,3,7),true,(39323/200000)⟩, ⟨areaIndex (2,5,9),true,(55273/500000)⟩, ⟨areaIndex (1,4,7),true,(73369/500000)⟩,
   ⟨areaIndex (1,2,3),true,(57373/500000)⟩, ⟨areaIndex (3,4,9),true,(160183/500000)⟩, ⟨areaIndex (3,4,7),true,(144713/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 61,[134, 110, 8, 2, 28],⟨areaIndex (1,4,8),true,(75441/500000)⟩⟩, .regular ⟨.polynomial 62,[17, 110, 16, 3, 46],⟨areaIndex (3,8,9),true,(137459/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[26, 155, 130, 150, 19, 146, 32],⟨areaIndex (1,2,7),true,(140493/1000000)⟩⟩, .regular ⟨.polynomial 19,[113, 156, 131, 26, 2, 147, 33],⟨areaIndex (1,4,7),true,(47441/250000)⟩⟩,
   .regular ⟨.polynomial 63,[132, 8, 42, 157, 19, 148, 34],⟨areaIndex (1,7,9),true,(136691/1000000)⟩⟩, .regular ⟨.polynomial 21,[25, 133, 118, 2, 17, 10, 30],⟨areaIndex (1,5,7),true,(231933/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[150, 21, 33, 37, 10, 134, 35],⟨areaIndex (0,7,9),true,(120253/1000000)⟩⟩, .regular ⟨.polynomial 65,[29, 74, 120, 26, 69, 20, 55],⟨areaIndex (0,5,8),true,(842/3125)⟩⟩,
   .regular ⟨.polynomial 66,[29, 75, 121, 26, 24, 21, 56],⟨areaIndex (1,5,8),true,(55397/200000)⟩⟩, .regular ⟨.polynomial 67,[14, 76, 137, 23, 25, 132, 113],⟨areaIndex (3,7,8),true,(108863/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[4, 77, 138, 23, 1, 133, 114],⟨areaIndex (5,7,8),true,(100193/1000000)⟩⟩, .regular ⟨.polynomial 23,[164, 132, 33, 8, 162, 17, 112],⟨areaIndex (0,2,7),true,(132371/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(132371/1000000)⟩, ⟨areaIndex (5,7,8),true,(100193/1000000)⟩, ⟨areaIndex (3,7,8),true,(108863/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(55397/200000)⟩, ⟨areaIndex (0,5,8),true,(842/3125)⟩, ⟨areaIndex (0,7,9),true,(120253/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(231933/1000000)⟩, ⟨areaIndex (1,7,9),true,(136691/1000000)⟩, ⟨areaIndex (1,4,7),true,(47441/250000)⟩,
   ⟨areaIndex (1,2,7),true,(140493/1000000)⟩, ⟨areaIndex (3,8,9),true,(137459/1000000)⟩, ⟨areaIndex (1,4,8),true,(75441/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 24,[34, 36, 125, 0, 74, 133, 58],⟨areaIndex (2,3,7),true,(56719/250000)⟩⟩, .regular ⟨.polynomial 27,[33, 122, 20, 15, 138, 124, 109],⟨areaIndex (2,4,8),true,(104083/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[167, 124, 37, 142, 166, 4, 116],⟨areaIndex (0,7,8),true,(101231/1000000)⟩⟩, .regular ⟨.polynomial 69,[133, 58, 28, 13, 35, 124, 63],⟨areaIndex (5,8,9),true,(161879/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[4, 50, 139],⟨areaIndex (0,2,4),true,(422193/1000000)⟩⟩, .regular ⟨.polynomial 32,[161, 2, 7],⟨areaIndex (0,3,8),true,(151547/500000)⟩⟩,
   .regular ⟨.polynomial 71,[15, 14, 141],⟨areaIndex (1,2,4),true,(423257/1000000)⟩⟩, .regular ⟨.polynomial 33,[16, 147, 43],⟨areaIndex (1,2,8),true,(68089/200000)⟩⟩,
   .regular ⟨.polynomial 72,[148, 15, 58],⟨areaIndex (1,8,9),true,(34569/100000)⟩⟩, .regular ⟨.polynomial 36,[24, 7, 23],⟨areaIndex (2,3,4),true,(462347/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[143, 46, 11],⟨areaIndex (2,5,8),true,(60029/200000)⟩⟩, .regular ⟨.polynomial 38,[25, 13, 133],⟨areaIndex (3,4,7),true,(305787/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(305787/1000000)⟩, ⟨areaIndex (2,5,8),true,(60029/200000)⟩, ⟨areaIndex (2,3,4),true,(462347/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(34569/100000)⟩, ⟨areaIndex (1,2,8),true,(68089/200000)⟩, ⟨areaIndex (1,2,4),true,(423257/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(151547/500000)⟩, ⟨areaIndex (0,2,4),true,(422193/1000000)⟩, ⟨areaIndex (5,8,9),true,(161879/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(101231/1000000)⟩, ⟨areaIndex (2,4,8),true,(104083/1000000)⟩, ⟨areaIndex (2,3,7),true,(56719/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 39,[26, 22, 133],⟨areaIndex (3,4,9),true,(334383/1000000)⟩⟩, .regular ⟨.polynomial 40,[138, 15, 14],⟨areaIndex (3,5,7),true,(37757/125000)⟩⟩,
   .regular ⟨.polynomial 41,[139, 24, 10],⟨areaIndex (3,5,9),true,(196169/500000)⟩⟩, .support 73 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [8, 76] ⟨areaIndex (1,2,5),true,(48949/250000)⟩,
   .support 42 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [8, 57] ⟨areaIndex (1,2,3),true,(151029/1000000)⟩, .regular ⟨.polynomial 43,[49],⟨areaIndex (3,4,5),false,(146599/500000)⟩⟩,
   .regular ⟨.polynomial 44,[8],⟨areaIndex (2,4,5),false,(537653/1000000)⟩⟩, .regular ⟨.polynomial 44,[44],⟨areaIndex (2,3,4),false,(347379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[139, 8, 66, 176, 185, 166],⟨areaIndex (1,3,7),true,(65229/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[139, 146, 25, 15, 139],⟨areaIndex (0,5,8),false,(96819/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[140, 147, 26, 16, 182, 54],⟨areaIndex (2,3,8),true,(268977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[141, 148, 27, 17, 18, 3, 48],⟨areaIndex (2,4,8),false,(232391/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(232391/1000000)⟩, ⟨areaIndex (2,3,8),true,(268977/1000000)⟩, ⟨areaIndex (0,5,8),false,(96819/200000)⟩,
   ⟨areaIndex (1,3,7),true,(65229/500000)⟩, ⟨areaIndex (2,3,4),false,(347379/500000)⟩, ⟨areaIndex (2,4,5),false,(537653/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(146599/500000)⟩, ⟨areaIndex (1,2,3),true,(151029/1000000)⟩, ⟨areaIndex (1,2,5),true,(48949/250000)⟩,
   ⟨areaIndex (3,5,9),true,(196169/500000)⟩, ⟨areaIndex (3,5,7),true,(37757/125000)⟩, ⟨areaIndex (3,4,9),true,(334383/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[142, 149, 28, 18, 183, 161, 43],⟨areaIndex (2,8,9),true,(99041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[143, 150, 29, 19, 60, 155],⟨areaIndex (3,4,8),true,(2117/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[144, 151, 30, 20, 42, 11],⟨areaIndex (3,8,9),true,(31199/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[69, 29, 24, 183, 193, 10, 19],⟨areaIndex (1,2,7),true,(151901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[70, 30, 25, 184, 189, 41, 19],⟨areaIndex (1,7,9),true,(150723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[145, 164, 37, 1, 20, 4, 150],⟨areaIndex (7,8,9),true,(7797/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[75, 66, 170, 2, 173, 55, 153],⟨areaIndex (4,5,7),true,(15661/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[144, 17, 37, 10, 178, 168, 50],⟨areaIndex (2,7,9),true,(95311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[73, 34, 172, 11, 196, 67, 44],⟨areaIndex (0,4,7),true,(215373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[13, 7, 31, 10, 150, 149],⟨areaIndex (1,2,8),false,(645633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[97, 159, 23, 11, 200, 199, 197],⟨areaIndex (0,1,8),true,(56113/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[98, 160, 24, 12, 195, 153],⟨areaIndex (0,3,8),false,(473833/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(473833/1000000)⟩, ⟨areaIndex (0,1,8),true,(56113/500000)⟩, ⟨areaIndex (1,2,8),false,(645633/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(215373/1000000)⟩, ⟨areaIndex (2,7,9),true,(95311/1000000)⟩, ⟨areaIndex (4,5,7),true,(15661/125000)⟩,
   ⟨areaIndex (7,8,9),true,(7797/62500)⟩, ⟨areaIndex (1,7,9),true,(150723/1000000)⟩, ⟨areaIndex (1,2,7),true,(151901/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(31199/200000)⟩, ⟨areaIndex (3,4,8),true,(2117/20000)⟩, ⟨areaIndex (2,8,9),true,(99041/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[99, 161, 25, 13, 19, 149],⟨areaIndex (1,3,8),false,(545491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[18, 6, 170, 172, 17, 19],⟨areaIndex (3,4,7),false,(126281/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[19, 7, 171, 173, 175, 25, 23],⟨areaIndex (3,7,9),true,(18653/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,3, true⟩,[148, 160, 12, 13, 19, 176],⟨areaIndex (2,3,8),false,(481507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[149, 161, 13, 14, 39, 175, 8],⟨areaIndex (2,7,8),true,(27823/250000)⟩⟩, .regular ⟨.polynomial 0,[38, 163],⟨areaIndex (0,3,4),true,(701081/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[39, 43],⟨areaIndex (0,3,5),true,(354137/500000)⟩⟩, .regular ⟨.polynomial 46,[183, 44],⟨areaIndex (1,3,5),true,(700043/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[3, 46],⟨areaIndex (2,3,5),true,(145401/200000)⟩⟩, .regular ⟨.polynomial 48,[45, 12, 180],⟨areaIndex (0,2,4),true,(55093/125000)⟩⟩,
   .regular ⟨.polynomial 74,[43, 51, 16],⟨areaIndex (0,8,9),true,(86559/250000)⟩⟩, .regular ⟨.polynomial 49,[19, 55, 182],⟨areaIndex (1,2,4),true,(86933/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(86933/200000)⟩, ⟨areaIndex (0,8,9),true,(86559/250000)⟩, ⟨areaIndex (0,2,4),true,(55093/125000)⟩,
   ⟨areaIndex (2,3,5),true,(145401/200000)⟩, ⟨areaIndex (1,3,5),true,(700043/1000000)⟩, ⟨areaIndex (0,3,5),true,(354137/500000)⟩,
   ⟨areaIndex (0,3,4),true,(701081/1000000)⟩, ⟨areaIndex (2,7,8),true,(27823/250000)⟩, ⟨areaIndex (2,3,8),false,(481507/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(18653/100000)⟩, ⟨areaIndex (3,4,7),false,(126281/250000)⟩, ⟨areaIndex (1,3,8),false,(545491/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 50,[20, 188, 7],⟨areaIndex (1,2,8),true,(356193/1000000)⟩⟩, .regular ⟨.polynomial 51,[28, 189, 51],⟨areaIndex (1,3,8),true,(332321/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[190, 21, 20],⟨areaIndex (1,8,9),true,(14739/40000)⟩⟩, .regular ⟨.polynomial 53,[28, 49, 25],⟨areaIndex (2,3,4),true,(47891/100000)⟩⟩,
   .regular ⟨.polynomial 54,[187, 185, 21],⟨areaIndex (2,4,5),true,(38911/125000)⟩⟩, .regular ⟨.polynomial 55,[186, 12, 54],⟨areaIndex (2,5,8),true,(60897/200000)⟩⟩,
   .regular ⟨.polynomial 56,[28, 56, 176],⟨areaIndex (3,4,7),true,(307713/1000000)⟩⟩, .regular ⟨.polynomial 57,[29, 28, 176],⟨areaIndex (3,4,9),true,(70969/200000)⟩⟩,
   .regular ⟨.polynomial 75,[8, 193, 203, 4, 173],⟨areaIndex (2,4,9),true,(15303/125000)⟩⟩, .regular ⟨.polynomial 6,[41, 194, 204, 12, 174],⟨areaIndex (2,5,9),true,(6183/50000)⟩⟩,
   .regular ⟨.polynomial 7,[223, 3, 214, 204, 177],⟨areaIndex (1,3,7),true,(130801/1000000)⟩⟩, .regular ⟨.polynomial 8,[219, 3, 17, 196, 39],⟨areaIndex (0,3,9),true,(43509/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(43509/200000)⟩, ⟨areaIndex (1,3,7),true,(130801/1000000)⟩, ⟨areaIndex (2,5,9),true,(6183/50000)⟩,
   ⟨areaIndex (2,4,9),true,(15303/125000)⟩, ⟨areaIndex (3,4,9),true,(70969/200000)⟩, ⟨areaIndex (3,4,7),true,(307713/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(60897/200000)⟩, ⟨areaIndex (2,4,5),true,(38911/125000)⟩, ⟨areaIndex (2,3,4),true,(47891/100000)⟩,
   ⟨areaIndex (1,8,9),true,(14739/40000)⟩, ⟨areaIndex (1,3,8),true,(332321/1000000)⟩, ⟨areaIndex (1,2,8),true,(356193/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 10,[220, 185, 54, 15, 178],⟨areaIndex (2,3,8),true,(137967/500000)⟩⟩, .regular ⟨.polynomial 11,[19, 186, 55, 191, 179],⟨areaIndex (3,4,8),true,(1061/10000)⟩⟩,
   .regular ⟨.polynomial 60,[20, 184, 29, 0, 24],⟨areaIndex (0,4,8),true,(43579/250000)⟩⟩, .regular ⟨.polynomial 76,[15, 1, 209, 61, 43],⟨areaIndex (1,4,8),true,(170349/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[58, 60, 17, 189, 42],⟨areaIndex (3,8,9),true,(41967/250000)⟩⟩, .regular ⟨.polynomial 18,[24, 230, 205, 225, 16, 221, 29],⟨areaIndex (1,2,7),true,(30587/200000)⟩⟩,
   .regular ⟨.polynomial 19,[188, 231, 206, 24, 2, 222, 30],⟨areaIndex (1,4,7),true,(200693/1000000)⟩⟩, .regular ⟨.polynomial 63,[207, 7, 37, 232, 16, 223, 31],⟨areaIndex (1,7,9),true,(154801/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[51, 65, 7, 112, 19, 224, 31],⟨areaIndex (0,2,7),true,(138811/1000000)⟩⟩, .regular ⟨.polynomial 79,[24, 66, 194, 0, 15, 225, 29],⟨areaIndex (0,5,7),true,(238463/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[230, 210, 69, 35, 226, 21, 33],⟨areaIndex (0,2,7),true,(148693/1000000)⟩⟩, .regular ⟨.polynomial 64,[227, 20, 32, 36, 11, 211, 34],⟨areaIndex (0,7,9),true,(27657/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(27657/200000)⟩, ⟨areaIndex (0,2,7),true,(148693/1000000)⟩, ⟨areaIndex (0,5,7),true,(238463/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(138811/1000000)⟩, ⟨areaIndex (1,7,9),true,(154801/1000000)⟩, ⟨areaIndex (1,4,7),true,(200693/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(30587/200000)⟩, ⟨areaIndex (3,8,9),true,(41967/250000)⟩, ⟨areaIndex (1,4,8),true,(170349/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(43579/250000)⟩, ⟨areaIndex (3,4,8),true,(1061/10000)⟩, ⟨areaIndex (2,3,8),true,(137967/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 65,[29, 70, 197, 26, 66, 19, 52],⟨areaIndex (0,5,8),true,(300907/1000000)⟩⟩, .regular ⟨.polynomial 66,[29, 71, 198, 25, 23, 20, 53],⟨areaIndex (1,5,8),true,(77989/250000)⟩⟩,
   .regular ⟨.polynomial 67,[15, 72, 214, 22, 24, 209, 190],⟨areaIndex (3,7,8),true,(22947/200000)⟩⟩, .regular ⟨.polynomial 81,[61, 73, 0, 22, 200, 210, 55],⟨areaIndex (5,7,8),true,(109107/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[33, 35, 201, 5, 70, 209, 54],⟨areaIndex (2,3,7),true,(249623/1000000)⟩⟩, .regular ⟨.polynomial 82,[60, 198, 214, 13, 224, 15, 53],⟨areaIndex (1,3,9),true,(171071/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[33, 199, 20, 16, 215, 201, 186],⟨areaIndex (2,4,8),true,(108339/1000000)⟩⟩, .regular ⟨.polynomial 29,[244, 201, 37, 219, 243, 4, 193],⟨areaIndex (0,7,8),true,(10217/100000)⟩⟩,
   .regular ⟨.polynomial 69,[210, 55, 27, 15, 35, 201, 60],⟨areaIndex (5,8,9),true,(185787/1000000)⟩⟩, .regular ⟨.polynomial 70,[10, 48, 216],⟨areaIndex (0,2,4),true,(228533/500000)⟩⟩,
   .regular ⟨.polynomial 32,[238, 2, 7],⟨areaIndex (0,3,8),true,(61981/200000)⟩⟩, .regular ⟨.polynomial 71,[17, 16, 218],⟨areaIndex (1,2,4),true,(111657/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(111657/250000)⟩, ⟨areaIndex (0,3,8),true,(61981/200000)⟩, ⟨areaIndex (0,2,4),true,(228533/500000)⟩,
   ⟨areaIndex (5,8,9),true,(185787/1000000)⟩, ⟨areaIndex (0,7,8),true,(10217/100000)⟩, ⟨areaIndex (2,4,8),true,(108339/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(171071/1000000)⟩, ⟨areaIndex (2,3,7),true,(249623/1000000)⟩, ⟨areaIndex (5,7,8),true,(109107/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(22947/200000)⟩, ⟨areaIndex (1,5,8),true,(77989/250000)⟩, ⟨areaIndex (0,5,8),true,(300907/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 33,[18, 224, 43],⟨areaIndex (1,2,8),true,(357227/1000000)⟩⟩, .regular ⟨.polynomial 83,[35, 11, 210],⟨areaIndex (1,3,5),true,(737277/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[27, 226, 11],⟨areaIndex (1,3,8),true,(42317/125000)⟩⟩, .regular ⟨.polynomial 72,[227, 19, 57],⟨areaIndex (1,8,9),true,(372553/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[27, 9, 26],⟨areaIndex (2,3,4),true,(490373/1000000)⟩⟩, .regular ⟨.polynomial 37,[222, 48, 13],⟨areaIndex (2,5,8),true,(313399/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[28, 15, 212],⟨areaIndex (3,4,7),true,(62767/200000)⟩⟩, .regular ⟨.polynomial 39,[29, 26, 212],⟨areaIndex (3,4,9),true,(45871/125000)⟩⟩,
   .regular ⟨.polynomial 40,[217, 17, 16],⟨areaIndex (3,5,7),true,(158421/500000)⟩⟩, .regular ⟨.polynomial 41,[218, 28, 12],⟨areaIndex (3,5,9),true,(89331/200000)⟩⟩,
   .support 73 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [10, 75] ⟨areaIndex (1,2,5),true,(42379/200000)⟩, .support 42 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [10, 58] ⟨areaIndex (1,2,3),true,(166743/1000000)⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(166743/1000000)⟩, ⟨areaIndex (1,2,5),true,(42379/200000)⟩, ⟨areaIndex (3,5,9),true,(89331/200000)⟩,
   ⟨areaIndex (3,5,7),true,(158421/500000)⟩, ⟨areaIndex (3,4,9),true,(45871/125000)⟩, ⟨areaIndex (3,4,7),true,(62767/200000)⟩,
   ⟨areaIndex (2,5,8),true,(313399/1000000)⟩, ⟨areaIndex (2,3,4),true,(490373/1000000)⟩, ⟨areaIndex (1,8,9),true,(372553/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(42317/125000)⟩, ⟨areaIndex (1,3,5),true,(737277/1000000)⟩, ⟨areaIndex (1,2,8),true,(357227/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 43,[51],⟨areaIndex (3,4,5),false,(54599/200000)⟩⟩, .regular ⟨.polynomial 44,[8],⟨areaIndex (2,4,5),false,(509627/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[45],⟨areaIndex (2,3,4),false,(86089/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[217, 6, 29, 255, 264, 13],⟨areaIndex (1,3,7),true,(132291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[218, 225, 27, 17, 218],⟨areaIndex (0,5,8),false,(119321/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[219, 226, 28, 18, 261, 56],⟨areaIndex (2,3,8),true,(7039/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[220, 227, 29, 19, 20, 3, 49],⟨areaIndex (2,4,8),false,(215561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[221, 228, 30, 20, 262, 240, 45],⟨areaIndex (2,8,9),true,(20759/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[222, 229, 31, 21, 62, 234],⟨areaIndex (3,4,8),true,(106819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[223, 230, 32, 22, 45, 11],⟨areaIndex (3,8,9),true,(180247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[70, 31, 26, 262, 272, 10, 21],⟨areaIndex (1,2,7),true,(160761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[71, 32, 27, 263, 268, 29, 19],⟨areaIndex (1,7,9),true,(82351/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(82351/500000)⟩, ⟨areaIndex (1,2,7),true,(160761/1000000)⟩, ⟨areaIndex (3,8,9),true,(180247/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(106819/1000000)⟩, ⟨areaIndex (2,8,9),true,(20759/200000)⟩, ⟨areaIndex (2,4,8),false,(215561/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(7039/25000)⟩, ⟨areaIndex (0,5,8),false,(119321/250000)⟩, ⟨areaIndex (1,3,7),true,(132291/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(86089/125000)⟩, ⟨areaIndex (2,4,5),false,(509627/1000000)⟩, ⟨areaIndex (3,4,5),false,(54599/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[224, 243, 41, 1, 20, 4, 229],⟨areaIndex (7,8,9),true,(25857/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[75, 68, 249, 2, 252, 56, 232],⟨areaIndex (4,5,7),true,(1013/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[224, 19, 43, 10, 257, 247, 53],⟨areaIndex (2,7,9),true,(12169/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[225, 6, 47, 24, 258, 248, 54],⟨areaIndex (2,8,9),true,(104137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[75, 37, 252, 12, 276, 70, 49],⟨areaIndex (0,4,7),true,(111911/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[76, 38, 253, 13, 276, 70, 40],⟨areaIndex (0,5,7),true,(124159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[15, 9, 35, 12, 231, 230],⟨areaIndex (1,2,8),false,(642887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[16, 10, 36, 13, 16],⟨areaIndex (2,3,8),false,(236777/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[179, 241, 26, 14, 282, 281, 279],⟨areaIndex (0,1,8),true,(4523/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[180, 242, 27, 15, 277, 235],⟨areaIndex (0,3,8),false,(46097/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[181, 243, 28, 16, 22, 231],⟨areaIndex (1,3,8),false,(52941/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[21, 9, 252, 254, 20, 22],⟨areaIndex (3,4,7),false,(487169/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(487169/1000000)⟩, ⟨areaIndex (1,3,8),false,(52941/100000)⟩, ⟨areaIndex (0,3,8),false,(46097/100000)⟩,
   ⟨areaIndex (0,1,8),true,(4523/40000)⟩, ⟨areaIndex (2,3,8),false,(236777/500000)⟩, ⟨areaIndex (1,2,8),false,(642887/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(124159/500000)⟩, ⟨areaIndex (0,4,7),true,(111911/500000)⟩, ⟨areaIndex (2,8,9),true,(104137/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(12169/125000)⟩, ⟨areaIndex (4,5,7),true,(1013/8000)⟩, ⟨areaIndex (7,8,9),true,(25857/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[22, 10, 253, 255, 257, 28, 26],⟨areaIndex (3,7,9),true,(51883/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[230, 242, 15, 16, 44, 256, 10],⟨areaIndex (2,7,8),true,(57329/500000)⟩⟩,
   .regular ⟨.polynomial 0,[42, 244],⟨areaIndex (0,3,4),true,(35101/50000)⟩⟩, .regular ⟨.polynomial 45,[43, 47],⟨areaIndex (0,3,5),true,(718127/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[2, 49],⟨areaIndex (2,3,5),true,(736243/1000000)⟩⟩, .regular ⟨.polynomial 48,[54, 12, 260],⟨areaIndex (0,2,4),true,(93103/200000)⟩⟩,
   .regular ⟨.polynomial 84,[244, 282, 12],⟨areaIndex (3,5,7),false,(538871/1000000)⟩⟩, .regular ⟨.polynomial 74,[47, 55, 18],⟨areaIndex (0,8,9),true,(18487/50000)⟩⟩,
   .regular ⟨.polynomial 49,[21, 61, 263],⟨areaIndex (1,2,4),true,(227227/500000)⟩⟩, .regular ⟨.polynomial 50,[22, 269, 7],⟨areaIndex (1,2,8),true,(368419/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[43, 56, 255],⟨areaIndex (1,3,5),true,(185873/250000)⟩⟩, .regular ⟨.polynomial 51,[31, 271, 56],⟨areaIndex (1,3,8),true,(170013/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(170013/500000)⟩, ⟨areaIndex (1,3,5),true,(185873/250000)⟩, ⟨areaIndex (1,2,8),true,(368419/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(227227/500000)⟩, ⟨areaIndex (0,8,9),true,(18487/50000)⟩, ⟨areaIndex (3,5,7),false,(538871/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(93103/200000)⟩, ⟨areaIndex (2,3,5),true,(736243/1000000)⟩, ⟨areaIndex (0,3,5),true,(718127/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(35101/50000)⟩, ⟨areaIndex (2,7,8),true,(57329/500000)⟩, ⟨areaIndex (3,7,9),true,(51883/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 51,[13, 272, 57],⟨areaIndex (1,3,7),false,(12867/40000)⟩⟩, .regular ⟨.polynomial 52,[273, 25, 24],⟨areaIndex (1,8,9),true,(386987/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[32, 55, 29],⟨areaIndex (2,3,4),true,(248359/500000)⟩⟩, .regular ⟨.polynomial 54,[270, 268, 25],⟨areaIndex (2,4,5),true,(2501/8000)⟩⟩,
   .regular ⟨.polynomial 55,[269, 14, 60],⟨areaIndex (2,5,8),true,(63353/200000)⟩⟩, .regular ⟨.polynomial 57,[32, 31, 258],⟨areaIndex (3,4,9),true,(190033/500000)⟩⟩,
   .regular ⟨.polynomial 75,[9, 275, 285, 3, 255],⟨areaIndex (2,4,9),true,(63731/500000)⟩⟩, .regular ⟨.polynomial 6,[44, 276, 286, 14, 256],⟨areaIndex (2,5,9),true,(25411/200000)⟩⟩,
   .regular ⟨.polynomial 86,[305, 47, 296, 9, 258],⟨areaIndex (1,3,7),true,(33237/250000)⟩⟩, .regular ⟨.polynomial 8,[301, 3, 18, 278, 42],⟨areaIndex (0,3,9),true,(4569/20000)⟩⟩,
   .regular ⟨.polynomial 10,[302, 267, 59, 17, 260],⟨areaIndex (2,3,8),true,(71203/250000)⟩⟩, .regular ⟨.polynomial 11,[20, 268, 60, 273, 261],⟨areaIndex (3,4,8),true,(106919/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(106919/1000000)⟩, ⟨areaIndex (2,3,8),true,(71203/250000)⟩, ⟨areaIndex (0,3,9),true,(4569/20000)⟩,
   ⟨areaIndex (1,3,7),true,(33237/250000)⟩, ⟨areaIndex (2,5,9),true,(25411/200000)⟩, ⟨areaIndex (2,4,9),true,(63731/500000)⟩,
   ⟨areaIndex (3,4,9),true,(190033/500000)⟩, ⟨areaIndex (2,5,8),true,(63353/200000)⟩, ⟨areaIndex (2,4,5),true,(2501/8000)⟩,
   ⟨areaIndex (2,3,4),true,(248359/500000)⟩, ⟨areaIndex (1,8,9),true,(386987/1000000)⟩, ⟨areaIndex (1,3,7),false,(12867/40000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 60,[21, 266, 31, 0, 24],⟨areaIndex (0,4,8),true,(183137/1000000)⟩⟩, .regular ⟨.polynomial 76,[16, 1, 291, 66, 46],⟨areaIndex (1,4,8),true,(89861/500000)⟩⟩,
   .regular ⟨.polynomial 77,[63, 65, 18, 271, 45],⟨areaIndex (3,8,9),true,(96339/500000)⟩⟩, .regular ⟨.polynomial 18,[25, 312, 287, 307, 17, 303, 29],⟨areaIndex (1,2,7),true,(160773/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[270, 313, 288, 25, 2, 304, 30],⟨areaIndex (1,4,7),true,(104187/500000)⟩⟩, .regular ⟨.polynomial 63,[289, 7, 40, 314, 15, 305, 31],⟨areaIndex (1,7,9),true,(166541/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[54, 70, 7, 194, 20, 306, 31],⟨areaIndex (0,2,7),true,(30027/200000)⟩⟩, .regular ⟨.polynomial 79,[26, 71, 276, 0, 14, 307, 35],⟨areaIndex (0,5,7),true,(125269/500000)⟩⟩,
   .regular ⟨.polynomial 80,[312, 292, 75, 35, 308, 22, 33],⟨areaIndex (0,2,7),true,(8029/50000)⟩⟩, .regular ⟨.polynomial 64,[309, 19, 32, 36, 11, 293, 34],⟨areaIndex (0,7,9),true,(76219/500000)⟩⟩,
   .regular ⟨.polynomial 65,[30, 75, 279, 28, 71, 18, 55],⟨areaIndex (0,5,8),true,(316501/1000000)⟩⟩, .regular ⟨.polynomial 66,[24, 76, 280, 26, 23, 19, 56],⟨areaIndex (1,5,8),true,(33267/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(33267/100000)⟩, ⟨areaIndex (0,5,8),true,(316501/1000000)⟩, ⟨areaIndex (0,7,9),true,(76219/500000)⟩,
   ⟨areaIndex (0,2,7),true,(8029/50000)⟩, ⟨areaIndex (0,5,7),true,(125269/500000)⟩, ⟨areaIndex (0,2,7),true,(30027/200000)⟩,
   ⟨areaIndex (1,7,9),true,(166541/1000000)⟩, ⟨areaIndex (1,4,7),true,(104187/500000)⟩, ⟨areaIndex (1,2,7),true,(160773/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(96339/500000)⟩, ⟨areaIndex (1,4,8),true,(89861/500000)⟩, ⟨areaIndex (0,4,8),true,(183137/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 67,[15, 77, 296, 21, 24, 291, 272],⟨areaIndex (3,7,8),true,(118809/1000000)⟩⟩, .regular ⟨.polynomial 81,[64, 78, 0, 21, 282, 292, 58],⟨areaIndex (5,7,8),true,(11633/100000)⟩⟩,
   .regular ⟨.polynomial 24,[34, 36, 283, 5, 75, 291, 57],⟨areaIndex (2,3,7),true,(26419/100000)⟩⟩, .regular ⟨.polynomial 87,[10, 284, 281, 28, 299, 289, 32],⟨areaIndex (1,4,8),true,(90163/500000)⟩⟩,
   .regular ⟨.polynomial 88,[326, 67, 65, 316, 323, 1, 27],⟨areaIndex (0,2,5),true,(57311/250000)⟩⟩, .regular ⟨.polynomial 89,[321, 282, 298, 16, 320, 17, 58],⟨areaIndex (0,3,9),true,(229629/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[66, 283, 299, 2, 309, 18, 59],⟨areaIndex (1,3,9),true,(39173/200000)⟩⟩, .regular ⟨.polynomial 27,[38, 284, 23, 19, 300, 286, 271],⟨areaIndex (2,4,8),true,(109943/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[329, 286, 41, 304, 328, 7, 278],⟨areaIndex (0,7,8),true,(102749/1000000)⟩⟩, .regular ⟨.polynomial 69,[295, 53, 29, 18, 40, 286, 66],⟨areaIndex (5,8,9),true,(100471/500000)⟩⟩,
   .regular ⟨.polynomial 70,[13, 53, 301],⟨areaIndex (0,2,4),true,(238701/500000)⟩⟩, .regular ⟨.polynomial 31,[84, 12, 292],⟨areaIndex (0,3,5),true,(359703/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(359703/500000)⟩, ⟨areaIndex (0,2,4),true,(238701/500000)⟩, ⟨areaIndex (5,8,9),true,(100471/500000)⟩,
   ⟨areaIndex (0,7,8),true,(102749/1000000)⟩, ⟨areaIndex (2,4,8),true,(109943/1000000)⟩, ⟨areaIndex (1,3,9),true,(39173/200000)⟩,
   ⟨areaIndex (0,3,9),true,(229629/1000000)⟩, ⟨areaIndex (0,2,5),true,(57311/250000)⟩, ⟨areaIndex (1,4,8),true,(90163/500000)⟩,
   ⟨areaIndex (2,3,7),true,(26419/100000)⟩, ⟨areaIndex (5,7,8),true,(11633/100000)⟩, ⟨areaIndex (3,7,8),true,(118809/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 32,[324, 3, 11],⟨areaIndex (0,3,8),true,(157279/500000)⟩⟩, .regular ⟨.polynomial 71,[21, 20, 304],⟨areaIndex (1,2,4),true,(462147/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[22, 310, 48],⟨areaIndex (1,2,8),true,(368431/1000000)⟩⟩, .regular ⟨.polynomial 83,[39, 15, 296],⟨areaIndex (1,3,5),true,(11964/15625)⟩⟩,
   .regular ⟨.polynomial 35,[31, 312, 15],⟨areaIndex (1,3,8),true,(344757/1000000)⟩⟩, .regular ⟨.polynomial 72,[313, 23, 64],⟨areaIndex (1,8,9),true,(194413/500000)⟩⟩,
   .regular ⟨.polynomial 36,[31, 10, 30],⟨areaIndex (2,3,4),true,(250837/500000)⟩⟩, .regular ⟨.polynomial 37,[308, 53, 17],⟨areaIndex (2,5,8),true,(80997/250000)⟩⟩,
   .regular ⟨.polynomial 38,[32, 19, 298],⟨areaIndex (3,4,7),true,(39841/125000)⟩⟩, .regular ⟨.polynomial 39,[33, 30, 298],⟨areaIndex (3,4,9),true,(392597/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[303, 21, 20],⟨areaIndex (3,5,7),true,(328139/1000000)⟩⟩, .regular ⟨.polynomial 41,[304, 32, 13],⟨areaIndex (3,5,9),true,(24331/50000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(24331/50000)⟩, ⟨areaIndex (3,5,7),true,(328139/1000000)⟩, ⟨areaIndex (3,4,9),true,(392597/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(39841/125000)⟩, ⟨areaIndex (2,5,8),true,(80997/250000)⟩, ⟨areaIndex (2,3,4),true,(250837/500000)⟩,
   ⟨areaIndex (1,8,9),true,(194413/500000)⟩, ⟨areaIndex (1,3,8),true,(344757/1000000)⟩, ⟨areaIndex (1,3,5),true,(11964/15625)⟩,
   ⟨areaIndex (1,2,8),true,(368431/1000000)⟩, ⟨areaIndex (1,2,4),true,(462147/1000000)⟩, ⟨areaIndex (0,3,8),true,(157279/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.support 73 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [10, 82] ⟨areaIndex (1,2,5),true,(231919/1000000)⟩, .support 42 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [10, 62] ⟨areaIndex (1,2,3),true,(35553/200000)⟩,
   .regular ⟨.polynomial 44,[7],⟨areaIndex (2,4,5),false,(249163/500000)⟩⟩, .regular ⟨.polynomial 44,[47],⟨areaIndex (2,3,4),false,(5499/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[303, 40, 39, 15, 343, 321, 45],⟨areaIndex (2,8,9),true,(105769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[303, 6, 33, 341, 350, 13],⟨areaIndex (1,3,7),true,(137233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[304, 311, 31, 17, 304],⟨areaIndex (0,5,8),false,(472631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[305, 312, 32, 18, 347, 62],⟨areaIndex (2,3,8),true,(57741/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[306, 313, 33, 19, 21, 4, 52],⟨areaIndex (2,4,8),false,(206931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[307, 314, 34, 20, 28, 252],⟨areaIndex (2,5,8),false,(231403/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[308, 315, 35, 21, 67, 320],⟨areaIndex (3,4,8),true,(10741/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[309, 316, 36, 22, 29, 11],⟨areaIndex (3,8,9),true,(24771/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(24771/125000)⟩, ⟨areaIndex (3,4,8),true,(10741/100000)⟩, ⟨areaIndex (2,5,8),false,(231403/500000)⟩,
   ⟨areaIndex (2,4,8),false,(206931/1000000)⟩, ⟨areaIndex (2,3,8),true,(57741/200000)⟩, ⟨areaIndex (0,5,8),false,(472631/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(137233/1000000)⟩, ⟨areaIndex (2,8,9),true,(105769/1000000)⟩, ⟨areaIndex (2,3,4),false,(5499/8000)⟩,
   ⟨areaIndex (2,4,5),false,(249163/500000)⟩, ⟨areaIndex (1,2,3),true,(35553/200000)⟩, ⟨areaIndex (1,2,5),true,(231919/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[74, 35, 27, 348, 358, 10, 21],⟨areaIndex (1,2,7),true,(167461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[75, 36, 28, 349, 354, 30, 19],⟨areaIndex (1,7,9),true,(17561/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[310, 329, 45, 1, 20, 9, 315],⟨areaIndex (7,8,9),true,(131871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[80, 73, 335, 2, 338, 59, 318],⟨areaIndex (4,5,7),true,(31757/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[310, 19, 47, 10, 343, 333, 57],⟨areaIndex (2,7,9),true,(6143/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[311, 6, 37, 24, 344, 334, 58],⟨areaIndex (2,8,9),true,(26571/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[79, 41, 338, 12, 362, 75, 53],⟨areaIndex (0,4,7),true,(230503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[80, 42, 339, 13, 362, 31, 44],⟨areaIndex (0,5,7),true,(130487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[16, 9, 36, 12, 317, 316],⟨areaIndex (1,2,8),false,(80221/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[17, 10, 37, 13, 17],⟨areaIndex (2,3,8),false,(235011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[265, 327, 26, 14, 368, 367, 365],⟨areaIndex (0,1,8),true,(113753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[266, 328, 27, 15, 363, 321],⟨areaIndex (0,3,8),false,(225347/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(225347/500000)⟩, ⟨areaIndex (0,1,8),true,(113753/1000000)⟩, ⟨areaIndex (2,3,8),false,(235011/500000)⟩,
   ⟨areaIndex (1,2,8),false,(80221/125000)⟩, ⟨areaIndex (0,5,7),true,(130487/500000)⟩, ⟨areaIndex (0,4,7),true,(230503/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(26571/250000)⟩, ⟨areaIndex (2,7,9),true,(6143/62500)⟩, ⟨areaIndex (4,5,7),true,(31757/250000)⟩,
   ⟨areaIndex (7,8,9),true,(131871/1000000)⟩, ⟨areaIndex (1,7,9),true,(17561/100000)⟩, ⟨areaIndex (1,2,7),true,(167461/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[267, 329, 28, 16, 22, 317],⟨areaIndex (1,3,8),false,(6459/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[22, 9, 338, 340, 342, 27, 25],⟨areaIndex (3,7,9),true,(222371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[16, 48, 84, 339, 4, 331],⟨areaIndex (3,7,8),false,(118043/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[316, 328, 15, 16, 48, 342, 10],⟨areaIndex (2,7,8),true,(58379/500000)⟩⟩,
   .regular ⟨.polynomial 0,[43, 330],⟨areaIndex (0,3,4),true,(702599/1000000)⟩⟩, .regular ⟨.polynomial 45,[44, 51],⟨areaIndex (0,3,5),true,(725929/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[2, 53],⟨areaIndex (2,3,5),true,(742417/1000000)⟩⟩, .regular ⟨.polynomial 48,[58, 12, 346],⟨areaIndex (0,2,4),true,(484083/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[59, 47, 4],⟨areaIndex (0,2,8),true,(380087/1000000)⟩⟩, .regular ⟨.polynomial 84,[331, 369, 13],⟨areaIndex (3,5,7),false,(105243/200000)⟩⟩,
   .regular ⟨.polynomial 74,[49, 60, 19],⟨areaIndex (0,8,9),true,(193529/500000)⟩⟩, .regular ⟨.polynomial 49,[22, 66, 350],⟨areaIndex (1,2,4),true,(93767/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(93767/200000)⟩, ⟨areaIndex (0,8,9),true,(193529/500000)⟩, ⟨areaIndex (3,5,7),false,(105243/200000)⟩,
   ⟨areaIndex (0,2,8),true,(380087/1000000)⟩, ⟨areaIndex (0,2,4),true,(484083/1000000)⟩, ⟨areaIndex (2,3,5),true,(742417/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(725929/1000000)⟩, ⟨areaIndex (0,3,4),true,(702599/1000000)⟩, ⟨areaIndex (2,7,8),true,(58379/500000)⟩,
   ⟨areaIndex (3,7,8),false,(118043/500000)⟩, ⟨areaIndex (3,7,9),true,(222371/1000000)⟩, ⟨areaIndex (1,3,8),false,(6459/12500)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 50,[23, 356, 8],⟨areaIndex (1,2,8),true,(377219/1000000)⟩⟩, .regular ⟨.polynomial 85,[44, 61, 342],⟨areaIndex (1,3,5),true,(770427/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[32, 358, 61],⟨areaIndex (1,3,8),true,(174521/500000)⟩⟩, .regular ⟨.polynomial 51,[14, 359, 62],⟨areaIndex (1,3,7),false,(304911/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[360, 26, 25],⟨areaIndex (1,8,9),true,(400481/1000000)⟩⟩, .regular ⟨.polynomial 53,[33, 57, 30],⟨areaIndex (2,3,4),true,(253029/500000)⟩⟩,
   .regular ⟨.polynomial 54,[357, 355, 26],⟨areaIndex (2,4,5),true,(78257/250000)⟩⟩, .regular ⟨.polynomial 55,[356, 15, 65],⟨areaIndex (2,5,8),true,(40761/125000)⟩⟩,
   .regular ⟨.polynomial 57,[33, 32, 345],⟨areaIndex (3,4,9),true,(199289/500000)⟩⟩, .regular ⟨.polynomial 75,[9, 362, 372, 3, 342],⟨areaIndex (2,4,9),true,(130641/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[45, 363, 373, 15, 343],⟨areaIndex (2,5,9),true,(65283/500000)⟩⟩, .regular ⟨.polynomial 91,[392, 16, 17, 45, 340],⟨areaIndex (0,2,3),true,(243617/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(243617/1000000)⟩, ⟨areaIndex (2,5,9),true,(65283/500000)⟩, ⟨areaIndex (2,4,9),true,(130641/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(199289/500000)⟩, ⟨areaIndex (2,5,8),true,(40761/125000)⟩, ⟨areaIndex (2,4,5),true,(78257/250000)⟩,
   ⟨areaIndex (2,3,4),true,(253029/500000)⟩, ⟨areaIndex (1,8,9),true,(400481/1000000)⟩, ⟨areaIndex (1,3,7),false,(304911/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(174521/500000)⟩, ⟨areaIndex (1,3,5),true,(770427/1000000)⟩, ⟨areaIndex (1,2,8),true,(377219/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 86,[393, 49, 384, 10, 346],⟨areaIndex (1,3,7),true,(137733/1000000)⟩⟩, .regular ⟨.polynomial 8,[1, 4, 20, 366, 45],⟨areaIndex (0,3,9),true,(118161/500000)⟩⟩,
   .regular ⟨.polynomial 11,[21, 355, 61, 360, 348],⟨areaIndex (3,4,8),true,(107471/1000000)⟩⟩, .regular ⟨.polynomial 92,[19, 0, 22, 67, 47],⟨areaIndex (0,4,8),true,(5877/31250)⟩⟩,
   .regular ⟨.polynomial 76,[16, 1, 378, 68, 48],⟨areaIndex (1,4,8),true,(11519/62500)⟩⟩, .regular ⟨.polynomial 93,[4, 25, 373, 74, 26],⟨areaIndex (1,2,7),true,(172187/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[21, 359, 65, 10, 47],⟨areaIndex (2,3,8),true,(36477/125000)⟩⟩, .regular ⟨.polynomial 77,[66, 69, 20, 360, 48],⟨areaIndex (3,8,9),true,(104949/500000)⟩⟩,
   .regular ⟨.polynomial 19,[358, 401, 376, 27, 3, 392, 32],⟨areaIndex (1,4,7),true,(21419/100000)⟩⟩, .regular ⟨.polynomial 63,[377, 7, 42, 402, 16, 393, 33],⟨areaIndex (1,7,9),true,(87807/500000)⟩⟩,
   .regular ⟨.polynomial 80,[10, 378, 79, 35, 394, 21, 33],⟨areaIndex (0,2,7),true,(84949/500000)⟩⟩, .regular ⟨.polynomial 95,[29, 379, 60, 36, 395, 83, 34],⟨areaIndex (0,5,7),true,(131383/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(131383/500000)⟩, ⟨areaIndex (0,2,7),true,(84949/500000)⟩, ⟨areaIndex (1,7,9),true,(87807/500000)⟩,
   ⟨areaIndex (1,4,7),true,(21419/100000)⟩, ⟨areaIndex (3,8,9),true,(104949/500000)⟩, ⟨areaIndex (2,3,8),true,(36477/125000)⟩,
   ⟨areaIndex (1,2,7),true,(172187/1000000)⟩, ⟨areaIndex (1,4,8),true,(11519/62500)⟩, ⟨areaIndex (0,4,8),true,(5877/31250)⟩,
   ⟨areaIndex (3,4,8),true,(107471/1000000)⟩, ⟨areaIndex (0,3,9),true,(118161/500000)⟩, ⟨areaIndex (1,3,7),true,(137733/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 64,[396, 19, 34, 37, 10, 380, 35],⟨areaIndex (0,7,9),true,(81783/500000)⟩⟩, .regular ⟨.polynomial 65,[31, 77, 366, 29, 72, 18, 57],⟨areaIndex (0,5,8),true,(324853/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[24, 78, 367, 26, 23, 19, 58],⟨areaIndex (1,5,8),true,(345611/1000000)⟩⟩, .regular ⟨.polynomial 67,[14, 79, 383, 21, 24, 378, 359],⟨areaIndex (3,7,8),true,(3049/25000)⟩⟩,
   .regular ⟨.polynomial 81,[65, 80, 0, 21, 369, 379, 60],⟨areaIndex (5,7,8),true,(120607/1000000)⟩⟩, .regular ⟨.polynomial 24,[35, 37, 370, 6, 76, 378, 58],⟨areaIndex (2,3,7),true,(274659/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[9, 371, 368, 28, 386, 376, 32],⟨areaIndex (1,4,8),true,(190451/1000000)⟩⟩, .regular ⟨.polynomial 88,[413, 68, 66, 403, 410, 1, 27],⟨areaIndex (0,2,5),true,(127297/500000)⟩⟩,
   .regular ⟨.polynomial 89,[20, 369, 385, 16, 407, 17, 59],⟨areaIndex (0,3,9),true,(60577/250000)⟩⟩, .regular ⟨.polynomial 82,[67, 370, 386, 2, 396, 18, 60],⟨areaIndex (1,3,9),true,(42757/200000)⟩⟩,
   .regular ⟨.polynomial 27,[39, 371, 23, 19, 387, 373, 358],⟨areaIndex (2,4,8),true,(111181/1000000)⟩⟩, .regular ⟨.polynomial 29,[416, 373, 42, 391, 415, 7, 365],⟨areaIndex (0,7,8),true,(51591/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(51591/500000)⟩, ⟨areaIndex (2,4,8),true,(111181/1000000)⟩, ⟨areaIndex (1,3,9),true,(42757/200000)⟩,
   ⟨areaIndex (0,3,9),true,(60577/250000)⟩, ⟨areaIndex (0,2,5),true,(127297/500000)⟩, ⟨areaIndex (1,4,8),true,(190451/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(274659/1000000)⟩, ⟨areaIndex (5,7,8),true,(120607/1000000)⟩, ⟨areaIndex (3,7,8),true,(3049/25000)⟩,
   ⟨areaIndex (1,5,8),true,(345611/1000000)⟩, ⟨areaIndex (0,5,8),true,(324853/1000000)⟩, ⟨areaIndex (0,7,9),true,(81783/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 69,[382, 54, 29, 16, 41, 373, 68],⟨areaIndex (5,8,9),true,(210413/1000000)⟩⟩, .regular ⟨.polynomial 70,[14, 54, 388],⟨areaIndex (0,2,4),true,(493401/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[85, 12, 379],⟨areaIndex (0,3,5),true,(732411/1000000)⟩⟩, .regular ⟨.polynomial 32,[411, 3, 11],⟨areaIndex (0,3,8),true,(159071/500000)⟩⟩,
   .regular ⟨.polynomial 96,[39, 13, 66],⟨areaIndex (1,2,5),true,(32503/125000)⟩⟩, .regular ⟨.polynomial 33,[23, 397, 49],⟨areaIndex (1,2,8),true,(76389/200000)⟩⟩,
   .regular ⟨.polynomial 83,[39, 15, 383],⟨areaIndex (1,3,5),true,(787653/1000000)⟩⟩, .regular ⟨.polynomial 35,[30, 399, 15],⟨areaIndex (1,3,8),true,(352693/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[400, 22, 65],⟨areaIndex (1,8,9),true,(80097/200000)⟩⟩, .regular ⟨.polynomial 36,[26, 10, 30],⟨areaIndex (2,3,4),true,(127617/250000)⟩⟩,
   .regular ⟨.polynomial 37,[395, 54, 17],⟨areaIndex (2,5,8),true,(66073/200000)⟩⟩, .regular ⟨.polynomial 38,[32, 19, 385],⟨areaIndex (3,4,7),true,(322431/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(322431/1000000)⟩, ⟨areaIndex (2,5,8),true,(66073/200000)⟩, ⟨areaIndex (2,3,4),true,(127617/250000)⟩,
   ⟨areaIndex (1,8,9),true,(80097/200000)⟩, ⟨areaIndex (1,3,8),true,(352693/1000000)⟩, ⟨areaIndex (1,3,5),true,(787653/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(76389/200000)⟩, ⟨areaIndex (1,2,5),true,(32503/125000)⟩, ⟨areaIndex (0,3,8),true,(159071/500000)⟩,
   ⟨areaIndex (0,3,5),true,(732411/1000000)⟩, ⟨areaIndex (0,2,4),true,(493401/1000000)⟩, ⟨areaIndex (5,8,9),true,(210413/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 39,[33, 28, 385],⟨areaIndex (3,4,9),true,(410369/1000000)⟩⟩, .regular ⟨.polynomial 40,[390, 21, 20],⟨areaIndex (3,5,7),true,(335567/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[391, 30, 13],⟨areaIndex (3,5,9),true,(513311/1000000)⟩⟩, .support 42 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [9, 62] ⟨areaIndex (1,2,3),true,(189023/1000000)⟩,
   .regular ⟨.polynomial 44,[6],⟨areaIndex (2,4,5),false,(122383/250000)⟩⟩, .regular ⟨.polynomial 44,[46],⟨areaIndex (2,3,4),false,(171743/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[389, 39, 38, 14, 429, 407, 44],⟨areaIndex (2,8,9),true,(53553/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[389, 5, 31, 427, 436, 12],⟨areaIndex (1,3,7),true,(35207/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[390, 397, 30, 16, 390],⟨areaIndex (0,5,8),false,(469047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[391, 398, 31, 17, 45, 62],⟨areaIndex (2,3,8),true,(58817/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[392, 399, 32, 18, 20, 4, 51],⟨areaIndex (2,4,8),false,(25101/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[393, 400, 33, 19, 27, 338],⟨areaIndex (2,5,8),false,(91287/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(91287/200000)⟩, ⟨areaIndex (2,4,8),false,(25101/125000)⟩, ⟨areaIndex (2,3,8),true,(58817/200000)⟩,
   ⟨areaIndex (0,5,8),false,(469047/1000000)⟩, ⟨areaIndex (1,3,7),true,(35207/250000)⟩, ⟨areaIndex (2,8,9),true,(53553/500000)⟩,
   ⟨areaIndex (2,3,4),false,(171743/250000)⟩, ⟨areaIndex (2,4,5),false,(122383/250000)⟩, ⟨areaIndex (1,2,3),true,(189023/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(513311/1000000)⟩, ⟨areaIndex (3,5,7),true,(335567/1000000)⟩, ⟨areaIndex (3,4,9),true,(410369/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[394, 401, 34, 20, 67, 406],⟨areaIndex (3,4,8),true,(2157/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[395, 402, 35, 21, 28, 10],⟨areaIndex (3,8,9),true,(3299/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[74, 34, 26, 434, 444, 10, 20],⟨areaIndex (1,2,7),true,(87303/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[75, 35, 27, 435, 440, 29, 18],⟨areaIndex (1,7,9),true,(184101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[396, 415, 43, 1, 19, 9, 401],⟨areaIndex (7,8,9),true,(133733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[80, 73, 421, 2, 424, 58, 404],⟨areaIndex (4,5,7),true,(127187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[396, 18, 45, 10, 429, 419, 56],⟨areaIndex (2,7,9),true,(98927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[397, 6, 36, 23, 430, 420, 57],⟨areaIndex (2,8,9),true,(26961/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[79, 40, 424, 12, 448, 75, 52],⟨areaIndex (0,4,7),true,(47111/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[80, 41, 425, 13, 448, 30, 43],⟨areaIndex (0,5,7),true,(271271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[16, 9, 35, 12, 16],⟨areaIndex (2,3,8),false,(467941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[350, 21, 420, 41, 350],⟨areaIndex (2,3,7),false,(478433/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(478433/1000000)⟩, ⟨areaIndex (2,3,8),false,(467941/1000000)⟩, ⟨areaIndex (0,5,7),true,(271271/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(47111/200000)⟩, ⟨areaIndex (2,8,9),true,(26961/250000)⟩, ⟨areaIndex (2,7,9),true,(98927/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(127187/1000000)⟩, ⟨areaIndex (7,8,9),true,(133733/1000000)⟩, ⟨areaIndex (1,7,9),true,(184101/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(87303/500000)⟩, ⟨areaIndex (3,8,9),true,(3299/15625)⟩, ⟨areaIndex (3,4,8),true,(2157/20000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[351, 413, 25, 14, 454, 453, 451],⟨areaIndex (0,1,8),true,(57081/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[352, 414, 26, 15, 61, 407],⟨areaIndex (0,3,8),false,(11109/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[353, 415, 27, 16, 22, 403],⟨areaIndex (1,3,8),false,(127151/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[22, 9, 424, 426, 428, 26, 24],⟨areaIndex (3,7,9),true,(116571/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[16, 47, 84, 425, 5, 417],⟨areaIndex (3,7,8),false,(114553/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[402, 414, 15, 16, 47, 428, 10],⟨areaIndex (2,7,8),true,(14783/125000)⟩⟩,
   .regular ⟨.polynomial 0,[42, 416],⟨areaIndex (0,3,4),true,(87879/125000)⟩⟩, .regular ⟨.polynomial 47,[1, 51],⟨areaIndex (2,3,5),true,(373537/500000)⟩⟩,
   .regular ⟨.polynomial 48,[57, 11, 431],⟨areaIndex (0,2,4),true,(498453/1000000)⟩⟩, .regular ⟨.polynomial 90,[58, 45, 3],⟨areaIndex (0,2,8),true,(24459/62500)⟩⟩,
   .regular ⟨.polynomial 84,[416, 454, 12],⟨areaIndex (3,5,7),false,(257959/500000)⟩⟩, .regular ⟨.polynomial 2,[43, 57, 424],⟨areaIndex (0,3,5),true,(147199/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(147199/200000)⟩, ⟨areaIndex (3,5,7),false,(257959/500000)⟩, ⟨areaIndex (0,2,8),true,(24459/62500)⟩,
   ⟨areaIndex (0,2,4),true,(498453/1000000)⟩, ⟨areaIndex (2,3,5),true,(373537/500000)⟩, ⟨areaIndex (0,3,4),true,(87879/125000)⟩,
   ⟨areaIndex (2,7,8),true,(14783/125000)⟩, ⟨areaIndex (3,7,8),false,(114553/500000)⟩, ⟨areaIndex (3,7,9),true,(116571/500000)⟩,
   ⟨areaIndex (1,3,8),false,(127151/250000)⟩, ⟨areaIndex (0,3,8),false,(11109/25000)⟩, ⟨areaIndex (0,1,8),true,(57081/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 74,[48, 59, 19],⟨areaIndex (0,8,9),true,(400481/1000000)⟩⟩, .regular ⟨.polynomial 49,[22, 64, 436],⟨areaIndex (1,2,4),true,(120449/250000)⟩⟩,
   .regular ⟨.polynomial 50,[23, 442, 8],⟨areaIndex (1,2,8),true,(38587/100000)⟩⟩, .regular ⟨.polynomial 85,[43, 60, 428],⟨areaIndex (1,3,5),true,(98913/125000)⟩⟩,
   .regular ⟨.polynomial 51,[32, 444, 60],⟨areaIndex (1,3,8),true,(88947/250000)⟩⟩, .regular ⟨.polynomial 51,[14, 445, 61],⟨areaIndex (1,3,7),false,(73411/250000)⟩⟩,
   .regular ⟨.polynomial 52,[446, 26, 25],⟨areaIndex (1,8,9),true,(205417/500000)⟩⟩, .regular ⟨.polynomial 53,[33, 56, 30],⟨areaIndex (2,3,4),true,(128279/250000)⟩⟩,
   .regular ⟨.polynomial 54,[443, 441, 26],⟨areaIndex (2,4,5),true,(313187/1000000)⟩⟩, .regular ⟨.polynomial 55,[442, 15, 64],⟨areaIndex (2,5,8),true,(331871/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[33, 66, 432],⟨areaIndex (3,4,7),true,(32281/100000)⟩⟩, .regular ⟨.polynomial 57,[34, 33, 432],⟨areaIndex (3,4,9),true,(205993/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(205993/500000)⟩, ⟨areaIndex (3,4,7),true,(32281/100000)⟩, ⟨areaIndex (2,5,8),true,(331871/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(313187/1000000)⟩, ⟨areaIndex (2,3,4),true,(128279/250000)⟩, ⟨areaIndex (1,8,9),true,(205417/500000)⟩,
   ⟨areaIndex (1,3,7),false,(73411/250000)⟩, ⟨areaIndex (1,3,8),true,(88947/250000)⟩, ⟨areaIndex (1,3,5),true,(98913/125000)⟩,
   ⟨areaIndex (1,2,8),true,(38587/100000)⟩, ⟨areaIndex (1,2,4),true,(120449/250000)⟩, ⟨areaIndex (0,8,9),true,(400481/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 75,[10, 449, 459, 4, 429],⟨areaIndex (2,4,9),true,(133323/1000000)⟩⟩, .regular ⟨.polynomial 6,[56, 450, 460, 17, 430],⟨areaIndex (2,5,9),true,(33739/250000)⟩⟩,
   .regular ⟨.polynomial 91,[479, 18, 14, 46, 427],⟨areaIndex (0,2,3),true,(254503/1000000)⟩⟩, .regular ⟨.polynomial 86,[480, 49, 471, 11, 433],⟨areaIndex (1,3,7),true,(70607/500000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 4, 21, 453, 46],⟨areaIndex (0,3,9),true,(123901/500000)⟩⟩, .regular ⟨.polynomial 11,[22, 442, 61, 447, 435],⟨areaIndex (3,4,8),true,(13487/125000)⟩⟩,
   .regular ⟨.polynomial 93,[2, 24, 458, 72, 25],⟨areaIndex (1,2,7),true,(36877/200000)⟩⟩, .regular ⟨.polynomial 97,[454, 53, 452, 8, 31],⟨areaIndex (4,5,7),true,(63989/500000)⟩⟩,
   .regular ⟨.polynomial 94,[22, 445, 64, 10, 47],⟨areaIndex (2,3,8),true,(75673/250000)⟩⟩, .regular ⟨.polynomial 77,[65, 68, 20, 446, 48],⟨areaIndex (3,8,9),true,(111061/500000)⟩⟩,
   .regular ⟨.polynomial 19,[444, 487, 462, 27, 75, 478, 32],⟨areaIndex (1,4,7),true,(10931/50000)⟩⟩, .regular ⟨.polynomial 80,[8, 463, 77, 34, 479, 20, 32],⟨areaIndex (0,2,7),true,(22343/125000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(22343/125000)⟩, ⟨areaIndex (1,4,7),true,(10931/50000)⟩, ⟨areaIndex (3,8,9),true,(111061/500000)⟩,
   ⟨areaIndex (2,3,8),true,(75673/250000)⟩, ⟨areaIndex (4,5,7),true,(63989/500000)⟩, ⟨areaIndex (1,2,7),true,(36877/200000)⟩,
   ⟨areaIndex (3,4,8),true,(13487/125000)⟩, ⟨areaIndex (0,3,9),true,(123901/500000)⟩, ⟨areaIndex (1,3,7),true,(70607/500000)⟩,
   ⟨areaIndex (0,2,3),true,(254503/1000000)⟩, ⟨areaIndex (2,5,9),true,(33739/250000)⟩, ⟨areaIndex (2,4,9),true,(133323/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 22,[29, 464, 13, 35, 480, 77, 33],⟨areaIndex (0,4,7),true,(117917/500000)⟩⟩, .regular ⟨.polynomial 95,[25, 465, 59, 36, 481, 82, 34],⟨areaIndex (0,5,7),true,(273097/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[482, 19, 34, 37, 9, 466, 35],⟨areaIndex (0,7,9),true,(34553/200000)⟩⟩, .regular ⟨.polynomial 65,[27, 76, 452, 30, 71, 18, 57],⟨areaIndex (0,5,8),true,(331633/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[24, 77, 453, 26, 23, 19, 58],⟨areaIndex (1,5,8),true,(88873/250000)⟩⟩, .regular ⟨.polynomial 67,[13, 78, 469, 21, 24, 464, 445],⟨areaIndex (3,7,8),true,(124333/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[64, 79, 0, 21, 455, 465, 60],⟨areaIndex (5,7,8),true,(123581/1000000)⟩⟩, .regular ⟨.polynomial 24,[31, 37, 456, 7, 75, 464, 58],⟨areaIndex (2,3,7),true,(284091/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[7, 457, 454, 32, 80, 462, 33],⟨areaIndex (0,4,8),true,(96891/500000)⟩⟩, .regular ⟨.polynomial 87,[10, 458, 455, 29, 473, 463, 34],⟨areaIndex (1,4,8),true,(99407/500000)⟩⟩,
   .regular ⟨.polynomial 88,[500, 68, 77, 490, 497, 2, 28],⟨areaIndex (0,2,5),true,(69651/250000)⟩⟩, .regular ⟨.polynomial 82,[67, 456, 472, 1, 482, 17, 60],⟨areaIndex (1,3,9),true,(57397/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(57397/250000)⟩, ⟨areaIndex (0,2,5),true,(69651/250000)⟩, ⟨areaIndex (1,4,8),true,(99407/500000)⟩,
   ⟨areaIndex (0,4,8),true,(96891/500000)⟩, ⟨areaIndex (2,3,7),true,(284091/1000000)⟩, ⟨areaIndex (5,7,8),true,(123581/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(124333/1000000)⟩, ⟨areaIndex (1,5,8),true,(88873/250000)⟩, ⟨areaIndex (0,5,8),true,(331633/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(34553/200000)⟩, ⟨areaIndex (0,5,7),true,(273097/1000000)⟩, ⟨areaIndex (0,4,7),true,(117917/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 27,[40, 457, 22, 18, 473, 459, 444],⟨areaIndex (2,4,8),true,(112347/1000000)⟩⟩, .regular ⟨.polynomial 29,[502, 459, 42, 477, 501, 7, 451],⟨areaIndex (0,7,8),true,(103507/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[468, 54, 29, 16, 42, 459, 68],⟨areaIndex (5,8,9),true,(217/1000)⟩⟩, .regular ⟨.polynomial 70,[15, 14, 474],⟨areaIndex (0,2,4),true,(253789/500000)⟩⟩,
   .regular ⟨.polynomial 31,[84, 12, 465],⟨areaIndex (0,3,5),true,(29711/40000)⟩⟩, .regular ⟨.polynomial 32,[497, 3, 11],⟨areaIndex (0,3,8),true,(8021/25000)⟩⟩,
   .regular ⟨.polynomial 71,[23, 19, 477],⟨areaIndex (1,2,4),true,(99201/200000)⟩⟩, .regular ⟨.polynomial 96,[40, 14, 67],⟨areaIndex (1,2,5),true,(284927/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[25, 484, 50],⟨areaIndex (1,2,8),true,(395649/1000000)⟩⟩, .regular ⟨.polynomial 83,[40, 16, 470],⟨areaIndex (1,3,5),true,(20107/25000)⟩⟩,
   .regular ⟨.polynomial 35,[30, 486, 16],⟨areaIndex (1,3,8),true,(358547/1000000)⟩⟩, .regular ⟨.polynomial 36,[26, 10, 29],⟨areaIndex (2,3,4),true,(104587/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(104587/200000)⟩, ⟨areaIndex (1,3,8),true,(358547/1000000)⟩, ⟨areaIndex (1,3,5),true,(20107/25000)⟩,
   ⟨areaIndex (1,2,8),true,(395649/1000000)⟩, ⟨areaIndex (1,2,5),true,(284927/1000000)⟩, ⟨areaIndex (1,2,4),true,(99201/200000)⟩,
   ⟨areaIndex (0,3,8),true,(8021/25000)⟩, ⟨areaIndex (0,3,5),true,(29711/40000)⟩, ⟨areaIndex (0,2,4),true,(253789/500000)⟩,
   ⟨areaIndex (5,8,9),true,(217/1000)⟩, ⟨areaIndex (0,7,8),true,(103507/1000000)⟩, ⟨areaIndex (2,4,8),true,(112347/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 99,[483, 481, 28],⟨areaIndex (2,4,5),true,(156989/500000)⟩⟩, .regular ⟨.polynomial 37,[482, 55, 18],⟨areaIndex (2,5,8),true,(66969/200000)⟩⟩,
   .regular ⟨.polynomial 38,[32, 20, 472],⟨areaIndex (3,4,7),true,(325229/1000000)⟩⟩, .regular ⟨.polynomial 39,[33, 29, 472],⟨areaIndex (3,4,9),true,(211509/500000)⟩⟩,
   .regular ⟨.polynomial 40,[477, 22, 21],⟨areaIndex (3,5,7),true,(170457/500000)⟩⟩, .regular ⟨.polynomial 41,[478, 31, 14],⟨areaIndex (3,5,9),true,(266061/500000)⟩⟩,
   .support 42 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [9, 63] ⟨areaIndex (1,2,3),true,(6217/31250)⟩, .regular ⟨.polynomial 44,[7],⟨areaIndex (2,4,5),false,(95413/200000)⟩⟩,
   .regular ⟨.polynomial 44,[7],⟨areaIndex (2,3,4),false,(343011/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[475, 4, 31, 513, 522, 11],⟨areaIndex (1,3,7),true,(143503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[476, 483, 30, 16, 476],⟨areaIndex (0,5,8),false,(466349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[477, 484, 31, 17, 19, 2, 10],⟨areaIndex (2,4,8),false,(39079/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(39079/200000)⟩, ⟨areaIndex (0,5,8),false,(466349/1000000)⟩, ⟨areaIndex (1,3,7),true,(143503/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(343011/500000)⟩, ⟨areaIndex (2,4,5),false,(95413/200000)⟩, ⟨areaIndex (1,2,3),true,(6217/31250)⟩,
   ⟨areaIndex (3,5,9),true,(266061/500000)⟩, ⟨areaIndex (3,5,7),true,(170457/500000)⟩, ⟨areaIndex (3,4,9),true,(211509/500000)⟩,
   ⟨areaIndex (3,4,7),true,(325229/1000000)⟩, ⟨areaIndex (2,5,8),true,(66969/200000)⟩, ⟨areaIndex (2,4,5),true,(156989/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[478, 485, 32, 18, 25, 423],⟨areaIndex (2,5,8),false,(225559/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[479, 486, 33, 19, 520, 498, 47],⟨areaIndex (2,8,9),true,(108293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[480, 487, 34, 20, 67, 492],⟨areaIndex (3,4,8),true,(108181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[73, 33, 25, 519, 524, 27, 56],⟨areaIndex (1,7,9),true,(38267/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[480, 499, 41, 45, 57, 2, 485],⟨areaIndex (7,8,9),true,(33847/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[479, 14, 42, 7, 512, 502, 52],⟨areaIndex (2,7,9),true,(9947/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[480, 3, 32, 19, 513, 503, 53],⟨areaIndex (2,8,9),true,(21833/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[76, 37, 507, 9, 531, 72, 34],⟨areaIndex (0,4,7),true,(119877/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[77, 38, 508, 10, 531, 27, 40],⟨areaIndex (0,5,7),true,(34893/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[12, 6, 32, 48, 12],⟨areaIndex (2,3,8),false,(232747/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[433, 17, 503, 38, 433],⟨areaIndex (2,3,7),false,(236543/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[434, 496, 21, 50, 537, 536, 534],⟨areaIndex (0,1,8),true,(114449/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(114449/1000000)⟩, ⟨areaIndex (2,3,7),false,(236543/500000)⟩, ⟨areaIndex (2,3,8),false,(232747/500000)⟩,
   ⟨areaIndex (0,5,7),true,(34893/125000)⟩, ⟨areaIndex (0,4,7),true,(119877/500000)⟩, ⟨areaIndex (2,8,9),true,(21833/200000)⟩,
   ⟨areaIndex (2,7,9),true,(9947/100000)⟩, ⟨areaIndex (7,8,9),true,(33847/250000)⟩, ⟨areaIndex (1,7,9),true,(38267/200000)⟩,
   ⟨areaIndex (3,4,8),true,(108181/1000000)⟩, ⟨areaIndex (2,8,9),true,(108293/1000000)⟩, ⟨areaIndex (2,5,8),false,(225559/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[435, 497, 22, 51, 57, 490],⟨areaIndex (0,3,8),false,(27431/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[436, 498, 23, 52, 18, 486],⟨areaIndex (1,3,8),false,(62837/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[18, 54, 507, 509, 511, 22, 20],⟨areaIndex (3,7,9),true,(242937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[14, 44, 81, 508, 5, 500],⟨areaIndex (3,7,8),false,(223117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[485, 497, 54, 13, 44, 511, 10],⟨areaIndex (2,7,8),true,(23923/200000)⟩⟩, .regular ⟨.polynomial 0,[39, 499],⟨areaIndex (0,3,4),true,(703357/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[1, 48],⟨areaIndex (2,3,5),true,(375399/500000)⟩⟩, .regular ⟨.polynomial 48,[55, 11, 514],⟨areaIndex (0,2,4),true,(255749/500000)⟩⟩,
   .regular ⟨.polynomial 90,[56, 42, 3],⟨areaIndex (0,2,8),true,(200933/500000)⟩⟩, .regular ⟨.polynomial 84,[499, 537, 12],⟨areaIndex (3,5,7),false,(101609/200000)⟩⟩,
   .regular ⟨.polynomial 2,[40, 54, 507],⟨areaIndex (0,3,5),true,(745473/1000000)⟩⟩, .regular ⟨.polynomial 74,[45, 56, 18],⟨areaIndex (0,8,9),true,(20583/50000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(20583/50000)⟩, ⟨areaIndex (0,3,5),true,(745473/1000000)⟩, ⟨areaIndex (3,5,7),false,(101609/200000)⟩,
   ⟨areaIndex (0,2,8),true,(200933/500000)⟩, ⟨areaIndex (0,2,4),true,(255749/500000)⟩, ⟨areaIndex (2,3,5),true,(375399/500000)⟩,
   ⟨areaIndex (0,3,4),true,(703357/1000000)⟩, ⟨areaIndex (2,7,8),true,(23923/200000)⟩, ⟨areaIndex (3,7,8),false,(223117/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(242937/1000000)⟩, ⟨areaIndex (1,3,8),false,(62837/125000)⟩, ⟨areaIndex (0,3,8),false,(27431/62500)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 50,[65, 524, 7],⟨areaIndex (1,2,8),true,(397/1000)⟩⟩, .regular ⟨.polynomial 85,[38, 56, 510],⟨areaIndex (1,3,5),true,(807039/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[28, 526, 56],⟨areaIndex (1,3,8),true,(90209/250000)⟩⟩, .regular ⟨.polynomial 51,[13, 527, 57],⟨areaIndex (1,3,7),false,(285363/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[528, 24, 23],⟨areaIndex (1,8,9),true,(419723/1000000)⟩⟩, .regular ⟨.polynomial 53,[68, 52, 26],⟨areaIndex (2,3,4),true,(26161/50000)⟩⟩,
   .regular ⟨.polynomial 55,[523, 13, 59],⟨areaIndex (2,5,8),true,(84049/250000)⟩⟩, .regular ⟨.polynomial 56,[28, 61, 513],⟨areaIndex (3,4,7),true,(162757/500000)⟩⟩,
   .regular ⟨.polynomial 57,[29, 70, 513],⟨areaIndex (3,4,9),true,(423303/1000000)⟩⟩, .regular ⟨.polynomial 5,[50, 57, 540, 539, 505],⟨areaIndex (1,2,3),true,(199497/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[51, 531, 541, 4, 511],⟨areaIndex (2,4,9),true,(68291/500000)⟩⟩, .regular ⟨.polynomial 6,[51, 532, 542, 16, 512],⟨areaIndex (2,5,9),true,(138793/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(138793/1000000)⟩, ⟨areaIndex (2,4,9),true,(68291/500000)⟩, ⟨areaIndex (1,2,3),true,(199497/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(423303/1000000)⟩, ⟨areaIndex (3,4,7),true,(162757/500000)⟩, ⟨areaIndex (2,5,8),true,(84049/250000)⟩,
   ⟨areaIndex (2,3,4),true,(26161/50000)⟩, ⟨areaIndex (1,8,9),true,(419723/1000000)⟩, ⟨areaIndex (1,3,7),false,(285363/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(90209/250000)⟩, ⟨areaIndex (1,3,5),true,(807039/1000000)⟩, ⟨areaIndex (1,2,8),true,(397/1000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 91,[561, 17, 13, 2, 509],⟨areaIndex (0,2,3),true,(132383/500000)⟩⟩, .regular ⟨.polynomial 86,[562, 44, 553, 11, 515],⟨areaIndex (1,3,7),true,(71897/500000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 5, 20, 535, 41],⟨areaIndex (0,3,9),true,(258721/1000000)⟩⟩, .regular ⟨.polynomial 11,[21, 524, 57, 529, 517],⟨areaIndex (3,4,8),true,(21643/200000)⟩⟩,
   .regular ⟨.polynomial 93,[2, 23, 540, 68, 24],⟨areaIndex (1,2,7),true,(12219/62500)⟩⟩, .regular ⟨.polynomial 97,[536, 48, 534, 9, 30],⟨areaIndex (4,5,7),true,(131007/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[21, 527, 60, 11, 43],⟨areaIndex (2,3,8),true,(311437/1000000)⟩⟩, .regular ⟨.polynomial 77,[61, 64, 19, 528, 44],⟨areaIndex (3,8,9),true,(115693/500000)⟩⟩,
   .regular ⟨.polynomial 19,[526, 569, 544, 26, 70, 560, 31],⟨areaIndex (1,4,7),true,(223183/1000000)⟩⟩, .regular ⟨.polynomial 22,[27, 545, 13, 33, 561, 71, 31],⟨areaIndex (0,4,7),true,(241013/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[23, 546, 53, 34, 562, 77, 32],⟨areaIndex (0,5,7),true,(281297/1000000)⟩⟩, .regular ⟨.polynomial 64,[563, 18, 32, 35, 8, 547, 33],⟨areaIndex (0,7,9),true,(180823/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(180823/1000000)⟩, ⟨areaIndex (0,5,7),true,(281297/1000000)⟩, ⟨areaIndex (0,4,7),true,(241013/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(223183/1000000)⟩, ⟨areaIndex (3,8,9),true,(115693/500000)⟩, ⟨areaIndex (2,3,8),true,(311437/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(131007/1000000)⟩, ⟨areaIndex (1,2,7),true,(12219/62500)⟩, ⟨areaIndex (3,4,8),true,(21643/200000)⟩,
   ⟨areaIndex (0,3,9),true,(258721/1000000)⟩, ⟨areaIndex (1,3,7),true,(71897/500000)⟩, ⟨areaIndex (0,2,3),true,(132383/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 65,[25, 71, 533, 28, 66, 59, 51],⟨areaIndex (0,5,8),true,(67653/200000)⟩⟩, .regular ⟨.polynomial 66,[23, 72, 534, 66, 22, 60, 52],⟨areaIndex (1,5,8),true,(364553/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[12, 73, 550, 20, 23, 545, 526],⟨areaIndex (3,7,8),true,(63367/500000)⟩⟩, .regular ⟨.polynomial 81,[58, 74, 0, 62, 536, 546, 54],⟨areaIndex (5,7,8),true,(126441/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[577, 545, 29, 11, 575, 80, 525],⟨areaIndex (0,2,7),true,(188063/1000000)⟩⟩, .regular ⟨.polynomial 24,[30, 36, 538, 0, 71, 546, 54],⟨areaIndex (2,3,7),true,(146347/500000)⟩⟩,
   .regular ⟨.polynomial 98,[8, 539, 536, 31, 76, 544, 32],⟨areaIndex (0,4,8),true,(24941/125000)⟩⟩, .regular ⟨.polynomial 87,[10, 540, 537, 29, 555, 545, 33],⟨areaIndex (1,4,8),true,(205611/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[582, 63, 72, 572, 579, 2, 28],⟨areaIndex (0,2,5),true,(299351/1000000)⟩⟩, .regular ⟨.polynomial 89,[20, 538, 554, 2, 576, 17, 57],⟨areaIndex (0,3,9),true,(27249/100000)⟩⟩,
   .regular ⟨.polynomial 82,[24, 539, 555, 2, 565, 18, 58],⟨areaIndex (1,3,9),true,(1527/6250)⟩⟩, .regular ⟨.polynomial 27,[40, 540, 23, 19, 556, 542, 527],⟨areaIndex (2,4,8),true,(113323/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(113323/1000000)⟩, ⟨areaIndex (1,3,9),true,(1527/6250)⟩, ⟨areaIndex (0,3,9),true,(27249/100000)⟩,
   ⟨areaIndex (0,2,5),true,(299351/1000000)⟩, ⟨areaIndex (1,4,8),true,(205611/1000000)⟩, ⟨areaIndex (0,4,8),true,(24941/125000)⟩,
   ⟨areaIndex (2,3,7),true,(146347/500000)⟩, ⟨areaIndex (0,2,7),true,(188063/1000000)⟩, ⟨areaIndex (5,7,8),true,(126441/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(63367/500000)⟩, ⟨areaIndex (1,5,8),true,(364553/1000000)⟩, ⟨areaIndex (0,5,8),true,(67653/200000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 29,[585, 542, 42, 560, 584, 9, 534],⟨areaIndex (0,7,8),true,(4153/40000)⟩⟩, .regular ⟨.polynomial 69,[551, 54, 72, 17, 42, 542, 64],⟨areaIndex (5,8,9),true,(2781/12500)⟩⟩,
   .regular ⟨.polynomial 100,[41, 49, 19],⟨areaIndex (0,2,3),true,(274407/1000000)⟩⟩, .regular ⟨.polynomial 70,[10, 17, 558],⟨areaIndex (0,2,4),true,(130519/250000)⟩⟩,
   .regular ⟨.polynomial 31,[82, 15, 549],⟨areaIndex (0,3,5),true,(150421/200000)⟩⟩, .regular ⟨.polynomial 32,[581, 4, 14],⟨areaIndex (0,3,8),true,(323559/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[25, 21, 561],⟨areaIndex (1,2,4),true,(511687/1000000)⟩⟩, .regular ⟨.polynomial 96,[42, 17, 66],⟨areaIndex (1,2,5),true,(62087/200000)⟩⟩,
   .regular ⟨.polynomial 33,[27, 568, 51],⟨areaIndex (1,2,8),true,(408119/1000000)⟩⟩, .regular ⟨.polynomial 83,[42, 19, 554],⟨areaIndex (1,3,5),true,(818389/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[32, 570, 19],⟨areaIndex (1,3,8),true,(45441/125000)⟩⟩, .regular ⟨.polynomial 36,[28, 11, 31],⟨areaIndex (2,3,4),true,(21319/40000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(21319/40000)⟩, ⟨areaIndex (1,3,8),true,(45441/125000)⟩, ⟨areaIndex (1,3,5),true,(818389/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(408119/1000000)⟩, ⟨areaIndex (1,2,5),true,(62087/200000)⟩, ⟨areaIndex (1,2,4),true,(511687/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(323559/1000000)⟩, ⟨areaIndex (0,3,5),true,(150421/200000)⟩, ⟨areaIndex (0,2,4),true,(130519/250000)⟩,
   ⟨areaIndex (0,2,3),true,(274407/1000000)⟩, ⟨areaIndex (5,8,9),true,(2781/12500)⟩, ⟨areaIndex (0,7,8),true,(4153/40000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 99,[567, 565, 30],⟨areaIndex (2,4,5),true,(317007/1000000)⟩⟩, .regular ⟨.polynomial 37,[566, 56, 21],⟨areaIndex (2,5,8),true,(21191/62500)⟩⟩,
   .regular ⟨.polynomial 38,[34, 23, 556],⟨areaIndex (3,4,7),true,(327949/1000000)⟩⟩, .regular ⟨.polynomial 39,[35, 31, 556],⟨areaIndex (3,4,9),true,(432601/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[561, 25, 24],⟨areaIndex (3,5,7),true,(13847/40000)⟩⟩, .regular ⟨.polynomial 41,[562, 33, 15],⟨areaIndex (3,5,9),true,(273433/500000)⟩⟩,
   .support 42 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [9, 64] ⟨areaIndex (1,2,3),true,(207571/1000000)⟩, .regular ⟨.polynomial 44,[7],⟨areaIndex (2,4,5),false,(18681/40000)⟩⟩,
   .regular ⟨.polynomial 44,[7],⟨areaIndex (2,3,4),false,(682993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[559, 4, 34, 597, 606, 11],⟨areaIndex (1,3,7),true,(145897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[560, 567, 33, 16, 560],⟨areaIndex (0,5,8),false,(46363/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[561, 568, 34, 17, 19, 2, 10],⟨areaIndex (2,4,8),false,(37613/200000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(37613/200000)⟩, ⟨areaIndex (0,5,8),false,(46363/100000)⟩, ⟨areaIndex (1,3,7),true,(145897/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(682993/1000000)⟩, ⟨areaIndex (2,4,5),false,(18681/40000)⟩, ⟨areaIndex (1,2,3),true,(207571/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(273433/500000)⟩, ⟨areaIndex (3,5,7),true,(13847/40000)⟩, ⟨areaIndex (3,4,9),true,(432601/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(327949/1000000)⟩, ⟨areaIndex (2,5,8),true,(21191/62500)⟩, ⟨areaIndex (2,4,5),true,(317007/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[562, 569, 35, 18, 27, 507],⟨areaIndex (2,5,8),false,(111531/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[563, 570, 36, 19, 604, 582, 49],⟨areaIndex (2,8,9),true,(109833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[564, 571, 37, 20, 68, 576],⟨areaIndex (3,4,8),true,(108503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[74, 36, 26, 603, 608, 28, 58],⟨areaIndex (1,7,9),true,(198027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[564, 583, 43, 47, 59, 2, 569],⟨areaIndex (7,8,9),true,(27397/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[563, 14, 44, 7, 596, 586, 54],⟨areaIndex (2,7,9),true,(100109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[564, 3, 34, 19, 597, 587, 55],⟨areaIndex (2,8,9),true,(22143/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[77, 40, 591, 9, 615, 73, 36],⟨areaIndex (0,4,7),true,(121739/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[78, 41, 592, 10, 615, 27, 43],⟨areaIndex (0,5,7),true,(286119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[12, 6, 33, 50, 12],⟨areaIndex (2,3,8),false,(461167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[517, 17, 587, 40, 517],⟨areaIndex (2,3,7),false,(18713/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[518, 580, 21, 52, 621, 620, 618],⟨areaIndex (0,1,8),true,(114719/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(114719/1000000)⟩, ⟨areaIndex (2,3,7),false,(18713/40000)⟩, ⟨areaIndex (2,3,8),false,(461167/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(286119/1000000)⟩, ⟨areaIndex (0,4,7),true,(121739/500000)⟩, ⟨areaIndex (2,8,9),true,(22143/200000)⟩,
   ⟨areaIndex (2,7,9),true,(100109/1000000)⟩, ⟨areaIndex (7,8,9),true,(27397/200000)⟩, ⟨areaIndex (1,7,9),true,(198027/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(108503/1000000)⟩, ⟨areaIndex (2,8,9),true,(109833/1000000)⟩, ⟨areaIndex (2,5,8),false,(111531/250000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[519, 581, 22, 53, 33, 574],⟨areaIndex (0,3,8),false,(432769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[520, 582, 23, 54, 18, 570],⟨areaIndex (1,3,8),false,(248607/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[18, 56, 591, 593, 595, 22, 20],⟨areaIndex (3,7,9),true,(50201/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[14, 47, 82, 592, 5, 584],⟨areaIndex (3,7,8),false,(3382/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[569, 581, 56, 13, 46, 595, 10],⟨areaIndex (2,7,8),true,(120871/1000000)⟩⟩, .regular ⟨.polynomial 0,[40, 583],⟨areaIndex (0,3,4),true,(28147/40000)⟩⟩,
   .regular ⟨.polynomial 47,[1, 51],⟨areaIndex (2,3,5),true,(150891/200000)⟩⟩, .regular ⟨.polynomial 48,[50, 11, 598],⟨areaIndex (0,2,4),true,(524541/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[51, 43, 3],⟨areaIndex (0,2,8),true,(412759/1000000)⟩⟩, .regular ⟨.polynomial 84,[583, 621, 12],⟨areaIndex (3,5,7),false,(50107/100000)⟩⟩,
   .regular ⟨.polynomial 2,[40, 57, 591],⟨areaIndex (0,3,5),true,(94353/125000)⟩⟩, .regular ⟨.polynomial 74,[46, 59, 18],⟨areaIndex (0,8,9),true,(421633/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(421633/1000000)⟩, ⟨areaIndex (0,3,5),true,(94353/125000)⟩, ⟨areaIndex (3,5,7),false,(50107/100000)⟩,
   ⟨areaIndex (0,2,8),true,(412759/1000000)⟩, ⟨areaIndex (0,2,4),true,(524541/1000000)⟩, ⟨areaIndex (2,3,5),true,(150891/200000)⟩,
   ⟨areaIndex (0,3,4),true,(28147/40000)⟩, ⟨areaIndex (2,7,8),true,(120871/1000000)⟩, ⟨areaIndex (3,7,8),false,(3382/15625)⟩,
   ⟨areaIndex (3,7,9),true,(50201/200000)⟩, ⟨areaIndex (1,3,8),false,(248607/500000)⟩, ⟨areaIndex (0,3,8),false,(432769/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 50,[67, 608, 7],⟨areaIndex (1,2,8),true,(131/320)⟩⟩, .regular ⟨.polynomial 101,[27, 64, 34],⟨areaIndex (1,3,4),true,(697029/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[39, 60, 595],⟨areaIndex (1,3,5),true,(821081/1000000)⟩⟩, .regular ⟨.polynomial 51,[29, 611, 60],⟨areaIndex (1,3,8),true,(365631/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[14, 612, 61],⟨areaIndex (1,3,7),false,(6937/25000)⟩⟩, .regular ⟨.polynomial 52,[613, 25, 24],⟨areaIndex (1,8,9),true,(107003/250000)⟩⟩,
   .regular ⟨.polynomial 53,[71, 54, 27],⟨areaIndex (2,3,4),true,(533263/1000000)⟩⟩, .regular ⟨.polynomial 55,[608, 14, 63],⟨areaIndex (2,5,8),true,(42539/125000)⟩⟩,
   .regular ⟨.polynomial 56,[29, 65, 598],⟨areaIndex (3,4,7),true,(328237/1000000)⟩⟩, .regular ⟨.polynomial 5,[50, 58, 624, 7, 589],⟨areaIndex (1,2,3),true,(106133/500000)⟩⟩,
   .regular ⟨.polynomial 75,[51, 615, 625, 3, 595],⟨areaIndex (2,4,9),true,(140029/1000000)⟩⟩, .regular ⟨.polynomial 6,[51, 616, 626, 16, 596],⟨areaIndex (2,5,9),true,(142701/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(142701/1000000)⟩, ⟨areaIndex (2,4,9),true,(140029/1000000)⟩, ⟨areaIndex (1,2,3),true,(106133/500000)⟩,
   ⟨areaIndex (3,4,7),true,(328237/1000000)⟩, ⟨areaIndex (2,5,8),true,(42539/125000)⟩, ⟨areaIndex (2,3,4),true,(533263/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(107003/250000)⟩, ⟨areaIndex (1,3,7),false,(6937/25000)⟩, ⟨areaIndex (1,3,8),true,(365631/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(821081/1000000)⟩, ⟨areaIndex (1,3,4),true,(697029/1000000)⟩, ⟨areaIndex (1,2,8),true,(131/320)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 91,[645, 17, 13, 2, 593],⟨areaIndex (0,2,3),true,(138471/500000)⟩⟩, .regular ⟨.polynomial 86,[646, 44, 637, 10, 599],⟨areaIndex (1,3,7),true,(146181/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[20, 607, 56, 612, 600],⟨areaIndex (3,4,8),true,(13567/125000)⟩⟩, .regular ⟨.polynomial 93,[1, 22, 623, 69, 23],⟨areaIndex (1,2,7),true,(6481/31250)⟩⟩,
   .regular ⟨.polynomial 102,[2, 35, 624, 25, 24],⟨areaIndex (1,7,9),true,(100181/500000)⟩⟩, .regular ⟨.polynomial 97,[620, 48, 618, 8, 30],⟨areaIndex (4,5,7),true,(134067/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[21, 611, 60, 10, 43],⟨areaIndex (2,3,8),true,(320293/1000000)⟩⟩, .regular ⟨.polynomial 77,[61, 65, 19, 612, 44],⟨areaIndex (3,8,9),true,(1499/6250)⟩⟩,
   .regular ⟨.polynomial 19,[610, 653, 628, 26, 72, 644, 31],⟨areaIndex (1,4,7),true,(227871/1000000)⟩⟩, .regular ⟨.polynomial 22,[27, 629, 12, 33, 645, 73, 31],⟨areaIndex (0,4,7),true,(122903/500000)⟩⟩,
   .regular ⟨.polynomial 95,[23, 630, 53, 34, 646, 80, 32],⟨areaIndex (0,5,7),true,(289241/1000000)⟩⟩, .regular ⟨.polynomial 64,[647, 17, 32, 35, 73, 631, 33],⟨areaIndex (0,7,9),true,(23617/125000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(23617/125000)⟩, ⟨areaIndex (0,5,7),true,(289241/1000000)⟩, ⟨areaIndex (0,4,7),true,(122903/500000)⟩,
   ⟨areaIndex (1,4,7),true,(227871/1000000)⟩, ⟨areaIndex (3,8,9),true,(1499/6250)⟩, ⟨areaIndex (2,3,8),true,(320293/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(134067/1000000)⟩, ⟨areaIndex (1,7,9),true,(100181/500000)⟩, ⟨areaIndex (1,2,7),true,(6481/31250)⟩,
   ⟨areaIndex (3,4,8),true,(13567/125000)⟩, ⟨areaIndex (1,3,7),true,(146181/1000000)⟩, ⟨areaIndex (0,2,3),true,(138471/500000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 65,[25, 72, 617, 28, 66, 59, 51],⟨areaIndex (0,5,8),true,(346843/1000000)⟩⟩, .regular ⟨.polynomial 66,[22, 73, 618, 66, 21, 60, 52],⟨areaIndex (1,5,8),true,(187807/500000)⟩⟩,
   .regular ⟨.polynomial 67,[12, 74, 634, 19, 22, 629, 610],⟨areaIndex (3,7,8),true,(129041/1000000)⟩⟩, .regular ⟨.polynomial 81,[58, 75, 0, 62, 620, 630, 54],⟨areaIndex (5,7,8),true,(64997/500000)⟩⟩,
   .regular ⟨.polynomial 23,[661, 629, 29, 12, 659, 82, 609],⟨areaIndex (0,2,7),true,(9989/50000)⟩⟩, .regular ⟨.polynomial 24,[30, 36, 622, 0, 71, 630, 54],⟨areaIndex (2,3,7),true,(75441/250000)⟩⟩,
   .regular ⟨.polynomial 98,[8, 623, 620, 31, 77, 628, 32],⟨areaIndex (0,4,8),true,(204989/1000000)⟩⟩, .regular ⟨.polynomial 87,[10, 624, 621, 28, 639, 629, 33],⟨areaIndex (1,4,8),true,(211949/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[666, 63, 72, 656, 663, 2, 27],⟨areaIndex (0,2,5),true,(321207/1000000)⟩⟩, .regular ⟨.polynomial 89,[20, 622, 638, 2, 660, 18, 57],⟨areaIndex (0,3,9),true,(291991/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[24, 623, 639, 2, 649, 19, 58],⟨areaIndex (1,3,9),true,(5269/20000)⟩⟩, .regular ⟨.polynomial 27,[40, 624, 23, 20, 640, 626, 611],⟨areaIndex (2,4,8),true,(114303/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(114303/1000000)⟩, ⟨areaIndex (1,3,9),true,(5269/20000)⟩, ⟨areaIndex (0,3,9),true,(291991/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(321207/1000000)⟩, ⟨areaIndex (1,4,8),true,(211949/1000000)⟩, ⟨areaIndex (0,4,8),true,(204989/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(75441/250000)⟩, ⟨areaIndex (0,2,7),true,(9989/50000)⟩, ⟨areaIndex (5,7,8),true,(64997/500000)⟩,
   ⟨areaIndex (3,7,8),true,(129041/1000000)⟩, ⟨areaIndex (1,5,8),true,(187807/500000)⟩, ⟨areaIndex (0,5,8),true,(346843/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 29,[669, 626, 42, 644, 668, 9, 618],⟨areaIndex (0,7,8),true,(10413/100000)⟩⟩, .regular ⟨.polynomial 69,[635, 54, 72, 17, 42, 626, 64],⟨areaIndex (5,8,9),true,(114563/500000)⟩⟩,
   .regular ⟨.polynomial 100,[41, 49, 19],⟨areaIndex (0,2,3),true,(300283/1000000)⟩⟩, .regular ⟨.polynomial 70,[10, 17, 642],⟨areaIndex (0,2,4),true,(269293/500000)⟩⟩,
   .regular ⟨.polynomial 31,[82, 15, 633],⟨areaIndex (0,3,5),true,(381701/500000)⟩⟩, .regular ⟨.polynomial 32,[665, 4, 14],⟨areaIndex (0,3,8),true,(326171/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[41, 52, 23],⟨areaIndex (1,2,3),true,(116227/500000)⟩⟩, .regular ⟨.polynomial 71,[27, 22, 646],⟨areaIndex (1,2,4),true,(528263/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[43, 18, 67],⟨areaIndex (1,2,5),true,(67773/200000)⟩⟩, .regular ⟨.polynomial 83,[41, 19, 638],⟨areaIndex (1,3,5),true,(166849/200000)⟩⟩,
   .regular ⟨.polynomial 35,[32, 654, 19],⟨areaIndex (1,3,8),true,(184111/500000)⟩⟩, .regular ⟨.polynomial 72,[655, 30, 66],⟨areaIndex (1,8,9),true,(430347/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(430347/1000000)⟩, ⟨areaIndex (1,3,8),true,(184111/500000)⟩, ⟨areaIndex (1,3,5),true,(166849/200000)⟩,
   ⟨areaIndex (1,2,5),true,(67773/200000)⟩, ⟨areaIndex (1,2,4),true,(528263/1000000)⟩, ⟨areaIndex (1,2,3),true,(116227/500000)⟩,
   ⟨areaIndex (0,3,8),true,(326171/1000000)⟩, ⟨areaIndex (0,3,5),true,(381701/500000)⟩, ⟨areaIndex (0,2,4),true,(269293/500000)⟩,
   ⟨areaIndex (0,2,3),true,(300283/1000000)⟩, ⟨areaIndex (5,8,9),true,(114563/500000)⟩, ⟨areaIndex (0,7,8),true,(10413/100000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 36,[29, 12, 33],⟨areaIndex (2,3,4),true,(135783/250000)⟩⟩, .regular ⟨.polynomial 99,[652, 650, 31],⟨areaIndex (2,4,5),true,(320067/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[651, 57, 22],⟨areaIndex (2,5,8),true,(68773/200000)⟩⟩, .regular ⟨.polynomial 38,[36, 24, 641],⟨areaIndex (3,4,7),true,(330577/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[37, 32, 641],⟨areaIndex (3,4,9),true,(13793/31250)⟩⟩, .regular ⟨.polynomial 40,[646, 26, 25],⟨areaIndex (3,5,7),true,(70407/200000)⟩⟩,
   .regular ⟨.polynomial 41,[647, 34, 16],⟨areaIndex (3,5,9),true,(280983/500000)⟩⟩, .regular ⟨.polynomial 44,[6],⟨areaIndex (2,4,5),false,(114217/250000)⟩⟩,
   .regular ⟨.polynomial 44,[6],⟨areaIndex (2,3,4),false,(679933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[643, 3, 34, 681, 690, 11],⟨areaIndex (1,3,7),true,(74289/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[644, 651, 33, 16, 644],⟨areaIndex (0,5,8),false,(230509/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[645, 652, 34, 17, 19, 2, 9],⟨areaIndex (2,4,8),false,(180617/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(180617/1000000)⟩, ⟨areaIndex (0,5,8),false,(230509/500000)⟩, ⟨areaIndex (1,3,7),true,(74289/500000)⟩,
   ⟨areaIndex (2,3,4),false,(679933/1000000)⟩, ⟨areaIndex (2,4,5),false,(114217/250000)⟩, ⟨areaIndex (3,5,9),true,(280983/500000)⟩,
   ⟨areaIndex (3,5,7),true,(70407/200000)⟩, ⟨areaIndex (3,4,9),true,(13793/31250)⟩, ⟨areaIndex (3,4,7),true,(330577/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(68773/200000)⟩, ⟨areaIndex (2,4,5),true,(320067/1000000)⟩, ⟨areaIndex (2,3,4),true,(135783/250000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[646, 653, 35, 18, 27, 591],⟨areaIndex (2,5,8),false,(441123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[647, 654, 36, 19, 688, 666, 49],⟨areaIndex (2,8,9),true,(111417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[648, 655, 37, 20, 68, 660],⟨areaIndex (3,4,8),true,(27203/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[74, 36, 26, 687, 692, 28, 15],⟨areaIndex (1,7,9),true,(103253/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[648, 667, 43, 48, 16, 2, 653],⟨areaIndex (7,8,9),true,(5553/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[647, 13, 44, 7, 680, 670, 54],⟨areaIndex (2,7,9),true,(25203/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[648, 3, 34, 19, 681, 671, 55],⟨areaIndex (2,8,9),true,(56181/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[77, 40, 675, 9, 699, 73, 36],⟨areaIndex (0,4,7),true,(49439/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[78, 41, 676, 10, 699, 27, 43],⟨areaIndex (0,5,7),true,(294247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[12, 6, 33, 50, 12],⟨areaIndex (2,3,8),false,(228409/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[601, 16, 671, 40, 601],⟨areaIndex (2,3,7),false,(92393/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[602, 664, 20, 52, 705, 704, 702],⟨areaIndex (0,1,8),true,(115027/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(115027/1000000)⟩, ⟨areaIndex (2,3,7),false,(92393/200000)⟩, ⟨areaIndex (2,3,8),false,(228409/500000)⟩,
   ⟨areaIndex (0,5,7),true,(294247/1000000)⟩, ⟨areaIndex (0,4,7),true,(49439/200000)⟩, ⟨areaIndex (2,8,9),true,(56181/500000)⟩,
   ⟨areaIndex (2,7,9),true,(25203/250000)⟩, ⟨areaIndex (7,8,9),true,(5553/40000)⟩, ⟨areaIndex (1,7,9),true,(103253/500000)⟩,
   ⟨areaIndex (3,4,8),true,(27203/250000)⟩, ⟨areaIndex (2,8,9),true,(111417/1000000)⟩, ⟨areaIndex (2,5,8),false,(441123/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[603, 665, 21, 53, 33, 658],⟨areaIndex (0,3,8),false,(425449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[604, 666, 22, 54, 30, 654],⟨areaIndex (1,3,8),false,(489413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[18, 56, 675, 677, 679, 21, 19],⟨areaIndex (3,7,9),true,(129689/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[14, 47, 82, 676, 5, 668],⟨areaIndex (3,7,8),false,(41971/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[653, 665, 56, 13, 46, 679, 10],⟨areaIndex (2,7,8),true,(611/5000)⟩⟩, .regular ⟨.polynomial 0,[40, 667],⟨areaIndex (0,3,4),true,(35199/50000)⟩⟩,
   .regular ⟨.polynomial 47,[1, 51],⟨areaIndex (2,3,5),true,(758091/1000000)⟩⟩, .regular ⟨.polynomial 48,[50, 11, 682],⟨areaIndex (0,2,4),true,(21599/40000)⟩⟩,
   .regular ⟨.polynomial 90,[51, 43, 3],⟨areaIndex (0,2,8),true,(42611/100000)⟩⟩, .regular ⟨.polynomial 84,[667, 705, 12],⟨areaIndex (3,5,7),false,(246471/500000)⟩⟩,
   .regular ⟨.polynomial 2,[40, 57, 675],⟨areaIndex (0,3,5),true,(383007/500000)⟩⟩, .regular ⟨.polynomial 104,[10, 46, 56],⟨areaIndex (0,3,7),false,(96139/500000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(96139/500000)⟩, ⟨areaIndex (0,3,5),true,(383007/500000)⟩, ⟨areaIndex (3,5,7),false,(246471/500000)⟩,
   ⟨areaIndex (0,2,8),true,(42611/100000)⟩, ⟨areaIndex (0,2,4),true,(21599/40000)⟩, ⟨areaIndex (2,3,5),true,(758091/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(35199/50000)⟩, ⟨areaIndex (2,7,8),true,(611/5000)⟩, ⟨areaIndex (3,7,8),false,(41971/200000)⟩,
   ⟨areaIndex (3,7,9),true,(129689/500000)⟩, ⟨areaIndex (1,3,8),false,(489413/1000000)⟩, ⟨areaIndex (0,3,8),false,(425449/1000000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 74,[47, 60, 19],⟨areaIndex (0,8,9),true,(431891/1000000)⟩⟩, .regular ⟨.polynomial 50,[69, 693, 8],⟨areaIndex (1,2,8),true,(6603/15625)⟩⟩,
   .regular ⟨.polynomial 85,[39, 60, 679],⟨areaIndex (1,3,5),true,(209209/250000)⟩⟩, .regular ⟨.polynomial 51,[29, 695, 60],⟨areaIndex (1,3,8),true,(370619/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[14, 696, 61],⟨areaIndex (1,3,7),false,(66843/250000)⟩⟩, .regular ⟨.polynomial 52,[697, 25, 24],⟨areaIndex (1,8,9),true,(438331/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[71, 54, 27],⟨areaIndex (2,3,4),true,(33963/62500)⟩⟩, .regular ⟨.polynomial 55,[692, 14, 63],⟨areaIndex (2,5,8),true,(172597/500000)⟩⟩,
   .regular ⟨.polynomial 56,[29, 65, 682],⟨areaIndex (3,4,7),true,(330853/1000000)⟩⟩, .regular ⟨.polynomial 75,[49, 698, 708, 2, 678],⟨areaIndex (2,4,9),true,(14361/100000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 699, 709, 15, 679],⟨areaIndex (2,5,9),true,(73499/500000)⟩⟩, .regular ⟨.polynomial 86,[728, 41, 719, 8, 681],⟨areaIndex (1,3,7),true,(37213/250000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(37213/250000)⟩, ⟨areaIndex (2,5,9),true,(73499/500000)⟩, ⟨areaIndex (2,4,9),true,(14361/100000)⟩,
   ⟨areaIndex (3,4,7),true,(330853/1000000)⟩, ⟨areaIndex (2,5,8),true,(172597/500000)⟩, ⟨areaIndex (2,3,4),true,(33963/62500)⟩,
   ⟨areaIndex (1,8,9),true,(438331/1000000)⟩, ⟨areaIndex (1,3,7),false,(66843/250000)⟩, ⟨areaIndex (1,3,8),true,(370619/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(209209/250000)⟩, ⟨areaIndex (1,2,8),true,(6603/15625)⟩, ⟨areaIndex (0,8,9),true,(431891/1000000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 11,[18, 689, 54, 694, 682],⟨areaIndex (3,4,8),true,(27211/250000)⟩⟩, .regular ⟨.polynomial 93,[1, 20, 705, 67, 21],⟨areaIndex (1,2,7),true,(27551/125000)⟩⟩,
   .regular ⟨.polynomial 102,[2, 33, 706, 23, 22],⟨areaIndex (1,7,9),true,(26677/125000)⟩⟩, .regular ⟨.polynomial 97,[702, 45, 700, 6, 28],⟨areaIndex (4,5,7),true,(68737/500000)⟩⟩,
   .regular ⟨.polynomial 94,[19, 693, 58, 8, 41],⟨areaIndex (2,3,8),true,(330183/1000000)⟩⟩, .regular ⟨.polynomial 77,[59, 63, 16, 694, 42],⟨areaIndex (3,8,9),true,(249231/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[14, 692, 710, 5, 26],⟨areaIndex (1,4,8),true,(664/3125)⟩⟩, .regular ⟨.polynomial 19,[693, 736, 711, 25, 0, 727, 30],⟨areaIndex (1,4,7),true,(2917/12500)⟩⟩,
   .regular ⟨.polynomial 21,[25, 712, 697, 6, 12, 8, 34],⟨areaIndex (1,5,7),true,(77921/250000)⟩⟩, .regular ⟨.polynomial 22,[27, 713, 12, 33, 729, 2, 31],⟨areaIndex (0,4,7),true,(251909/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[23, 714, 52, 34, 730, 80, 32],⟨areaIndex (0,5,7),true,(11987/40000)⟩⟩, .regular ⟨.polynomial 64,[731, 17, 32, 35, 73, 715, 33],⟨areaIndex (0,7,9),true,(9987/50000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(9987/50000)⟩, ⟨areaIndex (0,5,7),true,(11987/40000)⟩, ⟨areaIndex (0,4,7),true,(251909/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(77921/250000)⟩, ⟨areaIndex (1,4,7),true,(2917/12500)⟩, ⟨areaIndex (1,4,8),true,(664/3125)⟩,
   ⟨areaIndex (3,8,9),true,(249231/1000000)⟩, ⟨areaIndex (2,3,8),true,(330183/1000000)⟩, ⟨areaIndex (4,5,7),true,(68737/500000)⟩,
   ⟨areaIndex (1,7,9),true,(26677/125000)⟩, ⟨areaIndex (1,2,7),true,(27551/125000)⟩, ⟨areaIndex (3,4,8),true,(27211/250000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 65,[25, 72, 701, 28, 66, 58, 51],⟨areaIndex (0,5,8),true,(35617/100000)⟩⟩, .regular ⟨.polynomial 66,[22, 73, 702, 65, 21, 59, 52],⟨areaIndex (1,5,8),true,(387397/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[14, 74, 718, 19, 22, 713, 694],⟨areaIndex (3,7,8),true,(16429/125000)⟩⟩, .regular ⟨.polynomial 81,[57, 75, 0, 61, 704, 714, 54],⟨areaIndex (5,7,8),true,(13377/100000)⟩⟩,
   .regular ⟨.polynomial 23,[745, 713, 29, 14, 743, 82, 693],⟨areaIndex (0,2,7),true,(42609/200000)⟩⟩, .regular ⟨.polynomial 24,[30, 36, 706, 0, 71, 714, 54],⟨areaIndex (2,3,7),true,(155909/500000)⟩⟩,
   .regular ⟨.polynomial 98,[8, 707, 704, 31, 77, 712, 32],⟨areaIndex (0,4,8),true,(21169/100000)⟩⟩, .regular ⟨.polynomial 87,[11, 708, 705, 28, 723, 713, 33],⟨areaIndex (1,4,8),true,(54863/250000)⟩⟩,
   .regular ⟨.polynomial 88,[750, 62, 71, 740, 747, 2, 27],⟨areaIndex (0,2,5),true,(13951/40000)⟩⟩, .regular ⟨.polynomial 89,[78, 706, 722, 2, 744, 20, 57],⟨areaIndex (0,3,9),true,(319659/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[75, 707, 723, 2, 733, 21, 58],⟨areaIndex (1,3,9),true,(288731/1000000)⟩⟩, .regular ⟨.polynomial 27,[40, 708, 24, 22, 724, 710, 695],⟨areaIndex (2,4,8),true,(115333/1000000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(115333/1000000)⟩, ⟨areaIndex (1,3,9),true,(288731/1000000)⟩, ⟨areaIndex (0,3,9),true,(319659/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(13951/40000)⟩, ⟨areaIndex (1,4,8),true,(54863/250000)⟩, ⟨areaIndex (0,4,8),true,(21169/100000)⟩,
   ⟨areaIndex (2,3,7),true,(155909/500000)⟩, ⟨areaIndex (0,2,7),true,(42609/200000)⟩, ⟨areaIndex (5,7,8),true,(13377/100000)⟩,
   ⟨areaIndex (3,7,8),true,(16429/125000)⟩, ⟨areaIndex (1,5,8),true,(387397/1000000)⟩, ⟨areaIndex (0,5,8),true,(35617/100000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 106,[6, 709, 54, 23, 725, 710, 60],⟨areaIndex (3,7,9),true,(269193/1000000)⟩⟩, .regular ⟨.polynomial 107,[754, 9, 38, 729, 752, 10, 702],⟨areaIndex (0,7,8),true,(104703/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[720, 55, 72, 20, 43, 711, 65],⟨areaIndex (5,8,9),true,(11819/50000)⟩⟩, .regular ⟨.polynomial 108,[10, 39, 9],⟨areaIndex (0,2,3),true,(66517/200000)⟩⟩,
   .regular ⟨.polynomial 70,[11, 18, 727],⟨areaIndex (0,2,4),true,(278977/500000)⟩⟩, .regular ⟨.polynomial 31,[83, 16, 718],⟨areaIndex (0,3,5),true,(775341/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[750, 4, 15],⟨areaIndex (0,3,8),true,(65827/200000)⟩⟩, .regular ⟨.polynomial 109,[29, 38, 13],⟨areaIndex (1,2,3),true,(132427/500000)⟩⟩,
   .regular ⟨.polynomial 71,[30, 24, 731],⟨areaIndex (1,2,4),true,(34173/62500)⟩⟩, .regular ⟨.polynomial 96,[43, 19, 68],⟨areaIndex (1,2,5),true,(184433/500000)⟩⟩,
   .regular ⟨.polynomial 83,[42, 20, 723],⟨areaIndex (1,3,5),true,(106377/125000)⟩⟩, .regular ⟨.polynomial 35,[35, 739, 20],⟨areaIndex (1,3,8),true,(93321/250000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(93321/250000)⟩, ⟨areaIndex (1,3,5),true,(106377/125000)⟩, ⟨areaIndex (1,2,5),true,(184433/500000)⟩,
   ⟨areaIndex (1,2,4),true,(34173/62500)⟩, ⟨areaIndex (1,2,3),true,(132427/500000)⟩, ⟨areaIndex (0,3,8),true,(65827/200000)⟩,
   ⟨areaIndex (0,3,5),true,(775341/1000000)⟩, ⟨areaIndex (0,2,4),true,(278977/500000)⟩, ⟨areaIndex (0,2,3),true,(66517/200000)⟩,
   ⟨areaIndex (5,8,9),true,(11819/50000)⟩, ⟨areaIndex (0,7,8),true,(104703/1000000)⟩, ⟨areaIndex (3,7,9),true,(269193/1000000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.polynomial 72,[740, 33, 67],⟨areaIndex (1,8,9),true,(445241/1000000)⟩⟩, .regular ⟨.polynomial 99,[736, 734, 33],⟨areaIndex (2,4,5),true,(161737/500000)⟩⟩,
   .regular ⟨.polynomial 37,[735, 57, 22],⟨areaIndex (2,5,8),true,(34897/100000)⟩⟩, .regular ⟨.polynomial 38,[38, 24, 725],⟨areaIndex (3,4,7),true,(83319/250000)⟩⟩,
   .regular ⟨.polynomial 40,[729, 25, 24],⟨areaIndex (3,5,7),true,(179101/500000)⟩⟩, .regular ⟨.polynomial 41,[730, 35, 14],⟨areaIndex (3,5,9),true,(578611/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[4],⟨areaIndex (2,3,4),false,(338263/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[725, 2, 32, 763, 726, 761],⟨areaIndex (0,4,7),false,(50489/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,5, false⟩,[726, 3, 33, 764, 726],⟨areaIndex (0,5,7),false,(428987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[727, 4, 34, 765, 774, 10],⟨areaIndex (1,3,7),true,(151409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[728, 735, 33, 15, 728],⟨areaIndex (0,5,8),false,(229027/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[729, 736, 34, 16, 18, 4, 9],⟨areaIndex (2,4,8),false,(43039/250000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(43039/250000)⟩, ⟨areaIndex (0,5,8),false,(229027/500000)⟩, ⟨areaIndex (1,3,7),true,(151409/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(428987/1000000)⟩, ⟨areaIndex (0,4,7),false,(50489/125000)⟩, ⟨areaIndex (2,3,4),false,(338263/500000)⟩,
   ⟨areaIndex (3,5,9),true,(578611/1000000)⟩, ⟨areaIndex (3,5,7),true,(179101/500000)⟩, ⟨areaIndex (3,4,7),true,(83319/250000)⟩,
   ⟨areaIndex (2,5,8),true,(34897/100000)⟩, ⟨areaIndex (2,4,5),true,(161737/500000)⟩, ⟨areaIndex (1,8,9),true,(445241/1000000)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[730, 737, 35, 17, 27, 675],⟨areaIndex (2,5,8),false,(108789/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[731, 738, 36, 18, 772, 750, 50],⟨areaIndex (2,8,9),true,(113191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[732, 739, 37, 19, 68, 744],⟨areaIndex (3,4,8),true,(54579/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[733, 740, 38, 20, 29, 9],⟨areaIndex (3,8,9),true,(125069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[75, 37, 26, 772, 777, 29, 15],⟨areaIndex (1,7,9),true,(109083/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[733, 752, 45, 51, 16, 3, 738],⟨areaIndex (7,8,9),true,(141273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[732, 14, 46, 8, 765, 755, 56],⟨areaIndex (2,7,9),true,(1587/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[733, 4, 35, 19, 766, 756, 57],⟨areaIndex (2,8,9),true,(114123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[78, 41, 760, 10, 784, 74, 37],⟨areaIndex (0,4,7),true,(63039/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[79, 42, 761, 11, 784, 27, 44],⟨areaIndex (0,5,7),true,(304077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[15, 7, 34, 53, 15],⟨areaIndex (2,3,8),false,(90407/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[686, 18, 756, 41, 686],⟨areaIndex (2,3,7),false,(227899/500000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(227899/500000)⟩, ⟨areaIndex (2,3,8),false,(90407/200000)⟩, ⟨areaIndex (0,5,7),true,(304077/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(63039/250000)⟩, ⟨areaIndex (2,8,9),true,(114123/1000000)⟩, ⟨areaIndex (2,7,9),true,(1587/15625)⟩,
   ⟨areaIndex (7,8,9),true,(141273/1000000)⟩, ⟨areaIndex (1,7,9),true,(109083/500000)⟩, ⟨areaIndex (3,8,9),true,(125069/500000)⟩,
   ⟨areaIndex (3,4,8),true,(54579/500000)⟩, ⟨areaIndex (2,8,9),true,(113191/1000000)⟩, ⟨areaIndex (2,5,8),false,(108789/250000)⟩] ++ state59

theorem steps60_checked : replay facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[687, 749, 21, 55, 790, 789, 787],⟨areaIndex (0,1,8),true,(57677/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[688, 750, 22, 56, 33, 743],⟨areaIndex (0,3,8),false,(208591/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[689, 751, 23, 57, 30, 739],⟨areaIndex (1,3,8),false,(240259/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[14, 47, 82, 760, 4, 752],⟨areaIndex (3,7,8),false,(50593/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[737, 749, 12, 13, 46, 763, 9],⟨areaIndex (2,7,8),true,(12367/100000)⟩⟩, .regular ⟨.polynomial 0,[39, 751],⟨areaIndex (0,3,4),true,(704553/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[49, 9, 765],⟨areaIndex (0,2,4),true,(558201/1000000)⟩⟩, .regular ⟨.polynomial 90,[50, 41, 2],⟨areaIndex (0,2,8),true,(220709/500000)⟩⟩,
   .regular ⟨.polynomial 84,[750, 788, 10],⟨areaIndex (3,5,7),false,(60389/125000)⟩⟩, .regular ⟨.polynomial 2,[38, 56, 758],⟨areaIndex (0,3,5),true,(155661/200000)⟩⟩,
   .regular ⟨.polynomial 74,[44, 58, 16],⟨areaIndex (0,8,9),true,(111429/250000)⟩⟩, .regular ⟨.polynomial 85,[35, 57, 760],⟨areaIndex (1,3,5),true,(853681/1000000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(853681/1000000)⟩, ⟨areaIndex (0,8,9),true,(111429/250000)⟩, ⟨areaIndex (0,3,5),true,(155661/200000)⟩,
   ⟨areaIndex (3,5,7),false,(60389/125000)⟩, ⟨areaIndex (0,2,8),true,(220709/500000)⟩, ⟨areaIndex (0,2,4),true,(558201/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(704553/1000000)⟩, ⟨areaIndex (2,7,8),true,(12367/100000)⟩, ⟨areaIndex (3,7,8),false,(50593/250000)⟩,
   ⟨areaIndex (1,3,8),false,(240259/500000)⟩, ⟨areaIndex (0,3,8),false,(208591/500000)⟩, ⟨areaIndex (0,1,8),true,(57677/500000)⟩] ++ state60

theorem steps61_checked : replay facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.polynomial 51,[26, 776, 57],⟨areaIndex (1,3,8),true,(375841/1000000)⟩⟩, .regular ⟨.polynomial 51,[10, 777, 58],⟨areaIndex (1,3,7),false,(128043/500000)⟩⟩,
   .regular ⟨.polynomial 52,[778, 21, 20],⟨areaIndex (1,8,9),true,(452439/1000000)⟩⟩, .regular ⟨.polynomial 53,[70, 51, 24],⟨areaIndex (2,3,4),true,(277337/500000)⟩⟩,
   .regular ⟨.polynomial 4,[71, 37, 765],⟨areaIndex (2,3,5),true,(772153/1000000)⟩⟩, .regular ⟨.polynomial 55,[774, 12, 61],⟨areaIndex (2,5,8),true,(8761/25000)⟩⟩,
   .regular ⟨.polynomial 56,[27, 63, 764],⟨areaIndex (3,4,7),true,(33359/100000)⟩⟩, .regular ⟨.polynomial 57,[28, 27, 764],⟨areaIndex (3,4,9),true,(56537/125000)⟩⟩,
   .regular ⟨.polynomial 75,[47, 781, 791, 4, 761],⟨areaIndex (2,4,9),true,(147599/1000000)⟩⟩, .regular ⟨.polynomial 6,[47, 782, 792, 4, 762],⟨areaIndex (2,5,9),true,(152903/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[811, 41, 802, 10, 764],⟨areaIndex (1,3,7),true,(15169/100000)⟩⟩, .regular ⟨.polynomial 110,[782, 3, 2, 4, 40],⟨areaIndex (4,7,9),true,(26991/200000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(26991/200000)⟩, ⟨areaIndex (1,3,7),true,(15169/100000)⟩, ⟨areaIndex (2,5,9),true,(152903/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(147599/1000000)⟩, ⟨areaIndex (3,4,9),true,(56537/125000)⟩, ⟨areaIndex (3,4,7),true,(33359/100000)⟩,
   ⟨areaIndex (2,5,8),true,(8761/25000)⟩, ⟨areaIndex (2,3,5),true,(772153/1000000)⟩, ⟨areaIndex (2,3,4),true,(277337/500000)⟩,
   ⟨areaIndex (1,8,9),true,(452439/1000000)⟩, ⟨areaIndex (1,3,7),false,(128043/500000)⟩, ⟨areaIndex (1,3,8),true,(375841/1000000)⟩] ++ state61

theorem steps62_checked : replay facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step :=
  [.regular ⟨.polynomial 111,[39, 10, 804, 75, 43],⟨areaIndex (0,1,7),false,(22577/100000)⟩⟩, .regular ⟨.polynomial 93,[2, 20, 789, 67, 21],⟨areaIndex (1,2,7),true,(235993/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[3, 32, 790, 61, 22],⟨areaIndex (1,7,9),true,(287/1250)⟩⟩, .regular ⟨.polynomial 97,[786, 46, 784, 8, 27],⟨areaIndex (4,5,7),true,(141151/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[20, 777, 57, 10, 41],⟨areaIndex (2,3,8),true,(341431/1000000)⟩⟩, .regular ⟨.polynomial 112,[58, 776, 70, 778, 42],⟨areaIndex (3,4,8),true,(21961/200000)⟩⟩,
   .regular ⟨.polynomial 77,[59, 63, 19, 779, 43],⟨areaIndex (3,8,9),true,(52069/200000)⟩⟩, .regular ⟨.polynomial 105,[18, 777, 795, 1, 27],⟨areaIndex (1,4,8),true,(111589/500000)⟩⟩,
   .regular ⟨.polynomial 113,[14, 777, 36, 779, 44],⟨areaIndex (5,8,9),true,(3137/12500)⟩⟩, .regular ⟨.polynomial 19,[779, 822, 797, 27, 1, 813, 31],⟨areaIndex (1,4,7),true,(240497/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[28, 798, 15, 33, 814, 2, 31],⟨areaIndex (0,4,7),true,(64909/250000)⟩⟩, .regular ⟨.polynomial 95,[25, 799, 54, 34, 815, 81, 32],⟨areaIndex (0,5,7),true,(311601/1000000)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(311601/1000000)⟩, ⟨areaIndex (0,4,7),true,(64909/250000)⟩, ⟨areaIndex (1,4,7),true,(240497/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(3137/12500)⟩, ⟨areaIndex (1,4,8),true,(111589/500000)⟩, ⟨areaIndex (3,8,9),true,(52069/200000)⟩,
   ⟨areaIndex (3,4,8),true,(21961/200000)⟩, ⟨areaIndex (2,3,8),true,(341431/1000000)⟩, ⟨areaIndex (4,5,7),true,(141151/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(287/1250)⟩, ⟨areaIndex (1,2,7),true,(235993/1000000)⟩, ⟨areaIndex (0,1,7),false,(22577/100000)⟩] ++ state62

theorem steps63_checked : replay facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step :=
  [.regular ⟨.polynomial 64,[816, 21, 71, 35, 74, 800, 33],⟨areaIndex (0,7,9),true,(42811/200000)⟩⟩, .regular ⟨.polynomial 65,[27, 73, 786, 30, 66, 59, 54],⟨areaIndex (0,5,8),true,(36679/100000)⟩⟩,
   .regular ⟨.polynomial 66,[26, 74, 787, 65, 25, 60, 55],⟨areaIndex (1,5,8),true,(400401/1000000)⟩⟩, .regular ⟨.polynomial 67,[16, 75, 803, 23, 26, 798, 779],⟨areaIndex (3,7,8),true,(67013/500000)⟩⟩,
   .regular ⟨.polynomial 81,[59, 76, 0, 62, 789, 799, 57],⟨areaIndex (5,7,8),true,(137933/1000000)⟩⟩, .regular ⟨.polynomial 23,[830, 798, 31, 15, 828, 83, 778],⟨areaIndex (0,2,7),true,(9159/40000)⟩⟩,
   .regular ⟨.polynomial 24,[32, 37, 791, 0, 71, 799, 55],⟨areaIndex (2,3,7),true,(323449/1000000)⟩⟩, .regular ⟨.polynomial 98,[8, 792, 789, 33, 77, 797, 34],⟨areaIndex (0,4,8),true,(219961/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[10, 793, 790, 32, 808, 798, 35],⟨areaIndex (1,4,8),true,(114267/500000)⟩⟩, .regular ⟨.polynomial 88,[835, 64, 71, 825, 832, 2, 31],⟨areaIndex (0,2,5),true,(5961/15625)⟩⟩,
   .regular ⟨.polynomial 89,[78, 791, 807, 2, 829, 16, 58],⟨areaIndex (0,3,9),true,(357807/1000000)⟩⟩, .regular ⟨.polynomial 82,[75, 792, 808, 2, 818, 17, 59],⟨areaIndex (1,3,9),true,(325849/1000000)⟩⟩]

def state64 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(325849/1000000)⟩, ⟨areaIndex (0,3,9),true,(357807/1000000)⟩, ⟨areaIndex (0,2,5),true,(5961/15625)⟩,
   ⟨areaIndex (1,4,8),true,(114267/500000)⟩, ⟨areaIndex (0,4,8),true,(219961/1000000)⟩, ⟨areaIndex (2,3,7),true,(323449/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(9159/40000)⟩, ⟨areaIndex (5,7,8),true,(137933/1000000)⟩, ⟨areaIndex (3,7,8),true,(67013/500000)⟩,
   ⟨areaIndex (1,5,8),true,(400401/1000000)⟩, ⟨areaIndex (0,5,8),true,(36679/100000)⟩, ⟨areaIndex (0,7,9),true,(42811/200000)⟩] ++ state63

theorem steps64_checked : replay facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step :=
  [.regular ⟨.polynomial 27,[31, 793, 26, 18, 809, 795, 780],⟨areaIndex (2,4,8),true,(943/8000)⟩⟩, .regular ⟨.polynomial 106,[6, 794, 54, 19, 810, 795, 61],⟨areaIndex (3,7,9),true,(289751/1000000)⟩⟩,
   .regular ⟨.polynomial 107,[839, 9, 40, 814, 837, 10, 787],⟨areaIndex (0,7,8),true,(106737/1000000)⟩⟩, .regular ⟨.polynomial 114,[26, 831, 37],⟨areaIndex (0,1,3),false,(48607/125000)⟩⟩,
   .regular ⟨.polynomial 115,[27, 68, 18],⟨areaIndex (0,1,4),false,(77837/200000)⟩⟩, .regular ⟨.polynomial 31,[82, 15, 802],⟨areaIndex (0,3,5),true,(31557/40000)⟩⟩,
   .regular ⟨.polynomial 32,[834, 3, 14],⟨areaIndex (0,3,8),true,(333763/1000000)⟩⟩, .regular ⟨.polynomial 116,[20, 18, 31],⟨areaIndex (0,4,9),true,(304323/500000)⟩⟩,
   .regular ⟨.polynomial 109,[30, 42, 13],⟨areaIndex (1,2,3),true,(75839/250000)⟩⟩, .regular ⟨.polynomial 71,[31, 23, 816],⟨areaIndex (1,2,4),true,(56949/100000)⟩⟩,
   .regular ⟨.polynomial 33,[32, 822, 53],⟨areaIndex (1,2,8),true,(452663/1000000)⟩⟩, .regular ⟨.polynomial 117,[36, 25, 40],⟨areaIndex (1,3,4),true,(725777/1000000)⟩⟩]

def state65 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(725777/1000000)⟩, ⟨areaIndex (1,2,8),true,(452663/1000000)⟩, ⟨areaIndex (1,2,4),true,(56949/100000)⟩,
   ⟨areaIndex (1,2,3),true,(75839/250000)⟩, ⟨areaIndex (0,4,9),true,(304323/500000)⟩, ⟨areaIndex (0,3,8),true,(333763/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(31557/40000)⟩, ⟨areaIndex (0,1,4),false,(77837/200000)⟩, ⟨areaIndex (0,1,3),false,(48607/125000)⟩,
   ⟨areaIndex (0,7,8),true,(106737/1000000)⟩, ⟨areaIndex (3,7,9),true,(289751/1000000)⟩, ⟨areaIndex (2,4,8),true,(943/8000)⟩] ++ state64

theorem steps65_checked : replay facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step :=
  [.regular ⟨.polynomial 83,[47, 21, 809],⟨areaIndex (1,3,5),true,(434621/500000)⟩⟩, .regular ⟨.polynomial 35,[38, 825, 21],⟨areaIndex (1,3,8),true,(94679/250000)⟩⟩,
   .regular ⟨.polynomial 118,[28, 35, 38],⟨areaIndex (1,4,9),true,(151263/250000)⟩⟩, .regular ⟨.polynomial 36,[34, 14, 33],⟨areaIndex (2,3,4),true,(569111/1000000)⟩⟩,
   .regular ⟨.polynomial 119,[35, 46, 813],⟨areaIndex (2,3,5),true,(784871/1000000)⟩⟩, .regular ⟨.polynomial 99,[824, 822, 37],⟨areaIndex (2,4,5),true,(327151/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[823, 61, 25],⟨areaIndex (2,5,8),true,(354603/1000000)⟩⟩, .regular ⟨.polynomial 38,[37, 27, 813],⟨areaIndex (3,4,7),true,(336831/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[38, 37, 813],⟨areaIndex (3,4,9),true,(9263/20000)⟩⟩, .regular ⟨.polynomial 40,[818, 29, 28],⟨areaIndex (3,5,7),true,(364959/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[819, 39, 37],⟨areaIndex (3,5,9),true,(120861/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,5, false⟩,[813, 1, 35, 851, 813],⟨areaIndex (0,5,7),false,(42223/100000)⟩⟩]

def state66 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(42223/100000)⟩, ⟨areaIndex (3,5,9),true,(120861/200000)⟩, ⟨areaIndex (3,5,7),true,(364959/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(9263/20000)⟩, ⟨areaIndex (3,4,7),true,(336831/1000000)⟩, ⟨areaIndex (2,5,8),true,(354603/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(327151/1000000)⟩, ⟨areaIndex (2,3,5),true,(784871/1000000)⟩, ⟨areaIndex (2,3,4),true,(569111/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(151263/250000)⟩, ⟨areaIndex (1,3,8),true,(94679/250000)⟩, ⟨areaIndex (1,3,5),true,(434621/500000)⟩] ++ state65

theorem steps66_checked : replay facts clauses state65 steps66 = some state66 := by decide +kernel

def steps67 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[814, 2, 36, 852, 861, 11],⟨areaIndex (1,3,7),true,(30899/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[815, 822, 35, 18, 815],⟨areaIndex (0,5,8),false,(226713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,5, true⟩,[816, 823, 36, 19, 816],⟨areaIndex (3,5,8),false,(44909/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[817, 824, 37, 20, 28, 4],⟨areaIndex (3,8,9),true,(133477/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[814, 8, 42, 3, 847, 837, 55],⟨areaIndex (2,7,9),true,(102431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[74, 37, 841, 4, 864, 23, 39],⟨areaIndex (0,5,7),true,(157859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[811, 823, 2, 48, 35, 837, 1],⟨areaIndex (2,7,8),true,(125373/1000000)⟩⟩]

def state67 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(125373/1000000)⟩, ⟨areaIndex (0,5,7),true,(157859/500000)⟩, ⟨areaIndex (2,7,9),true,(102431/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(133477/500000)⟩, ⟨areaIndex (3,5,8),false,(44909/250000)⟩, ⟨areaIndex (0,5,8),false,(226713/500000)⟩,
   ⟨areaIndex (1,3,7),true,(30899/200000)⟩] ++ state66

theorem steps67_checked : replay facts clauses state66 steps67 = some state67 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),false,(48607/125000)⟩, ⟨areaIndex (0,1,4),false,(77837/200000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(5961/15625)⟩, ⟨areaIndex (0,3,4),true,(704553/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(31557/40000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(333763/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(357807/1000000)⟩, ⟨areaIndex (0,4,9),true,(304323/500000)⟩, ⟨areaIndex (0,5,7),true,(157859/500000)⟩,
   ⟨areaIndex (0,5,7),false,(42223/100000)⟩, ⟨areaIndex (0,5,8),true,(36679/100000)⟩, ⟨areaIndex (0,5,8),false,(226713/500000)⟩,
   ⟨areaIndex (1,2,3),true,(75839/250000)⟩, ⟨areaIndex (1,2,4),true,(56949/100000)⟩, ⟨areaIndex (1,2,4),false,(48513/62500)⟩,
   ⟨areaIndex (1,2,7),true,(235993/1000000)⟩, ⟨areaIndex (1,2,8),true,(452663/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(725777/1000000)⟩, ⟨areaIndex (1,3,8),true,(94679/250000)⟩, ⟨areaIndex (1,3,9),true,(325849/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(240497/1000000)⟩, ⟨areaIndex (1,4,9),true,(151263/250000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(569111/1000000)⟩, ⟨areaIndex (2,3,5),true,(784871/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(323449/1000000)⟩, ⟨areaIndex (2,3,8),true,(341431/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(327151/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(943/8000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(354603/1000000)⟩, ⟨areaIndex (2,7,8),true,(125373/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(102431/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(336831/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(21961/200000)⟩, ⟨areaIndex (3,4,9),true,(9263/20000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),false,(44909/250000)⟩, ⟨areaIndex (3,7,9),true,(289751/1000000)⟩, ⟨areaIndex (3,8,9),true,(133477/500000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩]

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
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hb58 := replay_sound hs hx hr hb57 steps57_checked
  have hb59 := replay_sound hs hx hr hb58 steps58_checked
  have hb60 := replay_sound hs hx hr hb59 steps59_checked
  have hb61 := replay_sound hs hx hr hb60 steps60_checked
  have hb62 := replay_sound hs hx hr hb61 steps61_checked
  have hb63 := replay_sound hs hx hr hb62 steps62_checked
  have hb64 := replay_sound hs hx hr hb63 steps63_checked
  have hb65 := replay_sound hs hx hr hb64 steps64_checked
  have hb66 := replay_sound hs hx hr hb65 steps65_checked
  have hb67 := replay_sound hs hx hr hb66 steps66_checked
  have hb68 := replay_sound hs hx hr hb67 steps67_checked
  have hsub : exported.all (state67.contains) = true := by decide +kernel
  intro e he
  exact hb68 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RppmpmStage0
