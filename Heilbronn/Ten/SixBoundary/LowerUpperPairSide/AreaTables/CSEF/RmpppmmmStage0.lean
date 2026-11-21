module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmpppmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpppmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(42309/62500)), ((105659/1000000),(299233/1000000)), ((93/250),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(299233/1000000)), ((60893/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((82713/250000),(813887/1000000)), ((151479/1000000),(164007/250000)), ((269073/1000000),(811241/1000000)), ((398811/1000000),(55091/62500)), ((26031/40000),(1)), ((119813/1000000),(157/250))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(537429947261/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(32786597/40000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (2,4,9),false,(198815537/250000000)⟩, ⟨areaIndex (2,3,9),false,(123588359/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩, ⟨areaIndex (1,4,5),false,(299233/1000000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩,
   ⟨areaIndex (0,1,3),false,(93223043381/125000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(105659/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(249916473489/1000000000000)⟩,
   ⟨areaIndex (1,4,9),true,(175771/500000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(700767/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(11981378631/62500000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (537429947261/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (32786597/40000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (198815537/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123588359/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (299233/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (440094394341/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (93223043381/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (249916473489/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (175771/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (700767/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (11981378631/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (3,5,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,5,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,2,5,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨7,3,4,5,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨8,1,3,4,7⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨9,1,4,5,7⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 1 2 3 4 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 7 3 5 8 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 8 1 3 4 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 8 1 2 3 4

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 2 3 4 5

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,1,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,3,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (1,7,8,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (2,3,5,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,3,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (2,4,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (3,4,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (3,5,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (4,5,7,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (5,7,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def terms33 : SignedPoly := [((-1),[(2,4,9),(4,5,9)]), ((1023/1000),[(2,4,9)]), ((-1023/1000),[(2,5,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,1,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,4,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (2,3,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,4,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (3,4,7) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (3,4,9) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (4,5,9) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨7,1,4,5,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 1 3 2 4 7 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 3 5 1 4 7 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 3 5 2 4 7 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 3 7 0 1 2 9

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 4 9 1 3 5 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 4 9 2 3 5 8

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 4 9 2 3 7 8

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 4 9 2 5 7 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 7 8 0 1 2 9

def clause57 : Clause := [(relation57.index facts true).getD []]

def terms58 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation59 : Relation := .six 7 9 2 3 5 8

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (2,7,8,9)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (2,3,8,9)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (3,5,7,9)

def clause62 : Clause := [(relation62.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   clause58_holds S hs,
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 13],⟨areaIndex (3,7,8),false,(43963/200000)⟩⟩, .regular ⟨.polynomial 1,[2, 24, 16],⟨areaIndex (3,7,9),false,(89533/200000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 24, 16],⟨areaIndex (3,8,9),false,(89533/200000)⟩⟩, .regular ⟨.polynomial 3,[55, 43, 53, 46, 15],⟨areaIndex (1,2,4),true,(50281/500000)⟩⟩,
   .regular ⟨.polynomial 4,[56, 43, 53, 47, 16],⟨areaIndex (1,2,5),true,(98139/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 35, 46, 37, 15],⟨areaIndex (2,5,9),true,(106151/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 30, 44, 39, 15],⟨areaIndex (2,3,7),true,(101179/1000000)⟩⟩, .regular ⟨.polynomial 7,[50, 28, 46, 37, 12],⟨areaIndex (1,3,9),true,(133709/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[16, 5, 0, 30, 29],⟨areaIndex (1,3,8),false,(124159/200000)⟩⟩, .regular ⟨.polynomial 9,[42, 31, 40, 34, 14],⟨areaIndex (3,4,8),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 7, 40, 32, 31],⟨areaIndex (2,3,8),false,(19071/31250)⟩⟩, .regular ⟨.polynomial 11,[50, 25, 46, 33, 12],⟨areaIndex (1,5,8),true,(264581/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(264581/1000000)⟩, ⟨areaIndex (2,3,8),false,(19071/31250)⟩, ⟨areaIndex (3,4,8),true,(93731/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(124159/200000)⟩, ⟨areaIndex (1,3,9),true,(133709/1000000)⟩, ⟨areaIndex (2,3,7),true,(101179/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(106151/1000000)⟩, ⟨areaIndex (1,2,5),true,(98139/1000000)⟩, ⟨areaIndex (1,2,4),true,(50281/500000)⟩,
   ⟨areaIndex (3,8,9),false,(89533/200000)⟩, ⟨areaIndex (3,7,9),false,(89533/200000)⟩, ⟨areaIndex (3,7,8),false,(43963/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[44, 26, 6, 34, 13],⟨areaIndex (2,5,8),true,(248269/1000000)⟩⟩, .regular ⟨.polynomial 13,[6, 31, 41, 37, 12],⟨areaIndex (2,4,7),true,(160847/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[38, 29, 37, 31, 12],⟨areaIndex (4,5,7),true,(115921/1000000)⟩⟩, .regular ⟨.polynomial 15,[52, 33, 49, 5, 14],⟨areaIndex (1,4,8),true,(2464/15625)⟩⟩,
   .regular ⟨.polynomial 16,[47, 34, 44, 6, 15],⟨areaIndex (2,4,8),true,(2464/15625)⟩⟩, .regular ⟨.polynomial 17,[53, 32, 52, 34, 17],⟨areaIndex (1,7,9),true,(104079/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[42, 70, 4, 69, 11, 68, 24],⟨areaIndex (0,1,7),true,(4687/50000)⟩⟩, .regular ⟨.polynomial 19,[41, 46, 33, 12, 40, 47, 16],⟨areaIndex (2,5,7),true,(226553/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[60, 48, 44, 62, 58, 3, 9],⟨areaIndex (1,4,7),true,(173339/1000000)⟩⟩, .regular ⟨.polynomial 21,[64, 39, 61, 49, 17, 41, 27],⟨areaIndex (1,7,8),true,(95647/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[47, 50, 51, 42, 54, 40, 28],⟨areaIndex (5,7,8),true,(95469/1000000)⟩⟩, .regular ⟨.polynomial 23,[4, 69, 61],⟨areaIndex (0,1,3),true,(13987/50000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(13987/50000)⟩, ⟨areaIndex (5,7,8),true,(95469/1000000)⟩, ⟨areaIndex (1,7,8),true,(95647/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(173339/1000000)⟩, ⟨areaIndex (2,5,7),true,(226553/1000000)⟩, ⟨areaIndex (0,1,7),true,(4687/50000)⟩,
   ⟨areaIndex (1,7,9),true,(104079/1000000)⟩, ⟨areaIndex (2,4,8),true,(2464/15625)⟩, ⟨areaIndex (1,4,8),true,(2464/15625)⟩,
   ⟨areaIndex (4,5,7),true,(115921/1000000)⟩, ⟨areaIndex (2,4,7),true,(160847/1000000)⟩, ⟨areaIndex (2,5,8),true,(248269/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[62, 2, 44],⟨areaIndex (1,3,8),true,(281647/1000000)⟩⟩, .regular ⟨.polynomial 25,[3, 7, 38],⟨areaIndex (1,8,9),true,(146363/500000)⟩⟩,
   .regular ⟨.polynomial 26,[31, 30, 47],⟨areaIndex (2,5,9),false,(382879/500000)⟩⟩, .regular ⟨.polynomial 27,[20, 55, 47],⟨areaIndex (2,3,8),true,(287179/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[14, 55, 45],⟨areaIndex (2,4,9),true,(346847/1000000)⟩⟩, .regular ⟨.polynomial 29,[19, 49, 47],⟨areaIndex (3,4,7),true,(279731/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[52, 50, 7],⟨areaIndex (3,5,7),true,(281469/1000000)⟩⟩, .regular ⟨.polynomial 31,[16, 48, 46],⟨areaIndex (4,5,9),true,(301921/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 47, 45],⟨areaIndex (5,8,9),true,(281469/1000000)⟩⟩, .support 33 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [4, 33] ⟨areaIndex (2,5,9),true,(164631/1000000)⟩,
   .regular ⟨.polynomial 34,[59],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 34,[67],⟨areaIndex (3,4,5),false,(153/500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,5,9),true,(164631/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(281469/1000000)⟩, ⟨areaIndex (4,5,9),true,(301921/1000000)⟩, ⟨areaIndex (3,5,7),true,(281469/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(279731/1000000)⟩, ⟨areaIndex (2,4,9),true,(346847/1000000)⟩, ⟨areaIndex (2,3,8),true,(287179/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(382879/500000)⟩, ⟨areaIndex (1,8,9),true,(146363/500000)⟩, ⟨areaIndex (1,3,8),true,(281647/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[69],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,5, false⟩,[46, 7, 16, 75, 45, 44],⟨areaIndex (1,5,7),false,(30431/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[47, 8, 17, 76, 81, 71],⟨areaIndex (2,3,7),true,(20251/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[30, 59, 17, 77, 80, 69, 65],⟨areaIndex (2,7,9),true,(3777/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[46, 10, 26, 1, 3, 4],⟨areaIndex (4,5,7),false,(270369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[6, 10, 21, 2, 93, 17, 90],⟨areaIndex (0,1,7),true,(34911/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[7, 64, 29, 14, 7],⟨areaIndex (2,3,8),false,(565731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[8, 65, 30, 15, 47, 16],⟨areaIndex (2,8,9),false,(612951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[9, 66, 31, 16, 77, 69],⟨areaIndex (3,4,8),true,(50303/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[10, 67, 32, 17, 75, 66],⟨areaIndex (3,8,9),true,(229273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, true⟩,[11, 68, 33, 18, 12, 47],⟨areaIndex (5,8,9),false,(459213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[4, 67, 75, 8, 43, 87, 31],⟨areaIndex (1,4,7),true,(41891/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(41891/200000)⟩, ⟨areaIndex (5,8,9),false,(459213/1000000)⟩, ⟨areaIndex (3,8,9),true,(229273/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(50303/500000)⟩, ⟨areaIndex (2,8,9),false,(612951/1000000)⟩, ⟨areaIndex (2,3,8),false,(565731/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(34911/250000)⟩, ⟨areaIndex (4,5,7),false,(270369/1000000)⟩, ⟨areaIndex (2,7,9),true,(3777/31250)⟩,
   ⟨areaIndex (2,3,7),true,(20251/200000)⟩, ⟨areaIndex (1,5,7),false,(30431/50000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[5, 68, 76, 9, 43, 87, 36],⟨areaIndex (1,5,7),true,(225881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[6, 69, 77, 10, 53, 46],⟨areaIndex (3,7,9),false,(404731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[6, 63, 10, 78, 79, 69, 18],⟨areaIndex (4,5,7),true,(126619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,2, false⟩,[53, 67, 5, 6, 94, 47, 92],⟨areaIndex (1,2,8),true,(47749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[53, 19, 6, 74, 60, 44],⟨areaIndex (1,3,8),false,(130659/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,7, true⟩,[54, 20, 7, 75, 91, 15, 35],⟨areaIndex (1,7,8),false,(35853/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[55, 21, 8, 76, 19, 84],⟨areaIndex (2,3,8),false,(3013/6250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[56, 22, 9, 77, 56],⟨areaIndex (3,8,9),false,(111299/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,3,5, true⟩,[56, 71, 73, 5, 81, 57],⟨areaIndex (3,5,7),false,(519893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,1,9, false⟩,[10, 70, 72, 34, 92, 31],⟨areaIndex (1,7,9),true,(13737/125000)⟩⟩,
   .regular ⟨.polynomial 36,[36, 35],⟨areaIndex (1,3,5),true,(348983/500000)⟩⟩, .regular ⟨.polynomial 37,[87, 36],⟨areaIndex (2,3,5),true,(695319/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(695319/1000000)⟩, ⟨areaIndex (1,3,5),true,(348983/500000)⟩, ⟨areaIndex (1,7,9),true,(13737/125000)⟩,
   ⟨areaIndex (3,5,7),false,(519893/1000000)⟩, ⟨areaIndex (3,8,9),false,(111299/250000)⟩, ⟨areaIndex (2,3,8),false,(3013/6250)⟩,
   ⟨areaIndex (1,7,8),false,(35853/125000)⟩, ⟨areaIndex (1,3,8),false,(130659/250000)⟩, ⟨areaIndex (1,2,8),true,(47749/500000)⟩,
   ⟨areaIndex (4,5,7),true,(126619/1000000)⟩, ⟨areaIndex (3,7,9),false,(404731/1000000)⟩, ⟨areaIndex (1,5,7),true,(225881/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[18, 106, 98],⟨areaIndex (0,1,3),true,(81411/250000)⟩⟩, .regular ⟨.polynomial 39,[13, 3, 78],⟨areaIndex (1,4,9),true,(412351/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[23, 90, 82],⟨areaIndex (2,3,8),true,(57451/200000)⟩⟩, .regular ⟨.polynomial 40,[8, 91, 83],⟨areaIndex (2,3,7),false,(3701/12500)⟩⟩,
   .regular ⟨.polynomial 41,[50, 24, 81],⟨areaIndex (2,4,9),true,(374711/1000000)⟩⟩, .regular ⟨.polynomial 42,[20, 85, 83],⟨areaIndex (3,4,7),true,(143303/500000)⟩⟩,
   .regular ⟨.polynomial 43,[21, 20, 82],⟨areaIndex (3,4,9),true,(422879/1000000)⟩⟩, .regular ⟨.polynomial 44,[16, 84, 82],⟨areaIndex (4,5,9),true,(312619/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[120, 9, 117, 111, 80],⟨areaIndex (1,2,5),true,(49317/500000)⟩⟩, .regular ⟨.polynomial 5,[0, 99, 110, 9, 42],⟨areaIndex (1,2,3),true,(12053/125000)⟩⟩,
   .regular ⟨.polynomial 45,[103, 98, 31, 53, 15],⟨areaIndex (2,4,7),true,(41751/250000)⟩⟩, .regular ⟨.polynomial 6,[1, 5, 109, 104, 80],⟨areaIndex (2,3,7),true,(103067/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(103067/1000000)⟩, ⟨areaIndex (2,4,7),true,(41751/250000)⟩, ⟨areaIndex (1,2,3),true,(12053/125000)⟩,
   ⟨areaIndex (1,2,5),true,(49317/500000)⟩, ⟨areaIndex (4,5,9),true,(312619/1000000)⟩, ⟨areaIndex (3,4,9),true,(422879/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(143303/500000)⟩, ⟨areaIndex (2,4,9),true,(374711/1000000)⟩, ⟨areaIndex (2,3,7),false,(3701/12500)⟩,
   ⟨areaIndex (2,3,8),true,(57451/200000)⟩, ⟨areaIndex (1,4,9),true,(412351/1000000)⟩, ⟨areaIndex (0,1,3),true,(81411/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 7,[2, 93, 13, 102, 37],⟨areaIndex (1,3,9),true,(72673/500000)⟩⟩, .regular ⟨.polynomial 9,[106, 95, 10, 98, 38],⟨areaIndex (3,4,8),true,(100613/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[122, 6, 119, 9, 85],⟨areaIndex (2,4,5),true,(53839/500000)⟩⟩, .regular ⟨.polynomial 47,[27, 90, 26, 92, 34],⟨areaIndex (1,7,9),true,(9359/62500)⟩⟩,
   .regular ⟨.polynomial 48,[5, 91, 56, 93, 35],⟨areaIndex (2,7,9),true,(135373/1000000)⟩⟩, .regular ⟨.polynomial 14,[11, 92, 46, 94, 36],⟨areaIndex (3,7,9),true,(195403/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 93, 47, 95, 28],⟨areaIndex (4,5,7),true,(130533/1000000)⟩⟩, .regular ⟨.polynomial 16,[16, 97, 107, 5, 78],⟨areaIndex (2,4,8),true,(1641/10000)⟩⟩,
   .regular ⟨.polynomial 49,[98, 10, 108, 120, 0, 118, 27],⟨areaIndex (2,4,7),true,(10691/62500)⟩⟩, .regular ⟨.polynomial 19,[103, 4, 48, 9, 102, 109, 25],⟨areaIndex (2,5,7),true,(14901/62500)⟩⟩,
   .regular ⟨.polynomial 20,[122, 110, 16, 30, 120, 2, 27],⟨areaIndex (1,4,7),true,(11181/50000)⟩⟩, .regular ⟨.polynomial 50,[0, 105, 101, 24, 61, 108, 26],⟨areaIndex (1,4,8),true,(36393/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(36393/200000)⟩, ⟨areaIndex (1,4,7),true,(11181/50000)⟩, ⟨areaIndex (2,5,7),true,(14901/62500)⟩,
   ⟨areaIndex (2,4,7),true,(10691/62500)⟩, ⟨areaIndex (2,4,8),true,(1641/10000)⟩, ⟨areaIndex (4,5,7),true,(130533/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(195403/1000000)⟩, ⟨areaIndex (2,7,9),true,(135373/1000000)⟩, ⟨areaIndex (1,7,9),true,(9359/62500)⟩,
   ⟨areaIndex (2,4,5),true,(53839/500000)⟩, ⟨areaIndex (3,4,8),true,(100613/1000000)⟩, ⟨areaIndex (1,3,9),true,(72673/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 51,[3, 106, 102, 24, 112, 109, 27],⟨areaIndex (2,4,8),true,(34323/200000)⟩⟩, .regular ⟨.polynomial 52,[137, 7, 126, 131, 132, 123, 21],⟨areaIndex (0,1,9),true,(599/5000)⟩⟩,
   .regular ⟨.polynomial 53,[27, 102, 108, 24, 61, 18, 88],⟨areaIndex (1,5,8),true,(275659/1000000)⟩⟩, .regular ⟨.polynomial 54,[27, 103, 109, 22, 24, 19, 89],⟨areaIndex (2,5,8),true,(136393/500000)⟩⟩,
   .regular ⟨.polynomial 55,[16, 104, 116, 21, 25, 105, 91],⟨areaIndex (3,7,8),true,(95097/1000000)⟩⟩, .regular ⟨.polynomial 56,[7, 105, 117, 21, 1, 106, 92],⟨areaIndex (5,7,8),true,(96339/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[142, 103, 131, 134, 4, 118, 36],⟨areaIndex (0,2,9),true,(6197/62500)⟩⟩, .regular ⟨.polynomial 21,[21, 109, 131, 119, 87, 2, 97],⟨areaIndex (1,7,8),true,(1504/15625)⟩⟩,
   .regular ⟨.polynomial 24,[130, 0, 3],⟨areaIndex (1,3,8),true,(284353/1000000)⟩⟩, .regular ⟨.polynomial 26,[58, 97, 114],⟨areaIndex (2,5,9),false,(353677/500000)⟩⟩,
   .regular ⟨.polynomial 27,[22, 122, 5],⟨areaIndex (2,3,8),true,(72791/250000)⟩⟩, .regular ⟨.polynomial 28,[14, 18, 112],⟨areaIndex (2,4,9),true,(399429/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(399429/1000000)⟩, ⟨areaIndex (2,3,8),true,(72791/250000)⟩, ⟨areaIndex (2,5,9),false,(353677/500000)⟩,
   ⟨areaIndex (1,3,8),true,(284353/1000000)⟩, ⟨areaIndex (1,7,8),true,(1504/15625)⟩, ⟨areaIndex (0,2,9),true,(6197/62500)⟩,
   ⟨areaIndex (5,7,8),true,(96339/1000000)⟩, ⟨areaIndex (3,7,8),true,(95097/1000000)⟩, ⟨areaIndex (2,5,8),true,(136393/500000)⟩,
   ⟨areaIndex (1,5,8),true,(275659/1000000)⟩, ⟨areaIndex (0,1,9),true,(599/5000)⟩, ⟨areaIndex (2,4,8),true,(34323/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 29,[22, 7, 114],⟨areaIndex (3,4,7),true,(28871/100000)⟩⟩, .regular ⟨.polynomial 30,[119, 8, 7],⟨areaIndex (3,5,7),true,(71109/250000)⟩⟩,
   .regular ⟨.polynomial 31,[19, 115, 113],⟨areaIndex (4,5,9),true,(316533/1000000)⟩⟩, .regular ⟨.polynomial 32,[9, 114, 112],⟨areaIndex (5,8,9),true,(282339/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[40],⟨areaIndex (3,4,5),false,(304681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,5, false⟩,[110, 4, 18, 139, 109, 108],⟨areaIndex (1,5,7),false,(598679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[111, 5, 19, 140, 32, 135],⟨areaIndex (2,3,7),true,(51647/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[109, 6, 22, 0, 66, 2],⟨areaIndex (4,5,7),false,(16837/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[69, 6, 22, 1, 156, 43, 153],⟨areaIndex (0,1,7),true,(154153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[70, 127, 17, 10, 109, 11],⟨areaIndex (2,8,9),false,(142691/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[71, 128, 18, 11, 139, 131],⟨areaIndex (3,4,8),true,(50507/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[72, 129, 19, 12, 137, 128],⟨areaIndex (3,8,9),true,(116161/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(116161/500000)⟩, ⟨areaIndex (3,4,8),true,(50507/500000)⟩, ⟨areaIndex (2,8,9),false,(142691/250000)⟩,
   ⟨areaIndex (0,1,7),true,(154153/1000000)⟩, ⟨areaIndex (4,5,7),false,(16837/62500)⟩, ⟨areaIndex (2,3,7),true,(51647/500000)⟩,
   ⟨areaIndex (1,5,7),false,(598679/1000000)⟩, ⟨areaIndex (3,4,5),false,(304681/1000000)⟩, ⟨areaIndex (5,8,9),true,(282339/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(316533/1000000)⟩, ⟨areaIndex (3,5,7),true,(71109/250000)⟩, ⟨areaIndex (3,4,7),true,(28871/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[53, 19, 136, 5, 104, 148, 24],⟨areaIndex (1,4,7),true,(233791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[54, 20, 137, 6, 40, 50, 22],⟨areaIndex (1,5,7),true,(31523/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[55, 21, 138, 7, 114, 54],⟨areaIndex (3,7,9),false,(388453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[5, 124, 34, 139, 51, 133, 132],⟨areaIndex (3,5,7),true,(72267/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[6, 125, 35, 140, 37, 131, 13],⟨areaIndex (4,5,7),true,(131813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[114, 13, 5, 135, 52, 162, 27],⟨areaIndex (0,1,8),true,(11011/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[115, 14, 6, 136, 122, 41],⟨areaIndex (1,3,8),false,(104053/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,7, true⟩,[116, 15, 7, 137, 153, 13, 39],⟨areaIndex (1,7,8),false,(275509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[117, 16, 8, 138, 81, 146],⟨areaIndex (2,3,8),false,(481117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[118, 17, 9, 139, 121, 23],⟨areaIndex (2,8,9),false,(8652/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[119, 18, 10, 140, 119],⟨areaIndex (3,8,9),false,(222163/500000)⟩⟩, .regular ⟨.polynomial 36,[27, 29],⟨areaIndex (1,3,5),true,(139889/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(139889/200000)⟩, ⟨areaIndex (3,8,9),false,(222163/500000)⟩, ⟨areaIndex (2,8,9),false,(8652/15625)⟩,
   ⟨areaIndex (2,3,8),false,(481117/1000000)⟩, ⟨areaIndex (1,7,8),false,(275509/1000000)⟩, ⟨areaIndex (1,3,8),false,(104053/200000)⟩,
   ⟨areaIndex (0,1,8),true,(11011/62500)⟩, ⟨areaIndex (4,5,7),true,(131813/1000000)⟩, ⟨areaIndex (3,5,7),true,(72267/250000)⟩,
   ⟨areaIndex (3,7,9),false,(388453/1000000)⟩, ⟨areaIndex (1,5,7),true,(31523/125000)⟩, ⟨areaIndex (1,4,7),true,(233791/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 37,[148, 30],⟨areaIndex (2,3,5),true,(696189/1000000)⟩⟩, .regular ⟨.polynomial 0,[32, 134],⟨areaIndex (3,5,9),true,(694947/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[17, 168, 160],⟨areaIndex (0,1,3),true,(340153/1000000)⟩⟩, .regular ⟨.polynomial 39,[14, 47, 140],⟨areaIndex (1,4,9),true,(95307/200000)⟩⟩,
   .regular ⟨.polynomial 40,[21, 152, 35],⟨areaIndex (2,3,8),true,(291391/1000000)⟩⟩, .regular ⟨.polynomial 40,[8, 153, 36],⟨areaIndex (2,3,7),false,(14651/50000)⟩⟩,
   .regular ⟨.polynomial 42,[19, 37, 144],⟨areaIndex (3,4,7),true,(289111/1000000)⟩⟩, .regular ⟨.polynomial 43,[20, 19, 143],⟨areaIndex (3,4,9),true,(13323/31250)⟩⟩,
   .regular ⟨.polynomial 44,[15, 145, 143],⟨areaIndex (4,5,9),true,(317813/1000000)⟩⟩, .regular ⟨.polynomial 3,[181, 169, 179, 59, 141],⟨areaIndex (1,2,4),true,(101047/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[182, 10, 179, 60, 142],⟨areaIndex (1,2,5),true,(19849/200000)⟩⟩, .regular ⟨.polynomial 5,[0, 161, 172, 10, 37],⟨areaIndex (1,2,3),true,(5229/50000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(5229/50000)⟩, ⟨areaIndex (1,2,5),true,(19849/200000)⟩, ⟨areaIndex (1,2,4),true,(101047/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(317813/1000000)⟩, ⟨areaIndex (3,4,9),true,(13323/31250)⟩, ⟨areaIndex (3,4,7),true,(289111/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(14651/50000)⟩, ⟨areaIndex (2,3,8),true,(291391/1000000)⟩, ⟨areaIndex (1,4,9),true,(95307/200000)⟩,
   ⟨areaIndex (0,1,3),true,(340153/1000000)⟩, ⟨areaIndex (3,5,9),true,(694947/1000000)⟩, ⟨areaIndex (2,3,5),true,(696189/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 6,[0, 5, 170, 165, 141],⟨areaIndex (2,3,7),true,(52987/500000)⟩⟩, .regular ⟨.polynomial 7,[1, 11, 13, 163, 98],⟨areaIndex (1,3,9),true,(151847/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[167, 156, 9, 159, 99],⟨areaIndex (3,4,8),true,(101037/1000000)⟩⟩, .regular ⟨.polynomial 47,[26, 150, 25, 152, 31],⟨areaIndex (1,7,9),true,(167769/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[55, 151, 54, 153, 32],⟨areaIndex (2,7,9),true,(70679/500000)⟩⟩, .regular ⟨.polynomial 14,[10, 152, 25, 154, 33],⟨areaIndex (3,7,9),true,(499/2500)⟩⟩,
   .regular ⟨.polynomial 14,[11, 153, 26, 155, 27],⟨areaIndex (4,5,7),true,(69211/500000)⟩⟩, .regular ⟨.polynomial 49,[157, 7, 167, 179, 54, 177, 24],⟨areaIndex (2,4,7),true,(43659/250000)⟩⟩,
   .regular ⟨.polynomial 19,[162, 3, 40, 7, 18, 168, 21],⟨areaIndex (2,5,7),true,(121191/500000)⟩⟩, .regular ⟨.polynomial 50,[32, 163, 159, 21, 49, 166, 84],⟨areaIndex (1,4,8),true,(92079/500000)⟩⟩,
   .regular ⟨.polynomial 51,[2, 164, 160, 21, 170, 167, 85],⟨areaIndex (2,4,8),true,(172411/1000000)⟩⟩, .regular ⟨.polynomial 52,[195, 5, 184, 189, 52, 181, 17],⟨areaIndex (0,1,9),true,(7771/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(7771/62500)⟩, ⟨areaIndex (2,4,8),true,(172411/1000000)⟩, ⟨areaIndex (1,4,8),true,(92079/500000)⟩,
   ⟨areaIndex (2,5,7),true,(121191/500000)⟩, ⟨areaIndex (2,4,7),true,(43659/250000)⟩, ⟨areaIndex (4,5,7),true,(69211/500000)⟩,
   ⟨areaIndex (3,7,9),true,(499/2500)⟩, ⟨areaIndex (2,7,9),true,(70679/500000)⟩, ⟨areaIndex (1,7,9),true,(167769/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(101037/1000000)⟩, ⟨areaIndex (1,3,9),true,(151847/1000000)⟩, ⟨areaIndex (2,3,7),true,(52987/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 53,[24, 160, 166, 20, 51, 15, 146],⟨areaIndex (1,5,8),true,(57561/200000)⟩⟩, .regular ⟨.polynomial 54,[24, 161, 167, 49, 20, 16, 147],⟨areaIndex (2,5,8),true,(280259/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[13, 162, 174, 18, 21, 163, 149],⟨areaIndex (3,7,8),true,(3853/40000)⟩⟩, .regular ⟨.polynomial 56,[6, 163, 175, 18, 1, 164, 150],⟨areaIndex (5,7,8),true,(24571/250000)⟩⟩,
   .regular ⟨.polynomial 57,[200, 161, 189, 192, 4, 176, 32],⟨areaIndex (0,2,9),true,(26189/250000)⟩⟩, .regular ⟨.polynomial 21,[17, 167, 189, 177, 19, 2, 155],⟨areaIndex (1,7,8),true,(24331/250000)⟩⟩,
   .regular ⟨.polynomial 24,[188, 0, 3],⟨areaIndex (1,3,8),true,(286649/1000000)⟩⟩, .regular ⟨.polynomial 26,[116, 155, 29],⟨areaIndex (2,5,9),false,(706407/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[19, 180, 5],⟨areaIndex (2,3,8),true,(295299/1000000)⟩⟩, .regular ⟨.polynomial 28,[13, 16, 170],⟨areaIndex (2,4,9),true,(204497/500000)⟩⟩,
   .regular ⟨.polynomial 29,[19, 7, 172],⟨areaIndex (3,4,7),true,(145181/500000)⟩⟩, .regular ⟨.polynomial 31,[16, 172, 170],⟨areaIndex (4,5,9),true,(162211/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(162211/500000)⟩, ⟨areaIndex (3,4,7),true,(145181/500000)⟩, ⟨areaIndex (2,4,9),true,(204497/500000)⟩,
   ⟨areaIndex (2,3,8),true,(295299/1000000)⟩, ⟨areaIndex (2,5,9),false,(706407/1000000)⟩, ⟨areaIndex (1,3,8),true,(286649/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(24331/250000)⟩, ⟨areaIndex (0,2,9),true,(26189/250000)⟩, ⟨areaIndex (5,7,8),true,(24571/250000)⟩,
   ⟨areaIndex (3,7,8),true,(3853/40000)⟩, ⟨areaIndex (2,5,8),true,(280259/1000000)⟩, ⟨areaIndex (1,5,8),true,(57561/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 32,[8, 171, 169],⟨areaIndex (5,8,9),true,(71071/250000)⟩⟩, .regular ⟨.polynomial 58,[25],⟨areaIndex (1,2,5),true,(5229/50000)⟩⟩,
   .regular ⟨.polynomial 34,[37],⟨areaIndex (3,4,5),false,(303811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,5, false⟩,[168, 4, 50, 197, 167, 166],⟨areaIndex (1,5,7),false,(11937/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[169, 5, 51, 198, 28, 193],⟨areaIndex (2,3,7),true,(2653/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[167, 6, 21, 0, 124, 2],⟨areaIndex (4,5,7),false,(134109/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[127, 184, 16, 9, 195, 187],⟨areaIndex (3,4,8),true,(50719/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[128, 185, 17, 10, 193, 41],⟨areaIndex (3,8,9),true,(47159/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[47, 17, 192, 3, 216, 41, 50],⟨areaIndex (0,1,7),true,(1989/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[48, 18, 193, 4, 35, 205, 23],⟨areaIndex (1,4,7),true,(29413/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[49, 19, 194, 5, 8, 46, 21],⟨areaIndex (1,5,7),true,(259981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[50, 20, 195, 6, 171, 48],⟨areaIndex (3,7,9),false,(387761/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(387761/1000000)⟩, ⟨areaIndex (1,5,7),true,(259981/1000000)⟩, ⟨areaIndex (1,4,7),true,(29413/125000)⟩,
   ⟨areaIndex (0,1,7),true,(1989/12500)⟩, ⟨areaIndex (3,8,9),true,(47159/200000)⟩, ⟨areaIndex (3,4,8),true,(50719/500000)⟩,
   ⟨areaIndex (4,5,7),false,(134109/500000)⟩, ⟨areaIndex (2,3,7),true,(2653/25000)⟩, ⟨areaIndex (1,5,7),false,(11937/20000)⟩,
   ⟨areaIndex (3,4,5),false,(303811/1000000)⟩, ⟨areaIndex (1,2,5),true,(5229/50000)⟩, ⟨areaIndex (5,8,9),true,(71071/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[50, 181, 31, 196, 47, 190, 46],⟨areaIndex (3,5,7),true,(59081/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[170, 12, 5, 191, 46, 218, 25],⟨areaIndex (0,1,8),true,(7291/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[171, 13, 6, 192, 178, 36],⟨areaIndex (1,3,8),false,(258589/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,7, true⟩,[172, 14, 7, 193, 209, 11, 35],⟨areaIndex (1,7,8),false,(67709/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[173, 15, 8, 194, 137, 202],⟨areaIndex (2,3,8),false,(95793/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[174, 16, 9, 195, 177, 21],⟨areaIndex (2,8,9),false,(552711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[175, 17, 10, 196, 175],⟨areaIndex (3,8,9),false,(442381/1000000)⟩⟩, .regular ⟨.polynomial 36,[25, 27],⟨areaIndex (1,3,5),true,(351229/500000)⟩⟩,
   .regular ⟨.polynomial 37,[204, 28],⟨areaIndex (2,3,5),true,(349067/500000)⟩⟩, .regular ⟨.polynomial 0,[30, 190],⟨areaIndex (3,5,9),true,(27847/40000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 224, 216],⟨areaIndex (0,1,3),true,(2157/6250)⟩⟩, .regular ⟨.polynomial 39,[13, 43, 196],⟨areaIndex (1,4,9),true,(496073/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(496073/1000000)⟩, ⟨areaIndex (0,1,3),true,(2157/6250)⟩, ⟨areaIndex (3,5,9),true,(27847/40000)⟩,
   ⟨areaIndex (2,3,5),true,(349067/500000)⟩, ⟨areaIndex (1,3,5),true,(351229/500000)⟩, ⟨areaIndex (3,8,9),false,(442381/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(552711/1000000)⟩, ⟨areaIndex (2,3,8),false,(95793/200000)⟩, ⟨areaIndex (1,7,8),false,(67709/250000)⟩,
   ⟨areaIndex (1,3,8),false,(258589/500000)⟩, ⟨areaIndex (0,1,8),true,(7291/40000)⟩, ⟨areaIndex (3,5,7),true,(59081/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 40,[19, 208, 33],⟨areaIndex (2,3,8),true,(59089/200000)⟩⟩, .regular ⟨.polynomial 40,[8, 209, 34],⟨areaIndex (2,3,7),false,(7241/25000)⟩⟩,
   .regular ⟨.polynomial 42,[19, 35, 200],⟨areaIndex (3,4,7),true,(290763/1000000)⟩⟩, .regular ⟨.polynomial 43,[20, 19, 199],⟨areaIndex (3,4,9),true,(430233/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[236, 224, 234, 52, 196],⟨areaIndex (1,2,4),true,(51101/500000)⟩⟩, .regular ⟨.polynomial 5,[27, 215, 226, 8, 33],⟨areaIndex (1,2,3),true,(105679/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 3, 224, 219, 195],⟨areaIndex (2,3,7),true,(26631/250000)⟩⟩, .regular ⟨.polynomial 7,[1, 9, 11, 217, 152],⟨areaIndex (1,3,9),true,(153141/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[221, 210, 7, 213, 153],⟨areaIndex (3,4,8),true,(101453/1000000)⟩⟩, .regular ⟨.polynomial 47,[23, 204, 22, 206, 27],⟨areaIndex (1,7,9),true,(171731/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[50, 205, 49, 207, 28],⟨areaIndex (2,7,9),true,(144593/1000000)⟩⟩, .regular ⟨.polynomial 14,[8, 206, 22, 208, 29],⟨areaIndex (3,7,9),true,(203243/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(203243/1000000)⟩, ⟨areaIndex (2,7,9),true,(144593/1000000)⟩, ⟨areaIndex (1,7,9),true,(171731/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(101453/1000000)⟩, ⟨areaIndex (1,3,9),true,(153141/1000000)⟩, ⟨areaIndex (2,3,7),true,(26631/250000)⟩,
   ⟨areaIndex (1,2,3),true,(105679/1000000)⟩, ⟨areaIndex (1,2,4),true,(51101/500000)⟩, ⟨areaIndex (3,4,9),true,(430233/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(290763/1000000)⟩, ⟨areaIndex (2,3,7),false,(7241/25000)⟩, ⟨areaIndex (2,3,8),true,(59089/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 14,[9, 207, 23, 209, 24],⟨areaIndex (4,5,7),true,(28117/200000)⟩⟩, .regular ⟨.polynomial 49,[211, 7, 221, 233, 50, 231, 22],⟨areaIndex (2,4,7),true,(8801/50000)⟩⟩,
   .regular ⟨.polynomial 19,[216, 3, 37, 7, 16, 222, 19],⟨areaIndex (2,5,7),true,(122603/500000)⟩⟩, .regular ⟨.polynomial 50,[29, 217, 213, 19, 45, 220, 138],⟨areaIndex (1,4,8),true,(185159/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[2, 218, 214, 19, 224, 221, 139],⟨areaIndex (2,4,8),true,(173007/1000000)⟩⟩, .regular ⟨.polynomial 52,[249, 5, 238, 243, 48, 235, 15],⟨areaIndex (0,1,9),true,(32189/250000)⟩⟩,
   .regular ⟨.polynomial 53,[22, 214, 220, 18, 47, 42, 200],⟨areaIndex (1,5,8),true,(18413/62500)⟩⟩, .regular ⟨.polynomial 54,[22, 215, 221, 45, 18, 43, 201],⟨areaIndex (2,5,8),true,(35809/125000)⟩⟩,
   .regular ⟨.polynomial 55,[13, 216, 228, 16, 19, 217, 203],⟨areaIndex (3,7,8),true,(97319/1000000)⟩⟩, .regular ⟨.polynomial 56,[6, 217, 229, 45, 1, 218, 204],⟨areaIndex (5,7,8),true,(50057/500000)⟩⟩,
   .regular ⟨.polynomial 57,[254, 215, 243, 246, 4, 230, 30],⟨areaIndex (0,2,9),true,(108081/1000000)⟩⟩, .regular ⟨.polynomial 21,[17, 221, 243, 231, 18, 2, 209],⟨areaIndex (1,7,8),true,(48843/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(48843/500000)⟩, ⟨areaIndex (0,2,9),true,(108081/1000000)⟩, ⟨areaIndex (5,7,8),true,(50057/500000)⟩,
   ⟨areaIndex (3,7,8),true,(97319/1000000)⟩, ⟨areaIndex (2,5,8),true,(35809/125000)⟩, ⟨areaIndex (1,5,8),true,(18413/62500)⟩,
   ⟨areaIndex (0,1,9),true,(32189/250000)⟩, ⟨areaIndex (2,4,8),true,(173007/1000000)⟩, ⟨areaIndex (1,4,8),true,(185159/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(122603/500000)⟩, ⟨areaIndex (2,4,7),true,(8801/50000)⟩, ⟨areaIndex (4,5,7),true,(28117/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 24,[242, 0, 3],⟨areaIndex (1,3,8),true,(57601/200000)⟩⟩, .regular ⟨.polynomial 26,[170, 209, 27],⟨areaIndex (2,5,9),false,(705179/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[19, 234, 5],⟨areaIndex (2,3,8),true,(296843/1000000)⟩⟩, .regular ⟨.polynomial 28,[13, 16, 224],⟨areaIndex (2,4,9),true,(413613/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[19, 7, 226],⟨areaIndex (3,4,7),true,(72943/250000)⟩⟩, .regular ⟨.polynomial 31,[16, 226, 224],⟨areaIndex (4,5,9),true,(65317/200000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 225, 223],⟨areaIndex (5,8,9),true,(143057/500000)⟩⟩, .regular ⟨.polynomial 58,[25],⟨areaIndex (1,2,5),true,(105679/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[35],⟨areaIndex (3,4,5),false,(150933/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,5, false⟩,[222, 4, 47, 251, 221, 220],⟨areaIndex (1,5,7),false,(595289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[223, 5, 48, 252, 28, 247],⟨areaIndex (2,3,7),true,(26661/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[221, 6, 21, 0, 178, 2],⟨areaIndex (4,5,7),false,(66909/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(66909/250000)⟩, ⟨areaIndex (2,3,7),true,(26661/250000)⟩, ⟨areaIndex (1,5,7),false,(595289/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(150933/500000)⟩, ⟨areaIndex (1,2,5),true,(105679/1000000)⟩, ⟨areaIndex (5,8,9),true,(143057/500000)⟩,
   ⟨areaIndex (4,5,9),true,(65317/200000)⟩, ⟨areaIndex (3,4,7),true,(72943/250000)⟩, ⟨areaIndex (2,4,9),true,(413613/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(296843/1000000)⟩, ⟨areaIndex (2,5,9),false,(705179/1000000)⟩, ⟨areaIndex (1,3,8),true,(57601/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[181, 238, 16, 9, 181],⟨areaIndex (2,5,8),false,(517157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[182, 239, 17, 10, 250, 242],⟨areaIndex (3,4,8),true,(25399/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[183, 240, 18, 11, 248, 40],⟨areaIndex (3,8,9),true,(11869/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[46, 18, 247, 4, 271, 40, 49],⟨areaIndex (0,1,7),true,(161831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[47, 19, 248, 5, 35, 260, 24],⟨areaIndex (1,4,7),true,(47379/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[48, 20, 249, 6, 9, 45, 22],⟨areaIndex (1,5,7),true,(13181/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[49, 21, 250, 7, 226, 47],⟨areaIndex (3,7,9),false,(193397/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[49, 236, 32, 251, 46, 245, 45],⟨areaIndex (3,5,7),true,(296311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[225, 13, 5, 246, 45, 273, 26],⟨areaIndex (0,1,8),true,(92531/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[226, 14, 6, 247, 233, 37],⟨areaIndex (1,3,8),false,(25741/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,7, true⟩,[227, 15, 7, 248, 264, 12, 36],⟨areaIndex (1,7,8),false,(268007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[228, 16, 8, 249, 192, 257],⟨areaIndex (2,3,8),false,(23847/50000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(23847/50000)⟩, ⟨areaIndex (1,7,8),false,(268007/1000000)⟩, ⟨areaIndex (1,3,8),false,(25741/50000)⟩,
   ⟨areaIndex (0,1,8),true,(92531/500000)⟩, ⟨areaIndex (3,5,7),true,(296311/1000000)⟩, ⟨areaIndex (3,7,9),false,(193397/500000)⟩,
   ⟨areaIndex (1,5,7),true,(13181/50000)⟩, ⟨areaIndex (1,4,7),true,(47379/200000)⟩, ⟨areaIndex (0,1,7),true,(161831/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(11869/50000)⟩, ⟨areaIndex (3,4,8),true,(25399/250000)⟩, ⟨areaIndex (2,5,8),false,(517157/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[229, 17, 9, 250, 232, 22],⟨areaIndex (2,8,9),false,(275789/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[230, 18, 10, 251, 230],⟨areaIndex (3,8,9),false,(440551/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[26, 28],⟨areaIndex (1,3,5),true,(14093/20000)⟩⟩, .regular ⟨.polynomial 37,[259, 29],⟨areaIndex (2,3,5),true,(174991/250000)⟩⟩,
   .regular ⟨.polynomial 0,[31, 245],⟨areaIndex (3,5,9),true,(697169/1000000)⟩⟩, .regular ⟨.polynomial 38,[13, 279, 271],⟨areaIndex (0,1,3),true,(347831/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 44, 251],⟨areaIndex (1,4,9),true,(250813/500000)⟩⟩, .regular ⟨.polynomial 40,[20, 263, 34],⟨areaIndex (2,3,8),true,(296963/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 264, 35],⟨areaIndex (2,3,7),false,(286621/1000000)⟩⟩, .regular ⟨.polynomial 42,[19, 36, 255],⟨areaIndex (3,4,7),true,(58383/200000)⟩⟩,
   .regular ⟨.polynomial 43,[20, 19, 254],⟨areaIndex (3,4,9),true,(53997/125000)⟩⟩, .regular ⟨.polynomial 3,[291, 279, 289, 53, 251],⟨areaIndex (1,2,4),true,(51179/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(51179/500000)⟩, ⟨areaIndex (3,4,9),true,(53997/125000)⟩, ⟨areaIndex (3,4,7),true,(58383/200000)⟩,
   ⟨areaIndex (2,3,7),false,(286621/1000000)⟩, ⟨areaIndex (2,3,8),true,(296963/1000000)⟩, ⟨areaIndex (1,4,9),true,(250813/500000)⟩,
   ⟨areaIndex (0,1,3),true,(347831/1000000)⟩, ⟨areaIndex (3,5,9),true,(697169/1000000)⟩, ⟨areaIndex (2,3,5),true,(174991/250000)⟩,
   ⟨areaIndex (1,3,5),true,(14093/20000)⟩, ⟨areaIndex (3,8,9),false,(440551/1000000)⟩, ⟨areaIndex (2,8,9),false,(275789/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 5,[28, 270, 281, 8, 34],⟨areaIndex (1,2,3),true,(106249/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 3, 279, 274, 250],⟨areaIndex (2,3,7),true,(106847/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 9, 11, 272, 207],⟨areaIndex (1,3,9),true,(481/3125)⟩⟩, .regular ⟨.polynomial 9,[276, 265, 7, 268, 208],⟨areaIndex (3,4,8),true,(101609/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[23, 259, 22, 261, 28],⟨areaIndex (1,7,9),true,(86961/500000)⟩⟩, .regular ⟨.polynomial 48,[51, 260, 50, 262, 29],⟨areaIndex (2,7,9),true,(14637/100000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 261, 22, 263, 30],⟨areaIndex (3,7,9),true,(511/2500)⟩⟩, .regular ⟨.polynomial 14,[9, 262, 23, 264, 24],⟨areaIndex (4,5,7),true,(141431/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[266, 7, 276, 288, 51, 286, 22],⟨areaIndex (2,4,7),true,(44259/250000)⟩⟩, .regular ⟨.polynomial 19,[271, 3, 38, 7, 16, 277, 19],⟨areaIndex (2,5,7),true,(247461/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[29, 272, 268, 19, 46, 275, 193],⟨areaIndex (1,4,8),true,(1859/10000)⟩⟩, .regular ⟨.polynomial 51,[2, 273, 269, 19, 279, 276, 194],⟨areaIndex (2,4,8),true,(43379/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(43379/250000)⟩, ⟨areaIndex (1,4,8),true,(1859/10000)⟩, ⟨areaIndex (2,5,7),true,(247461/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(44259/250000)⟩, ⟨areaIndex (4,5,7),true,(141431/1000000)⟩, ⟨areaIndex (3,7,9),true,(511/2500)⟩,
   ⟨areaIndex (2,7,9),true,(14637/100000)⟩, ⟨areaIndex (1,7,9),true,(86961/500000)⟩, ⟨areaIndex (3,4,8),true,(101609/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(481/3125)⟩, ⟨areaIndex (2,3,7),true,(106847/1000000)⟩, ⟨areaIndex (1,2,3),true,(106249/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 52,[304, 5, 293, 298, 49, 290, 15],⟨areaIndex (0,1,9),true,(65783/500000)⟩⟩, .regular ⟨.polynomial 53,[22, 269, 275, 18, 48, 43, 255],⟨areaIndex (1,5,8),true,(148589/500000)⟩⟩,
   .regular ⟨.polynomial 54,[22, 270, 276, 46, 18, 44, 256],⟨areaIndex (2,5,8),true,(288971/1000000)⟩⟩, .regular ⟨.polynomial 55,[13, 271, 283, 16, 19, 272, 258],⟨areaIndex (3,7,8),true,(48869/500000)⟩⟩,
   .regular ⟨.polynomial 56,[6, 272, 284, 46, 1, 273, 259],⟨areaIndex (5,7,8),true,(100923/1000000)⟩⟩, .regular ⟨.polynomial 57,[309, 270, 298, 301, 4, 285, 30],⟨areaIndex (0,2,9),true,(110197/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[17, 276, 298, 286, 18, 2, 264],⟨areaIndex (1,7,8),true,(48907/500000)⟩⟩, .regular ⟨.polynomial 59,[27, 272, 281, 13, 23, 274, 42],⟨areaIndex (3,7,9),true,(102799/500000)⟩⟩,
   .regular ⟨.polynomial 26,[225, 264, 27],⟨areaIndex (2,5,9),false,(140837/200000)⟩⟩, .regular ⟨.polynomial 27,[19, 289, 5],⟨areaIndex (2,3,8),true,(59517/200000)⟩⟩,
   .regular ⟨.polynomial 28,[13, 16, 279],⟨areaIndex (2,4,9),true,(208203/500000)⟩⟩, .regular ⟨.polynomial 60,[291, 17, 276],⟨areaIndex (2,8,9),true,(33237/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(33237/100000)⟩, ⟨areaIndex (2,4,9),true,(208203/500000)⟩, ⟨areaIndex (2,3,8),true,(59517/200000)⟩,
   ⟨areaIndex (2,5,9),false,(140837/200000)⟩, ⟨areaIndex (3,7,9),true,(102799/500000)⟩, ⟨areaIndex (1,7,8),true,(48907/500000)⟩,
   ⟨areaIndex (0,2,9),true,(110197/1000000)⟩, ⟨areaIndex (5,7,8),true,(100923/1000000)⟩, ⟨areaIndex (3,7,8),true,(48869/500000)⟩,
   ⟨areaIndex (2,5,8),true,(288971/1000000)⟩, ⟨areaIndex (1,5,8),true,(148589/500000)⟩, ⟨areaIndex (0,1,9),true,(65783/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 29,[20, 8, 282],⟨areaIndex (3,4,7),true,(292347/1000000)⟩⟩, .regular ⟨.polynomial 31,[17, 282, 280],⟨areaIndex (4,5,9),true,(327431/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 281, 279],⟨areaIndex (5,8,9),true,(286923/1000000)⟩⟩, .regular ⟨.polynomial 58,[26],⟨areaIndex (1,2,5),true,(106249/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[36],⟨areaIndex (3,4,5),false,(75009/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,5, false⟩,[278, 4, 48, 307, 277, 276],⟨areaIndex (1,5,7),false,(148663/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[279, 5, 49, 308, 29, 303],⟨areaIndex (2,3,7),true,(53449/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[277, 6, 22, 0, 234, 2],⟨areaIndex (4,5,7),false,(267169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[237, 294, 17, 10, 237],⟨areaIndex (2,5,8),false,(103283/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[238, 295, 18, 11, 306, 298],⟨areaIndex (3,4,8),true,(12709/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[239, 296, 19, 12, 304, 41],⟨areaIndex (3,8,9),true,(9531/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[47, 19, 303, 4, 327, 41, 50],⟨areaIndex (0,1,7),true,(40831/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(40831/250000)⟩, ⟨areaIndex (3,8,9),true,(9531/40000)⟩, ⟨areaIndex (3,4,8),true,(12709/125000)⟩,
   ⟨areaIndex (2,5,8),false,(103283/200000)⟩, ⟨areaIndex (4,5,7),false,(267169/1000000)⟩, ⟨areaIndex (2,3,7),true,(53449/500000)⟩,
   ⟨areaIndex (1,5,7),false,(148663/250000)⟩, ⟨areaIndex (3,4,5),false,(75009/250000)⟩, ⟨areaIndex (1,2,5),true,(106249/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(286923/1000000)⟩, ⟨areaIndex (4,5,9),true,(327431/1000000)⟩, ⟨areaIndex (3,4,7),true,(292347/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[48, 20, 304, 5, 36, 316, 25],⟨areaIndex (1,4,7),true,(29721/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[49, 21, 305, 6, 9, 46, 23],⟨areaIndex (1,5,7),true,(132863/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[50, 22, 306, 7, 282, 48],⟨areaIndex (3,7,9),false,(3859/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[50, 292, 33, 307, 47, 301, 46],⟨areaIndex (3,5,7),true,(59441/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[281, 13, 5, 302, 46, 329, 27],⟨areaIndex (0,1,8),true,(186579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[282, 14, 6, 303, 289, 38],⟨areaIndex (1,3,8),false,(102751/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,7, true⟩,[283, 15, 7, 304, 320, 12, 37],⟨areaIndex (1,7,8),false,(266737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[284, 16, 8, 305, 248, 313],⟨areaIndex (2,3,8),false,(95209/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[285, 17, 9, 306, 288, 23],⟨areaIndex (2,8,9),false,(550837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[286, 18, 10, 307, 286],⟨areaIndex (3,8,9),false,(219871/500000)⟩⟩,
   .regular ⟨.polynomial 36,[27, 29],⟨areaIndex (1,3,5),true,(705587/1000000)⟩⟩, .regular ⟨.polynomial 37,[315, 30],⟨areaIndex (2,3,5),true,(700773/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(700773/1000000)⟩, ⟨areaIndex (1,3,5),true,(705587/1000000)⟩, ⟨areaIndex (3,8,9),false,(219871/500000)⟩,
   ⟨areaIndex (2,8,9),false,(550837/1000000)⟩, ⟨areaIndex (2,3,8),false,(95209/200000)⟩, ⟨areaIndex (1,7,8),false,(266737/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(102751/200000)⟩, ⟨areaIndex (0,1,8),true,(186579/1000000)⟩, ⟨areaIndex (3,5,7),true,(59441/200000)⟩,
   ⟨areaIndex (3,7,9),false,(3859/10000)⟩, ⟨areaIndex (1,5,7),true,(132863/500000)⟩, ⟨areaIndex (1,4,7),true,(29721/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 0,[32, 301],⟨areaIndex (3,5,9),true,(174397/250000)⟩⟩, .regular ⟨.polynomial 38,[13, 335, 327],⟨areaIndex (0,1,3),true,(87331/250000)⟩⟩,
   .regular ⟨.polynomial 40,[19, 318, 34],⟨areaIndex (2,3,8),true,(74409/250000)⟩⟩, .regular ⟨.polynomial 40,[7, 319, 35],⟨areaIndex (2,3,7),false,(285307/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 36, 310],⟨areaIndex (3,4,7),true,(29241/100000)⟩⟩, .regular ⟨.polynomial 43,[19, 18, 309],⟨areaIndex (3,4,9),true,(432947/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[346, 334, 344, 53, 306],⟨areaIndex (1,2,4),true,(102439/1000000)⟩⟩, .regular ⟨.polynomial 5,[27, 325, 336, 7, 34],⟨areaIndex (1,2,3),true,(106581/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 3, 334, 329, 305],⟨areaIndex (2,3,7),true,(53507/500000)⟩⟩, .regular ⟨.polynomial 7,[1, 8, 10, 327, 262],⟨areaIndex (1,3,9),true,(154321/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[331, 320, 7, 323, 263],⟨areaIndex (3,4,8),true,(50839/500000)⟩⟩, .regular ⟨.polynomial 10,[8, 10, 329, 321, 264],⟨areaIndex (3,8,9),true,(59613/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(59613/250000)⟩, ⟨areaIndex (3,4,8),true,(50839/500000)⟩, ⟨areaIndex (1,3,9),true,(154321/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(53507/500000)⟩, ⟨areaIndex (1,2,3),true,(106581/1000000)⟩, ⟨areaIndex (1,2,4),true,(102439/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(432947/1000000)⟩, ⟨areaIndex (3,4,7),true,(29241/100000)⟩, ⟨areaIndex (2,3,7),false,(285307/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(74409/250000)⟩, ⟨areaIndex (0,1,3),true,(87331/250000)⟩, ⟨areaIndex (3,5,9),true,(174397/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 47,[23, 315, 22, 317, 28],⟨areaIndex (1,7,9),true,(175263/1000000)⟩⟩, .regular ⟨.polynomial 48,[52, 316, 51, 318, 29],⟨areaIndex (2,7,9),true,(36941/250000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 317, 22, 319, 23],⟨areaIndex (4,5,7),true,(71047/500000)⟩⟩, .regular ⟨.polynomial 49,[321, 7, 331, 343, 51, 341, 21],⟨areaIndex (2,4,7),true,(44389/250000)⟩⟩,
   .regular ⟨.polynomial 19,[326, 2, 37, 7, 15, 332, 18],⟨areaIndex (2,5,7),true,(124303/500000)⟩⟩, .regular ⟨.polynomial 50,[28, 327, 323, 18, 46, 330, 248],⟨areaIndex (1,4,8),true,(186247/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[2, 328, 324, 18, 334, 331, 249],⟨areaIndex (2,4,8),true,(86877/500000)⟩⟩, .regular ⟨.polynomial 52,[359, 47, 348, 353, 49, 345, 15],⟨areaIndex (0,1,9),true,(33313/250000)⟩⟩,
   .regular ⟨.polynomial 54,[20, 324, 330, 45, 17, 42, 310],⟨areaIndex (2,5,8),true,(290133/1000000)⟩⟩, .regular ⟨.polynomial 55,[12, 325, 337, 15, 18, 326, 312],⟨areaIndex (3,7,8),true,(1959/20000)⟩⟩,
   .regular ⟨.polynomial 56,[5, 326, 338, 44, 1, 327, 313],⟨areaIndex (5,7,8),true,(25323/250000)⟩⟩, .regular ⟨.polynomial 57,[363, 324, 352, 355, 3, 339, 28],⟨areaIndex (0,2,9),true,(111309/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(111309/1000000)⟩, ⟨areaIndex (5,7,8),true,(25323/250000)⟩, ⟨areaIndex (3,7,8),true,(1959/20000)⟩,
   ⟨areaIndex (2,5,8),true,(290133/1000000)⟩, ⟨areaIndex (0,1,9),true,(33313/250000)⟩, ⟨areaIndex (2,4,8),true,(86877/500000)⟩,
   ⟨areaIndex (1,4,8),true,(186247/1000000)⟩, ⟨areaIndex (2,5,7),true,(124303/500000)⟩, ⟨areaIndex (2,4,7),true,(44389/250000)⟩,
   ⟨areaIndex (4,5,7),true,(71047/500000)⟩, ⟨areaIndex (2,7,9),true,(36941/250000)⟩, ⟨areaIndex (1,7,9),true,(175263/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 21,[16, 330, 352, 340, 17, 2, 318],⟨areaIndex (1,7,8),true,(24471/250000)⟩⟩, .regular ⟨.polynomial 59,[25, 326, 335, 11, 22, 328, 40],⟨areaIndex (3,7,9),true,(206411/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[279, 318, 25],⟨areaIndex (2,5,9),false,(351883/500000)⟩⟩, .regular ⟨.polynomial 27,[18, 343, 5],⟨areaIndex (2,3,8),true,(74491/250000)⟩⟩,
   .regular ⟨.polynomial 61,[32, 52, 16],⟨areaIndex (2,3,9),true,(94777/1000000)⟩⟩, .regular ⟨.polynomial 28,[13, 15, 334],⟨areaIndex (2,4,9),true,(5229/12500)⟩⟩,
   .regular ⟨.polynomial 60,[346, 16, 331],⟨areaIndex (2,8,9),true,(83441/250000)⟩⟩, .regular ⟨.polynomial 29,[20, 9, 337],⟨areaIndex (3,4,7),true,(73157/250000)⟩⟩,
   .regular ⟨.polynomial 31,[17, 337, 335],⟨areaIndex (4,5,9),true,(164047/500000)⟩⟩, .regular ⟨.polynomial 32,[10, 336, 334],⟨areaIndex (5,8,9),true,(71823/250000)⟩⟩,
   .regular ⟨.polynomial 58,[26],⟨areaIndex (1,2,5),true,(106581/1000000)⟩⟩, .regular ⟨.polynomial 34,[35],⟨areaIndex (3,4,5),false,(299227/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(299227/1000000)⟩, ⟨areaIndex (1,2,5),true,(106581/1000000)⟩, ⟨areaIndex (5,8,9),true,(71823/250000)⟩,
   ⟨areaIndex (4,5,9),true,(164047/500000)⟩, ⟨areaIndex (3,4,7),true,(73157/250000)⟩, ⟨areaIndex (2,8,9),true,(83441/250000)⟩,
   ⟨areaIndex (2,4,9),true,(5229/12500)⟩, ⟨areaIndex (2,3,9),true,(94777/1000000)⟩, ⟨areaIndex (2,3,8),true,(74491/250000)⟩,
   ⟨areaIndex (2,5,9),false,(351883/500000)⟩, ⟨areaIndex (3,7,9),true,(206411/1000000)⟩, ⟨areaIndex (1,7,8),true,(24471/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,1,5, false⟩,[333, 4, 47, 362, 332, 331],⟨areaIndex (1,5,7),false,(594341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[334, 5, 48, 363, 29, 358],⟨areaIndex (2,3,7),true,(669/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[332, 6, 22, 0, 289, 2],⟨areaIndex (4,5,7),false,(5339/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[292, 349, 18, 11, 292],⟨areaIndex (2,5,8),false,(129009/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[293, 350, 19, 12, 361, 353],⟨areaIndex (3,4,8),true,(101711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[294, 351, 20, 13, 12, 40],⟨areaIndex (3,8,9),true,(119443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[46, 20, 358, 4, 382, 40, 49],⟨areaIndex (0,1,7),true,(41029/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[47, 21, 359, 5, 36, 371, 25],⟨areaIndex (1,4,7),true,(59543/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[48, 22, 360, 6, 336, 46],⟨areaIndex (3,7,9),false,(192749/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[48, 346, 31, 361, 45, 355, 44],⟨areaIndex (3,5,7),true,(297687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[335, 12, 4, 356, 44, 383, 26],⟨areaIndex (0,1,8),true,(11713/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[336, 13, 5, 357, 343, 37],⟨areaIndex (1,3,8),false,(513263/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(513263/1000000)⟩, ⟨areaIndex (0,1,8),true,(11713/62500)⟩, ⟨areaIndex (3,5,7),true,(297687/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(192749/500000)⟩, ⟨areaIndex (1,4,7),true,(59543/250000)⟩, ⟨areaIndex (0,1,7),true,(41029/250000)⟩,
   ⟨areaIndex (3,8,9),true,(119443/500000)⟩, ⟨areaIndex (3,4,8),true,(101711/1000000)⟩, ⟨areaIndex (2,5,8),false,(129009/250000)⟩,
   ⟨areaIndex (4,5,7),false,(5339/20000)⟩, ⟨areaIndex (2,3,7),true,(669/6250)⟩, ⟨areaIndex (1,5,7),false,(594341/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,1,7, true⟩,[337, 14, 6, 358, 374, 11, 35],⟨areaIndex (1,7,8),false,(266109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[338, 15, 7, 359, 302, 20],⟨areaIndex (2,3,8),false,(95087/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[339, 16, 8, 360, 342, 23],⟨areaIndex (2,8,9),false,(275259/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[340, 17, 9, 361, 340],⟨areaIndex (3,8,9),false,(439373/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[27, 29],⟨areaIndex (1,3,5),true,(353013/500000)⟩⟩, .regular ⟨.polynomial 37,[369, 30],⟨areaIndex (2,3,5),true,(350571/500000)⟩⟩,
   .regular ⟨.polynomial 0,[32, 355],⟨areaIndex (3,5,9),true,(3489/5000)⟩⟩, .regular ⟨.polynomial 38,[12, 389, 381],⟨areaIndex (0,1,3),true,(87529/250000)⟩⟩,
   .regular ⟨.polynomial 40,[18, 372, 34],⟨areaIndex (2,3,8),true,(29799/100000)⟩⟩, .regular ⟨.polynomial 40,[7, 373, 35],⟨areaIndex (2,3,7),false,(56897/200000)⟩⟩,
   .regular ⟨.polynomial 42,[17, 36, 364],⟨areaIndex (3,4,7),true,(292661/1000000)⟩⟩, .regular ⟨.polynomial 43,[18, 17, 363],⟨areaIndex (3,4,9),true,(433597/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(433597/1000000)⟩, ⟨areaIndex (3,4,7),true,(292661/1000000)⟩, ⟨areaIndex (2,3,7),false,(56897/200000)⟩,
   ⟨areaIndex (2,3,8),true,(29799/100000)⟩, ⟨areaIndex (0,1,3),true,(87529/250000)⟩, ⟨areaIndex (3,5,9),true,(3489/5000)⟩,
   ⟨areaIndex (2,3,5),true,(350571/500000)⟩, ⟨areaIndex (1,3,5),true,(353013/500000)⟩, ⟨areaIndex (3,8,9),false,(439373/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(275259/500000)⟩, ⟨areaIndex (2,3,8),false,(95087/200000)⟩, ⟨areaIndex (1,7,8),false,(266109/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 3,[400, 388, 398, 52, 360],⟨areaIndex (1,2,4),true,(51243/500000)⟩⟩, .regular ⟨.polynomial 5,[26, 32, 390, 7, 34],⟨areaIndex (1,2,3),true,(53503/500000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 3, 388, 383, 359],⟨areaIndex (2,3,7),true,(107183/1000000)⟩⟩, .regular ⟨.polynomial 7,[1, 8, 10, 34, 316],⟨areaIndex (1,3,9),true,(156101/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[385, 374, 7, 377, 317],⟨areaIndex (3,4,8),true,(50857/500000)⟩⟩, .regular ⟨.polynomial 10,[8, 10, 36, 375, 318],⟨areaIndex (3,8,9),true,(3734/15625)⟩⟩,
   .regular ⟨.polynomial 48,[50, 369, 49, 371, 27],⟨areaIndex (2,7,9),true,(74233/500000)⟩⟩, .regular ⟨.polynomial 14,[8, 370, 21, 372, 22],⟨areaIndex (4,5,7),true,(142419/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[374, 6, 384, 396, 49, 394, 20],⟨areaIndex (2,4,7),true,(88923/500000)⟩⟩, .regular ⟨.polynomial 19,[379, 2, 35, 6, 14, 385, 17],⟨areaIndex (2,5,7),true,(31151/125000)⟩⟩,
   .regular ⟨.polynomial 50,[26, 380, 376, 17, 45, 383, 301],⟨areaIndex (1,4,8),true,(18641/100000)⟩⟩, .regular ⟨.polynomial 51,[2, 381, 377, 17, 387, 384, 302],⟨areaIndex (2,4,8),true,(10867/62500)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(10867/62500)⟩, ⟨areaIndex (1,4,8),true,(18641/100000)⟩, ⟨areaIndex (2,5,7),true,(31151/125000)⟩,
   ⟨areaIndex (2,4,7),true,(88923/500000)⟩, ⟨areaIndex (4,5,7),true,(142419/1000000)⟩, ⟨areaIndex (2,7,9),true,(74233/500000)⟩,
   ⟨areaIndex (3,8,9),true,(3734/15625)⟩, ⟨areaIndex (3,4,8),true,(50857/500000)⟩, ⟨areaIndex (1,3,9),true,(156101/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(107183/1000000)⟩, ⟨areaIndex (1,2,3),true,(53503/500000)⟩, ⟨areaIndex (1,2,4),true,(51243/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 52,[412, 46, 401, 406, 48, 398, 14],⟨areaIndex (0,1,9),true,(134267/1000000)⟩⟩, .regular ⟨.polynomial 54,[19, 377, 383, 43, 16, 40, 363],⟨areaIndex (2,5,8),true,(290891/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[11, 378, 390, 14, 17, 379, 365],⟨areaIndex (3,7,8),true,(98087/1000000)⟩⟩, .regular ⟨.polynomial 56,[5, 379, 391, 42, 1, 380, 366],⟨areaIndex (5,7,8),true,(12691/125000)⟩⟩,
   .regular ⟨.polynomial 57,[416, 377, 405, 408, 3, 392, 27],⟨areaIndex (0,2,9),true,(111927/1000000)⟩⟩, .regular ⟨.polynomial 21,[15, 383, 405, 393, 16, 2, 371],⟨areaIndex (1,7,8),true,(97951/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[24, 379, 388, 11, 21, 381, 38],⟨areaIndex (3,7,9),true,(10341/50000)⟩⟩, .regular ⟨.polynomial 26,[332, 371, 24],⟨areaIndex (2,5,9),false,(351777/500000)⟩⟩,
   .regular ⟨.polynomial 27,[17, 396, 5],⟨areaIndex (2,3,8),true,(29827/100000)⟩⟩, .regular ⟨.polynomial 61,[31, 50, 15],⟨areaIndex (2,3,9),true,(19461/200000)⟩⟩,
   .regular ⟨.polynomial 28,[13, 15, 387],⟨areaIndex (2,4,9),true,(26207/62500)⟩⟩, .regular ⟨.polynomial 60,[399, 16, 384],⟨areaIndex (2,8,9),true,(167233/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(167233/500000)⟩, ⟨areaIndex (2,4,9),true,(26207/62500)⟩, ⟨areaIndex (2,3,9),true,(19461/200000)⟩,
   ⟨areaIndex (2,3,8),true,(29827/100000)⟩, ⟨areaIndex (2,5,9),false,(351777/500000)⟩, ⟨areaIndex (3,7,9),true,(10341/50000)⟩,
   ⟨areaIndex (1,7,8),true,(97951/1000000)⟩, ⟨areaIndex (0,2,9),true,(111927/1000000)⟩, ⟨areaIndex (5,7,8),true,(12691/125000)⟩,
   ⟨areaIndex (3,7,8),true,(98087/1000000)⟩, ⟨areaIndex (2,5,8),true,(290891/1000000)⟩, ⟨areaIndex (0,1,9),true,(134267/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 29,[19, 9, 390],⟨areaIndex (3,4,7),true,(292801/1000000)⟩⟩, .regular ⟨.polynomial 62,[374, 6, 388],⟨areaIndex (3,5,7),false,(103969/200000)⟩⟩,
   .regular ⟨.polynomial 31,[18, 391, 389],⟨areaIndex (4,5,9),true,(328419/1000000)⟩⟩, .regular ⟨.polynomial 32,[11, 390, 388],⟨areaIndex (5,8,9),true,(35941/125000)⟩⟩,
   .regular ⟨.polynomial 58,[26],⟨areaIndex (1,2,5),true,(53503/500000)⟩⟩, .regular ⟨.polynomial 34,[35],⟨areaIndex (3,4,5),false,(149429/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[387, 5, 46, 416, 28, 411],⟨areaIndex (2,3,7),true,(67/625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[385, 6, 22, 0, 342, 1],⟨areaIndex (4,5,7),false,(4169/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[345, 402, 18, 11, 413, 405],⟨areaIndex (3,4,8),true,(101743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[346, 403, 19, 12, 11, 38],⟨areaIndex (3,8,9),true,(239451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[44, 19, 410, 3, 434, 38, 47],⟨areaIndex (0,1,7),true,(164581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[45, 20, 411, 4, 34, 423, 24],⟨areaIndex (1,4,7),true,(119219/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(119219/500000)⟩, ⟨areaIndex (0,1,7),true,(164581/1000000)⟩, ⟨areaIndex (3,8,9),true,(239451/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(101743/1000000)⟩, ⟨areaIndex (4,5,7),false,(4169/15625)⟩, ⟨areaIndex (2,3,7),true,(67/625)⟩,
   ⟨areaIndex (3,4,5),false,(149429/500000)⟩, ⟨areaIndex (1,2,5),true,(53503/500000)⟩, ⟨areaIndex (5,8,9),true,(35941/125000)⟩,
   ⟨areaIndex (4,5,9),true,(328419/1000000)⟩, ⟨areaIndex (3,5,7),false,(103969/200000)⟩, ⟨areaIndex (3,4,7),true,(292801/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[46, 21, 412, 5, 388, 44],⟨areaIndex (3,7,9),false,(48157/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[46, 398, 30, 413, 43, 407, 42],⟨areaIndex (3,5,7),true,(18619/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[387, 10, 4, 408, 42, 435, 25],⟨areaIndex (0,1,8),true,(1503/8000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[388, 11, 5, 409, 395, 35],⟨areaIndex (1,3,8),false,(64097/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[389, 12, 6, 410, 353, 18],⟨areaIndex (2,3,8),false,(474887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[390, 13, 7, 411, 393, 21],⟨areaIndex (2,8,9),false,(68793/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[391, 14, 8, 412, 391],⟨areaIndex (3,8,9),false,(439137/1000000)⟩⟩, .regular ⟨.polynomial 36,[25, 27],⟨areaIndex (1,3,5),true,(706329/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[420, 28],⟨areaIndex (2,3,5),true,(350689/500000)⟩⟩, .regular ⟨.polynomial 0,[30, 406],⟨areaIndex (3,5,9),true,(697937/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 440, 432],⟨areaIndex (0,1,3),true,(350581/1000000)⟩⟩, .regular ⟨.polynomial 40,[16, 423, 32],⟨areaIndex (2,3,8),true,(298287/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(298287/1000000)⟩, ⟨areaIndex (0,1,3),true,(350581/1000000)⟩, ⟨areaIndex (3,5,9),true,(697937/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(350689/500000)⟩, ⟨areaIndex (1,3,5),true,(706329/1000000)⟩, ⟨areaIndex (3,8,9),false,(439137/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(68793/125000)⟩, ⟨areaIndex (2,3,8),false,(474887/1000000)⟩, ⟨areaIndex (1,3,8),false,(64097/125000)⟩,
   ⟨areaIndex (0,1,8),true,(1503/8000)⟩, ⟨areaIndex (3,5,7),true,(18619/62500)⟩, ⟨areaIndex (3,7,9),false,(48157/125000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 40,[7, 424, 33],⟨areaIndex (2,3,7),false,(1419/5000)⟩⟩, .regular ⟨.polynomial 42,[16, 34, 415],⟨areaIndex (3,4,7),true,(29283/100000)⟩⟩,
   .regular ⟨.polynomial 43,[17, 16, 414],⟨areaIndex (3,4,9),true,(217097/500000)⟩⟩, .regular ⟨.polynomial 3,[451, 439, 449, 49, 411],⟨areaIndex (1,2,4),true,(51273/500000)⟩⟩,
   .regular ⟨.polynomial 5,[23, 30, 441, 7, 32],⟨areaIndex (1,2,3),true,(107511/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 3, 439, 434, 410],⟨areaIndex (2,3,7),true,(13421/125000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 8, 10, 32, 367],⟨areaIndex (1,3,9),true,(79253/500000)⟩⟩, .regular ⟨.polynomial 9,[436, 425, 7, 428, 368],⟨areaIndex (3,4,8),true,(6359/62500)⟩⟩,
   .regular ⟨.polynomial 10,[8, 10, 34, 426, 369],⟨areaIndex (3,8,9),true,(239509/1000000)⟩⟩, .regular ⟨.polynomial 48,[48, 420, 47, 422, 25],⟨areaIndex (2,7,9),true,(148851/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 421, 20, 423, 21],⟨areaIndex (4,5,7),true,(142601/1000000)⟩⟩, .regular ⟨.polynomial 49,[425, 6, 435, 447, 47, 445, 19],⟨areaIndex (2,4,7),true,(11133/62500)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(11133/62500)⟩, ⟨areaIndex (4,5,7),true,(142601/1000000)⟩, ⟨areaIndex (2,7,9),true,(148851/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(239509/1000000)⟩, ⟨areaIndex (3,4,8),true,(6359/62500)⟩, ⟨areaIndex (1,3,9),true,(79253/500000)⟩,
   ⟨areaIndex (2,3,7),true,(13421/125000)⟩, ⟨areaIndex (1,2,3),true,(107511/1000000)⟩, ⟨areaIndex (1,2,4),true,(51273/500000)⟩,
   ⟨areaIndex (3,4,9),true,(217097/500000)⟩, ⟨areaIndex (3,4,7),true,(29283/100000)⟩, ⟨areaIndex (2,3,7),false,(1419/5000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 19,[430, 2, 32, 6, 14, 436, 17],⟨areaIndex (2,5,7),true,(249631/1000000)⟩⟩, .regular ⟨.polynomial 50,[25, 431, 427, 17, 43, 434, 35],⟨areaIndex (1,4,8),true,(186541/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[2, 432, 428, 17, 438, 435, 36],⟨areaIndex (2,4,8),true,(8699/50000)⟩⟩, .regular ⟨.polynomial 52,[463, 44, 452, 457, 46, 449, 14],⟨areaIndex (0,1,9),true,(134927/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[19, 428, 434, 41, 16, 37, 414],⟨areaIndex (2,5,8),true,(36417/125000)⟩⟩, .regular ⟨.polynomial 55,[11, 429, 441, 14, 17, 430, 416],⟨areaIndex (3,7,8),true,(49107/500000)⟩⟩,
   .regular ⟨.polynomial 56,[5, 430, 442, 39, 1, 431, 417],⟨areaIndex (5,7,8),true,(25417/250000)⟩⟩, .regular ⟨.polynomial 26,[380, 419, 21],⟨areaIndex (2,5,9),false,(703417/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 444, 2],⟨areaIndex (2,3,8),true,(149291/500000)⟩⟩, .regular ⟨.polynomial 61,[28, 45, 12],⟨areaIndex (2,3,9),true,(6193/62500)⟩⟩,
   .regular ⟨.polynomial 28,[10, 12, 435],⟨areaIndex (2,4,9),true,(419979/1000000)⟩⟩, .regular ⟨.polynomial 60,[447, 13, 432],⟨areaIndex (2,8,9),true,(334851/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(334851/1000000)⟩, ⟨areaIndex (2,4,9),true,(419979/1000000)⟩, ⟨areaIndex (2,3,9),true,(6193/62500)⟩,
   ⟨areaIndex (2,3,8),true,(149291/500000)⟩, ⟨areaIndex (2,5,9),false,(703417/1000000)⟩, ⟨areaIndex (5,7,8),true,(25417/250000)⟩,
   ⟨areaIndex (3,7,8),true,(49107/500000)⟩, ⟨areaIndex (2,5,8),true,(36417/125000)⟩, ⟨areaIndex (0,1,9),true,(134927/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(8699/50000)⟩, ⟨areaIndex (1,4,8),true,(186541/1000000)⟩, ⟨areaIndex (2,5,7),true,(249631/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 29,[16, 6, 438],⟨areaIndex (3,4,7),true,(146479/500000)⟩⟩, .regular ⟨.polynomial 31,[14, 438, 436],⟨areaIndex (4,5,9),true,(328601/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 437, 435],⟨areaIndex (5,8,9),true,(71917/250000)⟩⟩, .regular ⟨.polynomial 58,[22],⟨areaIndex (1,2,5),true,(107511/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[31],⟨areaIndex (3,4,5),false,(149311/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[434, 4, 41, 463, 24, 458],⟨areaIndex (2,3,7),true,(13423/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[432, 5, 18, 0, 389, 1],⟨areaIndex (4,5,7),false,(266701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[392, 449, 14, 10, 460, 452],⟨areaIndex (3,4,8),true,(4071/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[393, 450, 15, 11, 10, 34],⟨areaIndex (3,8,9),true,(239919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[40, 15, 457, 3, 481, 34, 42],⟨areaIndex (0,1,7),true,(164897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[41, 16, 458, 4, 30, 470, 20],⟨areaIndex (1,4,7),true,(59673/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[42, 17, 459, 5, 435, 40],⟨areaIndex (3,7,9),false,(12033/31250)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(12033/31250)⟩, ⟨areaIndex (1,4,7),true,(59673/250000)⟩, ⟨areaIndex (0,1,7),true,(164897/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(239919/1000000)⟩, ⟨areaIndex (3,4,8),true,(4071/40000)⟩, ⟨areaIndex (4,5,7),false,(266701/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(13423/125000)⟩, ⟨areaIndex (3,4,5),false,(149311/500000)⟩, ⟨areaIndex (1,2,5),true,(107511/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(71917/250000)⟩, ⟨areaIndex (4,5,9),true,(328601/1000000)⟩, ⟨areaIndex (3,4,7),true,(146479/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[42, 445, 26, 460, 39, 454, 38],⟨areaIndex (3,5,7),true,(18627/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[434, 10, 4, 455, 38, 482, 21],⟨areaIndex (0,1,8),true,(188157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[435, 11, 5, 456, 442, 31],⟨areaIndex (1,3,8),false,(256167/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[436, 12, 6, 457, 400, 17],⟨areaIndex (2,3,8),false,(47453/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[437, 13, 7, 458, 440, 20],⟨areaIndex (2,8,9),false,(110047/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[438, 14, 8, 459, 438],⟨areaIndex (3,8,9),false,(438997/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[466, 23],⟨areaIndex (2,3,5),true,(350759/500000)⟩⟩, .regular ⟨.polynomial 0,[25, 452],⟨areaIndex (3,5,9),true,(43629/62500)⟩⟩,
   .regular ⟨.polynomial 38,[10, 486, 478],⟨areaIndex (0,1,3),true,(350897/1000000)⟩⟩, .regular ⟨.polynomial 40,[15, 469, 27],⟨areaIndex (2,3,8),true,(149299/500000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 28, 460],⟨areaIndex (3,4,7),true,(292989/1000000)⟩⟩, .regular ⟨.polynomial 43,[15, 14, 459],⟨areaIndex (3,4,9),true,(217347/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(217347/500000)⟩, ⟨areaIndex (3,4,7),true,(292989/1000000)⟩, ⟨areaIndex (2,3,8),true,(149299/500000)⟩,
   ⟨areaIndex (0,1,3),true,(350897/1000000)⟩, ⟨areaIndex (3,5,9),true,(43629/62500)⟩, ⟨areaIndex (2,3,5),true,(350759/500000)⟩,
   ⟨areaIndex (3,8,9),false,(438997/1000000)⟩, ⟨areaIndex (2,8,9),false,(110047/200000)⟩, ⟨areaIndex (2,3,8),false,(47453/100000)⟩,
   ⟨areaIndex (1,3,8),false,(256167/500000)⟩, ⟨areaIndex (0,1,8),true,(188157/1000000)⟩, ⟨areaIndex (3,5,7),true,(18627/62500)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 5,[20, 26, 485, 5, 28],⟨areaIndex (1,2,3),true,(107893/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 2, 483, 478, 454],⟨areaIndex (2,3,7),true,(107513/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[479, 468, 4, 471, 411],⟨areaIndex (3,4,8),true,(6361/62500)⟩⟩, .regular ⟨.polynomial 10,[5, 7, 29, 469, 412],⟨areaIndex (3,8,9),true,(239973/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[40, 463, 39, 465, 21],⟨areaIndex (2,7,9),true,(149161/1000000)⟩⟩, .regular ⟨.polynomial 14,[6, 464, 16, 466, 17],⟨areaIndex (4,5,7),true,(28549/200000)⟩⟩,
   .regular ⟨.polynomial 49,[468, 5, 478, 490, 39, 488, 15],⟨areaIndex (2,4,7),true,(17837/100000)⟩⟩, .regular ⟨.polynomial 19,[473, 2, 28, 5, 11, 479, 13],⟨areaIndex (2,5,7),true,(249933/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[13, 468, 474, 33, 10, 30, 454],⟨areaIndex (2,5,8),true,(291669/1000000)⟩⟩, .regular ⟨.polynomial 55,[7, 469, 481, 9, 11, 470, 456],⟨areaIndex (3,7,8),true,(3933/40000)⟩⟩,
   .regular ⟨.polynomial 56,[2, 470, 482, 32, 1, 471, 457],⟨areaIndex (5,7,8),true,(101763/1000000)⟩⟩, .regular ⟨.polynomial 26,[420, 459, 15],⟨areaIndex (2,5,9),false,(70329/100000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(70329/100000)⟩, ⟨areaIndex (5,7,8),true,(101763/1000000)⟩, ⟨areaIndex (3,7,8),true,(3933/40000)⟩,
   ⟨areaIndex (2,5,8),true,(291669/1000000)⟩, ⟨areaIndex (2,5,7),true,(249933/1000000)⟩, ⟨areaIndex (2,4,7),true,(17837/100000)⟩,
   ⟨areaIndex (4,5,7),true,(28549/200000)⟩, ⟨areaIndex (2,7,9),true,(149161/1000000)⟩, ⟨areaIndex (3,8,9),true,(239973/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(6361/62500)⟩, ⟨areaIndex (2,3,7),true,(107513/1000000)⟩, ⟨areaIndex (1,2,3),true,(107893/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 27,[10, 484, 2],⟨areaIndex (2,3,8),true,(149419/500000)⟩⟩, .regular ⟨.polynomial 61,[21, 37, 9],⟨areaIndex (2,3,9),true,(50147/500000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 9, 475],⟨areaIndex (2,4,9),true,(420531/1000000)⟩⟩, .regular ⟨.polynomial 29,[12, 5, 477],⟨areaIndex (3,4,7),true,(293101/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 477, 475],⟨areaIndex (4,5,9),true,(65749/200000)⟩⟩, .regular ⟨.polynomial 58,[16],⟨areaIndex (1,2,5),true,(107893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[471, 2, 31, 500, 17, 495],⟨areaIndex (2,3,7),true,(53763/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[428, 485, 10, 6, 496, 488],⟨areaIndex (3,4,8),true,(101801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[429, 486, 11, 7, 6, 24],⟨areaIndex (3,8,9),true,(240281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[29, 11, 493, 2, 517, 24, 31],⟨areaIndex (0,1,7),true,(33021/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[30, 12, 494, 3, 470, 28],⟨areaIndex (3,7,9),false,(15397/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[30, 480, 18, 495, 28, 489, 27],⟨areaIndex (3,5,7),true,(149059/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(149059/500000)⟩, ⟨areaIndex (3,7,9),false,(15397/40000)⟩, ⟨areaIndex (0,1,7),true,(33021/200000)⟩,
   ⟨areaIndex (3,8,9),true,(240281/1000000)⟩, ⟨areaIndex (3,4,8),true,(101801/1000000)⟩, ⟨areaIndex (2,3,7),true,(53763/500000)⟩,
   ⟨areaIndex (1,2,5),true,(107893/1000000)⟩, ⟨areaIndex (4,5,9),true,(65749/200000)⟩, ⟨areaIndex (3,4,7),true,(293101/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(420531/1000000)⟩, ⟨areaIndex (2,3,9),true,(50147/500000)⟩, ⟨areaIndex (2,3,8),true,(149419/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 37,[496, 13],⟨areaIndex (2,3,5),true,(701613/1000000)⟩⟩, .regular ⟨.polynomial 38,[3, 515, 507],⟨areaIndex (0,1,3),true,(70221/200000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 498, 16],⟨areaIndex (2,3,8),true,(298851/1000000)⟩⟩, .regular ⟨.polynomial 42,[7, 17, 489],⟨areaIndex (3,4,7),true,(146563/500000)⟩⟩,
   .regular ⟨.polynomial 43,[8, 7, 488],⟨areaIndex (3,4,9),true,(217541/500000)⟩⟩, .regular ⟨.polynomial 5,[11, 15, 514, 4, 17],⟨areaIndex (1,2,3),true,(27041/250000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 2, 512, 507, 483],⟨areaIndex (2,3,7),true,(53809/500000)⟩⟩, .regular ⟨.polynomial 14,[3, 490, 7, 492, 8],⟨areaIndex (4,5,7),true,(142847/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 492, 498, 17, 5, 15, 478],⟨areaIndex (2,5,8),true,(145969/500000)⟩⟩, .regular ⟨.polynomial 55,[2, 493, 505, 4, 6, 494, 480],⟨areaIndex (3,7,8),true,(98413/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 506, 0],⟨areaIndex (2,3,8),true,(299031/1000000)⟩⟩, .regular ⟨.polynomial 31,[3, 496, 494],⟨areaIndex (4,5,9),true,(328847/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(328847/1000000)⟩, ⟨areaIndex (2,3,8),true,(299031/1000000)⟩, ⟨areaIndex (3,7,8),true,(98413/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(145969/500000)⟩, ⟨areaIndex (4,5,7),true,(142847/1000000)⟩, ⟨areaIndex (2,3,7),true,(53809/500000)⟩,
   ⟨areaIndex (1,2,3),true,(27041/250000)⟩, ⟨areaIndex (3,4,9),true,(217541/500000)⟩, ⟨areaIndex (3,4,7),true,(146563/500000)⟩,
   ⟨areaIndex (2,3,8),true,(298851/1000000)⟩, ⟨areaIndex (0,1,3),true,(70221/200000)⟩, ⟨areaIndex (2,3,5),true,(701613/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[445, 502, 3, 1, 513, 505],⟨areaIndex (3,4,8),true,(101821/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(101821/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(70221/200000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(101821/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(98413/1000000)⟩, ⟨areaIndex (4,5,9),true,(328847/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state40.contains) = true := by decide +kernel
  intro e he
  exact hb41 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpppmmmStage0
