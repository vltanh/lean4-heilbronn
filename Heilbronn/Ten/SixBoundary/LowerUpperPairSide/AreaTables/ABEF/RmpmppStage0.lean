module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmpmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(168467/200000)), ((105659/1000000),(589857/1000000)), ((93/250),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(881867/1000000)), ((415943/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(907/1000)), ((119811/1000000),(907/1000)), ((105659/1000000),(907/1000)), ((119811/1000000),(907/1000)), ((557493/1000000),(1)), ((119813/1000000),(119149/157000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) false,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (2,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(130330263809/157000000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩,
   ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (0,3,5),false,(880189/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(179872185911/200000000000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(105659/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(105659/1000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(29530330753/200000000000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (130330263809/157000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179872185911/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (176095620581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (29530330753/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,1,2,3,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 8 2 3 4 7

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 4 0 3 5 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 4 0 3 7 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 1 3 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 7 1 3 4 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 5 0 2 4 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 9 0 2 3 4

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,1,3,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,3,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,4,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,4,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,5,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,1,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,2,3) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,2,9) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,3,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,5,8) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (3,4,7) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 0 3 1 5 7 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 4 7 1 2 3 5

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 4 8 0 2 3 5

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,3,4,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,1,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 2 7 0 1 3 4

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,2,7,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (1,3,4,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def terms42 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation43 : Relation := .fan (0,1,9) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (3,5,7) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 3 5 1 2 4 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 7 9 0 2 3 5

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (1,5,7,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (2,4,9) 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 2 4 1 7 8 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (0,1,7,9)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (2,5,7,9)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (1,5,7,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (2,5,9) 7

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (3,5,7,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 36, 19],⟨areaIndex (1,4,8),false,(708341/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 30, 26],⟨areaIndex (3,4,7),false,(170893/250000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 30, 21],⟨areaIndex (2,4,8),false,(170893/250000)⟩⟩, .regular ⟨.polynomial 3,[41, 35, 39, 36, 2],⟨areaIndex (1,3,7),true,(103327/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[48, 24, 0, 34, 8],⟨areaIndex (2,3,7),true,(109193/1000000)⟩⟩, .regular ⟨.polynomial 5,[43, 21, 1, 24, 3],⟨areaIndex (1,3,8),true,(27119/250000)⟩⟩,
   .regular ⟨.polynomial 6,[36, 22, 1, 25, 4],⟨areaIndex (2,3,8),true,(54637/500000)⟩⟩, .regular ⟨.polynomial 7,[50, 27, 45, 32, 9],⟨areaIndex (1,4,7),true,(104061/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 40, 28, 48, 33, 2, 7],⟨areaIndex (2,3,7),true,(141989/1000000)⟩⟩, .regular ⟨.polynomial 9,[59, 33, 27, 64, 58, 35, 11],⟨areaIndex (0,5,8),true,(116607/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[25, 65, 55, 40, 58, 35, 10],⟨areaIndex (0,3,7),true,(104709/1000000)⟩⟩, .regular ⟨.polynomial 11,[27, 54, 43, 41, 5, 36, 8],⟨areaIndex (1,3,7),true,(121829/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(121829/1000000)⟩, ⟨areaIndex (0,3,7),true,(104709/1000000)⟩, ⟨areaIndex (0,5,8),true,(116607/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(141989/1000000)⟩, ⟨areaIndex (1,4,7),true,(104061/1000000)⟩, ⟨areaIndex (2,3,8),true,(54637/500000)⟩,
   ⟨areaIndex (1,3,8),true,(27119/250000)⟩, ⟨areaIndex (2,3,7),true,(109193/1000000)⟩, ⟨areaIndex (1,3,7),true,(103327/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(170893/250000)⟩, ⟨areaIndex (3,4,7),false,(170893/250000)⟩, ⟨areaIndex (1,4,8),false,(708341/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[33, 53, 46, 3, 49, 37, 16],⟨areaIndex (2,5,7),true,(24653/250000)⟩⟩, .regular ⟨.polynomial 13,[68, 31, 37, 63, 66, 34, 14],⟨areaIndex (0,4,8),true,(121731/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[44, 59, 65, 36, 69, 29, 22],⟨areaIndex (4,7,9),true,(57941/500000)⟩⟩, .regular ⟨.polynomial 15,[72, 4, 3],⟨areaIndex (0,1,3),true,(159769/500000)⟩⟩,
   .regular ⟨.polynomial 16,[70, 5, 7],⟨areaIndex (0,2,3),true,(169849/500000)⟩⟩, .regular ⟨.polynomial 17,[66, 3, 36],⟨areaIndex (0,3,4),true,(307731/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[67, 8, 36],⟨areaIndex (0,3,5),true,(302607/1000000)⟩⟩, .regular ⟨.polynomial 19,[11, 51, 30],⟨areaIndex (1,4,8),true,(290061/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[45, 42, 5],⟨areaIndex (2,4,9),true,(150941/500000)⟩⟩, .regular ⟨.polynomial 21,[8, 44, 31],⟨areaIndex (2,5,8),true,(71153/250000)⟩⟩,
   .regular ⟨.polynomial 22,[43],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[32, 11, 12, 80, 75, 62, 50],⟨areaIndex (2,7,9),true,(7421/62500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(7421/62500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,5,8),true,(71153/250000)⟩,
   ⟨areaIndex (2,4,9),true,(150941/500000)⟩, ⟨areaIndex (1,4,8),true,(290061/1000000)⟩, ⟨areaIndex (0,3,5),true,(302607/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(307731/1000000)⟩, ⟨areaIndex (0,2,3),true,(169849/500000)⟩, ⟨areaIndex (0,1,3),true,(159769/500000)⟩,
   ⟨areaIndex (4,7,9),true,(57941/500000)⟩, ⟨areaIndex (0,4,8),true,(121731/1000000)⟩, ⟨areaIndex (2,5,7),true,(24653/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[31, 0, 69, 78, 73, 17, 38],⟨areaIndex (3,7,8),true,(4759/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[32, 1, 70, 79, 72, 51, 37],⟨areaIndex (4,5,7),true,(11837/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[32, 45, 12, 75, 10, 64],⟨areaIndex (1,3,8),true,(27759/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[33, 46, 13, 76, 10, 57],⟨areaIndex (2,3,8),true,(22649/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[34, 47, 14, 77, 80, 55, 7],⟨areaIndex (2,8,9),true,(6813/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[34, 47, 19, 78, 88, 33, 63],⟨areaIndex (1,4,8),false,(683023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[34, 49, 10, 3, 88, 11, 77],⟨areaIndex (0,5,8),true,(160981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[1, 42, 63, 23, 75, 61, 3],⟨areaIndex (2,3,7),true,(44479/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[2, 43, 64, 24, 71, 11, 3],⟨areaIndex (2,7,9),true,(4001/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[35, 53, 58, 1, 75, 70, 67],⟨areaIndex (1,5,7),true,(79933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[36, 54, 59, 2, 36],⟨areaIndex (3,4,7),false,(9354/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[12, 53, 13, 7, 37, 61],⟨areaIndex (2,4,8),false,(329323/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(329323/500000)⟩, ⟨areaIndex (3,4,7),false,(9354/15625)⟩, ⟨areaIndex (1,5,7),true,(79933/500000)⟩,
   ⟨areaIndex (2,7,9),true,(4001/31250)⟩, ⟨areaIndex (2,3,7),true,(44479/250000)⟩, ⟨areaIndex (0,5,8),true,(160981/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(683023/1000000)⟩, ⟨areaIndex (2,8,9),true,(6813/50000)⟩, ⟨areaIndex (2,3,8),true,(22649/200000)⟩,
   ⟨areaIndex (1,3,8),true,(27759/250000)⟩, ⟨areaIndex (4,5,7),true,(11837/125000)⟩, ⟨areaIndex (3,7,8),true,(4759/50000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 47, 59, 61, 96, 95, 92],⟨areaIndex (0,1,7),true,(2421/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[2, 48, 12, 56, 67, 5],⟨areaIndex (2,3,8),true,(137977/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[70, 13],⟨areaIndex (1,3,4),true,(69503/100000)⟩⟩, .regular ⟨.polynomial 24,[71, 14],⟨areaIndex (1,3,5),true,(69503/100000)⟩⟩,
   .regular ⟨.polynomial 25,[63, 15],⟨areaIndex (2,3,4),true,(69503/100000)⟩⟩, .regular ⟨.polynomial 26,[64, 16],⟨areaIndex (2,3,5),true,(69503/100000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 88, 74],⟨areaIndex (0,1,8),true,(6141/20000)⟩⟩, .regular ⟨.polynomial 28,[97, 32, 11],⟨areaIndex (0,2,3),true,(601/1600)⟩⟩,
   .regular ⟨.polynomial 29,[98, 89, 11],⟨areaIndex (0,2,9),true,(19627/62500)⟩⟩, .regular ⟨.polynomial 30,[94, 14, 63],⟨areaIndex (0,3,5),true,(346981/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 78, 56],⟨areaIndex (1,5,8),true,(172933/500000)⟩⟩, .regular ⟨.polynomial 2,[49, 9, 66],⟨areaIndex (2,4,8),false,(127719/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(127719/200000)⟩, ⟨areaIndex (1,5,8),true,(172933/500000)⟩, ⟨areaIndex (0,3,5),true,(346981/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(19627/62500)⟩, ⟨areaIndex (0,2,3),true,(601/1600)⟩, ⟨areaIndex (0,1,8),true,(6141/20000)⟩,
   ⟨areaIndex (2,3,5),true,(69503/100000)⟩, ⟨areaIndex (2,3,4),true,(69503/100000)⟩, ⟨areaIndex (1,3,5),true,(69503/100000)⟩,
   ⟨areaIndex (1,3,4),true,(69503/100000)⟩, ⟨areaIndex (2,3,8),true,(137977/1000000)⟩, ⟨areaIndex (0,1,7),true,(2421/20000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[67, 23, 59],⟨areaIndex (3,4,7),true,(14059/50000)⟩⟩, .regular ⟨.polynomial 5,[10, 24, 37, 68, 14],⟨areaIndex (1,3,8),true,(32357/250000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 25, 18, 69, 15],⟨areaIndex (2,3,8),true,(138141/1000000)⟩⟩, .regular ⟨.polynomial 33,[109, 9, 5, 93, 54],⟨areaIndex (0,2,5),true,(24467/250000)⟩⟩,
   .regular ⟨.polynomial 34,[18, 101, 84, 6, 5, 41, 61],⟨areaIndex (5,7,8),true,(47333/500000)⟩⟩, .regular ⟨.polynomial 10,[68, 108, 98, 12, 101, 78, 53],⟨areaIndex (0,3,7),true,(4193/40000)⟩⟩,
   .regular ⟨.polynomial 11,[29, 97, 86, 13, 4, 79, 6],⟨areaIndex (1,3,7),true,(16741/125000)⟩⟩, .regular ⟨.polynomial 12,[76, 96, 89, 23, 15, 80, 59],⟨areaIndex (2,5,7),true,(25741/250000)⟩⟩,
   .regular ⟨.polynomial 35,[100, 30, 16, 81, 98, 7, 33],⟨areaIndex (1,4,7),true,(54903/500000)⟩⟩, .regular ⟨.polynomial 36,[13, 70, 11, 81, 5, 76, 34],⟨areaIndex (0,4,8),true,(155283/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[17, 103, 40, 25, 113, 73, 66],⟨areaIndex (4,7,9),true,(130947/1000000)⟩⟩, .regular ⟨.polynomial 17,[108, 1, 78],⟨areaIndex (0,3,4),true,(341283/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(341283/1000000)⟩, ⟨areaIndex (4,7,9),true,(130947/1000000)⟩, ⟨areaIndex (0,4,8),true,(155283/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(54903/500000)⟩, ⟨areaIndex (2,5,7),true,(25741/250000)⟩, ⟨areaIndex (1,3,7),true,(16741/125000)⟩,
   ⟨areaIndex (0,3,7),true,(4193/40000)⟩, ⟨areaIndex (5,7,8),true,(47333/500000)⟩, ⟨areaIndex (0,2,5),true,(24467/250000)⟩,
   ⟨areaIndex (2,3,8),true,(138141/1000000)⟩, ⟨areaIndex (1,3,8),true,(32357/250000)⟩, ⟨areaIndex (3,4,7),true,(14059/50000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[64, 10, 79],⟨areaIndex (1,4,8),false,(671913/1000000)⟩⟩, .regular ⟨.polynomial 19,[4, 93, 72],⟨areaIndex (1,4,8),true,(147903/500000)⟩⟩,
   .regular ⟨.polynomial 20,[87, 29, 3],⟨areaIndex (2,4,9),true,(351979/1000000)⟩⟩, .regular ⟨.polynomial 21,[7, 86, 10],⟨areaIndex (2,5,8),true,(29063/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[71, 31, 109, 118, 113, 13, 78],⟨areaIndex (3,7,8),true,(99049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[71, 84, 7, 114, 20, 92, 2],⟨areaIndex (2,8,9),true,(72793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[70, 85, 4, 16, 124, 20, 113],⟨areaIndex (0,5,8),true,(44251/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[6, 78, 99, 10, 111, 26, 16],⟨areaIndex (2,3,7),true,(22963/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[7, 79, 100, 11, 107, 5, 2],⟨areaIndex (2,7,9),true,(137439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[71, 20, 94, 1, 111, 29, 103],⟨areaIndex (1,5,7),true,(8003/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[72, 21, 95, 2, 72],⟨areaIndex (3,4,7),false,(148217/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[48, 89, 7, 20, 73, 97],⟨areaIndex (2,4,8),false,(631877/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(631877/1000000)⟩, ⟨areaIndex (3,4,7),false,(148217/250000)⟩, ⟨areaIndex (1,5,7),true,(8003/50000)⟩,
   ⟨areaIndex (2,7,9),true,(137439/1000000)⟩, ⟨areaIndex (2,3,7),true,(22963/125000)⟩, ⟨areaIndex (0,5,8),true,(44251/250000)⟩,
   ⟨areaIndex (2,8,9),true,(72793/500000)⟩, ⟨areaIndex (3,7,8),true,(99049/1000000)⟩, ⟨areaIndex (2,5,8),true,(29063/100000)⟩,
   ⟨areaIndex (2,4,9),true,(351979/1000000)⟩, ⟨areaIndex (1,4,8),true,(147903/500000)⟩, ⟨areaIndex (1,4,8),false,(671913/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 83, 95, 97, 132, 131, 29],⟨areaIndex (0,1,7),true,(126367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[2, 84, 8, 92, 32, 5],⟨areaIndex (2,3,8),true,(144933/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[106, 9],⟨areaIndex (1,3,4),true,(698899/1000000)⟩⟩, .regular ⟨.polynomial 24,[107, 10],⟨areaIndex (1,3,5),true,(698899/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[99, 11],⟨areaIndex (2,3,4),true,(698899/1000000)⟩⟩, .regular ⟨.polynomial 26,[100, 12],⟨areaIndex (2,3,5),true,(698899/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 24, 23],⟨areaIndex (0,1,3),true,(1141/3125)⟩⟩, .regular ⟨.polynomial 27,[6, 125, 111],⟨areaIndex (0,1,8),true,(312367/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[134, 26, 12],⟨areaIndex (0,2,3),true,(381529/1000000)⟩⟩, .regular ⟨.polynomial 30,[130, 14, 99],⟨areaIndex (0,3,5),true,(90751/250000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 114, 29],⟨areaIndex (1,5,8),true,(173863/500000)⟩⟩, .regular ⟨.polynomial 2,[85, 9, 102],⟨areaIndex (2,4,8),false,(631639/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(631639/1000000)⟩, ⟨areaIndex (1,5,8),true,(173863/500000)⟩, ⟨areaIndex (0,3,5),true,(90751/250000)⟩,
   ⟨areaIndex (0,2,3),true,(381529/1000000)⟩, ⟨areaIndex (0,1,8),true,(312367/1000000)⟩, ⟨areaIndex (0,1,3),true,(1141/3125)⟩,
   ⟨areaIndex (2,3,5),true,(698899/1000000)⟩, ⟨areaIndex (2,3,4),true,(698899/1000000)⟩, ⟨areaIndex (1,3,5),true,(698899/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(698899/1000000)⟩, ⟨areaIndex (2,3,8),true,(144933/1000000)⟩, ⟨areaIndex (0,1,7),true,(126367/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 32,[103, 19, 95],⟨areaIndex (3,4,7),true,(285049/1000000)⟩⟩, .regular ⟨.polynomial 5,[10, 20, 30, 104, 14],⟨areaIndex (1,3,8),true,(137771/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 21, 18, 105, 15],⟨areaIndex (2,3,8),true,(145579/1000000)⟩⟩, .regular ⟨.polynomial 33,[145, 9, 5, 129, 90],⟨areaIndex (0,2,5),true,(99737/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[18, 137, 120, 6, 5, 34, 97],⟨areaIndex (5,7,8),true,(48323/500000)⟩⟩, .regular ⟨.polynomial 10,[104, 144, 134, 12, 137, 114, 89],⟨areaIndex (0,3,7),true,(52629/500000)⟩⟩,
   .regular ⟨.polynomial 11,[25, 133, 122, 13, 4, 115, 6],⟨areaIndex (1,3,7),true,(137771/1000000)⟩⟩, .regular ⟨.polynomial 39,[12, 116, 31, 132, 150, 23, 95],⟨areaIndex (0,2,7),true,(95159/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[113, 133, 126, 24, 16, 117, 96],⟨areaIndex (2,5,7),true,(2081/20000)⟩⟩, .regular ⟨.polynomial 35,[137, 67, 17, 118, 135, 8, 70],⟨areaIndex (1,4,7),true,(110599/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[13, 107, 12, 118, 6, 113, 71],⟨areaIndex (0,4,8),true,(161009/1000000)⟩⟩, .regular ⟨.polynomial 14,[18, 140, 35, 26, 150, 110, 103],⟨areaIndex (4,7,9),true,(139693/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(139693/1000000)⟩, ⟨areaIndex (0,4,8),true,(161009/1000000)⟩, ⟨areaIndex (1,4,7),true,(110599/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(2081/20000)⟩, ⟨areaIndex (0,2,7),true,(95159/1000000)⟩, ⟨areaIndex (1,3,7),true,(137771/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(52629/500000)⟩, ⟨areaIndex (5,7,8),true,(48323/500000)⟩, ⟨areaIndex (0,2,5),true,(99737/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(145579/1000000)⟩, ⟨areaIndex (1,3,8),true,(137771/1000000)⟩, ⟨areaIndex (3,4,7),true,(285049/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 40,[4, 141, 27],⟨areaIndex (0,2,9),true,(162799/500000)⟩⟩, .regular ⟨.polynomial 17,[146, 2, 116],⟨areaIndex (0,3,4),true,(347009/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[102, 7, 13],⟨areaIndex (1,4,7),false,(471521/1000000)⟩⟩, .regular ⟨.polynomial 37,[103, 13, 118],⟨areaIndex (1,4,8),false,(66357/100000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 132, 111],⟨areaIndex (1,4,8),true,(296599/1000000)⟩⟩, .regular ⟨.polynomial 20,[126, 32, 5],⟨areaIndex (2,4,9),true,(92533/250000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 125, 13],⟨areaIndex (2,5,8),true,(4589/15625)⟩⟩, .support 42 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [23, 3] ⟨areaIndex (0,1,4),true,(109749/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[111, 35, 149, 12, 153, 17, 118],⟨areaIndex (3,7,8),true,(20009/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[111, 124, 10, 154, 8, 132, 3],⟨areaIndex (2,8,9),true,(74421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[110, 125, 5, 20, 164, 24, 153],⟨areaIndex (0,5,8),true,(11409/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[7, 118, 139, 13, 151, 30, 20],⟨areaIndex (2,3,7),true,(4667/25000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(4667/25000)⟩, ⟨areaIndex (0,5,8),true,(11409/62500)⟩, ⟨areaIndex (2,8,9),true,(74421/500000)⟩,
   ⟨areaIndex (3,7,8),true,(20009/200000)⟩, ⟨areaIndex (0,1,4),true,(109749/1000000)⟩, ⟨areaIndex (2,5,8),true,(4589/15625)⟩,
   ⟨areaIndex (2,4,9),true,(92533/250000)⟩, ⟨areaIndex (1,4,8),true,(296599/1000000)⟩, ⟨areaIndex (1,4,8),false,(66357/100000)⟩,
   ⟨areaIndex (1,4,7),false,(471521/1000000)⟩, ⟨areaIndex (0,3,4),true,(347009/1000000)⟩, ⟨areaIndex (0,2,9),true,(162799/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[8, 119, 140, 14, 147, 6, 2],⟨areaIndex (2,7,9),true,(141147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[111, 24, 134, 1, 151, 33, 143],⟨areaIndex (1,5,7),true,(80259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[112, 25, 135, 2, 112],⟨areaIndex (3,4,7),false,(147473/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[113, 26, 136, 3, 88, 132],⟨areaIndex (3,5,7),false,(595317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[89, 130, 9, 25, 114, 138],⟨areaIndex (2,4,8),false,(623879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 124, 136, 138, 173, 9, 33],⟨areaIndex (0,1,7),true,(128197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[2, 25, 9, 132, 118, 148, 15],⟨areaIndex (1,4,8),false,(165059/250000)⟩⟩, .regular ⟨.polynomial 23,[147, 10],⟨areaIndex (1,3,4),true,(139979/200000)⟩⟩,
   .regular ⟨.polynomial 24,[148, 11],⟨areaIndex (1,3,5),true,(139979/200000)⟩⟩, .regular ⟨.polynomial 25,[140, 12],⟨areaIndex (2,3,4),true,(139979/200000)⟩⟩,
   .regular ⟨.polynomial 26,[141, 13],⟨areaIndex (2,3,5),true,(139979/200000)⟩⟩, .regular ⟨.polynomial 38,[5, 29, 28],⟨areaIndex (0,1,3),true,(185613/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(185613/500000)⟩, ⟨areaIndex (2,3,5),true,(139979/200000)⟩, ⟨areaIndex (2,3,4),true,(139979/200000)⟩,
   ⟨areaIndex (1,3,5),true,(139979/200000)⟩, ⟨areaIndex (1,3,4),true,(139979/200000)⟩, ⟨areaIndex (1,4,8),false,(165059/250000)⟩,
   ⟨areaIndex (0,1,7),true,(128197/1000000)⟩, ⟨areaIndex (2,4,8),false,(623879/1000000)⟩, ⟨areaIndex (3,5,7),false,(595317/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(147473/250000)⟩, ⟨areaIndex (1,5,7),true,(80259/500000)⟩, ⟨areaIndex (2,7,9),true,(141147/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 27,[6, 166, 152],⟨areaIndex (0,1,8),true,(314197/1000000)⟩⟩, .regular ⟨.polynomial 43,[7, 166, 152],⟨areaIndex (0,1,9),true,(314197/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[30, 32, 14],⟨areaIndex (0,2,3),true,(387097/1000000)⟩⟩, .regular ⟨.polynomial 30,[172, 16, 141],⟨areaIndex (0,3,5),true,(11517/31250)⟩⟩,
   .regular ⟨.polynomial 31,[14, 156, 35],⟨areaIndex (1,5,8),true,(87541/250000)⟩⟩, .regular ⟨.polynomial 32,[144, 20, 136],⟨areaIndex (3,4,7),true,(57209/200000)⟩⟩,
   .regular ⟨.polynomial 44,[144, 21, 37],⟨areaIndex (3,5,7),true,(289691/1000000)⟩⟩, .regular ⟨.polynomial 5,[11, 22, 36, 146, 16],⟨areaIndex (1,3,8),true,(140421/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[10, 23, 20, 147, 17],⟨areaIndex (2,3,8),true,(37033/250000)⟩⟩, .regular ⟨.polynomial 33,[187, 10, 5, 171, 132],⟨areaIndex (0,2,5),true,(2007/20000)⟩⟩,
   .regular ⟨.polynomial 34,[20, 179, 162, 6, 5, 40, 139],⟨areaIndex (5,7,8),true,(48871/500000)⟩⟩, .regular ⟨.polynomial 10,[146, 186, 176, 13, 179, 156, 131],⟨areaIndex (0,3,7),true,(10537/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(10537/100000)⟩, ⟨areaIndex (5,7,8),true,(48871/500000)⟩, ⟨areaIndex (0,2,5),true,(2007/20000)⟩,
   ⟨areaIndex (2,3,8),true,(37033/250000)⟩, ⟨areaIndex (1,3,8),true,(140421/1000000)⟩, ⟨areaIndex (3,5,7),true,(289691/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(57209/200000)⟩, ⟨areaIndex (1,5,8),true,(87541/250000)⟩, ⟨areaIndex (0,3,5),true,(11517/31250)⟩,
   ⟨areaIndex (0,2,3),true,(387097/1000000)⟩, ⟨areaIndex (0,1,9),true,(314197/1000000)⟩, ⟨areaIndex (0,1,8),true,(314197/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 11,[27, 175, 164, 14, 4, 157, 19],⟨areaIndex (1,3,7),true,(140177/1000000)⟩⟩, .regular ⟨.polynomial 39,[13, 158, 35, 174, 29, 25, 137],⟨areaIndex (0,2,7),true,(19519/200000)⟩⟩,
   .regular ⟨.polynomial 12,[155, 175, 168, 26, 17, 159, 138],⟨areaIndex (2,5,7),true,(20901/200000)⟩⟩, .regular ⟨.polynomial 45,[178, 8, 160, 18, 176, 156, 112],⟨areaIndex (1,4,7),true,(111003/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[13, 149, 12, 160, 6, 155, 113],⟨areaIndex (0,4,8),true,(163347/1000000)⟩⟩, .regular ⟨.polynomial 14,[19, 182, 39, 28, 192, 152, 145],⟨areaIndex (4,7,9),true,(71051/500000)⟩⟩,
   .regular ⟨.polynomial 46,[19, 183, 14, 29, 8, 153, 146],⟨areaIndex (5,7,9),true,(14059/100000)⟩⟩, .regular ⟨.polynomial 40,[5, 184, 30],⟨areaIndex (0,2,9),true,(165871/500000)⟩⟩,
   .regular ⟨.polynomial 17,[189, 3, 159],⟨areaIndex (0,3,4),true,(349347/1000000)⟩⟩, .regular ⟨.polynomial 41,[145, 8, 15],⟨areaIndex (1,4,7),false,(468119/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 174, 153],⟨areaIndex (1,4,8),true,(297003/1000000)⟩⟩, .regular ⟨.polynomial 47,[33, 174, 4],⟨areaIndex (1,5,9),true,(98527/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(98527/250000)⟩, ⟨areaIndex (1,4,8),true,(297003/1000000)⟩, ⟨areaIndex (1,4,7),false,(468119/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(349347/1000000)⟩, ⟨areaIndex (0,2,9),true,(165871/500000)⟩, ⟨areaIndex (5,7,9),true,(14059/100000)⟩,
   ⟨areaIndex (4,7,9),true,(71051/500000)⟩, ⟨areaIndex (0,4,8),true,(163347/1000000)⟩, ⟨areaIndex (1,4,7),true,(111003/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(20901/200000)⟩, ⟨areaIndex (0,2,7),true,(19519/200000)⟩, ⟨areaIndex (1,3,7),true,(140177/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 20,[169, 35, 6],⟨areaIndex (2,4,9),true,(376249/1000000)⟩⟩, .regular ⟨.polynomial 21,[10, 168, 14],⟨areaIndex (2,5,8),true,(295247/1000000)⟩⟩,
   .support 42 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [25, 31] ⟨areaIndex (0,1,4),true,(13927/125000)⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[154, 38, 192, 13, 196, 18, 161],⟨areaIndex (3,7,8),true,(25097/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[154, 167, 11, 197, 8, 175, 3],⟨areaIndex (2,8,9),true,(30037/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[155, 168, 12, 198, 194, 164, 11],⟨areaIndex (7,8,9),true,(98379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[155, 168, 43, 199, 28, 185, 6],⟨areaIndex (1,8,9),true,(74093/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[155, 170, 8, 23, 209, 27, 198],⟨areaIndex (0,5,8),true,(36901/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[37, 163, 184, 16, 196, 34, 23],⟨areaIndex (2,3,7),true,(37551/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[38, 164, 185, 17, 192, 8, 4],⟨areaIndex (2,7,9),true,(8907/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[156, 28, 179, 1, 196, 37, 188],⟨areaIndex (1,5,7),true,(502/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[157, 29, 180, 2, 157],⟨areaIndex (3,4,7),false,(588817/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(588817/1000000)⟩, ⟨areaIndex (1,5,7),true,(502/3125)⟩, ⟨areaIndex (2,7,9),true,(8907/62500)⟩,
   ⟨areaIndex (2,3,7),true,(37551/200000)⟩, ⟨areaIndex (0,5,8),true,(36901/200000)⟩, ⟨areaIndex (1,8,9),true,(74093/500000)⟩,
   ⟨areaIndex (7,8,9),true,(98379/1000000)⟩, ⟨areaIndex (2,8,9),true,(30037/200000)⟩, ⟨areaIndex (3,7,8),true,(25097/250000)⟩,
   ⟨areaIndex (0,1,4),true,(13927/125000)⟩, ⟨areaIndex (2,5,8),true,(295247/1000000)⟩, ⟨areaIndex (2,4,9),true,(376249/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[158, 30, 181, 3, 133, 177],⟨areaIndex (3,5,7),false,(594081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[134, 175, 11, 28, 159, 183],⟨areaIndex (2,4,8),false,(310567/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 169, 181, 183, 218, 11, 37],⟨areaIndex (0,1,7),true,(32219/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[2, 28, 11, 177, 163, 193, 17],⟨areaIndex (1,4,8),false,(658639/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[192, 12],⟨areaIndex (1,3,4),true,(350119/500000)⟩⟩, .regular ⟨.polynomial 24,[193, 13],⟨areaIndex (1,3,5),true,(350119/500000)⟩⟩,
   .regular ⟨.polynomial 25,[185, 14],⟨areaIndex (2,3,4),true,(350119/500000)⟩⟩, .regular ⟨.polynomial 26,[186, 15],⟨areaIndex (2,3,5),true,(350119/500000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 32, 31],⟨areaIndex (0,1,3),true,(374423/1000000)⟩⟩, .regular ⟨.polynomial 27,[6, 211, 197],⟨areaIndex (0,1,8),true,(78719/250000)⟩⟩,
   .regular ⟨.polynomial 28,[32, 34, 13],⟨areaIndex (0,2,3),true,(1221/3125)⟩⟩, .regular ⟨.polynomial 30,[216, 15, 185],⟨areaIndex (0,3,5),true,(74101/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(74101/200000)⟩, ⟨areaIndex (0,2,3),true,(1221/3125)⟩, ⟨areaIndex (0,1,8),true,(78719/250000)⟩,
   ⟨areaIndex (0,1,3),true,(374423/1000000)⟩, ⟨areaIndex (2,3,5),true,(350119/500000)⟩, ⟨areaIndex (2,3,4),true,(350119/500000)⟩,
   ⟨areaIndex (1,3,5),true,(350119/500000)⟩, ⟨areaIndex (1,3,4),true,(350119/500000)⟩, ⟨areaIndex (1,4,8),false,(658639/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(32219/250000)⟩, ⟨areaIndex (2,4,8),false,(310567/500000)⟩, ⟨areaIndex (3,5,7),false,(594081/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 31,[13, 200, 37],⟨areaIndex (1,5,8),true,(175691/500000)⟩⟩, .regular ⟨.polynomial 48,[194, 15, 31],⟨areaIndex (2,4,9),true,(188807/500000)⟩⟩,
   .regular ⟨.polynomial 32,[189, 22, 181],⟨areaIndex (3,4,7),true,(71597/250000)⟩⟩, .regular ⟨.polynomial 44,[189, 23, 40],⟨areaIndex (3,5,7),true,(29113/100000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 24, 39, 191, 16],⟨areaIndex (1,3,8),true,(35381/250000)⟩⟩, .regular ⟨.polynomial 6,[10, 25, 20, 192, 17],⟨areaIndex (2,3,8),true,(149039/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[232, 10, 6, 216, 177],⟨areaIndex (0,2,5),true,(100567/1000000)⟩⟩, .regular ⟨.polynomial 34,[20, 224, 207, 7, 6, 43, 184],⟨areaIndex (5,7,8),true,(98153/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[191, 231, 221, 13, 224, 201, 176],⟨areaIndex (0,3,7),true,(1647/15625)⟩⟩, .regular ⟨.polynomial 11,[29, 220, 209, 14, 4, 202, 19],⟨areaIndex (1,3,7),true,(17633/125000)⟩⟩,
   .regular ⟨.polynomial 49,[210, 8, 28, 221, 27, 203, 20],⟨areaIndex (1,7,9),true,(18691/200000)⟩⟩, .regular ⟨.polynomial 39,[14, 204, 38, 220, 32, 26, 183],⟨areaIndex (0,2,7),true,(98653/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(98653/1000000)⟩, ⟨areaIndex (1,7,9),true,(18691/200000)⟩, ⟨areaIndex (1,3,7),true,(17633/125000)⟩,
   ⟨areaIndex (0,3,7),true,(1647/15625)⟩, ⟨areaIndex (5,7,8),true,(98153/1000000)⟩, ⟨areaIndex (0,2,5),true,(100567/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(149039/1000000)⟩, ⟨areaIndex (1,3,8),true,(35381/250000)⟩, ⟨areaIndex (3,5,7),true,(29113/100000)⟩,
   ⟨areaIndex (3,4,7),true,(71597/250000)⟩, ⟨areaIndex (2,4,9),true,(188807/500000)⟩, ⟨areaIndex (1,5,8),true,(175691/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 12,[201, 221, 214, 27, 18, 205, 184],⟨areaIndex (2,5,7),true,(26167/250000)⟩⟩, .regular ⟨.polynomial 45,[224, 9, 206, 19, 222, 202, 158],⟨areaIndex (1,4,7),true,(55593/500000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 195, 14, 206, 7, 201, 159],⟨areaIndex (0,4,8),true,(20543/125000)⟩⟩, .regular ⟨.polynomial 14,[20, 228, 42, 29, 238, 198, 191],⟨areaIndex (4,7,9),true,(71517/500000)⟩⟩,
   .regular ⟨.polynomial 46,[20, 229, 16, 30, 9, 199, 192],⟨areaIndex (5,7,9),true,(70759/500000)⟩⟩, .regular ⟨.polynomial 50,[26, 230, 6],⟨areaIndex (0,1,9),true,(315331/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 231, 32],⟨areaIndex (0,2,9),true,(66833/200000)⟩⟩, .regular ⟨.polynomial 17,[236, 4, 206],⟨areaIndex (0,3,4),true,(43793/125000)⟩⟩,
   .regular ⟨.polynomial 41,[192, 10, 17],⟨areaIndex (1,4,7),false,(466889/1000000)⟩⟩, .regular ⟨.polynomial 19,[7, 221, 200],⟨areaIndex (1,4,8),true,(148593/500000)⟩⟩,
   .regular ⟨.polynomial 47,[35, 11, 5],⟨areaIndex (1,5,9),true,(395613/1000000)⟩⟩, .regular ⟨.polynomial 20,[216, 37, 7],⟨areaIndex (2,4,9),true,(189273/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(189273/500000)⟩, ⟨areaIndex (1,5,9),true,(395613/1000000)⟩, ⟨areaIndex (1,4,8),true,(148593/500000)⟩,
   ⟨areaIndex (1,4,7),false,(466889/1000000)⟩, ⟨areaIndex (0,3,4),true,(43793/125000)⟩, ⟨areaIndex (0,2,9),true,(66833/200000)⟩,
   ⟨areaIndex (0,1,9),true,(315331/1000000)⟩, ⟨areaIndex (5,7,9),true,(70759/500000)⟩, ⟨areaIndex (4,7,9),true,(71517/500000)⟩,
   ⟨areaIndex (0,4,8),true,(20543/125000)⟩, ⟨areaIndex (1,4,7),true,(55593/500000)⟩, ⟨areaIndex (2,5,7),true,(26167/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 21,[11, 215, 16],⟨areaIndex (2,5,8),true,(295821/1000000)⟩⟩, .regular ⟨.polynomial 51,[12, 39, 8],⟨areaIndex (2,5,9),true,(194349/500000)⟩⟩,
   .support 42 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [28, 34] ⟨areaIndex (0,1,4),true,(112149/1000000)⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[202, 41, 240, 15, 244, 21, 209],⟨areaIndex (3,7,8),true,(100509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[202, 215, 13, 245, 9, 223, 4],⟨areaIndex (2,8,9),true,(150703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[203, 216, 14, 246, 242, 212, 13],⟨areaIndex (7,8,9),true,(98481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[203, 216, 46, 247, 12, 233, 7],⟨areaIndex (1,8,9),true,(29693/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[203, 218, 9, 26, 257, 31, 246],⟨areaIndex (0,5,8),true,(185213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[40, 211, 232, 18, 244, 37, 26],⟨areaIndex (2,3,7),true,(94101/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[41, 212, 233, 19, 240, 9, 4],⟨areaIndex (2,7,9),true,(7153/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[204, 31, 227, 1, 244, 40, 236],⟨areaIndex (1,5,7),true,(160683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[205, 32, 228, 2, 205],⟨areaIndex (3,4,7),false,(58837/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(58837/100000)⟩, ⟨areaIndex (1,5,7),true,(160683/1000000)⟩, ⟨areaIndex (2,7,9),true,(7153/50000)⟩,
   ⟨areaIndex (2,3,7),true,(94101/500000)⟩, ⟨areaIndex (0,5,8),true,(185213/1000000)⟩, ⟨areaIndex (1,8,9),true,(29693/200000)⟩,
   ⟨areaIndex (7,8,9),true,(98481/1000000)⟩, ⟨areaIndex (2,8,9),true,(150703/1000000)⟩, ⟨areaIndex (3,7,8),true,(100509/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(112149/1000000)⟩, ⟨areaIndex (2,5,9),true,(194349/500000)⟩, ⟨areaIndex (2,5,8),true,(295821/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[206, 33, 229, 3, 181, 225],⟨areaIndex (3,5,7),false,(593567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[182, 223, 12, 31, 207, 231],⟨areaIndex (2,4,8),false,(620159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 217, 229, 231, 266, 11, 40],⟨areaIndex (0,1,7),true,(16143/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[2, 31, 11, 225, 211, 241, 18],⟨areaIndex (1,4,8),false,(329019/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 32, 12, 226, 235, 14, 6],⟨areaIndex (2,8,9),true,(75457/500000)⟩⟩, .regular ⟨.polynomial 23,[241, 13],⟨areaIndex (1,3,4),true,(700359/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[242, 14],⟨areaIndex (1,3,5),true,(700359/1000000)⟩⟩, .regular ⟨.polynomial 25,[234, 15],⟨areaIndex (2,3,4),true,(700359/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[235, 16],⟨areaIndex (2,3,5),true,(700359/1000000)⟩⟩, .regular ⟨.polynomial 38,[6, 36, 35],⟨areaIndex (0,1,3),true,(5869/15625)⟩⟩,
   .regular ⟨.polynomial 27,[7, 260, 246],⟨areaIndex (0,1,8),true,(39393/125000)⟩⟩, .regular ⟨.polynomial 28,[35, 38, 14],⟨areaIndex (0,2,3),true,(392263/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(392263/1000000)⟩, ⟨areaIndex (0,1,8),true,(39393/125000)⟩, ⟨areaIndex (0,1,3),true,(5869/15625)⟩,
   ⟨areaIndex (2,3,5),true,(700359/1000000)⟩, ⟨areaIndex (2,3,4),true,(700359/1000000)⟩, ⟨areaIndex (1,3,5),true,(700359/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(700359/1000000)⟩, ⟨areaIndex (2,8,9),true,(75457/500000)⟩, ⟨areaIndex (1,4,8),false,(329019/500000)⟩,
   ⟨areaIndex (0,1,7),true,(16143/125000)⟩, ⟨areaIndex (2,4,8),false,(620159/1000000)⟩, ⟨areaIndex (3,5,7),false,(593567/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 30,[265, 16, 234],⟨areaIndex (0,3,5),true,(371213/1000000)⟩⟩, .regular ⟨.polynomial 31,[14, 249, 41],⟨areaIndex (1,5,8),true,(87959/250000)⟩⟩,
   .regular ⟨.polynomial 48,[243, 16, 34],⟨areaIndex (2,4,9),true,(189547/500000)⟩⟩, .regular ⟨.polynomial 32,[238, 23, 230],⟨areaIndex (3,4,7),true,(286509/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[238, 24, 44],⟨areaIndex (3,5,7),true,(145831/500000)⟩⟩, .regular ⟨.polynomial 5,[11, 25, 43, 240, 17],⟨areaIndex (1,3,8),true,(8871/62500)⟩⟩,
   .regular ⟨.polynomial 6,[10, 26, 21, 241, 18],⟨areaIndex (2,3,8),true,(149387/1000000)⟩⟩, .regular ⟨.polynomial 33,[281, 10, 6, 265, 226],⟨areaIndex (0,2,5),true,(20129/200000)⟩⟩,
   .regular ⟨.polynomial 34,[21, 273, 256, 7, 6, 47, 233],⟨areaIndex (5,7,8),true,(98301/1000000)⟩⟩, .regular ⟨.polynomial 10,[240, 280, 270, 13, 273, 250, 225],⟨areaIndex (0,3,7),true,(52711/500000)⟩⟩,
   .regular ⟨.polynomial 11,[30, 269, 258, 14, 4, 251, 20],⟨areaIndex (1,3,7),true,(17673/125000)⟩⟩, .regular ⟨.polynomial 49,[259, 8, 29, 270, 28, 252, 21],⟨areaIndex (1,7,9),true,(93881/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(93881/1000000)⟩, ⟨areaIndex (1,3,7),true,(17673/125000)⟩, ⟨areaIndex (0,3,7),true,(52711/500000)⟩,
   ⟨areaIndex (5,7,8),true,(98301/1000000)⟩, ⟨areaIndex (0,2,5),true,(20129/200000)⟩, ⟨areaIndex (2,3,8),true,(149387/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(8871/62500)⟩, ⟨areaIndex (3,5,7),true,(145831/500000)⟩, ⟨areaIndex (3,4,7),true,(286509/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(189547/500000)⟩, ⟨areaIndex (1,5,8),true,(87959/250000)⟩, ⟨areaIndex (0,3,5),true,(371213/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 39,[14, 253, 40, 269, 33, 27, 232],⟨areaIndex (0,2,7),true,(9909/100000)⟩⟩, .regular ⟨.polynomial 12,[250, 270, 263, 28, 18, 254, 233],⟨areaIndex (2,5,7),true,(104733/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[273, 9, 255, 19, 271, 251, 207],⟨areaIndex (1,4,7),true,(111253/1000000)⟩⟩, .regular ⟨.polynomial 36,[15, 244, 14, 255, 7, 250, 208],⟨areaIndex (0,4,8),true,(20591/125000)⟩⟩,
   .regular ⟨.polynomial 14,[20, 277, 44, 30, 287, 247, 240],⟨areaIndex (4,7,9),true,(71709/500000)⟩⟩, .regular ⟨.polynomial 46,[20, 278, 16, 31, 9, 248, 241],⟨areaIndex (5,7,9),true,(141877/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[27, 279, 6],⟨areaIndex (0,1,9),true,(12641/40000)⟩⟩, .regular ⟨.polynomial 17,[284, 3, 254],⟨areaIndex (0,3,4),true,(43841/125000)⟩⟩,
   .regular ⟨.polynomial 41,[240, 9, 16],⟨areaIndex (1,4,7),false,(29153/62500)⟩⟩, .regular ⟨.polynomial 19,[6, 269, 248],⟨areaIndex (1,4,8),true,(297253/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[35, 10, 4],⟨areaIndex (1,5,9),true,(396441/1000000)⟩⟩, .regular ⟨.polynomial 20,[264, 37, 6],⟨areaIndex (2,4,9),true,(189739/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(189739/500000)⟩, ⟨areaIndex (1,5,9),true,(396441/1000000)⟩, ⟨areaIndex (1,4,8),true,(297253/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(29153/62500)⟩, ⟨areaIndex (0,3,4),true,(43841/125000)⟩, ⟨areaIndex (0,1,9),true,(12641/40000)⟩,
   ⟨areaIndex (5,7,9),true,(141877/1000000)⟩, ⟨areaIndex (4,7,9),true,(71709/500000)⟩, ⟨areaIndex (0,4,8),true,(20591/125000)⟩,
   ⟨areaIndex (1,4,7),true,(111253/1000000)⟩, ⟨areaIndex (2,5,7),true,(104733/1000000)⟩, ⟨areaIndex (0,2,7),true,(9909/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 21,[10, 263, 15],⟨areaIndex (2,5,8),true,(148017/500000)⟩⟩, .regular ⟨.polynomial 51,[11, 39, 7],⟨areaIndex (2,5,9),true,(38967/100000)⟩⟩,
   .support 42 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [27, 34] ⟨areaIndex (0,1,4),true,(112429/1000000)⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[250, 41, 288, 14, 292, 20, 257],⟨areaIndex (3,7,8),true,(25139/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[250, 263, 12, 293, 289, 259, 11],⟨areaIndex (7,8,9),true,(98523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[250, 263, 45, 294, 10, 280, 6],⟨areaIndex (1,8,9),true,(1189/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[250, 265, 8, 24, 304, 29, 293],⟨areaIndex (0,5,8),true,(185469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[39, 258, 279, 16, 291, 35, 24],⟨areaIndex (2,3,7),true,(18837/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[40, 259, 280, 17, 287, 8, 39],⟨areaIndex (2,7,9),true,(143279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[251, 29, 274, 1, 291, 38, 283],⟨areaIndex (1,5,7),true,(80349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[252, 30, 275, 2, 252],⟨areaIndex (3,4,7),false,(294101/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[253, 31, 276, 3, 228, 272],⟨areaIndex (3,5,7),false,(296687/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(296687/500000)⟩, ⟨areaIndex (3,4,7),false,(294101/500000)⟩, ⟨areaIndex (1,5,7),true,(80349/500000)⟩,
   ⟨areaIndex (2,7,9),true,(143279/1000000)⟩, ⟨areaIndex (2,3,7),true,(18837/100000)⟩, ⟨areaIndex (0,5,8),true,(185469/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(1189/8000)⟩, ⟨areaIndex (7,8,9),true,(98523/1000000)⟩, ⟨areaIndex (3,7,8),true,(25139/250000)⟩,
   ⟨areaIndex (0,1,4),true,(112429/1000000)⟩, ⟨areaIndex (2,5,9),true,(38967/100000)⟩, ⟨areaIndex (2,5,8),true,(148017/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[229, 270, 11, 29, 254, 278],⟨areaIndex (2,4,8),false,(123957/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 264, 276, 278, 313, 10, 38],⟨areaIndex (0,1,7),true,(4039/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[2, 29, 10, 272, 258, 288, 17],⟨areaIndex (1,4,8),false,(657813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 30, 11, 273, 282, 13, 6],⟨areaIndex (2,8,9),true,(30231/200000)⟩⟩,
   .regular ⟨.polynomial 23,[288, 12],⟨areaIndex (1,3,4),true,(350203/500000)⟩⟩, .regular ⟨.polynomial 24,[289, 13],⟨areaIndex (1,3,5),true,(350203/500000)⟩⟩,
   .regular ⟨.polynomial 25,[281, 14],⟨areaIndex (2,3,4),true,(350203/500000)⟩⟩, .regular ⟨.polynomial 26,[282, 15],⟨areaIndex (2,3,5),true,(350203/500000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 34, 33],⟨areaIndex (0,1,3),true,(188027/500000)⟩⟩, .regular ⟨.polynomial 27,[7, 307, 293],⟨areaIndex (0,1,8),true,(19703/62500)⟩⟩,
   .regular ⟨.polynomial 28,[33, 36, 14],⟨areaIndex (0,2,3),true,(196441/500000)⟩⟩, .regular ⟨.polynomial 30,[312, 16, 281],⟨areaIndex (0,3,5),true,(371469/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(371469/1000000)⟩, ⟨areaIndex (0,2,3),true,(196441/500000)⟩, ⟨areaIndex (0,1,8),true,(19703/62500)⟩,
   ⟨areaIndex (0,1,3),true,(188027/500000)⟩, ⟨areaIndex (2,3,5),true,(350203/500000)⟩, ⟨areaIndex (2,3,4),true,(350203/500000)⟩,
   ⟨areaIndex (1,3,5),true,(350203/500000)⟩, ⟨areaIndex (1,3,4),true,(350203/500000)⟩, ⟨areaIndex (2,8,9),true,(30231/200000)⟩,
   ⟨areaIndex (1,4,8),false,(657813/1000000)⟩, ⟨areaIndex (0,1,7),true,(4039/31250)⟩, ⟨areaIndex (2,4,8),false,(123957/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 31,[14, 296, 39],⟨areaIndex (1,5,8),true,(351999/1000000)⟩⟩, .regular ⟨.polynomial 48,[290, 16, 32],⟨areaIndex (2,4,9),true,(379697/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[285, 22, 277],⟨areaIndex (3,4,7),true,(71639/250000)⟩⟩, .regular ⟨.polynomial 44,[285, 23, 42],⟨areaIndex (3,5,7),true,(291857/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 24, 41, 287, 17],⟨areaIndex (1,3,8),true,(142091/1000000)⟩⟩, .regular ⟨.polynomial 6,[10, 25, 21, 288, 18],⟨areaIndex (2,3,8),true,(1869/12500)⟩⟩,
   .regular ⟨.polynomial 33,[328, 10, 6, 312, 273],⟨areaIndex (0,2,5),true,(100673/1000000)⟩⟩, .regular ⟨.polynomial 34,[21, 320, 303, 7, 6, 45, 280],⟨areaIndex (5,7,8),true,(19671/200000)⟩⟩,
   .regular ⟨.polynomial 10,[287, 327, 317, 13, 320, 297, 272],⟨areaIndex (0,3,7),true,(105427/1000000)⟩⟩, .regular ⟨.polynomial 11,[29, 316, 305, 14, 4, 298, 20],⟨areaIndex (1,3,7),true,(141507/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[306, 8, 29, 317, 28, 299, 21],⟨areaIndex (1,7,9),true,(94059/1000000)⟩⟩, .regular ⟨.polynomial 39,[14, 300, 39, 316, 32, 27, 279],⟨areaIndex (0,2,7),true,(12407/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(12407/125000)⟩, ⟨areaIndex (1,7,9),true,(94059/1000000)⟩, ⟨areaIndex (1,3,7),true,(141507/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(105427/1000000)⟩, ⟨areaIndex (5,7,8),true,(19671/200000)⟩, ⟨areaIndex (0,2,5),true,(100673/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(1869/12500)⟩, ⟨areaIndex (1,3,8),true,(142091/1000000)⟩, ⟨areaIndex (3,5,7),true,(291857/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(71639/250000)⟩, ⟨areaIndex (2,4,9),true,(379697/1000000)⟩, ⟨areaIndex (1,5,8),true,(351999/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 12,[297, 317, 310, 28, 18, 301, 280],⟨areaIndex (2,5,7),true,(52379/500000)⟩⟩, .regular ⟨.polynomial 45,[320, 9, 302, 19, 318, 298, 254],⟨areaIndex (1,4,7),true,(55639/500000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 291, 14, 302, 7, 297, 255],⟨areaIndex (0,4,8),true,(164873/1000000)⟩⟩, .regular ⟨.polynomial 14,[20, 324, 43, 30, 334, 294, 287],⟨areaIndex (4,7,9),true,(14357/100000)⟩⟩,
   .regular ⟨.polynomial 46,[20, 325, 16, 31, 9, 295, 288],⟨areaIndex (5,7,9),true,(2219/15625)⟩⟩, .regular ⟨.polynomial 50,[27, 326, 6],⟨areaIndex (0,1,9),true,(316307/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[331, 3, 301],⟨areaIndex (0,3,4),true,(350873/1000000)⟩⟩, .regular ⟨.polynomial 41,[287, 9, 16],⟨areaIndex (1,4,7),false,(233139/500000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 316, 295],⟨areaIndex (1,4,8),true,(148639/500000)⟩⟩, .regular ⟨.polynomial 47,[35, 10, 4],⟨areaIndex (1,5,9),true,(396773/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[311, 37, 6],⟨areaIndex (2,4,9),true,(379849/1000000)⟩⟩, .regular ⟨.polynomial 21,[10, 310, 15],⟨areaIndex (2,5,8),true,(296113/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(296113/1000000)⟩, ⟨areaIndex (2,4,9),true,(379849/1000000)⟩, ⟨areaIndex (1,5,9),true,(396773/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(148639/500000)⟩, ⟨areaIndex (1,4,7),false,(233139/500000)⟩, ⟨areaIndex (0,3,4),true,(350873/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(316307/1000000)⟩, ⟨areaIndex (5,7,9),true,(2219/15625)⟩, ⟨areaIndex (4,7,9),true,(14357/100000)⟩,
   ⟨areaIndex (0,4,8),true,(164873/1000000)⟩, ⟨areaIndex (1,4,7),true,(55639/500000)⟩, ⟨areaIndex (2,5,7),true,(52379/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 51,[11, 39, 7],⟨areaIndex (2,5,9),true,(390053/1000000)⟩⟩, .support 42 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [27, 34] ⟨areaIndex (0,1,4),true,(14067/125000)⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[297, 41, 335, 14, 339, 20, 304],⟨areaIndex (3,7,8),true,(50287/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[297, 310, 12, 340, 336, 306, 11],⟨areaIndex (7,8,9),true,(4927/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[297, 310, 45, 341, 10, 327, 6],⟨areaIndex (1,8,9),true,(14869/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[297, 312, 8, 24, 351, 29, 340],⟨areaIndex (0,5,8),true,(92781/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[39, 305, 326, 16, 338, 35, 24],⟨areaIndex (2,3,7),true,(94217/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[40, 306, 327, 17, 334, 8, 39],⟨areaIndex (2,7,9),true,(143391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[298, 29, 321, 1, 338, 38, 330],⟨areaIndex (1,5,7),true,(2511/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[299, 30, 322, 2, 299],⟨areaIndex (3,4,7),false,(294069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[300, 31, 323, 3, 275, 319],⟨areaIndex (3,5,7),false,(5933/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[276, 317, 11, 29, 301, 325],⟨areaIndex (2,4,8),false,(309821/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(309821/500000)⟩, ⟨areaIndex (3,5,7),false,(5933/10000)⟩, ⟨areaIndex (3,4,7),false,(294069/500000)⟩,
   ⟨areaIndex (1,5,7),true,(2511/15625)⟩, ⟨areaIndex (2,7,9),true,(143391/1000000)⟩, ⟨areaIndex (2,3,7),true,(94217/500000)⟩,
   ⟨areaIndex (0,5,8),true,(92781/500000)⟩, ⟨areaIndex (1,8,9),true,(14869/100000)⟩, ⟨areaIndex (7,8,9),true,(4927/50000)⟩,
   ⟨areaIndex (3,7,8),true,(50287/500000)⟩, ⟨areaIndex (0,1,4),true,(14067/125000)⟩, ⟨areaIndex (2,5,9),true,(390053/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 311, 323, 325, 360, 10, 38],⟨areaIndex (0,1,7),true,(16161/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[2, 29, 10, 319, 305, 335, 17],⟨areaIndex (1,4,8),false,(328863/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 30, 11, 320, 329, 13, 6],⟨areaIndex (2,8,9),true,(75627/500000)⟩⟩, .regular ⟨.polynomial 23,[335, 12],⟨areaIndex (1,3,4),true,(87553/125000)⟩⟩,
   .regular ⟨.polynomial 24,[336, 13],⟨areaIndex (1,3,5),true,(87553/125000)⟩⟩, .regular ⟨.polynomial 25,[328, 14],⟨areaIndex (2,3,4),true,(87553/125000)⟩⟩,
   .regular ⟨.polynomial 26,[329, 15],⟨areaIndex (2,3,5),true,(87553/125000)⟩⟩, .regular ⟨.polynomial 38,[6, 34, 33],⟨areaIndex (0,1,3),true,(188111/500000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 354, 340],⟨areaIndex (0,1,8),true,(39411/125000)⟩⟩, .regular ⟨.polynomial 28,[33, 36, 14],⟨areaIndex (0,2,3),true,(393117/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[359, 16, 328],⟨areaIndex (0,3,5),true,(185781/500000)⟩⟩, .regular ⟨.polynomial 31,[14, 343, 39],⟨areaIndex (1,5,8),true,(352059/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(352059/1000000)⟩, ⟨areaIndex (0,3,5),true,(185781/500000)⟩, ⟨areaIndex (0,2,3),true,(393117/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(39411/125000)⟩, ⟨areaIndex (0,1,3),true,(188111/500000)⟩, ⟨areaIndex (2,3,5),true,(87553/125000)⟩,
   ⟨areaIndex (2,3,4),true,(87553/125000)⟩, ⟨areaIndex (1,3,5),true,(87553/125000)⟩, ⟨areaIndex (1,3,4),true,(87553/125000)⟩,
   ⟨areaIndex (2,8,9),true,(75627/500000)⟩, ⟨areaIndex (1,4,8),false,(328863/500000)⟩, ⟨areaIndex (0,1,7),true,(16161/125000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 48,[337, 16, 32],⟨areaIndex (2,4,9),true,(379961/1000000)⟩⟩, .regular ⟨.polynomial 32,[332, 22, 324],⟨areaIndex (3,4,7),true,(143287/500000)⟩⟩,
   .regular ⟨.polynomial 44,[332, 23, 42],⟨areaIndex (3,5,7),true,(291929/1000000)⟩⟩, .regular ⟨.polynomial 5,[11, 24, 41, 334, 17],⟨areaIndex (1,3,8),true,(142151/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[10, 25, 21, 335, 18],⟨areaIndex (2,3,8),true,(149571/1000000)⟩⟩, .regular ⟨.polynomial 33,[375, 10, 6, 359, 320],⟨areaIndex (0,2,5),true,(25171/250000)⟩⟩,
   .regular ⟨.polynomial 34,[21, 367, 350, 7, 6, 45, 327],⟨areaIndex (5,7,8),true,(787/8000)⟩⟩, .regular ⟨.polynomial 10,[334, 374, 364, 13, 367, 344, 319],⟨areaIndex (0,3,7),true,(105429/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[29, 363, 352, 14, 4, 345, 20],⟨areaIndex (1,3,7),true,(70777/500000)⟩⟩, .regular ⟨.polynomial 49,[353, 8, 29, 364, 28, 346, 21],⟨areaIndex (1,7,9),true,(94133/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 347, 39, 363, 32, 27, 326],⟨areaIndex (0,2,7),true,(99319/1000000)⟩⟩, .regular ⟨.polynomial 12,[344, 364, 357, 28, 18, 348, 327],⟨areaIndex (2,5,7),true,(104767/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(104767/1000000)⟩, ⟨areaIndex (0,2,7),true,(99319/1000000)⟩, ⟨areaIndex (1,7,9),true,(94133/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(70777/500000)⟩, ⟨areaIndex (0,3,7),true,(105429/1000000)⟩, ⟨areaIndex (5,7,8),true,(787/8000)⟩,
   ⟨areaIndex (0,2,5),true,(25171/250000)⟩, ⟨areaIndex (2,3,8),true,(149571/1000000)⟩, ⟨areaIndex (1,3,8),true,(142151/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(291929/1000000)⟩, ⟨areaIndex (3,4,7),true,(143287/500000)⟩, ⟨areaIndex (2,4,9),true,(379961/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 45,[367, 9, 349, 19, 365, 345, 301],⟨areaIndex (1,4,7),true,(111287/1000000)⟩⟩, .regular ⟨.polynomial 36,[15, 338, 14, 349, 7, 344, 302],⟨areaIndex (0,4,8),true,(164927/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[20, 371, 43, 30, 381, 341, 334],⟨areaIndex (4,7,9),true,(71819/500000)⟩⟩, .regular ⟨.polynomial 46,[20, 372, 16, 31, 9, 342, 335],⟨areaIndex (5,7,9),true,(444/3125)⟩⟩,
   .regular ⟨.polynomial 50,[27, 373, 6],⟨areaIndex (0,1,9),true,(316421/1000000)⟩⟩, .regular ⟨.polynomial 17,[378, 3, 348],⟨areaIndex (0,3,4),true,(350927/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[334, 9, 16],⟨areaIndex (1,4,7),false,(466213/1000000)⟩⟩, .regular ⟨.polynomial 19,[6, 363, 342],⟨areaIndex (1,4,8),true,(297287/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[35, 10, 4],⟨areaIndex (1,5,9),true,(396917/1000000)⟩⟩, .regular ⟨.polynomial 20,[358, 37, 6],⟨areaIndex (2,4,9),true,(380029/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[10, 357, 15],⟨areaIndex (2,5,8),true,(148071/500000)⟩⟩, .regular ⟨.polynomial 51,[11, 39, 7],⟨areaIndex (2,5,9),true,(195119/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(195119/500000)⟩, ⟨areaIndex (2,5,8),true,(148071/500000)⟩, ⟨areaIndex (2,4,9),true,(380029/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(396917/1000000)⟩, ⟨areaIndex (1,4,8),true,(297287/1000000)⟩, ⟨areaIndex (1,4,7),false,(466213/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(350927/1000000)⟩, ⟨areaIndex (0,1,9),true,(316421/1000000)⟩, ⟨areaIndex (5,7,9),true,(444/3125)⟩,
   ⟨areaIndex (4,7,9),true,(71819/500000)⟩, ⟨areaIndex (0,4,8),true,(164927/1000000)⟩, ⟨areaIndex (1,4,7),true,(111287/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.support 42 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [27, 34] ⟨areaIndex (0,1,4),true,(112577/1000000)⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[344, 41, 382, 14, 386, 20, 351],⟨areaIndex (3,7,8),true,(5029/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[344, 357, 12, 387, 383, 353, 11],⟨areaIndex (7,8,9),true,(98547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[344, 357, 45, 388, 10, 374, 6],⟨areaIndex (1,8,9),true,(74359/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[344, 359, 8, 24, 398, 29, 387],⟨areaIndex (0,5,8),true,(46399/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[39, 352, 373, 16, 385, 35, 24],⟨areaIndex (2,3,7),true,(188459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[40, 353, 374, 17, 381, 8, 39],⟨areaIndex (2,7,9),true,(143441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[345, 29, 368, 1, 385, 38, 377],⟨areaIndex (1,5,7),true,(160707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[346, 30, 369, 2, 346],⟨areaIndex (3,4,7),false,(588113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[347, 31, 370, 3, 322, 366],⟨areaIndex (3,5,7),false,(593271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[323, 364, 11, 29, 348, 372],⟨areaIndex (2,4,8),false,(619587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 358, 370, 372, 407, 10, 38],⟨areaIndex (0,1,7),true,(129303/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(129303/1000000)⟩, ⟨areaIndex (2,4,8),false,(619587/1000000)⟩, ⟨areaIndex (3,5,7),false,(593271/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(588113/1000000)⟩, ⟨areaIndex (1,5,7),true,(160707/1000000)⟩, ⟨areaIndex (2,7,9),true,(143441/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(188459/1000000)⟩, ⟨areaIndex (0,5,8),true,(46399/250000)⟩, ⟨areaIndex (1,8,9),true,(74359/500000)⟩,
   ⟨areaIndex (7,8,9),true,(98547/1000000)⟩, ⟨areaIndex (3,7,8),true,(5029/50000)⟩, ⟨areaIndex (0,1,4),true,(112577/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[2, 29, 10, 366, 352, 382, 17],⟨areaIndex (1,4,8),false,(328847/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 30, 11, 367, 376, 13, 6],⟨areaIndex (2,8,9),true,(151299/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[382, 12],⟨areaIndex (1,3,4),true,(70043/100000)⟩⟩, .regular ⟨.polynomial 24,[383, 13],⟨areaIndex (1,3,5),true,(70043/100000)⟩⟩,
   .regular ⟨.polynomial 25,[375, 14],⟨areaIndex (2,3,4),true,(70043/100000)⟩⟩, .regular ⟨.polynomial 26,[376, 15],⟨areaIndex (2,3,5),true,(70043/100000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 34, 33],⟨areaIndex (0,1,3),true,(188143/500000)⟩⟩, .regular ⟨.polynomial 27,[7, 401, 387],⟨areaIndex (0,1,8),true,(315303/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[33, 36, 14],⟨areaIndex (0,2,3),true,(393207/1000000)⟩⟩, .regular ⟨.polynomial 30,[406, 16, 375],⟨areaIndex (0,3,5),true,(92899/250000)⟩⟩,
   .regular ⟨.polynomial 31,[14, 390, 39],⟨areaIndex (1,5,8),true,(176041/500000)⟩⟩, .regular ⟨.polynomial 48,[384, 16, 32],⟨areaIndex (2,4,9),true,(380079/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(380079/1000000)⟩, ⟨areaIndex (1,5,8),true,(176041/500000)⟩, ⟨areaIndex (0,3,5),true,(92899/250000)⟩,
   ⟨areaIndex (0,2,3),true,(393207/1000000)⟩, ⟨areaIndex (0,1,8),true,(315303/1000000)⟩, ⟨areaIndex (0,1,3),true,(188143/500000)⟩,
   ⟨areaIndex (2,3,5),true,(70043/100000)⟩, ⟨areaIndex (2,3,4),true,(70043/100000)⟩, ⟨areaIndex (1,3,5),true,(70043/100000)⟩,
   ⟨areaIndex (1,3,4),true,(70043/100000)⟩, ⟨areaIndex (2,8,9),true,(151299/1000000)⟩, ⟨areaIndex (1,4,8),false,(328847/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 32,[379, 22, 371],⟨areaIndex (3,4,7),true,(14329/50000)⟩⟩, .regular ⟨.polynomial 44,[379, 23, 42],⟨areaIndex (3,5,7),true,(58391/200000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 24, 41, 381, 17],⟨areaIndex (1,3,8),true,(35543/250000)⟩⟩, .regular ⟨.polynomial 6,[10, 25, 21, 382, 18],⟨areaIndex (2,3,8),true,(14959/100000)⟩⟩,
   .regular ⟨.polynomial 33,[422, 10, 6, 406, 367],⟨areaIndex (0,2,5),true,(100687/1000000)⟩⟩, .regular ⟨.polynomial 34,[21, 414, 397, 7, 6, 45, 374],⟨areaIndex (5,7,8),true,(49191/500000)⟩⟩,
   .regular ⟨.polynomial 10,[381, 421, 411, 13, 414, 391, 366],⟨areaIndex (0,3,7),true,(10543/100000)⟩⟩, .regular ⟨.polynomial 11,[29, 410, 399, 14, 4, 392, 20],⟨areaIndex (1,3,7),true,(141571/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[400, 8, 29, 411, 28, 393, 21],⟨areaIndex (1,7,9),true,(23541/250000)⟩⟩, .regular ⟨.polynomial 39,[14, 394, 39, 410, 32, 27, 373],⟨areaIndex (0,2,7),true,(99343/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[391, 411, 404, 28, 18, 395, 374],⟨areaIndex (2,5,7),true,(104771/1000000)⟩⟩, .regular ⟨.polynomial 45,[414, 9, 396, 19, 412, 392, 348],⟨areaIndex (1,4,7),true,(11129/100000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(11129/100000)⟩, ⟨areaIndex (2,5,7),true,(104771/1000000)⟩, ⟨areaIndex (0,2,7),true,(99343/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(23541/250000)⟩, ⟨areaIndex (1,3,7),true,(141571/1000000)⟩, ⟨areaIndex (0,3,7),true,(10543/100000)⟩,
   ⟨areaIndex (5,7,8),true,(49191/500000)⟩, ⟨areaIndex (0,2,5),true,(100687/1000000)⟩, ⟨areaIndex (2,3,8),true,(14959/100000)⟩,
   ⟨areaIndex (1,3,8),true,(35543/250000)⟩, ⟨areaIndex (3,5,7),true,(58391/200000)⟩, ⟨areaIndex (3,4,7),true,(14329/50000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 36,[15, 385, 14, 396, 7, 391, 349],⟨areaIndex (0,4,8),true,(164947/1000000)⟩⟩, .regular ⟨.polynomial 14,[20, 418, 43, 30, 428, 388, 381],⟨areaIndex (4,7,9),true,(143667/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[20, 419, 16, 31, 9, 389, 382],⟨areaIndex (5,7,9),true,(142107/1000000)⟩⟩, .regular ⟨.polynomial 50,[27, 420, 6],⟨areaIndex (0,1,9),true,(316467/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 408, 387],⟨areaIndex (1,4,8),true,(29729/100000)⟩⟩, .regular ⟨.polynomial 52,[33, 409, 11],⟨areaIndex (1,5,8),true,(352089/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[34, 9, 3],⟨areaIndex (1,5,9),true,(198489/500000)⟩⟩, .regular ⟨.polynomial 20,[404, 36, 5],⟨areaIndex (2,4,9),true,(95027/250000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 403, 14],⟨areaIndex (2,5,8),true,(296153/1000000)⟩⟩, .support 42 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [25, 32] ⟨areaIndex (0,1,4),true,(7037/62500)⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[389, 39, 427, 12, 431, 18, 396],⟨areaIndex (3,7,8),true,(100583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[389, 402, 10, 432, 428, 398, 9],⟨areaIndex (7,8,9),true,(1971/20000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(1971/20000)⟩, ⟨areaIndex (3,7,8),true,(100583/1000000)⟩, ⟨areaIndex (0,1,4),true,(7037/62500)⟩,
   ⟨areaIndex (2,5,8),true,(296153/1000000)⟩, ⟨areaIndex (2,4,9),true,(95027/250000)⟩, ⟨areaIndex (1,5,9),true,(198489/500000)⟩,
   ⟨areaIndex (1,5,8),true,(352089/1000000)⟩, ⟨areaIndex (1,4,8),true,(29729/100000)⟩, ⟨areaIndex (0,1,9),true,(316467/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(142107/1000000)⟩, ⟨areaIndex (4,7,9),true,(143667/1000000)⟩, ⟨areaIndex (0,4,8),true,(164947/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[389, 402, 43, 433, 8, 419, 5],⟨areaIndex (1,8,9),true,(148729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[389, 404, 8, 22, 443, 27, 432],⟨areaIndex (0,5,8),true,(23201/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[37, 397, 418, 14, 430, 33, 22],⟨areaIndex (2,3,7),true,(47117/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[38, 398, 419, 15, 426, 7, 37],⟨areaIndex (2,7,9),true,(71731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[390, 27, 413, 1, 390],⟨areaIndex (3,4,7),false,(73513/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[366, 407, 8, 25, 391, 415],⟨areaIndex (2,4,8),false,(309783/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 401, 413, 415, 450, 8, 34],⟨areaIndex (0,1,7),true,(129309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 402, 8, 410, 40, 23],⟨areaIndex (1,3,8),true,(142181/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[424, 9],⟨areaIndex (1,3,4),true,(700433/1000000)⟩⟩, .regular ⟨.polynomial 24,[425, 10],⟨areaIndex (1,3,5),true,(700433/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[417, 11],⟨areaIndex (2,3,4),true,(700433/1000000)⟩⟩, .regular ⟨.polynomial 26,[418, 12],⟨areaIndex (2,3,5),true,(700433/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(700433/1000000)⟩, ⟨areaIndex (2,3,4),true,(700433/1000000)⟩, ⟨areaIndex (1,3,5),true,(700433/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(700433/1000000)⟩, ⟨areaIndex (1,3,8),true,(142181/1000000)⟩, ⟨areaIndex (0,1,7),true,(129309/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(309783/500000)⟩, ⟨areaIndex (3,4,7),false,(73513/125000)⟩, ⟨areaIndex (2,7,9),true,(71731/500000)⟩,
   ⟨areaIndex (2,3,7),true,(47117/250000)⟩, ⟨areaIndex (0,5,8),true,(23201/125000)⟩, ⟨areaIndex (1,8,9),true,(148729/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 30,[445, 10, 414],⟨areaIndex (0,3,5),true,(46451/125000)⟩⟩, .regular ⟨.polynomial 48,[422, 9, 23],⟨areaIndex (2,4,9),true,(380129/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[27, 10, 23],⟨areaIndex (2,5,9),true,(19517/50000)⟩⟩, .regular ⟨.polynomial 32,[418, 16, 410],⟨areaIndex (3,4,7),true,(286583/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[418, 17, 34],⟨areaIndex (3,5,7),true,(58393/200000)⟩⟩, .regular ⟨.polynomial 33,[459, 5, 4, 443, 404],⟨areaIndex (0,2,5),true,(100689/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[0, 419, 5, 3, 379],⟨areaIndex (0,5,9),true,(681/4000)⟩⟩, .regular ⟨.polynomial 34,[59, 452, 435, 6, 25, 36, 412],⟨areaIndex (5,7,8),true,(19677/200000)⟩⟩,
   .regular ⟨.polynomial 11,[21, 447, 436, 9, 12, 429, 14],⟨areaIndex (1,3,7),true,(70789/500000)⟩⟩, .regular ⟨.polynomial 49,[437, 7, 21, 448, 20, 430, 15],⟨areaIndex (1,7,9),true,(94177/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[449, 5, 431, 12, 447, 427, 383],⟨areaIndex (1,4,7),true,(27823/250000)⟩⟩, .regular ⟨.polynomial 15,[16, 40, 2],⟨areaIndex (0,1,3),true,(376317/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(376317/1000000)⟩, ⟨areaIndex (1,4,7),true,(27823/250000)⟩, ⟨areaIndex (1,7,9),true,(94177/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(70789/500000)⟩, ⟨areaIndex (5,7,8),true,(19677/200000)⟩, ⟨areaIndex (0,5,9),true,(681/4000)⟩,
   ⟨areaIndex (0,2,5),true,(100689/1000000)⟩, ⟨areaIndex (3,5,7),true,(58393/200000)⟩, ⟨areaIndex (3,4,7),true,(286583/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(19517/50000)⟩, ⟨areaIndex (2,4,9),true,(380129/1000000)⟩, ⟨areaIndex (0,3,5),true,(46451/125000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 50,[17, 453, 2],⟨areaIndex (0,1,9),true,(158243/500000)⟩⟩, .regular ⟨.polynomial 41,[413, 4, 9],⟨areaIndex (1,4,7),false,(23309/50000)⟩⟩,
   .regular ⟨.polynomial 19,[3, 442, 421],⟨areaIndex (1,4,8),true,(74323/250000)⟩⟩, .regular ⟨.polynomial 52,[67, 443, 7],⟨areaIndex (1,5,8),true,(88023/250000)⟩⟩,
   .regular ⟨.polynomial 55,[430, 29, 8],⟨areaIndex (3,5,7),true,(4562/15625)⟩⟩, .regular ⟨.polynomial 22,[17],⟨areaIndex (3,4,5),false,(299567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[418, 14, 7, 9, 472, 17, 461],⟨areaIndex (0,5,7),true,(12767/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[419, 434, 4, 23, 473, 18, 462],⟨areaIndex (0,5,8),true,(185613/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(185613/1000000)⟩, ⟨areaIndex (0,5,7),true,(12767/100000)⟩, ⟨areaIndex (3,4,5),false,(299567/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(4562/15625)⟩, ⟨areaIndex (1,5,8),true,(88023/250000)⟩, ⟨areaIndex (1,4,8),true,(74323/250000)⟩,
   ⟨areaIndex (1,4,7),false,(23309/50000)⟩, ⟨areaIndex (0,1,9),true,(158243/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(376317/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(158243/500000)⟩,
   ⟨areaIndex (0,3,5),true,(46451/125000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(12767/100000)⟩, ⟨areaIndex (0,5,8),true,(185613/1000000)⟩, ⟨areaIndex (0,5,9),true,(681/4000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(700433/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(70789/500000)⟩, ⟨areaIndex (1,4,7),false,(23309/50000)⟩, ⟨areaIndex (1,4,8),true,(74323/250000)⟩,
   ⟨areaIndex (1,5,8),true,(88023/250000)⟩, ⟨areaIndex (2,3,4),true,(700433/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,5),false,(299567/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(286583/1000000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(4562/15625)⟩,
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
  have hsub : exported.all (state34.contains) = true := by decide +kernel
  intro e he
  exact hb35 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpmppStage0
