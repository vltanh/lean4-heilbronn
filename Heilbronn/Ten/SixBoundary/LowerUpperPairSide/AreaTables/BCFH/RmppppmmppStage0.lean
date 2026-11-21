module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmppppmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppppmmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(136721/250000)), ((21139/200000),(479911/1000000)), ((11363/20000),(881577/1000000)), ((26211/50000),(907/1000)), ((11363/20000),(881577/1000000)), ((572979/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((297131/1000000),(708787/1000000)), ((212863/1000000),(622081/1000000)), ((211197/1000000),(663091/1000000)), ((95629/200000),(887363/1000000)), ((181939/250000),(1)), ((119863/1000000),(582699/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(15258208737/20000000000)⟩, ⟨areaIndex (2,4,9),false,(8637/20000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(18943241/20000000)⟩, ⟨areaIndex (2,3,4),false,(8637/20000)⟩, ⟨areaIndex (1,5,9),false,(191178674161/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(115691536051/200000000000)⟩,
   ⟨areaIndex (0,1,9),false,(112814402493/200000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(4741791263/20000000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(11363/20000)⟩, ⟨areaIndex (0,2,3),true,(6991968591/20000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (15258208737/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (8637/20000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (18943241/20000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (8637/20000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (191178674161/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (115691536051/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (112814402493/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (4741791263/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (11363/20000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (6991968591/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(2,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,5,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,5,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,5,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,3,5,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨2,4,5,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨2,5,7,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨5,1,2,8,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨7,0,2,8,9⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨7,1,2,8,9⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨9,0,2,5,8⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨9,0,3,5,7⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 0 1 2 3 5 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 0 3 2 5 8 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 0 4 2 5 8 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 0 8 1 3 4 5

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 1 4 2 5 7 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 1 7 2 3 5 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 1 7 2 3 5 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 2 7 0 4 5 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 7 1 3 5 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 5 9 1 2 3 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 5 9 1 3 4 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 7 8 2 4 5 9

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,2,3,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,2,5,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (0,2,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,3,7,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,2,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (1,3,4,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (1,3,5,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,7,8,9)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (2,5,7,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def terms46 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((1),[(0,3,9),(0,8,9)]), ((1023/1000),[(0,3,9)]), ((1023/1000),[(3,8,9)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 3) (c := 4) (d := 8) (e := 0) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms49 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation51 : Relation := .fan (0,8,9) 7

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   clause46_holds S hbox hs,
   clause47_holds S hbox hs,
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 21],⟨areaIndex (7,8,9),false,(163061/1000000)⟩⟩, .regular ⟨.polynomial 1,[10, 43, 14],⟨areaIndex (0,5,8),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 32, 15],⟨areaIndex (1,5,8),false,(291947/500000)⟩⟩, .regular ⟨.polynomial 3,[3, 23, 16],⟨areaIndex (2,5,8),false,(576911/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[4, 27, 17],⟨areaIndex (2,8,9),false,(390911/1000000)⟩⟩, .regular ⟨.polynomial 4,[60, 50, 58, 55, 17],⟨areaIndex (0,2,5),true,(64877/500000)⟩⟩,
   .regular ⟨.polynomial 5,[61, 39, 59, 46, 13],⟨areaIndex (0,1,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 6,[62, 29, 1, 47, 18],⟨areaIndex (1,2,5),true,(33109/250000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 35, 48, 36, 8],⟨areaIndex (1,2,3),true,(100743/1000000)⟩⟩, .regular ⟨.polynomial 8,[38, 31, 36, 35, 12],⟨areaIndex (2,4,9),true,(4841/31250)⟩⟩,
   .regular ⟨.polynomial 9,[13, 5, 37, 33, 32],⟨areaIndex (2,3,8),false,(496123/1000000)⟩⟩, .regular ⟨.polynomial 10,[36, 33, 1, 34, 13],⟨areaIndex (2,8,9),true,(61119/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(61119/500000)⟩, ⟨areaIndex (2,3,8),false,(496123/1000000)⟩, ⟨areaIndex (2,4,9),true,(4841/31250)⟩,
   ⟨areaIndex (1,2,3),true,(100743/1000000)⟩, ⟨areaIndex (1,2,5),true,(33109/250000)⟩, ⟨areaIndex (0,1,9),true,(23583/250000)⟩,
   ⟨areaIndex (0,2,5),true,(64877/500000)⟩, ⟨areaIndex (2,8,9),false,(390911/1000000)⟩, ⟨areaIndex (2,5,8),false,(576911/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(291947/500000)⟩, ⟨areaIndex (0,5,8),false,(508137/1000000)⟩, ⟨areaIndex (7,8,9),false,(163061/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[36, 0, 34, 33, 8],⟨areaIndex (2,7,9),true,(6579/50000)⟩⟩, .regular ⟨.polynomial 12,[4, 30, 49, 41, 19],⟨areaIndex (2,3,8),true,(20501/100000)⟩⟩,
   .regular ⟨.polynomial 13,[42, 32, 41, 33, 18],⟨areaIndex (3,5,9),true,(84741/500000)⟩⟩, .regular ⟨.polynomial 14,[68, 37, 60, 7, 20],⟨areaIndex (0,2,5),true,(163671/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[0, 29, 61, 39, 16],⟨areaIndex (0,5,8),true,(219/800)⟩⟩, .regular ⟨.polynomial 16,[9, 30, 50, 40, 17],⟨areaIndex (1,5,8),true,(269943/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[46, 31, 41, 3, 18],⟨areaIndex (3,5,8),true,(7329/50000)⟩⟩, .regular ⟨.polynomial 18,[45, 32, 42, 35, 19],⟨areaIndex (4,5,8),true,(21413/125000)⟩⟩,
   .regular ⟨.polynomial 19,[64, 7, 63, 41, 19],⟨areaIndex (0,2,7),true,(64043/500000)⟩⟩, .regular ⟨.polynomial 20,[53, 8, 52, 42, 20],⟨areaIndex (1,2,7),true,(64043/500000)⟩⟩,
   .regular ⟨.polynomial 21,[15, 44, 67, 62, 27],⟨areaIndex (0,2,9),true,(136007/1000000)⟩⟩, .regular ⟨.polynomial 22,[32, 18, 0, 36, 45],⟨areaIndex (0,8,9),false,(119383/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(119383/250000)⟩, ⟨areaIndex (0,2,9),true,(136007/1000000)⟩, ⟨areaIndex (1,2,7),true,(64043/500000)⟩,
   ⟨areaIndex (0,2,7),true,(64043/500000)⟩, ⟨areaIndex (4,5,8),true,(21413/125000)⟩, ⟨areaIndex (3,5,8),true,(7329/50000)⟩,
   ⟨areaIndex (1,5,8),true,(269943/1000000)⟩, ⟨areaIndex (0,5,8),true,(219/800)⟩, ⟨areaIndex (0,2,5),true,(163671/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(84741/500000)⟩, ⟨areaIndex (2,3,8),true,(20501/100000)⟩, ⟨areaIndex (2,7,9),true,(6579/50000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[72, 38, 67, 9, 33],⟨areaIndex (3,7,9),true,(2127/20000)⟩⟩, .regular ⟨.polynomial 24,[52, 41, 47, 43, 26],⟨areaIndex (3,5,9),true,(3133/15625)⟩⟩,
   .regular ⟨.polynomial 25,[7, 81, 49, 80, 12, 79, 29],⟨areaIndex (0,1,8),true,(23341/200000)⟩⟩, .regular ⟨.polynomial 26,[22, 37, 50, 75, 40, 79, 49],⟨areaIndex (0,3,8),false,(168373/500000)⟩⟩,
   .regular ⟨.polynomial 27,[51, 74, 41, 79, 50, 75, 23],⟨areaIndex (0,4,5),true,(499399/1000000)⟩⟩, .regular ⟨.polynomial 28,[68, 12, 48, 2, 67, 76, 1],⟨areaIndex (1,4,5),true,(450701/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[54, 64, 51, 0, 53, 65, 38],⟨areaIndex (5,7,8),true,(98611/1000000)⟩⟩, .regular ⟨.polynomial 30,[59, 63, 12, 9, 54, 68, 20],⟨areaIndex (1,5,7),true,(44047/200000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 10, 54, 69, 59, 0, 35],⟨areaIndex (1,7,9),true,(58441/500000)⟩⟩, .regular ⟨.polynomial 32,[4, 54, 13, 12, 80, 57, 31],⟨areaIndex (2,4,7),true,(75801/500000)⟩⟩,
   .regular ⟨.polynomial 33,[72, 55, 15, 12, 70, 58, 31],⟨areaIndex (2,3,7),true,(187129/1000000)⟩⟩, .regular ⟨.polynomial 34,[26, 48, 71, 57, 76, 9, 40],⟨areaIndex (2,3,8),true,(54177/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(54177/200000)⟩, ⟨areaIndex (2,3,7),true,(187129/1000000)⟩, ⟨areaIndex (2,4,7),true,(75801/500000)⟩,
   ⟨areaIndex (1,7,9),true,(58441/500000)⟩, ⟨areaIndex (1,5,7),true,(44047/200000)⟩, ⟨areaIndex (5,7,8),true,(98611/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(450701/1000000)⟩, ⟨areaIndex (0,4,5),true,(499399/1000000)⟩, ⟨areaIndex (0,3,8),false,(168373/500000)⟩,
   ⟨areaIndex (0,1,8),true,(23341/200000)⟩, ⟨areaIndex (3,5,9),true,(3133/15625)⟩, ⟨areaIndex (3,7,9),true,(2127/20000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[75, 50, 71, 10, 73, 52, 41],⟨areaIndex (3,4,7),true,(124007/1000000)⟩⟩, .regular ⟨.polynomial 36,[53, 58, 59, 52, 27, 6, 39],⟨areaIndex (7,8,9),true,(115551/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[17, 87, 3],⟨areaIndex (0,2,3),true,(81643/200000)⟩⟩, .regular ⟨.polynomial 38,[50, 48, 61],⟨areaIndex (0,2,5),false,(152919/200000)⟩⟩,
   .regular ⟨.polynomial 39,[19, 84, 61],⟨areaIndex (0,2,8),true,(157043/500000)⟩⟩, .regular ⟨.polynomial 40,[90, 84, 16],⟨areaIndex (0,3,9),true,(5847/20000)⟩⟩,
   .regular ⟨.polynomial 41,[20, 74, 63],⟨areaIndex (1,2,8),true,(157043/500000)⟩⟩, .regular ⟨.polynomial 42,[80, 78, 6],⟨areaIndex (1,3,4),true,(310007/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[80, 26, 25],⟨areaIndex (1,3,5),true,(695523/1000000)⟩⟩, .regular ⟨.polynomial 44,[77, 12, 7],⟨areaIndex (1,8,9),true,(325433/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[70, 67, 15],⟨areaIndex (2,5,8),true,(284611/1000000)⟩⟩, .regular ⟨.polynomial 46,[73],⟨areaIndex (2,4,9),false,(153/500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,5,8),true,(284611/1000000)⟩, ⟨areaIndex (1,8,9),true,(325433/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(695523/1000000)⟩, ⟨areaIndex (1,3,4),true,(310007/1000000)⟩, ⟨areaIndex (1,2,8),true,(157043/500000)⟩,
   ⟨areaIndex (0,3,9),true,(5847/20000)⟩, ⟨areaIndex (0,2,8),true,(157043/500000)⟩, ⟨areaIndex (0,2,5),false,(152919/200000)⟩,
   ⟨areaIndex (0,2,3),true,(81643/200000)⟩, ⟨areaIndex (7,8,9),true,(115551/1000000)⟩, ⟨areaIndex (3,4,7),true,(124007/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 47,[70],⟨areaIndex (4,5,9),false,(153/500)⟩⟩, .support 48 ⟨areaIndex (0,3,9), areaIndex (0,8,9), areaIndex (3,8,9), (1023/1000)⟩ [7, 25] ⟨areaIndex (3,8,9),true,(77941/500000)⟩,
   .regular ⟨.polynomial 49,[10],⟨areaIndex (0,4,5),false,(152919/200000)⟩⟩, .regular ⟨.polynomial 50,[70],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[1, 32, 35, 99, 106, 8, 7],⟨areaIndex (1,3,8),true,(85191/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[29, 15, 96, 97, 108, 10, 93],⟨areaIndex (1,2,7),true,(17007/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[62, 20, 89, 0, 27, 13, 101],⟨areaIndex (0,7,8),true,(124131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[61, 36, 37, 2, 95, 82, 77],⟨areaIndex (2,8,9),true,(37479/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[61, 69, 10, 38, 12, 75, 74],⟨areaIndex (3,4,8),true,(1783/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[5, 38, 10, 21, 9, 75, 8],⟨areaIndex (4,8,9),false,(180797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,3, true⟩,[58, 71, 2, 11, 19, 68, 16],⟨areaIndex (0,3,8),false,(142839/500000)⟩⟩, .regular ⟨.polynomial 51,[4, 102, 21],⟨areaIndex (0,8,9),true,(166341/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(166341/500000)⟩, ⟨areaIndex (0,3,8),false,(142839/500000)⟩, ⟨areaIndex (4,8,9),false,(180797/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(1783/15625)⟩, ⟨areaIndex (2,8,9),true,(37479/125000)⟩, ⟨areaIndex (0,7,8),true,(124131/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(17007/125000)⟩, ⟨areaIndex (1,3,8),true,(85191/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,4,5),false,(152919/200000)⟩, ⟨areaIndex (3,8,9),true,(77941/500000)⟩, ⟨areaIndex (4,5,9),false,(153/500)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 52,[107, 10, 0, 3, 2],⟨areaIndex (0,3,8),true,(290159/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(290159/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 2)
    (index := areaIndex (0,3,8)) (low := (290159/1000000))
    (high := (142839/500000)) hb6
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppppmmppStage0
