module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(608703/1000000)), ((21139/200000),(589857/1000000)), ((514613/1000000),(881577/1000000)), ((491079/1000000),(907/1000)), ((514613/1000000),(881577/1000000)), ((12779/25000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((35059/100000),(788577/1000000)), ((303163/1000000),(375467/500000)), ((6963/50000),(577247/1000000)), ((324983/1000000),(773197/1000000)), ((71/100),(1)), ((119863/1000000),(240783/500000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true,
   Bracket.fact (1,4,7) true, Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true,
   Bracket.fact (1,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(409036067019/1000000000000)⟩, ⟨areaIndex (2,5,9),false,(366603561979/500000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(43069026287/62500000000)⟩, ⟨areaIndex (0,2,9),false,(543276647019/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,9),false,(119053050957/200000000000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(19185695979/25000000000)⟩, ⟨areaIndex (0,1,3),false,(784655573529/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(454853/3125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(347/500)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (409036067019/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (366603561979/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (43069026287/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (543276647019/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (119053050957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (519154970409/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (19185695979/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (784655573529/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (454853/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,4)]), ((-1),[(0,7,8)]), ((-1),[(1,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,1,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,1,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,4,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,1,3,4,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,1,4,7,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨1,0,4,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨4,0,1,2,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨4,0,1,5,7⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨4,0,1,7,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨5,0,1,2,7⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨7,0,1,5,8⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨7,0,1,8,9⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨7,1,3,5,8⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨7,1,3,8,9⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨8,0,1,5,7⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨8,1,4,5,7⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 0 1 2 4 5 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 0 8 1 4 5 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 1 4 0 2 5 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 2 5 0 1 4 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 2 5 1 3 4 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 5 8 0 1 2 4

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 5 8 0 1 4 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 7 8 0 1 2 4

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 7 8 0 1 4 9

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 7 8 0 2 4 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 7 8 1 2 3 9

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 7 9 0 1 2 4

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (0,1,3,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,1,4,5)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,1,4,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,3,4,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,3,7,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,4,5,7)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,5,7,8)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (1,3,7,8)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (1,4,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (1,5,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (2,4,5,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (2,5,7,8)

def clause49 : Clause := [(relation49.index facts false).getD []]

def terms50 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms52 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms53 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms54 : SignedPoly := [((-1),[(0,4,9),(0,1,4)]), ((105741/100000),[(0,4,9)]), ((-105741/100000),[(1,4,9)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 0 1 2 9 4 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms55 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms56 : SignedPoly := [((-1),[(0,1,7),(0,7,9)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,9)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms57 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms58 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation59 : Relation := .fan (0,2,3) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (0,3,4) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (0,3,5) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (0,4,7) 8

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .fan (3,8,9) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (4,8,9) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨0,1,3,4,9⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨0,1,4,7,8⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨1,0,3,4,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨4,0,1,3,9⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 0 3 1 2 4 7

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 0 3 1 4 5 7

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 0 3 1 4 7 8

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 0 7 1 2 4 9

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 1 4 0 7 8 9

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 1 7 0 2 3 4

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 4 7 0 1 2 9

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .affine (0,1,5,8)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (0,2,7,9)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (0,4,5,8)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .affine (0,4,7,8)

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .affine (1,4,5,8)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (2,4,5,7)

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .affine (2,4,7,8)

def clause89 : Clause := [(relation89.index facts false).getD []]

def terms90 : SignedPoly := [((-1),[(0,7,9),(0,1,7)]), ((1023/1000),[(0,7,9)]), ((-1023/1000),[(1,7,9)])]

def clause90 : Clause := [(terms90.index facts).getD []]

theorem clause90_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause90).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms90 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms90,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms91 : SignedPoly := [((1),[(3,8,9),(1,3,8)]), ((-1023/1000),[(3,8,9)]), ((-1023/1000),[(1,3,9)])]

def clause91 : Clause := [(terms91.index facts).getD []]

theorem clause91_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause91).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms91 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms91,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms92 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause92 : Clause := [(terms92.index facts).getD []]

theorem clause92_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause92).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms92 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms92,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation93 : Relation := .fan (0,2,4) 7

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .fan (0,3,9) 7

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .fan (2,5,7) 8

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .plucker ⟨2,0,1,5,7⟩

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .plucker ⟨7,0,2,4,5⟩

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .plucker ⟨7,0,4,8,9⟩

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .six 0 3 1 4 7 9

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .six 0 8 3 4 7 9

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .six 4 7 0 1 3 9

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .six 5 8 0 1 2 7

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .six 7 9 0 3 4 8

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .affine (0,3,5,8)

def clause105 : Clause := [(relation105.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   clause50_holds S hbox hs,
   clause51_holds S hbox hs,
   clause52_holds S hbox hs,
   clause53_holds S hbox hs,
   clause54_holds S hs,
   clause55_holds S hs,
   clause56_holds S hs,
   clause57_holds S hs,
   clause58_holds S hs,
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   clause90_holds S hs,
   clause91_holds S hs,
   clause92_holds S hs,
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 39],⟨areaIndex (1,7,8),false,(83789/500000)⟩⟩, .regular ⟨.polynomial 1,[13, 44, 33],⟨areaIndex (0,1,7),false,(98857/250000)⟩⟩,
   .regular ⟨.polynomial 2,[14, 44, 33],⟨areaIndex (0,1,8),false,(98857/250000)⟩⟩, .regular ⟨.polynomial 3,[6, 35, 33],⟨areaIndex (4,5,7),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[56, 45, 54, 51, 13],⟨areaIndex (0,1,9),true,(146423/1000000)⟩⟩, .regular ⟨.polynomial 5,[56, 47, 55, 50, 12],⟨areaIndex (0,1,8),true,(131313/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 11, 1, 49, 56],⟨areaIndex (0,7,9),false,(442621/1000000)⟩⟩, .regular ⟨.polynomial 7,[59, 43, 57, 45, 20],⟨areaIndex (1,2,4),true,(49753/500000)⟩⟩,
   .regular ⟨.polynomial 8,[60, 41, 57, 0, 20],⟨areaIndex (1,2,5),true,(601/6250)⟩⟩, .regular ⟨.polynomial 9,[59, 39, 58, 41, 12],⟨areaIndex (0,1,7),true,(114723/500000)⟩⟩,
   .regular ⟨.polynomial 9,[8, 13, 59, 42, 60],⟨areaIndex (1,5,7),false,(122461/250000)⟩⟩, .regular ⟨.polynomial 10,[47, 41, 46, 43, 14],⟨areaIndex (1,3,7),true,(29819/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(29819/250000)⟩, ⟨areaIndex (1,5,7),false,(122461/250000)⟩, ⟨areaIndex (0,1,7),true,(114723/500000)⟩,
   ⟨areaIndex (1,2,5),true,(601/6250)⟩, ⟨areaIndex (1,2,4),true,(49753/500000)⟩, ⟨areaIndex (0,7,9),false,(442621/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(131313/1000000)⟩, ⟨areaIndex (0,1,9),true,(146423/1000000)⟩, ⟨areaIndex (4,5,7),false,(509577/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(98857/250000)⟩, ⟨areaIndex (0,1,7),false,(98857/250000)⟩, ⟨areaIndex (1,7,8),false,(83789/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[64, 35, 60, 49, 16],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 11,[65, 36, 61, 50, 21],⟨areaIndex (1,2,4),true,(134721/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 39, 51, 40, 15],⟨areaIndex (1,2,3),true,(100223/1000000)⟩⟩, .regular ⟨.polynomial 13,[63, 47, 58, 1, 27],⟨areaIndex (2,4,7),true,(133079/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[66, 39, 57, 2, 25],⟨areaIndex (1,4,9),true,(179267/1000000)⟩⟩, .regular ⟨.polynomial 15,[61, 49, 60, 50, 29],⟨areaIndex (4,5,7),true,(10543/40000)⟩⟩,
   .regular ⟨.polynomial 16,[61, 1, 59, 50, 30],⟨areaIndex (4,7,9),true,(74637/500000)⟩⟩, .regular ⟨.polynomial 17,[68, 41, 59, 10, 8],⟨areaIndex (0,2,5),true,(107739/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 35, 59, 50, 19],⟨areaIndex (0,5,7),true,(282169/1000000)⟩⟩, .regular ⟨.polynomial 19,[11, 35, 60, 49, 20],⟨areaIndex (0,7,9),true,(89473/500000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 37, 52, 39, 21],⟨areaIndex (3,5,7),true,(221029/1000000)⟩⟩, .regular ⟨.polynomial 21,[11, 37, 51, 40, 22],⟨areaIndex (3,7,9),true,(23561/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(23561/200000)⟩, ⟨areaIndex (3,5,7),true,(221029/1000000)⟩, ⟨areaIndex (0,7,9),true,(89473/500000)⟩,
   ⟨areaIndex (0,5,7),true,(282169/1000000)⟩, ⟨areaIndex (0,2,5),true,(107739/1000000)⟩, ⟨areaIndex (4,7,9),true,(74637/500000)⟩,
   ⟨areaIndex (4,5,7),true,(10543/40000)⟩, ⟨areaIndex (1,4,9),true,(179267/1000000)⟩, ⟨areaIndex (2,4,7),true,(133079/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(100223/1000000)⟩, ⟨areaIndex (1,2,4),true,(134721/1000000)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[69, 55, 66, 58, 21],⟨areaIndex (3,4,8),true,(26247/200000)⟩⟩, .regular ⟨.polynomial 23,[19, 40, 64, 54, 24],⟨areaIndex (0,5,8),true,(24897/200000)⟩⟩,
   .regular ⟨.polynomial 24,[57, 41, 55, 42, 25],⟨areaIndex (4,5,8),true,(206447/1000000)⟩⟩, .regular ⟨.polynomial 25,[14, 45, 68, 52, 33],⟨areaIndex (2,4,9),true,(93141/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 80, 50, 78, 12, 77, 30],⟨areaIndex (0,1,7),true,(6537/25000)⟩⟩, .regular ⟨.polynomial 26,[31, 27, 11, 81, 13, 78, 79],⟨areaIndex (2,5,7),false,(7018/15625)⟩⟩,
   .regular ⟨.polynomial 27,[63, 69, 60, 72, 62, 4, 26],⟨areaIndex (0,1,8),true,(40059/200000)⟩⟩, .regular ⟨.polynomial 28,[11, 63, 53, 81, 10, 17, 34],⟨areaIndex (0,2,7),true,(137061/500000)⟩⟩,
   .regular ⟨.polynomial 29,[30, 34, 82, 54, 64, 12, 75],⟨areaIndex (1,2,5),false,(519551/1000000)⟩⟩, .regular ⟨.polynomial 30,[69, 55, 52, 24, 65, 59, 35],⟨areaIndex (1,3,7),true,(6471/50000)⟩⟩,
   .regular ⟨.polynomial 31,[86, 7, 20, 8, 84, 55, 43],⟨areaIndex (1,5,8),true,(57007/500000)⟩⟩, .regular ⟨.polynomial 32,[85, 50, 67, 9, 78, 0, 33],⟨areaIndex (4,5,8),true,(136471/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(136471/500000)⟩, ⟨areaIndex (1,5,8),true,(57007/500000)⟩, ⟨areaIndex (1,3,7),true,(6471/50000)⟩,
   ⟨areaIndex (1,2,5),false,(519551/1000000)⟩, ⟨areaIndex (0,2,7),true,(137061/500000)⟩, ⟨areaIndex (0,1,8),true,(40059/200000)⟩,
   ⟨areaIndex (2,5,7),false,(7018/15625)⟩, ⟨areaIndex (0,1,7),true,(6537/25000)⟩, ⟨areaIndex (2,4,9),true,(93141/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(206447/1000000)⟩, ⟨areaIndex (0,5,8),true,(24897/200000)⟩, ⟨areaIndex (3,4,8),true,(26247/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 33,[45, 35, 88, 52, 22, 75, 86],⟨areaIndex (2,7,8),false,(45589/250000)⟩⟩, .regular ⟨.polynomial 34,[87, 51, 20, 76, 32, 53, 42],⟨areaIndex (1,7,8),true,(21549/200000)⟩⟩,
   .regular ⟨.polynomial 35,[86, 52, 10, 77, 25, 54, 43],⟨areaIndex (2,7,8),true,(93141/1000000)⟩⟩, .regular ⟨.polynomial 36,[24, 53, 64, 1, 76, 56, 2],⟨areaIndex (1,3,9),true,(153491/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[92, 21, 26, 18, 90, 60, 49],⟨areaIndex (1,7,9),true,(23261/200000)⟩⟩, .regular ⟨.polynomial 38,[12, 87, 7],⟨areaIndex (0,1,3),true,(4839/10000)⟩⟩,
   .regular ⟨.polynomial 39,[92, 53, 45],⟨areaIndex (0,4,5),false,(176683/250000)⟩⟩, .regular ⟨.polynomial 40,[55, 14, 75],⟨areaIndex (0,4,7),false,(103237/250000)⟩⟩,
   .regular ⟨.polynomial 41,[89, 86, 19],⟨areaIndex (0,3,4),true,(63447/200000)⟩⟩, .regular ⟨.polynomial 42,[91, 23, 21],⟨areaIndex (0,3,9),true,(389751/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[2, 25, 28],⟨areaIndex (0,4,5),true,(33199/250000)⟩⟩, .regular ⟨.polynomial 44,[21, 86, 62],⟨areaIndex (0,5,7),true,(62097/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(62097/200000)⟩, ⟨areaIndex (0,4,5),true,(33199/250000)⟩, ⟨areaIndex (0,3,9),true,(389751/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(63447/200000)⟩, ⟨areaIndex (0,4,7),false,(103237/250000)⟩, ⟨areaIndex (0,4,5),false,(176683/250000)⟩,
   ⟨areaIndex (0,1,3),true,(4839/10000)⟩, ⟨areaIndex (1,7,9),true,(23261/200000)⟩, ⟨areaIndex (1,3,9),true,(153491/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(93141/1000000)⟩, ⟨areaIndex (1,7,8),true,(21549/200000)⟩, ⟨areaIndex (2,7,8),false,(45589/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 45,[14, 10, 65],⟨areaIndex (1,3,8),true,(66033/200000)⟩⟩, .regular ⟨.polynomial 46,[81, 11, 65],⟨areaIndex (1,4,8),true,(58749/200000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 12, 65],⟨areaIndex (1,5,7),true,(314759/1000000)⟩⟩, .regular ⟨.polynomial 48,[53, 72, 15],⟨areaIndex (2,4,8),false,(103127/200000)⟩⟩,
   .regular ⟨.polynomial 49,[73, 13, 67],⟨areaIndex (2,5,7),true,(279141/1000000)⟩⟩, .regular ⟨.polynomial 50,[8],⟨areaIndex (0,1,3),false,(136553/200000)⟩⟩,
   .regular ⟨.polynomial 50,[12],⟨areaIndex (0,3,4),false,(5161/10000)⟩⟩, .regular ⟨.polynomial 51,[105],⟨areaIndex (1,3,4),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 52,[80],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 53,[75],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩,
   .support 54 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (105741/100000)⟩ [99, 70] ⟨areaIndex (1,4,9),true,(190321/1000000)⟩, .support 55 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [11, 29] ⟨areaIndex (0,2,5),true,(34833/200000)⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(34833/200000)⟩, ⟨areaIndex (1,4,9),true,(190321/1000000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (1,3,4),false,(153/500)⟩, ⟨areaIndex (0,3,4),false,(5161/10000)⟩,
   ⟨areaIndex (0,1,3),false,(136553/200000)⟩, ⟨areaIndex (2,5,7),true,(279141/1000000)⟩, ⟨areaIndex (2,4,8),false,(103127/200000)⟩,
   ⟨areaIndex (1,5,7),true,(314759/1000000)⟩, ⟨areaIndex (1,4,8),true,(58749/200000)⟩, ⟨areaIndex (1,3,8),true,(66033/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.support 56 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [31, 53] ⟨areaIndex (0,1,9),true,(29669/200000)⟩, .regular ⟨.polynomial 57,[46],⟨areaIndex (1,2,5),true,(100223/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[29],⟨areaIndex (1,2,3),false,(519551/1000000)⟩⟩, .regular ⟨.polynomial 58,[89],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,0,2, true⟩,[76, 96, 107, 35, 116, 73],⟨areaIndex (0,2,7),false,(84087/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,0,5, false⟩,[77, 97, 108, 36, 76, 22],⟨areaIndex (0,5,7),false,(276447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,0,9, true⟩,[78, 98, 109, 37, 5, 71],⟨areaIndex (0,7,9),false,(99893/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,1,5, false⟩,[79, 99, 110, 38, 116, 70],⟨areaIndex (1,5,7),false,(17719/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[80, 100, 111, 39, 8, 6, 70],⟨areaIndex (2,5,7),false,(396703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[81, 101, 112, 40, 23, 29, 87],⟨areaIndex (3,7,9),true,(150953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,4,5, false⟩,[82, 102, 113, 41, 23, 103],⟨areaIndex (4,5,7),true,(268397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,4,9, true⟩,[83, 103, 114, 42, 112, 12],⟨areaIndex (4,7,9),true,(153293/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(153293/1000000)⟩, ⟨areaIndex (4,5,7),true,(268397/1000000)⟩, ⟨areaIndex (3,7,9),true,(150953/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(396703/1000000)⟩, ⟨areaIndex (1,5,7),false,(17719/40000)⟩, ⟨areaIndex (0,7,9),false,(99893/250000)⟩,
   ⟨areaIndex (0,5,7),false,(276447/500000)⟩, ⟨areaIndex (0,2,7),false,(84087/200000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (1,2,3),false,(519551/1000000)⟩, ⟨areaIndex (1,2,5),true,(100223/1000000)⟩, ⟨areaIndex (0,1,9),true,(29669/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[84, 22, 114, 41, 27, 108],⟨areaIndex (3,4,8),true,(27813/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,9, true⟩,[82, 57, 116, 41, 81, 16],⟨areaIndex (2,7,9),false,(148781/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[19, 1, 116, 119, 20, 18],⟨areaIndex (1,3,8),false,(491841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, false⟩,[20, 2, 117, 120, 81, 75],⟨areaIndex (3,8,9),false,(144291/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[21, 3, 118, 121, 81, 94],⟨areaIndex (4,8,9),false,(273091/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[83, 7, 55, 123, 129, 62, 114],⟨areaIndex (1,2,7),true,(47321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,1, false⟩,[34, 94, 117, 120, 128, 49],⟨areaIndex (0,1,8),true,(215183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[35, 95, 118, 121, 131, 65, 1],⟨areaIndex (1,2,8),true,(20553/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,4, false⟩,[14, 95, 119, 54, 130, 113, 112],⟨areaIndex (1,4,8),true,(295183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[84, 10, 30, 113, 66, 108, 107],⟨areaIndex (2,3,7),true,(2117/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, true⟩,[85, 46, 47, 1, 26, 18],⟨areaIndex (3,4,8),false,(133213/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,0,1, true⟩,[15, 98, 45, 48, 94, 81],⟨areaIndex (0,1,8),false,(378317/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(378317/1000000)⟩, ⟨areaIndex (3,4,8),false,(133213/500000)⟩, ⟨areaIndex (2,3,7),true,(2117/12500)⟩,
   ⟨areaIndex (1,4,8),true,(295183/1000000)⟩, ⟨areaIndex (1,2,8),true,(20553/200000)⟩, ⟨areaIndex (0,1,8),true,(215183/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(47321/500000)⟩, ⟨areaIndex (4,8,9),false,(273091/500000)⟩, ⟨areaIndex (3,8,9),false,(144291/250000)⟩,
   ⟨areaIndex (1,3,8),false,(491841/1000000)⟩, ⟨areaIndex (2,7,9),false,(148781/500000)⟩, ⟨areaIndex (3,4,8),true,(27813/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,1,5, false⟩,[16, 99, 46, 49, 16],⟨areaIndex (1,5,8),false,(24223/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[87, 14, 32, 69, 137, 135, 134],⟨areaIndex (0,1,7),true,(283299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[88, 15, 33, 70, 88],⟨areaIndex (4,5,7),false,(469357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[18, 102, 48, 108, 113, 64],⟨areaIndex (3,5,8),true,(13407/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,4, true⟩,[12, 102, 18, 105, 115, 36, 60],⟨areaIndex (2,4,7),false,(157687/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[12, 103, 17, 105, 75, 9, 126],⟨areaIndex (1,2,7),true,(25711/250000)⟩⟩,
   .regular ⟨.polynomial 0,[129, 52],⟨areaIndex (0,1,4),true,(141519/200000)⟩⟩, .regular ⟨.polynomial 1,[103, 5, 123],⟨areaIndex (0,4,7),false,(391129/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[104, 13, 134],⟨areaIndex (1,4,8),false,(91849/200000)⟩⟩, .regular ⟨.polynomial 59,[61, 139, 11],⟨areaIndex (0,2,3),true,(268241/500000)⟩⟩,
   .regular ⟨.polynomial 60,[139, 136, 21],⟨areaIndex (0,3,4),true,(65013/200000)⟩⟩, .regular ⟨.polynomial 61,[140, 69, 7],⟨areaIndex (0,3,5),true,(431997/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(431997/1000000)⟩, ⟨areaIndex (0,3,4),true,(65013/200000)⟩, ⟨areaIndex (0,2,3),true,(268241/500000)⟩,
   ⟨areaIndex (1,4,8),false,(91849/200000)⟩, ⟨areaIndex (0,4,7),false,(391129/1000000)⟩, ⟨areaIndex (0,1,4),true,(141519/200000)⟩,
   ⟨areaIndex (1,2,7),true,(25711/250000)⟩, ⟨areaIndex (2,4,7),false,(157687/500000)⟩, ⟨areaIndex (3,5,8),true,(13407/62500)⟩,
   ⟨areaIndex (4,5,7),false,(469357/1000000)⟩, ⟨areaIndex (0,1,7),true,(283299/1000000)⟩, ⟨areaIndex (1,5,8),false,(24223/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 62,[4, 135, 112],⟨areaIndex (0,4,8),false,(205129/1000000)⟩⟩, .regular ⟨.polynomial 63,[114, 27, 111],⟨areaIndex (3,8,9),true,(336953/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[114, 26, 112],⟨areaIndex (4,8,9),true,(339293/1000000)⟩⟩, .regular ⟨.polynomial 65,[45, 108, 151, 4, 8],⟨areaIndex (0,2,3),false,(807919/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[152, 141, 9, 87, 109],⟨areaIndex (0,1,9),true,(148927/1000000)⟩⟩, .regular ⟨.polynomial 66,[47, 106, 0, 6, 10],⟨areaIndex (0,3,9),false,(780837/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[11, 141, 16, 144, 10],⟨areaIndex (0,1,8),true,(29451/125000)⟩⟩, .regular ⟨.polynomial 68,[155, 44, 12, 140, 113],⟨areaIndex (1,2,4),true,(140283/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[13, 64, 3, 140, 50],⟨areaIndex (1,4,9),true,(190821/1000000)⟩⟩, .regular ⟨.polynomial 70,[157, 130, 11, 142, 42],⟨areaIndex (0,2,9),true,(112677/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[154, 131, 0, 133, 6],⟨areaIndex (2,4,9),true,(48201/500000)⟩⟩, .regular ⟨.polynomial 72,[16, 134, 12, 3, 116],⟨areaIndex (1,3,4),true,(73389/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(73389/500000)⟩, ⟨areaIndex (2,4,9),true,(48201/500000)⟩, ⟨areaIndex (0,2,9),true,(112677/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(190821/1000000)⟩, ⟨areaIndex (1,2,4),true,(140283/1000000)⟩, ⟨areaIndex (0,1,8),true,(29451/125000)⟩,
   ⟨areaIndex (0,3,9),false,(780837/1000000)⟩, ⟨areaIndex (0,1,9),true,(148927/1000000)⟩, ⟨areaIndex (0,2,3),false,(807919/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(339293/1000000)⟩, ⟨areaIndex (3,8,9),true,(336953/1000000)⟩, ⟨areaIndex (0,4,8),false,(205129/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 73,[113, 52, 17, 126, 13],⟨areaIndex (1,4,9),false,(626077/1000000)⟩⟩, .regular ⟨.polynomial 16,[152, 4, 150, 141, 121],⟨areaIndex (4,7,9),true,(6139/40000)⟩⟩,
   .regular ⟨.polynomial 18,[24, 125, 149, 59, 109],⟨areaIndex (0,5,7),true,(331901/1000000)⟩⟩, .regular ⟨.polynomial 19,[25, 125, 150, 70, 110],⟨areaIndex (0,7,9),true,(110883/500000)⟩⟩,
   .regular ⟨.polynomial 22,[157, 31, 154, 63, 28],⟨areaIndex (3,4,8),true,(76863/500000)⟩⟩, .regular ⟨.polynomial 23,[10, 128, 152, 78, 112],⟨areaIndex (0,5,8),true,(48507/250000)⟩⟩,
   .regular ⟨.polynomial 74,[159, 15, 156, 16, 31],⟨areaIndex (0,8,9),true,(236053/1000000)⟩⟩, .regular ⟨.polynomial 75,[14, 8, 156, 152, 6],⟨areaIndex (0,2,9),true,(126021/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[0, 134, 157, 141, 14],⟨areaIndex (2,4,9),true,(48833/500000)⟩⟩, .regular ⟨.polynomial 76,[13, 163, 149, 23, 27, 22, 63],⟨areaIndex (2,4,7),true,(70573/500000)⟩⟩,
   .regular ⟨.polynomial 77,[151, 164, 67, 23, 150, 22, 64],⟨areaIndex (4,5,7),true,(30323/100000)⟩⟩, .regular ⟨.polynomial 78,[151, 164, 81, 24, 38, 165, 65],⟨areaIndex (4,7,8),true,(26043/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(26043/250000)⟩, ⟨areaIndex (4,5,7),true,(30323/100000)⟩, ⟨areaIndex (2,4,7),true,(70573/500000)⟩,
   ⟨areaIndex (2,4,9),true,(48833/500000)⟩, ⟨areaIndex (0,2,9),true,(126021/1000000)⟩, ⟨areaIndex (0,8,9),true,(236053/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(48507/250000)⟩, ⟨areaIndex (3,4,8),true,(76863/500000)⟩, ⟨areaIndex (0,7,9),true,(110883/500000)⟩,
   ⟨areaIndex (0,5,7),true,(331901/1000000)⟩, ⟨areaIndex (4,7,9),true,(6139/40000)⟩, ⟨areaIndex (1,4,9),false,(626077/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 79,[16, 8, 3, 34, 157, 163, 55],⟨areaIndex (1,4,9),true,(201519/1000000)⟩⟩, .regular ⟨.polynomial 27,[154, 160, 70, 163, 153, 7, 34],⟨areaIndex (0,1,8),true,(59581/250000)⟩⟩,
   .regular ⟨.polynomial 28,[57, 125, 62, 154, 69, 31, 11],⟨areaIndex (1,2,4),false,(472821/1000000)⟩⟩, .regular ⟨.polynomial 28,[63, 155, 70, 32, 12, 19, 126],⟨areaIndex (0,2,7),true,(295239/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[163, 3, 138, 33, 9, 156, 31],⟨areaIndex (0,7,9),true,(231903/1000000)⟩⟩, .regular ⟨.polynomial 81,[31, 157, 152, 39, 30, 35, 134],⟨areaIndex (1,3,7),true,(33143/250000)⟩⟩,
   .regular ⟨.polynomial 82,[178, 16, 163, 169, 10, 158, 37],⟨areaIndex (0,1,9),true,(164693/1000000)⟩⟩, .regular ⟨.polynomial 31,[179, 91, 23, 13, 36, 148, 136],⟨areaIndex (1,5,8),true,(67157/500000)⟩⟩,
   .regular ⟨.polynomial 32,[37, 143, 160, 14, 171, 0, 126],⟨areaIndex (4,5,8),true,(153409/500000)⟩⟩, .regular ⟨.polynomial 34,[38, 143, 8, 168, 2, 9, 134],⟨areaIndex (1,7,8),true,(57777/500000)⟩⟩,
   .regular ⟨.polynomial 35,[178, 144, 13, 169, 14, 10, 135],⟨areaIndex (2,7,8),true,(98567/1000000)⟩⟩, .regular ⟨.polynomial 83,[9, 17, 46],⟨areaIndex (0,1,5),true,(95061/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(95061/500000)⟩, ⟨areaIndex (2,7,8),true,(98567/1000000)⟩, ⟨areaIndex (1,7,8),true,(57777/500000)⟩,
   ⟨areaIndex (4,5,8),true,(153409/500000)⟩, ⟨areaIndex (1,5,8),true,(67157/500000)⟩, ⟨areaIndex (0,1,9),true,(164693/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(33143/250000)⟩, ⟨areaIndex (0,7,9),true,(231903/1000000)⟩, ⟨areaIndex (0,2,7),true,(295239/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(472821/1000000)⟩, ⟨areaIndex (0,1,8),true,(59581/250000)⟩, ⟨areaIndex (1,4,9),true,(201519/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 84,[67, 7, 58],⟨areaIndex (0,2,9),false,(243047/500000)⟩⟩, .regular ⟨.polynomial 41,[178, 175, 20],⟨areaIndex (0,3,4),true,(169863/500000)⟩⟩,
   .regular ⟨.polynomial 42,[180, 9, 64],⟨areaIndex (0,3,9),true,(29741/62500)⟩⟩, .regular ⟨.polynomial 85,[38, 21, 6],⟨areaIndex (0,4,5),true,(295717/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[178, 175, 16],⟨areaIndex (0,4,7),true,(72543/250000)⟩⟩, .regular ⟨.polynomial 44,[23, 176, 152],⟨areaIndex (0,5,7),true,(95007/250000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 8, 155],⟨areaIndex (1,3,8),true,(170563/500000)⟩⟩, .regular ⟨.polynomial 87,[58, 11, 10],⟨areaIndex (1,4,5),true,(147263/200000)⟩⟩,
   .regular ⟨.polynomial 46,[172, 10, 20],⟨areaIndex (1,4,8),true,(156363/500000)⟩⟩, .regular ⟨.polynomial 47,[13, 11, 156],⟨areaIndex (1,5,7),true,(85717/250000)⟩⟩,
   .regular ⟨.polynomial 88,[24, 89, 23],⟨areaIndex (2,4,5),true,(723517/1000000)⟩⟩, .regular ⟨.polynomial 89,[25, 12, 23],⟨areaIndex (2,4,8),true,(68777/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(68777/200000)⟩, ⟨areaIndex (2,4,5),true,(723517/1000000)⟩, ⟨areaIndex (1,5,7),true,(85717/250000)⟩,
   ⟨areaIndex (1,4,8),true,(156363/500000)⟩, ⟨areaIndex (1,4,5),true,(147263/200000)⟩, ⟨areaIndex (1,3,8),true,(170563/500000)⟩,
   ⟨areaIndex (0,5,7),true,(95007/250000)⟩, ⟨areaIndex (0,4,7),true,(72543/250000)⟩, ⟨areaIndex (0,4,5),true,(295717/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(29741/62500)⟩, ⟨areaIndex (0,3,4),true,(169863/500000)⟩, ⟨areaIndex (0,2,9),false,(243047/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 49,[165, 13, 159],⟨areaIndex (2,5,7),true,(284567/1000000)⟩⟩, .regular ⟨.polynomial 50,[11],⟨areaIndex (0,1,3),false,(330137/500000)⟩⟩,
   .regular ⟨.polynomial 52,[3],⟨areaIndex (2,4,9),false,(276483/1000000)⟩⟩, .support 56 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [61, 80] ⟨areaIndex (0,1,9),true,(34529/200000)⟩,
   .support 90 ⟨areaIndex (0,7,9), areaIndex (0,1,7), areaIndex (1,7,9), (1023/1000)⟩ [23, 146] ⟨areaIndex (1,7,9),true,(142263/1000000)⟩, .support 91 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [51, 74] ⟨areaIndex (1,3,9),true,(174951/1000000)⟩,
   .regular ⟨.polynomial 92,[14],⟨areaIndex (0,2,5),true,(295717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,0,1, true⟩,[163, 183, 14, 65, 163],⟨areaIndex (0,1,7),false,(6004/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,0,2, true⟩,[164, 184, 15, 66, 204, 161],⟨areaIndex (0,2,7),false,(406247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,0,9, true⟩,[165, 185, 16, 67, 5, 158],⟨areaIndex (0,7,9),false,(93853/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,1,5, false⟩,[166, 186, 17, 68, 22, 157],⟨areaIndex (1,5,7),false,(104593/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[167, 187, 18, 69, 20, 5, 173],⟨areaIndex (3,7,9),true,(85191/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(85191/500000)⟩, ⟨areaIndex (1,5,7),false,(104593/250000)⟩, ⟨areaIndex (0,7,9),false,(93853/250000)⟩,
   ⟨areaIndex (0,2,7),false,(406247/1000000)⟩, ⟨areaIndex (0,1,7),false,(6004/15625)⟩, ⟨areaIndex (0,2,5),true,(295717/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(174951/1000000)⟩, ⟨areaIndex (1,7,9),true,(142263/1000000)⟩, ⟨areaIndex (0,1,9),true,(34529/200000)⟩,
   ⟨areaIndex (2,4,9),false,(276483/1000000)⟩, ⟨areaIndex (0,1,3),false,(330137/500000)⟩, ⟨areaIndex (2,5,7),true,(284567/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,4,5, false⟩,[168, 188, 19, 70, 20, 16],⟨areaIndex (4,5,7),true,(78561/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,4,9, true⟩,[169, 189, 20, 71, 198, 36],⟨areaIndex (4,7,9),true,(80149/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[170, 17, 200, 36, 10, 163],⟨areaIndex (0,8,9),false,(196951/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[171, 18, 201, 37, 25, 51],⟨areaIndex (3,4,8),true,(6249/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[68, 40, 199, 202, 212, 56, 70],⟨areaIndex (1,2,8),true,(106583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[166, 3, 36, 24, 213, 57, 198],⟨areaIndex (1,2,7),true,(52729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,0,4, false⟩,[165, 5, 20, 194, 174, 26],⟨areaIndex (0,4,7),false,(178401/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,4,5, true⟩,[166, 6, 21, 195, 166],⟨areaIndex (4,5,7),false,(445709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,7, false⟩,[9, 179, 34, 36, 2, 19],⟨areaIndex (2,7,8),true,(102039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[167, 8, 20, 47, 217, 74, 33],⟨areaIndex (0,1,7),true,(38367/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, false⟩,[168, 37, 187, 22, 19, 108],⟨areaIndex (4,8,9),false,(65797/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[0, 181, 9, 47, 63, 6, 204],⟨areaIndex (1,2,7),true,(10549/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(10549/100000)⟩, ⟨areaIndex (4,8,9),false,(65797/125000)⟩, ⟨areaIndex (0,1,7),true,(38367/125000)⟩,
   ⟨areaIndex (2,7,8),true,(102039/1000000)⟩, ⟨areaIndex (4,5,7),false,(445709/1000000)⟩, ⟨areaIndex (0,4,7),false,(178401/500000)⟩,
   ⟨areaIndex (1,2,7),true,(52729/500000)⟩, ⟨areaIndex (1,2,8),true,(106583/1000000)⟩, ⟨areaIndex (3,4,8),true,(6249/40000)⟩,
   ⟨areaIndex (0,8,9),false,(196951/500000)⟩, ⟨areaIndex (4,7,9),true,(80149/500000)⟩, ⟨areaIndex (4,5,7),true,(78561/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 0,[207, 38],⟨areaIndex (0,1,4),true,(178851/250000)⟩⟩, .regular ⟨.polynomial 93,[45, 32, 51],⟨areaIndex (0,2,4),true,(726557/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[215, 212, 10],⟨areaIndex (0,3,4),true,(13689/40000)⟩⟩, .regular ⟨.polynomial 94,[217, 46, 15],⟨areaIndex (0,3,9),true,(99057/200000)⟩⟩,
   .regular ⟨.polynomial 62,[9, 211, 52],⟨areaIndex (0,4,8),false,(15963/100000)⟩⟩, .regular ⟨.polynomial 62,[10, 215, 212],⟨areaIndex (4,7,8),false,(85401/500000)⟩⟩,
   .regular ⟨.polynomial 95,[195, 9, 189],⟨areaIndex (2,5,7),true,(288039/1000000)⟩⟩, .regular ⟨.polynomial 65,[29, 184, 227, 4, 6],⟨areaIndex (0,2,3),false,(384577/500000)⟩⟩,
   .regular ⟨.polynomial 67,[7, 215, 10, 218, 13],⟨areaIndex (0,1,8),true,(266471/1000000)⟩⟩, .regular ⟨.polynomial 68,[229, 56, 8, 214, 54],⟨areaIndex (0,1,9),true,(180351/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[9, 28, 0, 70, 32],⟨areaIndex (1,4,9),true,(4593/20000)⟩⟩, .regular ⟨.polynomial 11,[231, 62, 9, 216, 56],⟨areaIndex (0,2,9),true,(162117/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(162117/1000000)⟩, ⟨areaIndex (1,4,9),true,(4593/20000)⟩, ⟨areaIndex (0,1,9),true,(180351/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(266471/1000000)⟩, ⟨areaIndex (0,2,3),false,(384577/500000)⟩, ⟨areaIndex (2,5,7),true,(288039/1000000)⟩,
   ⟨areaIndex (4,7,8),false,(85401/500000)⟩, ⟨areaIndex (0,4,8),false,(15963/100000)⟩, ⟨areaIndex (0,3,9),true,(99057/200000)⟩,
   ⟨areaIndex (0,3,4),true,(13689/40000)⟩, ⟨areaIndex (0,2,4),true,(726557/1000000)⟩, ⟨areaIndex (0,1,4),true,(178851/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 11,[232, 63, 10, 217, 47],⟨areaIndex (1,2,4),true,(157691/1000000)⟩⟩, .regular ⟨.polynomial 96,[233, 6, 30, 13, 28],⟨areaIndex (1,2,5),true,(142727/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[12, 207, 2, 209, 6],⟨areaIndex (2,4,9),true,(112809/1000000)⟩⟩, .regular ⟨.polynomial 16,[46, 4, 224, 215, 195],⟨areaIndex (4,7,9),true,(85467/500000)⟩⟩,
   .regular ⟨.polynomial 97,[31, 20, 47, 9, 46],⟨areaIndex (2,4,7),false,(256527/1000000)⟩⟩, .regular ⟨.polynomial 98,[48, 199, 224, 1, 11],⟨areaIndex (0,7,9),true,(251067/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[9, 201, 225, 58, 185],⟨areaIndex (0,5,8),true,(222421/1000000)⟩⟩, .regular ⟨.polynomial 99,[48, 202, 59, 204, 186],⟨areaIndex (3,5,8),true,(65963/250000)⟩⟩,
   .regular ⟨.polynomial 78,[220, 233, 58, 17, 47, 234, 42],⟨areaIndex (4,7,8),true,(117039/1000000)⟩⟩, .regular ⟨.polynomial 100,[221, 17, 40, 18, 10, 235, 43],⟨areaIndex (4,7,9),true,(175843/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[9, 4, 7, 24, 227, 53, 37],⟨areaIndex (1,4,9),true,(124557/500000)⟩⟩, .regular ⟨.polynomial 101,[1, 236, 35, 233, 209, 230, 32],⟨areaIndex (3,4,7),true,(1037/10000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(1037/10000)⟩, ⟨areaIndex (1,4,9),true,(124557/500000)⟩, ⟨areaIndex (4,7,9),true,(175843/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(117039/1000000)⟩, ⟨areaIndex (3,5,8),true,(65963/250000)⟩, ⟨areaIndex (0,5,8),true,(222421/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(251067/1000000)⟩, ⟨areaIndex (2,4,7),false,(256527/1000000)⟩, ⟨areaIndex (4,7,9),true,(85467/500000)⟩,
   ⟨areaIndex (2,4,9),true,(112809/1000000)⟩, ⟨areaIndex (1,2,5),true,(142727/1000000)⟩, ⟨areaIndex (1,2,4),true,(157691/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 29,[23, 17, 224, 41, 55, 10, 194],⟨areaIndex (0,1,7),true,(311919/1000000)⟩⟩, .regular ⟨.polynomial 82,[245, 3, 230, 56, 13, 225, 8],⟨areaIndex (0,1,9),true,(227719/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[44, 57, 22, 226, 0, 2, 48],⟨areaIndex (4,7,9),true,(182411/1000000)⟩⟩, .regular ⟨.polynomial 103,[247, 210, 27, 8, 2, 216, 42],⟨areaIndex (1,5,8),true,(150451/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[27, 211, 228, 9, 59, 0, 44],⟨areaIndex (4,5,8),true,(340591/1000000)⟩⟩, .regular ⟨.polynomial 34,[28, 211, 6, 236, 3, 8, 202],⟨areaIndex (1,7,8),true,(132197/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[27, 212, 240, 42, 243, 3, 44],⟨areaIndex (3,4,8),true,(6887/40000)⟩⟩, .regular ⟨.polynomial 41,[244, 241, 0],⟨areaIndex (0,3,4),true,(14327/40000)⟩⟩,
   .regular ⟨.polynomial 105,[245, 13, 12],⟨areaIndex (0,3,5),true,(579273/1000000)⟩⟩, .regular ⟨.polynomial 85,[28, 14, 4],⟨areaIndex (0,4,5),true,(201691/500000)⟩⟩,
   .regular ⟨.polynomial 86,[244, 241, 13],⟨areaIndex (0,4,7),true,(303039/1000000)⟩⟩, .regular ⟨.polynomial 87,[62, 7, 6],⟨areaIndex (1,4,5),true,(100471/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(100471/125000)⟩, ⟨areaIndex (0,4,7),true,(303039/1000000)⟩, ⟨areaIndex (0,4,5),true,(201691/500000)⟩,
   ⟨areaIndex (0,3,5),true,(579273/1000000)⟩, ⟨areaIndex (0,3,4),true,(14327/40000)⟩, ⟨areaIndex (3,4,8),true,(6887/40000)⟩,
   ⟨areaIndex (1,7,8),true,(132197/1000000)⟩, ⟨areaIndex (4,5,8),true,(340591/1000000)⟩, ⟨areaIndex (1,5,8),true,(150451/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(182411/1000000)⟩, ⟨areaIndex (0,1,9),true,(227719/1000000)⟩, ⟨areaIndex (0,1,7),true,(311919/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 47,[8, 6, 219],⟨areaIndex (1,5,7),true,(11739/31250)⟩⟩, .regular ⟨.polynomial 50,[5],⟨areaIndex (0,1,3),false,(25673/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,4,5, false⟩,[218, 238, 3, 13, 4, 2],⟨areaIndex (4,5,7),true,(5723/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,0,3, false⟩,[210, 0, 2, 239, 1, 7, 6],⟨areaIndex (0,3,7),false,(86899/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(86899/1000000)⟩, ⟨areaIndex (4,5,7),true,(5723/15625)⟩, ⟨areaIndex (0,1,3),false,(25673/40000)⟩,
   ⟨areaIndex (1,5,7),true,(11739/31250)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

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
  have hb16 := replay_sound hs hx hr hb15 steps15_checked
  have hb17 := replay_sound hs hx hr hb16 steps16_checked
  have hb18 := replay_sound hs hx hr hb17 steps17_checked
  exact false_of_endpoints (l := 254) (u := 0)
    (index := areaIndex (0,3,7)) (low := (93/1000))
    (high := (86899/1000000)) hb18
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpppStage0
