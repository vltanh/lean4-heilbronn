module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmpmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((474523/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(88121/100000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((19849/50000),(881851/1000000)), ((191429/1000000),(683183/1000000)), ((21133/200000),(645551/1000000)), ((147491/500000),(907/1000)), ((71/100),(1)), ((119863/1000000),(131283/250000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) false,
   Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,5),false,(393939/1000000)⟩, ⟨areaIndex (2,4,9),false,(44947524081/62500000000)⟩,
   ⟨areaIndex (2,4,7),false,(164826254881/250000000000)⟩, ⟨areaIndex (2,3,5),false,(955869361/1000000000)⟩, ⟨areaIndex (2,3,4),false,(215000999/250000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,5,9),true,(58661634611/250000000000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (393939/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (44947524081/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,7) false false
      [((-1),[4, 9]), ((1),[2, 9]), ((1),[8]), ((-1),[2])] (164826254881/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (955869361/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (215000999/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (82874830239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (4122372391/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (58661634611/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,2,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 3 5 7 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 7 1 3 4 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 4 8 1 2 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 7 8 1 3 5 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (1,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,3,4,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,4,8,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def terms19 : SignedPoly := [((-1),[(4,5,7),(2,4,7)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(2,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 5) (c := 0) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms20 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (2,4,7) 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (2,4,9) 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (4,5,9) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨5,1,2,4,9⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨8,4,5,7,9⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 4 8 1 2 3 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 4 8 1 2 5 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 4 8 2 3 5 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 5 7 2 4 8 9

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 7 8 2 3 4 5

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (2,4,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (4,5,8,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨4,2,3,5,7⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨5,1,2,4,7⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 4 8 1 2 5 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 7 8 1 2 4 5

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (1,4,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨4,0,1,5,7⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 2 4 5 7 8 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨7,1,3,8,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨7,1,5,8,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 7 8 1 2 4 9

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (2,3,5,7)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (1,2,4,5)

def clause56 : Clause := [(relation56.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 18],⟨areaIndex (3,7,8),false,(130077/500000)⟩⟩, .regular ⟨.polynomial 1,[10, 42, 35],⟨areaIndex (1,2,7),false,(127/250)⟩⟩,
   .regular ⟨.polynomial 2,[7, 36, 33],⟨areaIndex (3,4,7),false,(122001/250000)⟩⟩, .regular ⟨.polynomial 3,[8, 33, 28],⟨areaIndex (2,3,8),false,(168501/250000)⟩⟩,
   .regular ⟨.polynomial 3,[9, 37, 34],⟨areaIndex (3,4,8),false,(122001/250000)⟩⟩, .regular ⟨.polynomial 4,[55, 47, 53, 49, 18],⟨areaIndex (1,2,5),true,(49917/500000)⟩⟩,
   .regular ⟨.polynomial 5,[50, 32, 48, 42, 10],⟨areaIndex (1,3,4),true,(467169/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 41, 48, 43, 16],⟨areaIndex (3,4,7),true,(155603/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[50, 42, 49, 43, 17],⟨areaIndex (3,5,7),true,(162431/1000000)⟩⟩, .regular ⟨.polynomial 8,[45, 27, 39, 1, 12],⟨areaIndex (3,4,8),true,(59921/500000)⟩⟩,
   .regular ⟨.polynomial 9,[51, 41, 48, 44, 7],⟨areaIndex (1,2,7),true,(106339/1000000)⟩⟩, .regular ⟨.polynomial 10,[44, 28, 41, 33, 6],⟨areaIndex (2,8,9),true,(106339/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(106339/1000000)⟩, ⟨areaIndex (1,2,7),true,(106339/1000000)⟩, ⟨areaIndex (3,4,8),true,(59921/500000)⟩,
   ⟨areaIndex (3,5,7),true,(162431/1000000)⟩, ⟨areaIndex (3,4,7),true,(155603/1000000)⟩, ⟨areaIndex (1,3,4),true,(467169/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(49917/500000)⟩, ⟨areaIndex (3,4,8),false,(122001/250000)⟩, ⟨areaIndex (2,3,8),false,(168501/250000)⟩,
   ⟨areaIndex (3,4,7),false,(122001/250000)⟩, ⟨areaIndex (1,2,7),false,(127/250)⟩, ⟨areaIndex (3,7,8),false,(130077/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[55, 31, 49, 41, 18],⟨areaIndex (2,5,9),true,(102217/1000000)⟩⟩, .regular ⟨.polynomial 12,[29, 45, 27, 48, 28, 47, 9],⟨areaIndex (5,7,9),true,(109289/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[40, 3, 53, 48, 56, 45, 21],⟨areaIndex (2,5,7),true,(1689/8000)⟩⟩, .regular ⟨.polynomial 14,[59, 35, 57, 45, 9, 5, 19],⟨areaIndex (1,4,8),true,(98627/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[58, 30, 53, 40, 56, 32, 16],⟨areaIndex (1,7,8),true,(12791/100000)⟩⟩, .regular ⟨.polynomial 16,[6, 58, 51],⟨areaIndex (1,2,3),true,(292339/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[23, 52, 10],⟨areaIndex (2,4,7),false,(611401/1000000)⟩⟩, .regular ⟨.polynomial 18,[49, 7, 36],⟨areaIndex (2,4,9),true,(292339/1000000)⟩⟩,
   .support 19 ⟨areaIndex (4,5,7), areaIndex (2,4,7), areaIndex (2,4,5), (1023/1000)⟩ [41, 1] ⟨areaIndex (2,4,5),true,(56127/500000)⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (1,2,5),true,(292339/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[48],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 22,[59],⟨areaIndex (2,4,5),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(292339/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(56127/500000)⟩, ⟨areaIndex (2,4,9),true,(292339/1000000)⟩, ⟨areaIndex (2,4,7),false,(611401/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(292339/1000000)⟩, ⟨areaIndex (1,7,8),true,(12791/100000)⟩, ⟨areaIndex (1,4,8),true,(98627/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(1689/8000)⟩, ⟨areaIndex (5,7,9),true,(109289/1000000)⟩, ⟨areaIndex (2,5,9),true,(102217/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[35, 47, 69, 71, 74, 6, 67],⟨areaIndex (1,2,7),true,(116551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,4, false⟩,[34, 59, 66, 0, 33, 32],⟨areaIndex (1,4,7),false,(379297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[0, 44, 9, 10, 69, 6, 53],⟨areaIndex (2,8,9),true,(126611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[32, 19, 58, 61, 3, 28],⟨areaIndex (4,5,7),false,(83857/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[5, 19, 13, 62, 33, 7],⟨areaIndex (2,4,7),false,(606299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,2,7, true⟩,[0, 47, 57, 59, 0],⟨areaIndex (2,7,8),false,(420299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[32, 47, 3, 60, 35, 62],⟨areaIndex (2,3,8),false,(625551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,4, false⟩,[31, 17, 54, 22, 43, 77, 41],⟨areaIndex (0,4,7),false,(95259/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[32, 18, 55, 23, 14, 10, 75],⟨areaIndex (1,2,7),true,(142531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[5, 49, 51, 53, 72, 7],⟨areaIndex (1,4,8),false,(154319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[6, 50, 52, 54, 65, 19],⟨areaIndex (2,7,8),true,(13589/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[7, 51, 53, 55, 15, 22, 62],⟨areaIndex (2,8,9),true,(150823/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(150823/1000000)⟩, ⟨areaIndex (2,7,8),true,(13589/100000)⟩, ⟨areaIndex (1,4,8),false,(154319/500000)⟩,
   ⟨areaIndex (1,2,7),true,(142531/1000000)⟩, ⟨areaIndex (0,4,7),false,(95259/125000)⟩, ⟨areaIndex (2,3,8),false,(625551/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(420299/1000000)⟩, ⟨areaIndex (2,4,7),false,(606299/1000000)⟩, ⟨areaIndex (4,5,7),false,(83857/250000)⟩,
   ⟨areaIndex (2,8,9),true,(126611/1000000)⟩, ⟨areaIndex (1,4,7),false,(379297/500000)⟩, ⟨areaIndex (1,2,7),true,(116551/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[8, 52, 54, 56, 37, 33],⟨areaIndex (3,4,8),false,(326621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,7, false⟩,[9, 53, 55, 57, 9],⟨areaIndex (4,7,8),false,(37357/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[10, 54, 56, 58, 57, 24],⟨areaIndex (5,8,9),true,(13457/125000)⟩⟩, .regular ⟨.polynomial 1,[6, 80, 73],⟨areaIndex (1,2,3),true,(328531/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[70, 5, 58],⟨areaIndex (2,4,7),true,(32189/100000)⟩⟩, .regular ⟨.polynomial 24,[71, 5, 58],⟨areaIndex (2,4,9),true,(336823/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[62, 59, 3],⟨areaIndex (4,5,9),true,(36707/125000)⟩⟩, .regular ⟨.polynomial 26,[3, 22, 21, 79, 20],⟨areaIndex (1,2,4),true,(132173/500000)⟩⟩,
   .regular ⟨.polynomial 27,[22, 2, 87, 23, 52],⟨areaIndex (2,5,9),true,(35091/250000)⟩⟩, .regular ⟨.polynomial 28,[80, 4, 79, 24, 50],⟨areaIndex (2,5,7),true,(11949/50000)⟩⟩,
   .regular ⟨.polynomial 5,[6, 72, 88, 82, 23],⟨areaIndex (1,3,4),true,(497419/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 81, 88, 83, 56],⟨areaIndex (3,4,7),true,(159657/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(159657/1000000)⟩, ⟨areaIndex (1,3,4),true,(497419/1000000)⟩, ⟨areaIndex (2,5,7),true,(11949/50000)⟩,
   ⟨areaIndex (2,5,9),true,(35091/250000)⟩, ⟨areaIndex (1,2,4),true,(132173/500000)⟩, ⟨areaIndex (4,5,9),true,(36707/125000)⟩,
   ⟨areaIndex (2,4,9),true,(336823/1000000)⟩, ⟨areaIndex (2,4,7),true,(32189/100000)⟩, ⟨areaIndex (1,2,3),true,(328531/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(13457/125000)⟩, ⟨areaIndex (4,7,8),false,(37357/250000)⟩, ⟨areaIndex (3,4,8),false,(326621/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[16, 24, 94, 7, 69],⟨areaIndex (0,2,4),false,(29141/40000)⟩⟩, .regular ⟨.polynomial 30,[5, 70, 88, 8, 23],⟨areaIndex (2,4,5),true,(142071/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[24, 26, 89, 9, 71],⟨areaIndex (1,2,4),false,(44379/62500)⟩⟩, .regular ⟨.polynomial 8,[87, 69, 81, 3, 22],⟨areaIndex (3,4,8),true,(65471/500000)⟩⟩,
   .regular ⟨.polynomial 31,[30, 9, 91, 7, 28],⟨areaIndex (1,5,9),true,(329029/1000000)⟩⟩, .regular ⟨.polynomial 32,[12, 69, 7, 71, 25],⟨areaIndex (2,7,8),true,(31101/200000)⟩⟩,
   .regular ⟨.polynomial 33,[74, 68, 71, 70, 16],⟨areaIndex (5,8,9),true,(115761/1000000)⟩⟩, .regular ⟨.polynomial 12,[71, 87, 69, 90, 0, 89, 24],⟨areaIndex (5,7,9),true,(60569/500000)⟩⟩,
   .regular ⟨.polynomial 14,[16, 76, 98, 86, 34, 4, 33],⟨areaIndex (1,4,8),true,(138033/1000000)⟩⟩, .regular ⟨.polynomial 34,[17, 75, 91, 0, 98, 87, 20],⟨areaIndex (1,2,7),true,(79663/500000)⟩⟩,
   .regular ⟨.polynomial 35,[36, 75, 5, 88, 101, 78, 24],⟨areaIndex (2,5,9),true,(26907/125000)⟩⟩, .regular ⟨.polynomial 36,[94, 77, 50, 89, 93, 79, 22],⟨areaIndex (2,5,7),true,(49059/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(49059/200000)⟩, ⟨areaIndex (2,5,9),true,(26907/125000)⟩, ⟨areaIndex (1,2,7),true,(79663/500000)⟩,
   ⟨areaIndex (1,4,8),true,(138033/1000000)⟩, ⟨areaIndex (5,7,9),true,(60569/500000)⟩, ⟨areaIndex (5,8,9),true,(115761/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(31101/200000)⟩, ⟨areaIndex (1,5,9),true,(329029/1000000)⟩, ⟨areaIndex (3,4,8),true,(65471/500000)⟩,
   ⟨areaIndex (1,2,4),false,(44379/62500)⟩, ⟨areaIndex (2,4,5),true,(142071/1000000)⟩, ⟨areaIndex (0,2,4),false,(29141/40000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[90, 4, 77, 0, 18, 76, 32],⟨areaIndex (2,8,9),true,(194983/1000000)⟩⟩, .regular ⟨.polynomial 38,[97, 77, 96, 79, 37, 60, 31],⟨areaIndex (3,4,5),true,(98259/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 103, 96],⟨areaIndex (1,2,3),true,(172663/500000)⟩⟩, .regular ⟨.polynomial 39,[93, 9, 81],⟨areaIndex (2,4,7),true,(68301/200000)⟩⟩,
   .regular ⟨.polynomial 18,[94, 3, 81],⟨areaIndex (2,4,9),true,(380983/1000000)⟩⟩, .regular ⟨.polynomial 40,[85, 82, 10],⟨areaIndex (4,5,9),true,(301761/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (1,2,5),true,(172663/500000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (2,3,5),false,(901741/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[18],⟨areaIndex (2,3,4),false,(857929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,4, false⟩,[78, 103, 110, 11, 18, 76],⟨areaIndex (1,4,7),false,(374887/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,4, false⟩,[79, 104, 111, 12, 26, 1],⟨areaIndex (2,4,7),false,(592571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[2, 23, 7, 105, 8, 27],⟨areaIndex (1,2,7),true,(83057/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(83057/500000)⟩, ⟨areaIndex (2,4,7),false,(592571/1000000)⟩, ⟨areaIndex (1,4,7),false,(374887/500000)⟩,
   ⟨areaIndex (2,3,4),false,(857929/1000000)⟩, ⟨areaIndex (2,3,5),false,(901741/1000000)⟩, ⟨areaIndex (1,2,5),true,(172663/500000)⟩,
   ⟨areaIndex (4,5,9),true,(301761/1000000)⟩, ⟨areaIndex (2,4,9),true,(380983/1000000)⟩, ⟨areaIndex (2,4,7),true,(68301/200000)⟩,
   ⟨areaIndex (1,2,3),true,(172663/500000)⟩, ⟨areaIndex (3,4,5),true,(98259/1000000)⟩, ⟨areaIndex (2,8,9),true,(194983/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[3, 24, 8, 106, 107, 22],⟨areaIndex (2,5,7),true,(256647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[4, 25, 9, 107, 4],⟨areaIndex (3,4,7),false,(6616/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[5, 26, 10, 108, 50, 75],⟨areaIndex (4,5,7),false,(334871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,4, false⟩,[7, 66, 2, 109, 26, 87, 121],⟨areaIndex (0,4,7),false,(44727/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[78, 93, 15, 106, 7, 108],⟨areaIndex (2,3,8),false,(624013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[2, 93, 95, 97, 116, 7],⟨areaIndex (1,4,8),false,(9499/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[3, 94, 96, 98, 14, 5],⟨areaIndex (2,7,8),true,(83059/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[4, 95, 97, 99, 14, 20, 106],⟨areaIndex (2,8,9),true,(206931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[5, 96, 98, 100, 81, 6],⟨areaIndex (3,4,8),false,(297643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[6, 97, 99, 101, 15, 25],⟨areaIndex (5,8,9),true,(117447/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[10, 123, 116],⟨areaIndex (1,2,3),true,(176057/500000)⟩⟩, .regular ⟨.polynomial 23,[113, 4, 101],⟨areaIndex (2,4,7),true,(176059/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(176059/500000)⟩, ⟨areaIndex (1,2,3),true,(176057/500000)⟩, ⟨areaIndex (5,8,9),true,(117447/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(297643/1000000)⟩, ⟨areaIndex (2,8,9),true,(206931/1000000)⟩, ⟨areaIndex (2,7,8),true,(83059/500000)⟩,
   ⟨areaIndex (1,4,8),false,(9499/31250)⟩, ⟨areaIndex (2,3,8),false,(624013/1000000)⟩, ⟨areaIndex (0,4,7),false,(44727/62500)⟩,
   ⟨areaIndex (4,5,7),false,(334871/1000000)⟩, ⟨areaIndex (3,4,7),false,(6616/15625)⟩, ⟨areaIndex (2,5,7),true,(256647/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 24,[114, 4, 101],⟨areaIndex (2,4,9),true,(392931/1000000)⟩⟩, .regular ⟨.polynomial 25,[105, 102, 3],⟨areaIndex (4,5,9),true,(303447/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 36, 19, 122, 18],⟨areaIndex (1,2,4),true,(160623/500000)⟩⟩, .regular ⟨.polynomial 28,[122, 3, 121, 37, 18],⟨areaIndex (2,5,7),true,(16509/62500)⟩⟩,
   .regular ⟨.polynomial 5,[5, 26, 130, 124, 20],⟨areaIndex (1,3,4),true,(252403/500000)⟩⟩, .regular ⟨.polynomial 6,[0, 123, 130, 125, 98],⟨areaIndex (3,4,7),true,(80323/500000)⟩⟩,
   .regular ⟨.polynomial 29,[14, 66, 136, 6, 111],⟨areaIndex (0,2,4),false,(133503/200000)⟩⟩, .regular ⟨.polynomial 30,[4, 112, 130, 7, 21],⟨areaIndex (2,4,5),true,(169177/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[22, 68, 131, 8, 113],⟨areaIndex (1,2,4),false,(688939/1000000)⟩⟩, .regular ⟨.polynomial 41,[129, 114, 69, 19, 22],⟨areaIndex (3,4,5),true,(54051/500000)⟩⟩,
   .regular ⟨.polynomial 8,[130, 112, 124, 4, 23],⟨areaIndex (3,4,8),true,(13413/100000)⟩⟩, .regular ⟨.polynomial 42,[28, 116, 134, 7, 71],⟨areaIndex (1,5,7),true,(406093/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(406093/1000000)⟩, ⟨areaIndex (3,4,8),true,(13413/100000)⟩, ⟨areaIndex (3,4,5),true,(54051/500000)⟩,
   ⟨areaIndex (1,2,4),false,(688939/1000000)⟩, ⟨areaIndex (2,4,5),true,(169177/1000000)⟩, ⟨areaIndex (0,2,4),false,(133503/200000)⟩,
   ⟨areaIndex (3,4,7),true,(80323/500000)⟩, ⟨areaIndex (1,3,4),true,(252403/500000)⟩, ⟨areaIndex (2,5,7),true,(16509/62500)⟩,
   ⟨areaIndex (1,2,4),true,(160623/500000)⟩, ⟨areaIndex (4,5,9),true,(303447/1000000)⟩, ⟨areaIndex (2,4,9),true,(392931/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 31,[29, 10, 135, 37, 72],⟨areaIndex (1,5,9),true,(104199/250000)⟩⟩, .regular ⟨.polynomial 43,[117, 41, 11, 113, 22],⟨areaIndex (5,8,9),true,(23583/200000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 114, 10, 116, 23],⟨areaIndex (2,7,8),true,(171147/1000000)⟩⟩, .regular ⟨.polynomial 12,[115, 131, 113, 134, 1, 133, 22],⟨areaIndex (5,7,9),true,(60879/500000)⟩⟩,
   .regular ⟨.polynomial 14,[17, 120, 142, 130, 33, 5, 32],⟨areaIndex (1,4,8),true,(30037/200000)⟩⟩, .regular ⟨.polynomial 34,[18, 119, 135, 0, 142, 131, 20],⟨areaIndex (1,2,7),true,(46501/250000)⟩⟩,
   .regular ⟨.polynomial 44,[35, 120, 6, 132, 0, 122, 24],⟨areaIndex (2,5,7),true,(286807/1000000)⟩⟩, .regular ⟨.polynomial 35,[36, 120, 6, 133, 146, 123, 25],⟨areaIndex (2,5,9),true,(261627/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[134, 4, 121, 1, 19, 120, 29],⟨areaIndex (2,8,9),true,(22259/100000)⟩⟩, .regular ⟨.polynomial 45,[18, 121, 144, 6, 38, 123, 81],⟨areaIndex (1,7,8),true,(261701/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 147, 140],⟨areaIndex (1,2,3),true,(93001/250000)⟩⟩, .regular ⟨.polynomial 46,[6, 1, 125],⟨areaIndex (1,4,7),true,(252443/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(252443/500000)⟩, ⟨areaIndex (1,2,3),true,(93001/250000)⟩, ⟨areaIndex (1,7,8),true,(261701/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(22259/100000)⟩, ⟨areaIndex (2,5,9),true,(261627/1000000)⟩, ⟨areaIndex (2,5,7),true,(286807/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(46501/250000)⟩, ⟨areaIndex (1,4,8),true,(30037/200000)⟩, ⟨areaIndex (5,7,9),true,(60879/500000)⟩,
   ⟨areaIndex (2,7,8),true,(171147/1000000)⟩, ⟨areaIndex (5,8,9),true,(23583/200000)⟩, ⟨areaIndex (1,5,9),true,(104199/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 39,[138, 9, 126],⟨areaIndex (2,4,7),true,(357147/1000000)⟩⟩, .regular ⟨.polynomial 18,[139, 4, 126],⟨areaIndex (2,4,9),true,(40859/100000)⟩⟩,
   .regular ⟨.polynomial 40,[130, 127, 12],⟨areaIndex (4,5,9),true,(60783/200000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(93001/250000)⟩⟩,
   .regular ⟨.polynomial 21,[18],⟨areaIndex (2,3,5),false,(445949/500000)⟩⟩, .regular ⟨.polynomial 22,[21],⟨areaIndex (2,3,4),false,(830823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,4, false⟩,[123, 148, 155, 12, 21, 121],⟨areaIndex (1,4,7),false,(746943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,4, false⟩,[124, 149, 156, 13, 28, 1],⟨areaIndex (2,4,7),false,(113021/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[2, 26, 7, 150, 9, 29],⟨areaIndex (1,2,7),true,(195873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[3, 27, 8, 151, 3],⟨areaIndex (3,4,7),false,(95169/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[4, 28, 9, 152, 94, 119],⟨areaIndex (4,5,7),false,(332839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,4, false⟩,[6, 110, 16, 153, 28, 131, 165],⟨areaIndex (0,4,7),false,(703273/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(703273/1000000)⟩, ⟨areaIndex (4,5,7),false,(332839/1000000)⟩, ⟨areaIndex (3,4,7),false,(95169/250000)⟩,
   ⟨areaIndex (1,2,7),true,(195873/1000000)⟩, ⟨areaIndex (2,4,7),false,(113021/200000)⟩, ⟨areaIndex (1,4,7),false,(746943/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(830823/1000000)⟩, ⟨areaIndex (2,3,5),false,(445949/500000)⟩, ⟨areaIndex (1,2,5),true,(93001/250000)⟩,
   ⟨areaIndex (4,5,9),true,(60783/200000)⟩, ⟨areaIndex (2,4,9),true,(40859/100000)⟩, ⟨areaIndex (2,4,7),true,(357147/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,4), 8,1,2, true⟩,[4, 138, 21, 150, 27, 118],⟨areaIndex (1,2,8),false,(545783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,1,3, true⟩,[5, 139, 22, 151, 14, 128, 162],⟨areaIndex (1,3,8),false,(261713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[6, 140, 23, 152, 158, 32],⟨areaIndex (3,4,8),true,(2813/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[4, 139, 141, 143, 162, 8],⟨areaIndex (1,4,8),false,(149999/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[5, 140, 142, 144, 160, 159, 158],⟨areaIndex (2,3,8),true,(101071/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[6, 141, 143, 145, 16, 22],⟨areaIndex (2,7,8),true,(17993/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[7, 142, 144, 146, 16, 22, 153],⟨areaIndex (2,8,9),true,(228297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[8, 143, 145, 147, 16, 27],⟨areaIndex (5,8,9),true,(118939/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[11, 169, 162],⟨areaIndex (1,2,3),true,(381873/1000000)⟩⟩, .regular ⟨.polynomial 3,[15, 159, 6],⟨areaIndex (2,3,8),false,(597173/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[160, 4, 148],⟨areaIndex (2,4,7),true,(36593/100000)⟩⟩, .regular ⟨.polynomial 24,[161, 4, 148],⟨areaIndex (2,4,9),true,(414297/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(414297/1000000)⟩, ⟨areaIndex (2,4,7),true,(36593/100000)⟩, ⟨areaIndex (2,3,8),false,(597173/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(381873/1000000)⟩, ⟨areaIndex (5,8,9),true,(118939/1000000)⟩, ⟨areaIndex (2,8,9),true,(228297/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(17993/100000)⟩, ⟨areaIndex (2,3,8),true,(101071/250000)⟩, ⟨areaIndex (1,4,8),false,(149999/500000)⟩,
   ⟨areaIndex (3,4,8),true,(2813/20000)⟩, ⟨areaIndex (1,3,8),false,(261713/500000)⟩, ⟨areaIndex (1,2,8),false,(545783/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 25,[152, 149, 4],⟨areaIndex (4,5,9),true,(304939/1000000)⟩⟩, .regular ⟨.polynomial 26,[4, 41, 21, 169, 20],⟨areaIndex (1,2,4),true,(45237/125000)⟩⟩,
   .regular ⟨.polynomial 5,[5, 40, 176, 170, 21],⟨areaIndex (1,3,4),true,(51787/100000)⟩⟩, .regular ⟨.polynomial 6,[0, 169, 176, 171, 144],⟨areaIndex (3,4,7),true,(162397/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[185, 157, 182, 28, 16],⟨areaIndex (1,4,5),true,(13587/125000)⟩⟩, .regular ⟨.polynomial 29,[17, 113, 183, 6, 158],⟨areaIndex (0,2,4),false,(162339/250000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 159, 1, 7, 23],⟨areaIndex (2,4,5),true,(94213/500000)⟩⟩, .regular ⟨.polynomial 30,[24, 115, 2, 8, 160],⟨areaIndex (1,2,4),false,(135333/200000)⟩⟩,
   .regular ⟨.polynomial 41,[176, 161, 116, 22, 24],⟨areaIndex (3,4,5),true,(17063/125000)⟩⟩, .regular ⟨.polynomial 8,[177, 159, 171, 5, 25],⟨areaIndex (3,4,8),true,(70469/500000)⟩⟩,
   .regular ⟨.polynomial 42,[30, 163, 5, 39, 118],⟨areaIndex (1,5,7),true,(220529/500000)⟩⟩, .regular ⟨.polynomial 31,[31, 10, 6, 39, 119],⟨areaIndex (1,5,9),true,(14489/31250)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(14489/31250)⟩, ⟨areaIndex (1,5,7),true,(220529/500000)⟩, ⟨areaIndex (3,4,8),true,(70469/500000)⟩,
   ⟨areaIndex (3,4,5),true,(17063/125000)⟩, ⟨areaIndex (1,2,4),false,(135333/200000)⟩, ⟨areaIndex (2,4,5),true,(94213/500000)⟩,
   ⟨areaIndex (0,2,4),false,(162339/250000)⟩, ⟨areaIndex (1,4,5),true,(13587/125000)⟩, ⟨areaIndex (3,4,7),true,(162397/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(51787/100000)⟩, ⟨areaIndex (1,2,4),true,(45237/125000)⟩, ⟨areaIndex (4,5,9),true,(304939/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 43,[164, 44, 11, 160, 25],⟨areaIndex (5,8,9),true,(4769/40000)⟩⟩, .regular ⟨.polynomial 9,[186, 14, 37, 179, 27],⟨areaIndex (1,2,7),true,(106371/500000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 167, 3, 15, 31],⟨areaIndex (2,5,7),true,(295539/1000000)⟩⟩, .regular ⟨.polynomial 32,[16, 163, 0, 165, 28],⟨areaIndex (2,7,8),true,(184823/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[164, 180, 162, 183, 3, 182, 18],⟨areaIndex (5,7,9),true,(63717/500000)⟩⟩, .regular ⟨.polynomial 49,[165, 17, 163, 10, 0, 179, 33],⟨areaIndex (5,8,9),true,(60081/500000)⟩⟩,
   .regular ⟨.polynomial 14,[21, 170, 192, 180, 38, 8, 37],⟨areaIndex (1,4,8),true,(80899/500000)⟩⟩, .regular ⟨.polynomial 44,[39, 169, 8, 181, 5, 171, 27],⟨areaIndex (2,5,7),true,(318001/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[40, 169, 8, 182, 195, 172, 28],⟨areaIndex (2,5,9),true,(71971/250000)⟩⟩, .regular ⟨.polynomial 37,[183, 4, 170, 1, 21, 169, 34],⟨areaIndex (2,8,9),true,(240221/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[20, 170, 17, 6, 42, 172, 130],⟨areaIndex (1,7,8),true,(2887/10000)⟩⟩, .regular ⟨.polynomial 16,[9, 196, 189],⟨areaIndex (1,2,3),true,(199371/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(199371/500000)⟩, ⟨areaIndex (1,7,8),true,(2887/10000)⟩, ⟨areaIndex (2,8,9),true,(240221/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(71971/250000)⟩, ⟨areaIndex (2,5,7),true,(318001/1000000)⟩, ⟨areaIndex (1,4,8),true,(80899/500000)⟩,
   ⟨areaIndex (5,8,9),true,(60081/500000)⟩, ⟨areaIndex (5,7,9),true,(63717/500000)⟩, ⟨areaIndex (2,7,8),true,(184823/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(295539/1000000)⟩, ⟨areaIndex (1,2,7),true,(106371/500000)⟩, ⟨areaIndex (5,8,9),true,(4769/40000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 46,[5, 1, 174],⟨areaIndex (1,4,7),true,(271749/500000)⟩⟩, .regular ⟨.polynomial 39,[187, 9, 175],⟨areaIndex (2,4,7),true,(370823/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[188, 4, 175],⟨areaIndex (2,4,9),true,(426221/1000000)⟩⟩, .regular ⟨.polynomial 40,[179, 176, 9],⟨areaIndex (4,5,9),true,(153081/500000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(199371/500000)⟩⟩, .regular ⟨.polynomial 21,[20],⟨areaIndex (2,3,5),false,(107937/125000)⟩⟩,
   .regular ⟨.polynomial 22,[23],⟨areaIndex (2,3,4),false,(405787/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,4, false⟩,[172, 197, 204, 17, 23, 170],⟨areaIndex (1,4,7),false,(372649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,4, false⟩,[173, 198, 205, 18, 30, 1],⟨areaIndex (2,4,7),false,(545567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[174, 199, 206, 19, 4, 3],⟨areaIndex (2,5,7),false,(144659/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[3, 30, 8, 200, 10, 32],⟨areaIndex (1,2,7),true,(111831/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[4, 31, 9, 201, 4],⟨areaIndex (3,4,7),false,(347751/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(347751/1000000)⟩, ⟨areaIndex (1,2,7),true,(111831/500000)⟩, ⟨areaIndex (2,5,7),false,(144659/250000)⟩,
   ⟨areaIndex (2,4,7),false,(545567/1000000)⟩, ⟨areaIndex (1,4,7),false,(372649/500000)⟩, ⟨areaIndex (2,3,4),false,(405787/500000)⟩,
   ⟨areaIndex (2,3,5),false,(107937/125000)⟩, ⟨areaIndex (1,2,5),true,(199371/500000)⟩, ⟨areaIndex (4,5,9),true,(153081/500000)⟩,
   ⟨areaIndex (2,4,9),true,(426221/1000000)⟩, ⟨areaIndex (2,4,7),true,(370823/1000000)⟩, ⟨areaIndex (1,4,7),true,(271749/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[5, 32, 10, 202, 144, 169],⟨areaIndex (4,5,7),false,(207/625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[6, 27, 199, 44, 6],⟨areaIndex (2,3,8),false,(144409/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,4, false⟩,[8, 161, 18, 204, 32, 182, 216],⟨areaIndex (0,4,7),false,(69573/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,8, false⟩,[1, 195, 23, 205, 50, 49],⟨areaIndex (1,7,8),false,(225379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[3, 188, 190, 192, 35, 8],⟨areaIndex (1,4,8),false,(148111/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[4, 189, 191, 193, 15, 21],⟨areaIndex (2,7,8),true,(193419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[5, 190, 192, 194, 15, 21, 201],⟨areaIndex (2,8,9),true,(24129/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[6, 191, 193, 195, 15, 26],⟨areaIndex (5,8,9),true,(15219/125000)⟩⟩,
   .regular ⟨.polynomial 0,[13, 194],⟨areaIndex (3,7,8),false,(52931/250000)⟩⟩, .regular ⟨.polynomial 1,[10, 218, 211],⟨areaIndex (1,2,3),true,(204831/500000)⟩⟩,
   .regular ⟨.polynomial 23,[208, 4, 196],⟨areaIndex (2,4,7),true,(379419/1000000)⟩⟩, .regular ⟨.polynomial 24,[209, 4, 196],⟨areaIndex (2,4,9),true,(42729/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(42729/100000)⟩, ⟨areaIndex (2,4,7),true,(379419/1000000)⟩, ⟨areaIndex (1,2,3),true,(204831/500000)⟩,
   ⟨areaIndex (3,7,8),false,(52931/250000)⟩, ⟨areaIndex (5,8,9),true,(15219/125000)⟩, ⟨areaIndex (2,8,9),true,(24129/100000)⟩,
   ⟨areaIndex (2,7,8),true,(193419/1000000)⟩, ⟨areaIndex (1,4,8),false,(148111/500000)⟩, ⟨areaIndex (1,7,8),false,(225379/500000)⟩,
   ⟨areaIndex (0,4,7),false,(69573/100000)⟩, ⟨areaIndex (2,3,8),false,(144409/250000)⟩, ⟨areaIndex (4,5,7),false,(207/625)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 25,[200, 197, 4],⟨areaIndex (4,5,9),true,(38469/125000)⟩⟩, .regular ⟨.polynomial 26,[3, 42, 20, 217, 19],⟨areaIndex (1,2,4),true,(204933/500000)⟩⟩,
   .regular ⟨.polynomial 47,[231, 203, 228, 25, 11],⟨areaIndex (1,4,5),true,(28759/250000)⟩⟩, .regular ⟨.polynomial 29,[12, 159, 229, 4, 204],⟨areaIndex (0,2,4),false,(318293/500000)⟩⟩,
   .regular ⟨.polynomial 30,[20, 160, 1, 5, 205],⟨areaIndex (1,2,4),false,(82623/125000)⟩⟩, .regular ⟨.polynomial 41,[221, 206, 161, 17, 20],⟨areaIndex (3,4,5),true,(159859/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[25, 207, 3, 34, 162],⟨areaIndex (1,5,7),true,(241553/500000)⟩⟩, .regular ⟨.polynomial 31,[26, 6, 4, 34, 163],⟨areaIndex (1,5,9),true,(2037/4000)⟩⟩,
   .regular ⟨.polynomial 9,[229, 9, 31, 222, 20],⟨areaIndex (1,2,7),true,(123409/500000)⟩⟩, .regular ⟨.polynomial 9,[230, 10, 32, 223, 187],⟨areaIndex (3,4,7),true,(168959/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[1, 211, 3, 11, 26],⟨areaIndex (2,5,7),true,(10573/31250)⟩⟩, .regular ⟨.polynomial 50,[232, 205, 36, 214, 14],⟨areaIndex (1,7,9),true,(83831/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(83831/500000)⟩, ⟨areaIndex (2,5,7),true,(10573/31250)⟩, ⟨areaIndex (3,4,7),true,(168959/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(123409/500000)⟩, ⟨areaIndex (1,5,9),true,(2037/4000)⟩, ⟨areaIndex (1,5,7),true,(241553/500000)⟩,
   ⟨areaIndex (3,4,5),true,(159859/1000000)⟩, ⟨areaIndex (1,2,4),false,(82623/125000)⟩, ⟨areaIndex (0,2,4),false,(318293/500000)⟩,
   ⟨areaIndex (1,4,5),true,(28759/250000)⟩, ⟨areaIndex (1,2,4),true,(204933/500000)⟩, ⟨areaIndex (4,5,9),true,(38469/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 51,[5, 206, 0, 208, 20],⟨areaIndex (5,7,9),true,(26853/200000)⟩⟩, .regular ⟨.polynomial 32,[14, 209, 2, 211, 24],⟨areaIndex (2,7,8),true,(201543/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[33, 212, 7, 224, 5, 214, 21],⟨areaIndex (2,5,7),true,(88587/250000)⟩⟩, .regular ⟨.polynomial 44,[34, 213, 8, 225, 6, 215, 29],⟨areaIndex (1,4,8),true,(90701/500000)⟩⟩,
   .regular ⟨.polynomial 35,[35, 213, 8, 226, 239, 216, 23],⟨areaIndex (2,5,9),true,(62853/200000)⟩⟩, .regular ⟨.polynomial 37,[227, 4, 214, 2, 17, 213, 28],⟨areaIndex (2,8,9),true,(128591/500000)⟩⟩,
   .regular ⟨.polynomial 45,[16, 214, 15, 4, 37, 216, 26],⟨areaIndex (2,4,5),true,(109133/500000)⟩⟩, .regular ⟨.polynomial 45,[17, 215, 16, 5, 38, 217, 175],⟨areaIndex (1,7,8),true,(4019/12500)⟩⟩,
   .regular ⟨.polynomial 52,[18, 214, 20, 0, 243, 218, 206],⟨areaIndex (2,7,8),true,(25739/125000)⟩⟩, .regular ⟨.polynomial 16,[12, 242, 235],⟨areaIndex (1,2,3),true,(216409/500000)⟩⟩,
   .regular ⟨.polynomial 46,[6, 2, 220],⟨areaIndex (1,4,7),true,(297961/500000)⟩⟩, .regular ⟨.polynomial 53,[237, 8, 194],⟨areaIndex (2,3,5),true,(609779/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(609779/1000000)⟩, ⟨areaIndex (1,4,7),true,(297961/500000)⟩, ⟨areaIndex (1,2,3),true,(216409/500000)⟩,
   ⟨areaIndex (2,7,8),true,(25739/125000)⟩, ⟨areaIndex (1,7,8),true,(4019/12500)⟩, ⟨areaIndex (2,4,5),true,(109133/500000)⟩,
   ⟨areaIndex (2,8,9),true,(128591/500000)⟩, ⟨areaIndex (2,5,9),true,(62853/200000)⟩, ⟨areaIndex (1,4,8),true,(90701/500000)⟩,
   ⟨areaIndex (2,5,7),true,(88587/250000)⟩, ⟨areaIndex (2,7,8),true,(201543/1000000)⟩, ⟨areaIndex (5,7,9),true,(26853/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 39,[234, 3, 222],⟨areaIndex (2,4,7),true,(48989/125000)⟩⟩, .regular ⟨.polynomial 18,[235, 7, 222],⟨areaIndex (2,4,9),true,(221591/500000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(216409/500000)⟩⟩, .regular ⟨.polynomial 21,[21],⟨areaIndex (2,3,5),false,(840141/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (3,4,5),false,(390221/1000000)⟩⟩, .regular ⟨.polynomial 22,[10],⟨areaIndex (2,3,4),false,(390867/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,4, false⟩,[219, 244, 251, 21, 28, 0],⟨areaIndex (2,4,7),false,(32331/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[220, 245, 252, 22, 253, 7],⟨areaIndex (3,5,7),true,(162929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[2, 22, 7, 246, 28, 224],⟨areaIndex (0,4,7),false,(688623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[3, 23, 8, 247, 11, 31],⟨areaIndex (1,2,7),true,(265747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[4, 24, 9, 248, 246, 8],⟨areaIndex (2,7,9),true,(24837/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[5, 25, 10, 249, 5],⟨areaIndex (3,4,7),false,(148411/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(148411/500000)⟩, ⟨areaIndex (2,7,9),true,(24837/250000)⟩, ⟨areaIndex (1,2,7),true,(265747/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(688623/1000000)⟩, ⟨areaIndex (3,5,7),true,(162929/1000000)⟩, ⟨areaIndex (2,4,7),false,(32331/62500)⟩,
   ⟨areaIndex (2,3,4),false,(390867/500000)⟩, ⟨areaIndex (3,4,5),false,(390221/1000000)⟩, ⟨areaIndex (2,3,5),false,(840141/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(216409/500000)⟩, ⟨areaIndex (2,4,9),true,(221591/500000)⟩, ⟨areaIndex (2,4,7),true,(48989/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[6, 26, 11, 250, 192, 7],⟨areaIndex (4,5,7),false,(65119/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[9, 5, 22, 251, 32, 224, 34],⟨areaIndex (1,4,7),false,(46083/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,1,7, true⟩,[7, 236, 17, 248, 4, 0],⟨areaIndex (1,7,8),false,(424437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[2, 235, 237, 239, 14, 24],⟨areaIndex (2,7,8),true,(106577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[3, 236, 238, 240, 14, 23, 5],⟨areaIndex (2,8,9),true,(4046/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,7, true⟩,[4, 237, 239, 241, 31, 9],⟨areaIndex (3,7,8),true,(94797/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[0, 240],⟨areaIndex (2,3,4),true,(694647/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 264, 257],⟨areaIndex (1,2,3),true,(451747/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[254, 4, 242],⟨areaIndex (2,4,7),true,(199577/500000)⟩⟩, .regular ⟨.polynomial 24,[255, 4, 242],⟨areaIndex (2,4,9),true,(27809/62500)⟩⟩,
   .regular ⟨.polynomial 26,[2, 27, 19, 3, 18],⟨areaIndex (1,2,4),true,(19009/40000)⟩⟩, .regular ⟨.polynomial 54,[3, 2, 0, 261, 17],⟨areaIndex (1,2,7),true,(143599/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(143599/500000)⟩, ⟨areaIndex (1,2,4),true,(19009/40000)⟩, ⟨areaIndex (2,4,9),true,(27809/62500)⟩,
   ⟨areaIndex (2,4,7),true,(199577/500000)⟩, ⟨areaIndex (1,2,3),true,(451747/1000000)⟩, ⟨areaIndex (2,3,4),true,(694647/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(94797/1000000)⟩, ⟨areaIndex (2,8,9),true,(4046/15625)⟩, ⟨areaIndex (2,7,8),true,(106577/500000)⟩,
   ⟨areaIndex (1,7,8),false,(424437/1000000)⟩, ⟨areaIndex (1,4,7),false,(46083/62500)⟩, ⟨areaIndex (4,5,7),false,(65119/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 55,[21, 3, 0, 29, 43],⟨areaIndex (2,5,7),true,(178103/500000)⟩⟩, .regular ⟨.polynomial 47,[278, 250, 275, 26, 16],⟨areaIndex (1,4,5),true,(123303/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 206, 0, 5, 251],⟨areaIndex (1,2,4),false,(316139/500000)⟩⟩, .regular ⟨.polynomial 42,[24, 252, 1, 2, 207],⟨areaIndex (1,5,7),true,(538161/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[273, 7, 29, 266, 16],⟨areaIndex (1,2,7),true,(9743/31250)⟩⟩, .regular ⟨.polynomial 48,[0, 254, 1, 8, 15],⟨areaIndex (2,5,7),true,(102327/250000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 250, 0, 252, 17],⟨areaIndex (2,7,8),true,(230921/1000000)⟩⟩, .regular ⟨.polynomial 45,[8, 251, 5, 0, 28, 253, 16],⟨areaIndex (2,4,5),true,(266049/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 252, 6, 1, 29, 254, 212],⟨areaIndex (1,7,8),true,(369023/1000000)⟩⟩, .regular ⟨.polynomial 45,[213, 18, 10, 253, 30, 255, 2],⟨areaIndex (1,4,5),false,(196733/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[11, 252, 12, 1, 281, 256, 244],⟨areaIndex (2,7,8),true,(24269/100000)⟩⟩, .regular ⟨.polynomial 56,[32, 1, 3],⟨areaIndex (1,2,4),true,(251067/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(251067/500000)⟩, ⟨areaIndex (2,7,8),true,(24269/100000)⟩, ⟨areaIndex (1,4,5),false,(196733/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(369023/1000000)⟩, ⟨areaIndex (2,4,5),true,(266049/1000000)⟩, ⟨areaIndex (2,7,8),true,(230921/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(102327/250000)⟩, ⟨areaIndex (1,2,7),true,(9743/31250)⟩, ⟨areaIndex (1,5,7),true,(538161/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(316139/500000)⟩, ⟨areaIndex (1,4,5),true,(123303/1000000)⟩, ⟨areaIndex (2,5,7),true,(178103/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 56,[9, 2, 4],⟨areaIndex (1,2,5),false,(281481/500000)⟩⟩, .regular ⟨.polynomial 39,[271, 2, 259],⟨areaIndex (2,4,7),true,(42869/100000)⟩⟩,
   .regular ⟨.polynomial 20,[1],⟨areaIndex (1,2,3),false,(281481/500000)⟩⟩, .regular ⟨.polynomial 22,[7],⟨areaIndex (2,3,4),false,(733951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,4, false⟩,[1, 278, 285, 11, 4, 0],⟨areaIndex (2,4,7),false,(204253/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(204253/500000)⟩, ⟨areaIndex (2,3,4),false,(733951/1000000)⟩, ⟨areaIndex (1,2,3),false,(281481/500000)⟩,
   ⟨areaIndex (2,4,7),true,(42869/100000)⟩, ⟨areaIndex (1,2,5),false,(281481/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 3) (u := 0)
    (index := areaIndex (2,4,7)) (low := (42869/100000))
    (high := (204253/500000)) hb21
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmmmStage0
