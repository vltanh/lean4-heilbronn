module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rppmpmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(73253/250000)), ((105659/1000000),(282237/500000)), ((105763/250000),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(628737/1000000)), ((415943/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((77917/500000),(723317/1000000)), ((129479/500000),(170863/200000)), ((14261/62500),(907/1000)), ((508943/1000000),(907/1000)), ((601801/1000000),(1)), ((119813/1000000),(745807/1000000))]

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
   Bracket.fact (0,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) false, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false,
   Bracket.fact (0,7,9) false, Bracket.fact (0,3,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(77024488781/100000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(584057/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(864823451/1000000000)⟩, ⟨areaIndex (1,4,9),false,(894341/1000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩, ⟨areaIndex (0,1,4),false,(145825957539/250000000000)⟩, ⟨areaIndex (0,1,3),false,(79949032789/125000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(15318139679/62500000000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(37775002747/250000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (77024488781/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (584057/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (864823451/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (145825957539/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (79949032789/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (15318139679/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (37775002747/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 7 0 3 4 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,3,4,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,3,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (3,4,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (3,4,8,9)

def clause16 : Clause := [(relation16.index facts false).getD []]

def terms17 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms18 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation21 : Relation := .fan (0,1,8) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (0,3,5) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (1,2,4) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,3,4) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,4,5) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (3,4,5) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (3,4,9) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (3,5,9) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨3,0,4,8,9⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨4,1,3,5,8⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 4 7 2 3 5 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def terms32 : SignedPoly := [((1),[(0,1,8),(0,3,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,3)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation33 : Relation := .six 0 7 1 3 4 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 42, 19],⟨areaIndex (0,4,8),false,(4769/10000)⟩⟩, .regular ⟨.polynomial 1,[6, 34, 20],⟨areaIndex (1,3,8),false,(522341/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[40, 37, 39, 38, 6],⟨areaIndex (1,2,3),true,(101179/1000000)⟩⟩, .regular ⟨.polynomial 3,[54, 22, 45, 39, 9],⟨areaIndex (1,3,8),true,(61161/250000)⟩⟩,
   .regular ⟨.polynomial 4,[50, 23, 46, 34, 10],⟨areaIndex (2,3,8),true,(59273/500000)⟩⟩, .regular ⟨.polynomial 5,[51, 23, 50, 34, 8],⟨areaIndex (0,3,9),true,(76849/500000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 24, 42, 35, 9],⟨areaIndex (1,3,9),true,(107271/1000000)⟩⟩, .regular ⟨.polynomial 7,[57, 28, 48, 43, 13],⟨areaIndex (1,4,5),true,(27689/250000)⟩⟩,
   .regular ⟨.polynomial 8,[58, 27, 53, 41, 13],⟨areaIndex (0,4,8),true,(7109/31250)⟩⟩, .regular ⟨.polynomial 9,[51, 20, 48, 28, 8],⟨areaIndex (3,8,9),true,(21763/200000)⟩⟩,
   .regular ⟨.polynomial 10,[43, 26, 42, 29, 8],⟨areaIndex (4,5,8),true,(24837/250000)⟩⟩, .regular ⟨.polynomial 11,[56, 42, 30, 59, 53, 45, 10],⟨areaIndex (1,3,7),true,(5197/25000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(5197/25000)⟩, ⟨areaIndex (4,5,8),true,(24837/250000)⟩, ⟨areaIndex (3,8,9),true,(21763/200000)⟩,
   ⟨areaIndex (0,4,8),true,(7109/31250)⟩, ⟨areaIndex (1,4,5),true,(27689/250000)⟩, ⟨areaIndex (1,3,9),true,(107271/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(76849/500000)⟩, ⟨areaIndex (2,3,8),true,(59273/500000)⟩, ⟨areaIndex (1,3,8),true,(61161/250000)⟩,
   ⟨areaIndex (1,2,3),true,(101179/1000000)⟩, ⟨areaIndex (1,3,8),false,(522341/1000000)⟩, ⟨areaIndex (0,4,8),false,(4769/10000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[18, 3, 31],⟨areaIndex (0,3,8),false,(132103/250000)⟩⟩, .regular ⟨.polynomial 13,[18, 9, 32],⟨areaIndex (1,4,8),false,(556697/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 40, 33],⟨areaIndex (2,3,4),true,(152273/500000)⟩⟩, .regular ⟨.polynomial 15,[34, 31, 4],⟨areaIndex (3,4,5),true,(71337/250000)⟩⟩,
   .regular ⟨.polynomial 16,[35, 6, 27],⟨areaIndex (3,4,9),true,(58963/200000)⟩⟩, .support 17 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [64, 3] ⟨areaIndex (0,1,4),true,(127173/1000000)⟩,
   .regular ⟨.polynomial 18,[15],⟨areaIndex (1,2,5),true,(101179/1000000)⟩⟩, .regular ⟨.polynomial 19,[3],⟨areaIndex (2,3,5),false,(178663/250000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (2,4,5),false,(347727/500000)⟩⟩, .regular ⟨.polynomial 20,[49],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[28, 41, 13, 64, 30, 29],⟨areaIndex (0,1,8),false,(551023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[29, 42, 14, 65, 5, 28],⟨areaIndex (1,4,8),false,(30531/62500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(30531/62500)⟩, ⟨areaIndex (0,1,8),false,(551023/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,4,5),false,(347727/500000)⟩, ⟨areaIndex (2,3,5),false,(178663/250000)⟩, ⟨areaIndex (1,2,5),true,(101179/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(127173/1000000)⟩, ⟨areaIndex (3,4,9),true,(58963/200000)⟩, ⟨areaIndex (3,4,5),true,(71337/250000)⟩,
   ⟨areaIndex (2,3,4),true,(152273/500000)⟩, ⟨areaIndex (1,4,8),false,(556697/1000000)⟩, ⟨areaIndex (0,3,8),false,(132103/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[30, 43, 15, 66, 70, 9],⟨areaIndex (2,3,8),true,(63471/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[31, 44, 16, 67, 19, 8],⟨areaIndex (3,8,9),true,(28433/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[13, 40, 66, 69, 67, 10, 15],⟨areaIndex (4,5,7),true,(12797/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[32, 47, 61, 15, 76, 71, 68],⟨areaIndex (0,5,7),true,(112341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[33, 47, 61, 24, 79, 34],⟨areaIndex (0,3,8),false,(480089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[34, 48, 62, 25, 11, 74],⟨areaIndex (0,4,8),true,(9189/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[35, 49, 63, 26, 22, 14],⟨areaIndex (4,5,8),true,(50267/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[7, 44, 62, 65, 28, 16, 6],⟨areaIndex (2,3,7),true,(181/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[10, 51, 58, 7, 12, 11],⟨areaIndex (2,5,8),false,(619091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[12, 6, 58, 60, 62, 16, 48],⟨areaIndex (3,7,9),true,(7243/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[1, 44, 57, 59, 86, 83, 81],⟨areaIndex (0,1,7),true,(6047/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[37, 4, 51, 54, 15, 14],⟨areaIndex (2,5,8),false,(597801/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(597801/1000000)⟩, ⟨areaIndex (0,1,7),true,(6047/50000)⟩, ⟨areaIndex (3,7,9),true,(7243/50000)⟩,
   ⟨areaIndex (2,5,8),false,(619091/1000000)⟩, ⟨areaIndex (2,3,7),true,(181/1250)⟩, ⟨areaIndex (4,5,8),true,(50267/500000)⟩,
   ⟨areaIndex (0,4,8),true,(9189/40000)⟩, ⟨areaIndex (0,3,8),false,(480089/1000000)⟩, ⟨areaIndex (0,5,7),true,(112341/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(12797/100000)⟩, ⟨areaIndex (3,8,9),true,(28433/250000)⟩, ⟨areaIndex (2,3,8),true,(63471/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[37, 47, 10, 55, 4, 63, 58],⟨areaIndex (2,7,8),true,(99941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[37, 46, 49, 10, 75, 18, 74],⟨areaIndex (1,2,7),true,(23289/200000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 78, 69],⟨areaIndex (0,1,8),true,(15347/50000)⟩⟩, .regular ⟨.polynomial 22,[82, 11, 56],⟨areaIndex (0,3,5),true,(298341/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[2, 74, 67],⟨areaIndex (1,2,4),true,(60489/200000)⟩⟩, .regular ⟨.polynomial 24,[16, 67, 60],⟨areaIndex (2,3,4),true,(156471/500000)⟩⟩,
   .regular ⟨.polynomial 25,[69, 67, 15],⟨areaIndex (2,4,5),true,(31397/100000)⟩⟩, .regular ⟨.polynomial 26,[62, 59, 12],⟨areaIndex (3,4,5),true,(143267/500000)⟩⟩,
   .regular ⟨.polynomial 27,[63, 18, 55],⟨areaIndex (3,4,9),true,(74933/250000)⟩⟩, .regular ⟨.polynomial 28,[62, 11, 54],⟨areaIndex (3,5,9),true,(16543/50000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 39, 83, 82, 50],⟨areaIndex (1,2,3),true,(108443/1000000)⟩⟩, .regular ⟨.polynomial 4,[93, 66, 89, 5, 53],⟨areaIndex (2,3,8),true,(64851/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(64851/500000)⟩, ⟨areaIndex (1,2,3),true,(108443/1000000)⟩, ⟨areaIndex (3,5,9),true,(16543/50000)⟩,
   ⟨areaIndex (3,4,9),true,(74933/250000)⟩, ⟨areaIndex (3,4,5),true,(143267/500000)⟩, ⟨areaIndex (2,4,5),true,(31397/100000)⟩,
   ⟨areaIndex (2,3,4),true,(156471/500000)⟩, ⟨areaIndex (1,2,4),true,(60489/200000)⟩, ⟨areaIndex (0,3,5),true,(298341/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(15347/50000)⟩, ⟨areaIndex (1,2,7),true,(23289/200000)⟩, ⟨areaIndex (2,7,8),true,(99941/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 5,[94, 3, 93, 77, 26],⟨areaIndex (0,3,9),true,(38281/200000)⟩⟩, .regular ⟨.polynomial 29,[91, 4, 0, 68, 55],⟨areaIndex (3,8,9),true,(119479/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 5, 86, 79, 28],⟨areaIndex (1,3,9),true,(67299/500000)⟩⟩, .regular ⟨.polynomial 7,[33, 7, 92, 87, 57],⟨areaIndex (1,4,5),true,(23791/200000)⟩⟩,
   .regular ⟨.polynomial 30,[0, 71, 85, 8, 57],⟨areaIndex (4,5,8),true,(101757/1000000)⟩⟩, .regular ⟨.polynomial 11,[98, 84, 72, 18, 95, 87, 52],⟨areaIndex (1,3,7),true,(13333/62500)⟩⟩,
   .regular ⟨.polynomial 31,[8, 81, 78, 74, 83, 27, 34],⟨areaIndex (4,7,9),true,(6001/62500)⟩⟩, .regular ⟨.polynomial 14,[7, 81, 74],⟨areaIndex (2,3,4),true,(157851/500000)⟩⟩,
   .regular ⟨.polynomial 15,[75, 72, 3],⟨areaIndex (3,4,5),true,(287757/1000000)⟩⟩, .regular ⟨.polynomial 16,[76, 7, 68],⟨areaIndex (3,4,9),true,(305479/1000000)⟩⟩,
   .support 32 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [19, 29] ⟨areaIndex (0,1,3),true,(81447/500000)⟩, .support 17 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [20, 35] ⟨areaIndex (0,1,4),true,(40093/250000)⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(40093/250000)⟩, ⟨areaIndex (0,1,3),true,(81447/500000)⟩, ⟨areaIndex (3,4,9),true,(305479/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(287757/1000000)⟩, ⟨areaIndex (2,3,4),true,(157851/500000)⟩, ⟨areaIndex (4,7,9),true,(6001/62500)⟩,
   ⟨areaIndex (1,3,7),true,(13333/62500)⟩, ⟨areaIndex (4,5,8),true,(101757/1000000)⟩, ⟨areaIndex (1,4,5),true,(23791/200000)⟩,
   ⟨areaIndex (1,3,9),true,(67299/500000)⟩, ⟨areaIndex (3,8,9),true,(119479/1000000)⟩, ⟨areaIndex (0,3,9),true,(38281/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 18,[13],⟨areaIndex (1,2,5),true,(108443/1000000)⟩⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (2,3,5),false,(712243/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6],⟨areaIndex (2,4,5),false,(342149/500000)⟩⟩, .regular ⟨.polynomial 20,[20],⟨areaIndex (2,3,4),false,(68603/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[41, 95, 104, 29, 109, 100, 83],⟨areaIndex (3,4,7),true,(295869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[71, 84, 35, 107, 6, 101],⟨areaIndex (1,3,8),true,(15371/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[72, 85, 36, 108, 6, 71],⟨areaIndex (1,4,8),false,(484859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[73, 86, 37, 109, 113, 11],⟨areaIndex (2,3,8),true,(130609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[74, 87, 38, 110, 19, 10],⟨areaIndex (3,8,9),true,(15171/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[40, 83, 109, 112, 110, 12, 16],⟨areaIndex (4,5,7),true,(132423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[75, 5, 104, 16, 119, 30, 111],⟨areaIndex (0,5,7),true,(7147/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[76, 90, 104, 5, 12, 77],⟨areaIndex (0,3,8),false,(478863/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(478863/1000000)⟩, ⟨areaIndex (0,5,7),true,(7147/62500)⟩, ⟨areaIndex (4,5,7),true,(132423/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(15171/125000)⟩, ⟨areaIndex (2,3,8),true,(130609/1000000)⟩, ⟨areaIndex (1,4,8),false,(484859/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(15371/62500)⟩, ⟨areaIndex (3,4,7),true,(295869/1000000)⟩, ⟨areaIndex (2,3,4),false,(68603/100000)⟩,
   ⟨areaIndex (2,4,5),false,(342149/500000)⟩, ⟨areaIndex (2,3,5),false,(712243/1000000)⟩, ⟨areaIndex (1,2,5),true,(108443/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[77, 91, 105, 6, 12, 117],⟨areaIndex (0,4,8),true,(233177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[78, 92, 106, 7, 21, 16],⟨areaIndex (4,5,8),true,(51069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[7, 87, 105, 108, 27, 18, 6],⟨areaIndex (2,3,7),true,(2382/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[39, 85, 38, 100, 127, 124, 36],⟨areaIndex (0,1,7),true,(63141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[78, 2, 92, 95, 14, 13],⟨areaIndex (2,5,8),false,(594383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[78, 88, 8, 96, 2, 104, 99],⟨areaIndex (2,7,8),true,(50483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[78, 87, 23, 8, 37, 17, 115],⟨areaIndex (1,2,7),true,(120213/1000000)⟩⟩, .regular ⟨.polynomial 21,[3, 119, 110],⟨areaIndex (0,1,8),true,(156141/500000)⟩⟩,
   .regular ⟨.polynomial 22,[123, 9, 97],⟨areaIndex (0,3,5),true,(4693/15625)⟩⟩, .regular ⟨.polynomial 23,[2, 115, 108],⟨areaIndex (1,2,4),true,(306213/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[14, 108, 101],⟨areaIndex (2,3,4),true,(316609/1000000)⟩⟩, .regular ⟨.polynomial 25,[110, 108, 13],⟨areaIndex (2,4,5),true,(318423/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(318423/1000000)⟩, ⟨areaIndex (2,3,4),true,(316609/1000000)⟩, ⟨areaIndex (1,2,4),true,(306213/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(4693/15625)⟩, ⟨areaIndex (0,1,8),true,(156141/500000)⟩, ⟨areaIndex (1,2,7),true,(120213/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(50483/500000)⟩, ⟨areaIndex (2,5,8),false,(594383/1000000)⟩, ⟨areaIndex (0,1,7),true,(63141/500000)⟩,
   ⟨areaIndex (2,3,7),true,(2382/15625)⟩, ⟨areaIndex (4,5,8),true,(51069/500000)⟩, ⟨areaIndex (0,4,8),true,(233177/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 26,[103, 100, 10],⟨areaIndex (3,4,5),true,(144069/500000)⟩⟩, .regular ⟨.polynomial 27,[104, 16, 96],⟨areaIndex (3,4,9),true,(38421/125000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 35, 123, 122, 90],⟨areaIndex (1,2,3),true,(29563/250000)⟩⟩, .regular ⟨.polynomial 4,[133, 106, 129, 4, 93],⟨areaIndex (2,3,8),true,(130907/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[134, 2, 133, 117, 24],⟨areaIndex (0,3,9),true,(20389/100000)⟩⟩, .regular ⟨.polynomial 29,[131, 3, 0, 108, 95],⟨areaIndex (3,8,9),true,(30839/250000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 4, 126, 119, 26],⟨areaIndex (1,3,9),true,(147061/1000000)⟩⟩, .regular ⟨.polynomial 7,[31, 6, 132, 127, 97],⟨areaIndex (1,4,5),true,(4077/31250)⟩⟩,
   .regular ⟨.polynomial 30,[0, 111, 125, 7, 97],⟨areaIndex (4,5,8),true,(51727/500000)⟩⟩, .regular ⟨.polynomial 33,[129, 133, 112, 17, 126, 136, 91],⟨areaIndex (0,4,7),true,(195721/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[139, 125, 113, 18, 136, 128, 93],⟨areaIndex (1,3,7),true,(21437/100000)⟩⟩, .regular ⟨.polynomial 14,[7, 121, 114],⟨areaIndex (2,3,4),true,(316907/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(316907/1000000)⟩, ⟨areaIndex (1,3,7),true,(21437/100000)⟩, ⟨areaIndex (0,4,7),true,(195721/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(51727/500000)⟩, ⟨areaIndex (1,4,5),true,(4077/31250)⟩, ⟨areaIndex (1,3,9),true,(147061/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(30839/250000)⟩, ⟨areaIndex (0,3,9),true,(20389/100000)⟩, ⟨areaIndex (2,3,8),true,(130907/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(29563/250000)⟩, ⟨areaIndex (3,4,9),true,(38421/125000)⟩, ⟨areaIndex (3,4,5),true,(144069/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 15,[115, 112, 3],⟨areaIndex (3,4,5),true,(144727/500000)⟩⟩, .regular ⟨.polynomial 16,[116, 7, 108],⟨areaIndex (3,4,9),true,(77339/250000)⟩⟩,
   .support 32 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [18, 26] ⟨areaIndex (0,1,3),true,(166103/1000000)⟩, .support 17 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [19, 32] ⟨areaIndex (0,1,4),true,(164273/1000000)⟩,
   .regular ⟨.polynomial 19,[3],⟨areaIndex (2,3,5),false,(355273/500000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (2,4,5),false,(683093/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[18],⟨areaIndex (2,3,4),false,(681577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[109, 38, 9, 146, 155, 16, 21],⟨areaIndex (1,2,7),true,(6109/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[110, 123, 31, 146, 5, 140],⟨areaIndex (1,3,8),true,(246287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[111, 124, 32, 147, 5, 110],⟨areaIndex (1,4,8),false,(30277/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[112, 125, 33, 148, 152, 10],⟨areaIndex (2,3,8),true,(26201/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[113, 126, 34, 149, 18, 9],⟨areaIndex (3,8,9),true,(12401/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(12401/100000)⟩, ⟨areaIndex (2,3,8),true,(26201/200000)⟩, ⟨areaIndex (1,4,8),false,(30277/62500)⟩,
   ⟨areaIndex (1,3,8),true,(246287/1000000)⟩, ⟨areaIndex (1,2,7),true,(6109/50000)⟩, ⟨areaIndex (2,3,4),false,(681577/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(683093/1000000)⟩, ⟨areaIndex (2,3,5),false,(355273/500000)⟩, ⟨areaIndex (0,1,4),true,(164273/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(166103/1000000)⟩, ⟨areaIndex (3,4,9),true,(77339/250000)⟩, ⟨areaIndex (3,4,5),true,(144727/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[36, 122, 148, 151, 149, 11, 15],⟨areaIndex (4,5,7),true,(133183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[114, 44, 143, 14, 158, 28, 150],⟨areaIndex (0,5,7),true,(114561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[115, 129, 143, 5, 11, 116],⟨areaIndex (0,3,8),false,(478529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[116, 130, 144, 6, 11, 156],⟨areaIndex (0,4,8),true,(233583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[117, 131, 145, 7, 20, 15],⟨areaIndex (4,5,8),true,(20773/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[7, 126, 144, 147, 26, 17, 6],⟨areaIndex (2,3,7),true,(158837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[37, 124, 36, 139, 166, 163, 34],⟨areaIndex (0,1,7),true,(127309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[117, 2, 131, 134, 14, 13],⟨areaIndex (2,5,8),false,(296517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[117, 127, 8, 135, 2, 143, 138],⟨areaIndex (2,7,8),true,(50911/500000)⟩⟩, .regular ⟨.polynomial 21,[2, 157, 148],⟨areaIndex (0,1,8),true,(313309/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[161, 8, 135],⟨areaIndex (0,3,5),true,(300561/1000000)⟩⟩, .regular ⟨.polynomial 23,[15, 153, 146],⟨areaIndex (1,2,4),true,(15409/50000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(15409/50000)⟩, ⟨areaIndex (0,3,5),true,(300561/1000000)⟩, ⟨areaIndex (0,1,8),true,(313309/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(50911/500000)⟩, ⟨areaIndex (2,5,8),false,(296517/500000)⟩, ⟨areaIndex (0,1,7),true,(127309/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(158837/1000000)⟩, ⟨areaIndex (4,5,8),true,(20773/200000)⟩, ⟨areaIndex (0,4,8),true,(233583/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(478529/1000000)⟩, ⟨areaIndex (0,5,7),true,(114561/1000000)⟩, ⟨areaIndex (4,5,7),true,(133183/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 24,[13, 146, 139],⟨areaIndex (2,3,4),true,(63401/200000)⟩⟩, .regular ⟨.polynomial 25,[148, 146, 12],⟨areaIndex (2,4,5),true,(319183/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[141, 138, 9],⟨areaIndex (3,4,5),true,(57973/200000)⟩⟩, .regular ⟨.polynomial 27,[142, 15, 134],⟨areaIndex (3,4,9),true,(31001/100000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 33, 161, 160, 128],⟨areaIndex (1,2,3),true,(61421/500000)⟩⟩, .regular ⟨.polynomial 4,[171, 144, 167, 4, 131],⟨areaIndex (2,3,8),true,(131037/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[172, 2, 171, 155, 23],⟨areaIndex (0,3,9),true,(51543/250000)⟩⟩, .regular ⟨.polynomial 29,[169, 3, 0, 146, 133],⟨areaIndex (3,8,9),true,(62237/500000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 4, 164, 157, 25],⟨areaIndex (1,3,9),true,(18821/125000)⟩⟩, .regular ⟨.polynomial 7,[29, 6, 170, 165, 135],⟨areaIndex (1,4,5),true,(66061/500000)⟩⟩,
   .regular ⟨.polynomial 30,[0, 149, 163, 7, 135],⟨areaIndex (4,5,8),true,(20833/200000)⟩⟩, .regular ⟨.polynomial 33,[167, 171, 150, 16, 164, 174, 129],⟨areaIndex (0,4,7),true,(3061/15625)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(3061/15625)⟩, ⟨areaIndex (4,5,8),true,(20833/200000)⟩, ⟨areaIndex (1,4,5),true,(66061/500000)⟩,
   ⟨areaIndex (1,3,9),true,(18821/125000)⟩, ⟨areaIndex (3,8,9),true,(62237/500000)⟩, ⟨areaIndex (0,3,9),true,(51543/250000)⟩,
   ⟨areaIndex (2,3,8),true,(131037/1000000)⟩, ⟨areaIndex (1,2,3),true,(61421/500000)⟩, ⟨areaIndex (3,4,9),true,(31001/100000)⟩,
   ⟨areaIndex (3,4,5),true,(57973/200000)⟩, ⟨areaIndex (2,4,5),true,(319183/1000000)⟩, ⟨areaIndex (2,3,4),true,(63401/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 11,[177, 163, 151, 17, 174, 166, 131],⟨areaIndex (1,3,7),true,(21457/100000)⟩⟩, .regular ⟨.polynomial 14,[7, 159, 152],⟨areaIndex (2,3,4),true,(317037/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[153, 150, 3],⟨areaIndex (3,4,5),true,(58033/200000)⟩⟩, .regular ⟨.polynomial 16,[154, 7, 146],⟨areaIndex (3,4,9),true,(155237/500000)⟩⟩,
   .support 32 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [18, 25] ⟨areaIndex (0,1,3),true,(5211/31250)⟩, .support 17 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [19, 31] ⟨areaIndex (0,1,4),true,(10309/62500)⟩,
   .regular ⟨.polynomial 19,[3],⟨areaIndex (2,3,5),false,(141967/200000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (2,4,5),false,(682963/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[18],⟨areaIndex (2,3,4),false,(680817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[147, 76, 9, 184, 193, 16, 21],⟨areaIndex (1,2,7),true,(6173/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[148, 161, 30, 184, 5, 178],⟨areaIndex (1,3,8),true,(123179/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[149, 162, 31, 185, 5, 148],⟨areaIndex (1,4,8),false,(242179/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(242179/500000)⟩, ⟨areaIndex (1,3,8),true,(123179/500000)⟩, ⟨areaIndex (1,2,7),true,(6173/50000)⟩,
   ⟨areaIndex (2,3,4),false,(680817/1000000)⟩, ⟨areaIndex (2,4,5),false,(682963/1000000)⟩, ⟨areaIndex (2,3,5),false,(141967/200000)⟩,
   ⟨areaIndex (0,1,4),true,(10309/62500)⟩, ⟨areaIndex (0,1,3),true,(5211/31250)⟩, ⟨areaIndex (3,4,9),true,(155237/500000)⟩,
   ⟨areaIndex (3,4,5),true,(58033/200000)⟩, ⟨areaIndex (2,3,4),true,(317037/1000000)⟩, ⟨areaIndex (1,3,7),true,(21457/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[150, 163, 32, 186, 190, 10],⟨areaIndex (2,3,8),true,(16381/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[151, 164, 33, 187, 18, 9],⟨areaIndex (3,8,9),true,(124627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[35, 160, 186, 189, 187, 11, 15],⟨areaIndex (4,5,7),true,(8343/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[152, 82, 181, 14, 196, 28, 188],⟨areaIndex (0,5,7),true,(114583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[153, 167, 181, 5, 11, 154],⟨areaIndex (0,3,8),false,(239231/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[154, 168, 182, 6, 11, 194],⟨areaIndex (0,4,8),true,(233653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[155, 169, 183, 7, 20, 15],⟨areaIndex (4,5,8),true,(104259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[7, 164, 182, 185, 26, 17, 6],⟨areaIndex (2,3,7),true,(20213/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[36, 162, 35, 177, 204, 201, 34],⟨areaIndex (0,1,7),true,(127549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[155, 2, 169, 172, 14, 13],⟨areaIndex (2,5,8),false,(592529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[155, 165, 8, 173, 2, 181, 176],⟨areaIndex (2,7,8),true,(51103/500000)⟩⟩, .regular ⟨.polynomial 21,[2, 195, 186],⟨areaIndex (0,1,8),true,(313549/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(313549/1000000)⟩, ⟨areaIndex (2,7,8),true,(51103/500000)⟩, ⟨areaIndex (2,5,8),false,(592529/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(127549/1000000)⟩, ⟨areaIndex (2,3,7),true,(20213/125000)⟩, ⟨areaIndex (4,5,8),true,(104259/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(233653/1000000)⟩, ⟨areaIndex (0,3,8),false,(239231/500000)⟩, ⟨areaIndex (0,5,7),true,(114583/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(8343/62500)⟩, ⟨areaIndex (3,8,9),true,(124627/1000000)⟩, ⟨areaIndex (2,3,8),true,(16381/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 22,[199, 8, 173],⟨areaIndex (0,3,5),true,(300583/1000000)⟩⟩, .regular ⟨.polynomial 23,[15, 191, 184],⟨areaIndex (1,2,4),true,(15473/50000)⟩⟩,
   .regular ⟨.polynomial 24,[13, 184, 177],⟨areaIndex (2,3,4),true,(39631/125000)⟩⟩, .regular ⟨.polynomial 25,[186, 184, 12],⟨areaIndex (2,4,5),true,(4992/15625)⟩⟩,
   .regular ⟨.polynomial 26,[179, 176, 9],⟨areaIndex (3,4,5),true,(290259/1000000)⟩⟩, .regular ⟨.polynomial 27,[180, 15, 172],⟨areaIndex (3,4,9),true,(310627/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 33, 199, 198, 166],⟨areaIndex (1,2,3),true,(62133/500000)⟩⟩, .regular ⟨.polynomial 4,[209, 182, 205, 4, 169],⟨areaIndex (2,3,8),true,(131051/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[210, 2, 209, 193, 23],⟨areaIndex (0,3,9),true,(6457/31250)⟩⟩, .regular ⟨.polynomial 29,[207, 3, 0, 184, 171],⟨areaIndex (3,8,9),true,(124727/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 4, 202, 195, 25],⟨areaIndex (1,3,9),true,(151497/1000000)⟩⟩, .regular ⟨.polynomial 7,[29, 6, 208, 203, 173],⟨areaIndex (1,4,5),true,(33107/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(33107/250000)⟩, ⟨areaIndex (1,3,9),true,(151497/1000000)⟩, ⟨areaIndex (3,8,9),true,(124727/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(6457/31250)⟩, ⟨areaIndex (2,3,8),true,(131051/1000000)⟩, ⟨areaIndex (1,2,3),true,(62133/500000)⟩,
   ⟨areaIndex (3,4,9),true,(310627/1000000)⟩, ⟨areaIndex (3,4,5),true,(290259/1000000)⟩, ⟨areaIndex (2,4,5),true,(4992/15625)⟩,
   ⟨areaIndex (2,3,4),true,(39631/125000)⟩, ⟨areaIndex (1,2,4),true,(15473/50000)⟩, ⟨areaIndex (0,3,5),true,(300583/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 30,[0, 187, 201, 7, 173],⟨areaIndex (4,5,8),true,(326/3125)⟩⟩, .regular ⟨.polynomial 33,[205, 209, 188, 16, 202, 212, 167],⟨areaIndex (0,4,7),true,(97973/500000)⟩⟩,
   .regular ⟨.polynomial 11,[215, 201, 189, 17, 212, 204, 169],⟨areaIndex (1,3,7),true,(214617/1000000)⟩⟩, .regular ⟨.polynomial 14,[7, 197, 190],⟨areaIndex (2,3,4),true,(317051/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[191, 188, 3],⟨areaIndex (3,4,5),true,(3629/12500)⟩⟩, .regular ⟨.polynomial 16,[192, 7, 184],⟨areaIndex (3,4,9),true,(310727/1000000)⟩⟩,
   .support 32 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [18, 25] ⟨areaIndex (0,1,3),true,(1669/10000)⟩, .support 17 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [19, 31] ⟨areaIndex (0,1,4),true,(165093/1000000)⟩,
   .regular ⟨.polynomial 19,[3],⟨areaIndex (2,3,5),false,(8871/12500)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (2,4,5),false,(682949/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[18],⟨areaIndex (2,3,4),false,(10633/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[185, 114, 9, 222, 231, 16, 21],⟨areaIndex (1,2,7),true,(12393/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(12393/100000)⟩, ⟨areaIndex (2,3,4),false,(10633/15625)⟩, ⟨areaIndex (2,4,5),false,(682949/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(8871/12500)⟩, ⟨areaIndex (0,1,4),true,(165093/1000000)⟩, ⟨areaIndex (0,1,3),true,(1669/10000)⟩,
   ⟨areaIndex (3,4,9),true,(310727/1000000)⟩, ⟨areaIndex (3,4,5),true,(3629/12500)⟩, ⟨areaIndex (2,3,4),true,(317051/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(214617/1000000)⟩, ⟨areaIndex (0,4,7),true,(97973/500000)⟩, ⟨areaIndex (4,5,8),true,(326/3125)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[186, 199, 30, 222, 5, 216],⟨areaIndex (1,3,8),true,(123187/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[187, 200, 31, 223, 5, 186],⟨areaIndex (1,4,8),false,(242171/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[188, 201, 32, 224, 228, 10],⟨areaIndex (2,3,8),true,(32763/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[189, 202, 33, 225, 18, 9],⟨areaIndex (3,8,9),true,(3119/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[35, 198, 224, 227, 225, 11, 15],⟨areaIndex (4,5,7),true,(133553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[190, 120, 219, 14, 234, 28, 226],⟨areaIndex (0,5,7),true,(22917/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[191, 205, 219, 5, 11, 192],⟨areaIndex (0,3,8),false,(239223/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[192, 206, 220, 6, 11, 232],⟨areaIndex (0,4,8),true,(58417/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[193, 207, 221, 7, 20, 15],⟨areaIndex (4,5,8),true,(104339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[7, 202, 220, 223, 26, 17, 6],⟨areaIndex (2,3,7),true,(81293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[36, 200, 35, 215, 242, 239, 34],⟨areaIndex (0,1,7),true,(1994/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[193, 2, 207, 210, 14, 13],⟨areaIndex (2,5,8),false,(592421/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(592421/1000000)⟩, ⟨areaIndex (0,1,7),true,(1994/15625)⟩, ⟨areaIndex (2,3,7),true,(81293/500000)⟩,
   ⟨areaIndex (4,5,8),true,(104339/1000000)⟩, ⟨areaIndex (0,4,8),true,(58417/250000)⟩, ⟨areaIndex (0,3,8),false,(239223/500000)⟩,
   ⟨areaIndex (0,5,7),true,(22917/200000)⟩, ⟨areaIndex (4,5,7),true,(133553/1000000)⟩, ⟨areaIndex (3,8,9),true,(3119/25000)⟩,
   ⟨areaIndex (2,3,8),true,(32763/250000)⟩, ⟨areaIndex (1,4,8),false,(242171/500000)⟩, ⟨areaIndex (1,3,8),true,(123187/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[193, 203, 8, 211, 2, 219, 214],⟨areaIndex (2,7,8),true,(25581/250000)⟩⟩, .regular ⟨.polynomial 21,[2, 233, 224],⟨areaIndex (0,1,8),true,(19601/62500)⟩⟩,
   .regular ⟨.polynomial 22,[237, 8, 211],⟨areaIndex (0,3,5),true,(60117/200000)⟩⟩, .regular ⟨.polynomial 23,[15, 229, 222],⟨areaIndex (1,2,4),true,(30993/100000)⟩⟩,
   .regular ⟨.polynomial 24,[13, 222, 215],⟨areaIndex (2,3,4),true,(79263/250000)⟩⟩, .regular ⟨.polynomial 25,[224, 222, 12],⟨areaIndex (2,4,5),true,(319553/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[217, 214, 9],⟨areaIndex (3,4,5),true,(290339/1000000)⟩⟩, .regular ⟨.polynomial 27,[218, 15, 210],⟨areaIndex (3,4,9),true,(7769/25000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 33, 237, 236, 204],⟨areaIndex (1,2,3),true,(124667/1000000)⟩⟩, .regular ⟨.polynomial 4,[247, 220, 243, 4, 207],⟨areaIndex (2,3,8),true,(131053/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[248, 2, 247, 231, 23],⟨areaIndex (0,3,9),true,(41353/200000)⟩⟩, .regular ⟨.polynomial 29,[245, 3, 0, 222, 209],⟨areaIndex (3,8,9),true,(62393/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(62393/500000)⟩, ⟨areaIndex (0,3,9),true,(41353/200000)⟩, ⟨areaIndex (2,3,8),true,(131053/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(124667/1000000)⟩, ⟨areaIndex (3,4,9),true,(7769/25000)⟩, ⟨areaIndex (3,4,5),true,(290339/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(319553/1000000)⟩, ⟨areaIndex (2,3,4),true,(79263/250000)⟩, ⟨areaIndex (1,2,4),true,(30993/100000)⟩,
   ⟨areaIndex (0,3,5),true,(60117/200000)⟩, ⟨areaIndex (0,1,8),true,(19601/62500)⟩, ⟨areaIndex (2,7,8),true,(25581/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 6,[3, 4, 240, 233, 25],⟨areaIndex (1,3,9),true,(151773/1000000)⟩⟩, .regular ⟨.polynomial 7,[29, 6, 246, 241, 211],⟨areaIndex (1,4,5),true,(66247/500000)⟩⟩,
   .regular ⟨.polynomial 30,[0, 225, 239, 7, 211],⟨areaIndex (4,5,8),true,(3261/31250)⟩⟩, .regular ⟨.polynomial 33,[243, 247, 226, 16, 240, 250, 205],⟨areaIndex (0,4,7),true,(97979/500000)⟩⟩,
   .regular ⟨.polynomial 11,[253, 239, 227, 17, 250, 242, 207],⟨areaIndex (1,3,7),true,(21463/100000)⟩⟩, .regular ⟨.polynomial 14,[7, 235, 228],⟨areaIndex (2,3,4),true,(317053/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[229, 226, 3],⟨areaIndex (3,4,5),true,(18147/62500)⟩⟩, .regular ⟨.polynomial 16,[230, 7, 222],⟨areaIndex (3,4,9),true,(155393/500000)⟩⟩,
   .support 32 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [18, 25] ⟨areaIndex (0,1,3),true,(166941/1000000)⟩, .support 17 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [19, 31] ⟨areaIndex (0,1,4),true,(165133/1000000)⟩,
   .regular ⟨.polynomial 19,[3],⟨areaIndex (2,3,5),false,(44353/62500)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (2,4,5),false,(682947/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(682947/1000000)⟩, ⟨areaIndex (2,3,5),false,(44353/62500)⟩, ⟨areaIndex (0,1,4),true,(165133/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(166941/1000000)⟩, ⟨areaIndex (3,4,9),true,(155393/500000)⟩, ⟨areaIndex (3,4,5),true,(18147/62500)⟩,
   ⟨areaIndex (2,3,4),true,(317053/1000000)⟩, ⟨areaIndex (1,3,7),true,(21463/100000)⟩, ⟨areaIndex (0,4,7),true,(97979/500000)⟩,
   ⟨areaIndex (4,5,8),true,(3261/31250)⟩, ⟨areaIndex (1,4,5),true,(66247/500000)⟩, ⟨areaIndex (1,3,9),true,(151773/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 20,[18],⟨areaIndex (2,3,4),false,(680447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[223, 152, 9, 260, 269, 16, 21],⟨areaIndex (1,2,7),true,(4963/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[224, 237, 30, 260, 5, 254],⟨areaIndex (1,3,8),true,(246379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[225, 238, 31, 261, 5, 224],⟨areaIndex (1,4,8),false,(242169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[226, 239, 32, 262, 17, 8],⟨areaIndex (3,8,9),true,(62397/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[34, 235, 261, 264, 262, 10, 14],⟨areaIndex (4,5,7),true,(133567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[227, 157, 256, 13, 271, 27, 263],⟨areaIndex (0,5,7),true,(57293/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[228, 242, 256, 4, 10, 229],⟨areaIndex (0,3,8),false,(239221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[229, 243, 257, 5, 10, 269],⟨areaIndex (0,4,8),true,(233673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[230, 244, 258, 6, 19, 14],⟨areaIndex (4,5,8),true,(26089/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[6, 239, 257, 260, 25, 16, 24],⟨areaIndex (2,3,7),true,(81417/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[35, 237, 34, 252, 279, 276, 33],⟨areaIndex (0,1,7),true,(7977/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(7977/62500)⟩, ⟨areaIndex (2,3,7),true,(81417/500000)⟩, ⟨areaIndex (4,5,8),true,(26089/250000)⟩,
   ⟨areaIndex (0,4,8),true,(233673/1000000)⟩, ⟨areaIndex (0,3,8),false,(239221/500000)⟩, ⟨areaIndex (0,5,7),true,(57293/500000)⟩,
   ⟨areaIndex (4,5,7),true,(133567/1000000)⟩, ⟨areaIndex (3,8,9),true,(62397/500000)⟩, ⟨areaIndex (1,4,8),false,(242169/500000)⟩,
   ⟨areaIndex (1,3,8),true,(246379/1000000)⟩, ⟨areaIndex (1,2,7),true,(4963/40000)⟩, ⟨areaIndex (2,3,4),false,(680447/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[230, 2, 244, 247, 13, 12],⟨areaIndex (2,5,8),false,(592399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[230, 240, 8, 248, 2, 256, 251],⟨areaIndex (2,7,8),true,(51179/500000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 270, 261],⟨areaIndex (0,1,8),true,(9801/31250)⟩⟩, .regular ⟨.polynomial 22,[274, 8, 248],⟨areaIndex (0,3,5),true,(150293/500000)⟩⟩,
   .regular ⟨.polynomial 23,[14, 266, 259],⟨areaIndex (1,2,4),true,(12403/40000)⟩⟩, .regular ⟨.polynomial 25,[260, 258, 11],⟨areaIndex (2,4,5),true,(319567/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[253, 250, 8],⟨areaIndex (3,4,5),true,(72589/250000)⟩⟩, .regular ⟨.polynomial 27,[254, 14, 246],⟨areaIndex (3,4,9),true,(155397/500000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 31, 273, 272, 240],⟨areaIndex (1,2,3),true,(124787/1000000)⟩⟩, .regular ⟨.polynomial 5,[283, 1, 282, 266, 20],⟨areaIndex (0,3,9),true,(206797/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[280, 2, 0, 257, 244],⟨areaIndex (3,8,9),true,(124801/1000000)⟩⟩, .regular ⟨.polynomial 6,[2, 3, 275, 268, 22],⟨areaIndex (1,3,9),true,(18981/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(18981/125000)⟩, ⟨areaIndex (3,8,9),true,(124801/1000000)⟩, ⟨areaIndex (0,3,9),true,(206797/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(124787/1000000)⟩, ⟨areaIndex (3,4,9),true,(155397/500000)⟩, ⟨areaIndex (3,4,5),true,(72589/250000)⟩,
   ⟨areaIndex (2,4,5),true,(319567/1000000)⟩, ⟨areaIndex (1,2,4),true,(12403/40000)⟩, ⟨areaIndex (0,3,5),true,(150293/500000)⟩,
   ⟨areaIndex (0,1,8),true,(9801/31250)⟩, ⟨areaIndex (2,7,8),true,(51179/500000)⟩, ⟨areaIndex (2,5,8),false,(592399/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 7,[26, 5, 281, 276, 246],⟨areaIndex (1,4,5),true,(132511/1000000)⟩⟩, .regular ⟨.polynomial 30,[0, 260, 274, 6, 246],⟨areaIndex (4,5,8),true,(104359/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[278, 282, 261, 14, 275, 285, 240],⟨areaIndex (0,4,7),true,(195961/1000000)⟩⟩, .regular ⟨.polynomial 15,[262, 259, 1],⟨areaIndex (3,4,5),true,(290359/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[263, 5, 255],⟨areaIndex (3,4,9),true,(310801/1000000)⟩⟩, .support 32 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [14, 21] ⟨areaIndex (0,1,3),true,(3339/20000)⟩,
   .support 17 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [15, 26] ⟨areaIndex (0,1,4),true,(165143/1000000)⟩, .regular ⟨.polynomial 20,[13],⟨areaIndex (2,3,4),false,(680433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[254, 183, 5, 291, 300, 11, 15],⟨areaIndex (1,2,7),true,(124119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[255, 268, 24, 291, 3, 285],⟨areaIndex (1,3,8),true,(12319/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[256, 269, 25, 292, 3, 255],⟨areaIndex (1,4,8),false,(484337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[257, 270, 26, 293, 13, 6],⟨areaIndex (3,8,9),true,(124803/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(124803/1000000)⟩, ⟨areaIndex (1,4,8),false,(484337/1000000)⟩, ⟨areaIndex (1,3,8),true,(12319/50000)⟩,
   ⟨areaIndex (1,2,7),true,(124119/1000000)⟩, ⟨areaIndex (2,3,4),false,(680433/1000000)⟩, ⟨areaIndex (0,1,4),true,(165143/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(3339/20000)⟩, ⟨areaIndex (3,4,9),true,(310801/1000000)⟩, ⟨areaIndex (3,4,5),true,(290359/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(195961/1000000)⟩, ⟨areaIndex (4,5,8),true,(104359/1000000)⟩, ⟨areaIndex (1,4,5),true,(132511/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[28, 266, 292, 295, 293, 8, 10],⟨areaIndex (4,5,7),true,(13357/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[258, 272, 286, 3, 6, 298],⟨areaIndex (0,4,8),true,(116837/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[25, 264, 24, 279, 306, 303, 23],⟨areaIndex (0,1,7),true,(31909/250000)⟩⟩, .regular ⟨.polynomial 21,[0, 295, 286],⟨areaIndex (0,1,8),true,(78409/250000)⟩⟩,
   .regular ⟨.polynomial 23,[7, 290, 283],⟨areaIndex (1,2,4),true,(310119/1000000)⟩⟩, .regular ⟨.polynomial 25,[284, 282, 4],⟨areaIndex (2,4,5),true,(31957/100000)⟩⟩,
   .regular ⟨.polynomial 27,[277, 6, 269],⟨areaIndex (3,4,9),true,(310803/1000000)⟩⟩, .regular ⟨.polynomial 2,[2, 19, 296, 295, 263],⟨areaIndex (1,2,3),true,(124821/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[306, 1, 305, 289, 12],⟨areaIndex (0,3,9),true,(51701/250000)⟩⟩, .regular ⟨.polynomial 29,[303, 2, 0, 280, 267],⟨areaIndex (3,8,9),true,(31201/250000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 3, 298, 291, 14],⟨areaIndex (1,3,9),true,(151869/1000000)⟩⟩, .regular ⟨.polynomial 33,[299, 303, 282, 8, 296, 306, 261],⟨areaIndex (0,4,7),true,(97981/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(97981/500000)⟩, ⟨areaIndex (1,3,9),true,(151869/1000000)⟩, ⟨areaIndex (3,8,9),true,(31201/250000)⟩,
   ⟨areaIndex (0,3,9),true,(51701/250000)⟩, ⟨areaIndex (1,2,3),true,(124821/1000000)⟩, ⟨areaIndex (3,4,9),true,(310803/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(31957/100000)⟩, ⟨areaIndex (1,2,4),true,(310119/1000000)⟩, ⟨areaIndex (0,1,8),true,(78409/250000)⟩,
   ⟨areaIndex (0,1,7),true,(31909/250000)⟩, ⟨areaIndex (0,4,8),true,(116837/500000)⟩, ⟨areaIndex (4,5,7),true,(13357/100000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 16,[283, 2, 275],⟨areaIndex (3,4,9),true,(77701/250000)⟩⟩, .support 17 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [9, 14] ⟨areaIndex (0,1,4),true,(33029/200000)⟩,
   .regular ⟨.polynomial 20,[8],⟨areaIndex (2,3,4),false,(68043/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[273, 202, 3, 310, 319, 7, 10],⟨areaIndex (1,2,7),true,(124131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[274, 287, 14, 310, 2, 273],⟨areaIndex (1,4,8),false,(30271/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[275, 288, 15, 311, 8, 4],⟨areaIndex (3,8,9),true,(24961/200000)⟩⟩,
   .regular ⟨.polynomial 23,[2, 304, 297],⟨areaIndex (1,2,4),true,(310131/1000000)⟩⟩, .regular ⟨.polynomial 27,[290, 1, 282],⟨areaIndex (3,4,9),true,(62161/200000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 9, 309, 308, 276],⟨areaIndex (1,2,3),true,(12483/100000)⟩⟩, .regular ⟨.polynomial 5,[319, 1, 318, 302, 6],⟨areaIndex (0,3,9),true,(103403/500000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 2, 310, 303, 7],⟨areaIndex (1,3,9),true,(75937/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,3,9, true⟩,[6, 288, 306, 309, 0, 3, 5],⟨areaIndex (3,7,9),true,(165717/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(165717/1000000)⟩, ⟨areaIndex (1,3,9),true,(75937/500000)⟩, ⟨areaIndex (0,3,9),true,(103403/500000)⟩,
   ⟨areaIndex (1,2,3),true,(12483/100000)⟩, ⟨areaIndex (3,4,9),true,(62161/200000)⟩, ⟨areaIndex (1,2,4),true,(310131/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(24961/200000)⟩, ⟨areaIndex (1,4,8),false,(30271/62500)⟩, ⟨areaIndex (1,2,7),true,(124131/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(68043/100000)⟩, ⟨areaIndex (0,1,4),true,(33029/200000)⟩, ⟨areaIndex (3,4,9),true,(77701/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 28,[293, 0, 285],⟨areaIndex (3,5,9),true,(351717/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(351717/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(150293/500000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(103403/500000)⟩, ⟨areaIndex (0,4,7),true,(97981/500000)⟩,
   ⟨areaIndex (0,4,8),true,(116837/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(295869/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(62161/200000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(351717/1000000)⟩]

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
  have hsub : exported.all (state23.contains) = true := by decide +kernel
  intro e he
  exact hb24 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmmmmStage0
