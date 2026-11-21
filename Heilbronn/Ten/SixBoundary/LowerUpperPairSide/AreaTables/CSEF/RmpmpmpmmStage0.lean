module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmpmpmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmpmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(666111/1000000)), ((105659/1000000),(58437/200000)), ((440739/1000000),(881867/1000000)), ((606037/1000000),(907/1000)), ((105659/1000000),(58437/200000)), ((305033/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((71643/200000),(440929/500000)), ((30383/200000),(65421/100000)), ((276039/1000000),(391949/500000)), ((430543/1000000),(217683/250000)), ((324303/500000),(1)), ((119813/1000000),(595039/1000000))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(106635714561/200000000000)⟩, ⟨areaIndex (3,5,9),false,(409933321/500000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (2,4,9),false,(18966166703/25000000000)⟩, ⟨areaIndex (2,3,9),false,(440242988807/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(959011273/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(2697433/3125000)⟩, ⟨areaIndex (1,4,9),false,(894341/1000000)⟩, ⟨areaIndex (1,4,5),false,(58437/200000)⟩,
   ⟨areaIndex (1,3,9),false,(704013608767/1000000000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩,
   ⟨areaIndex (0,4,5),false,(51435604593/200000000000)⟩, ⟨areaIndex (0,3,4),false,(414407423533/500000000000)⟩, ⟨areaIndex (0,1,3),false,(147299030493/200000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,4,5),true,(105659/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(121777757327/200000000000)⟩,
   ⟨areaIndex (1,3,4),true,(141563/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(105659/1000000)⟩, ⟨areaIndex (0,1,3),true,(85592576467/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (106635714561/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (409933321/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (18966166703/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (440242988807/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (959011273/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (2697433/3125000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (58437/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (704013608767/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (51435604593/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (414407423533/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (147299030493/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (121777757327/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (141563/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (85592576467/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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

def relation1 : Relation := .fan (2,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 4 5 7 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 3 5 7 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 7 3 5 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,4,7,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (3,4,7,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (3,5,7,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (4,5,7,9)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (5,7,8,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def terms18 : SignedPoly := [((-1),[(4,5,7),(2,4,7)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(2,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 5) (c := 0) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms19 : SignedPoly := [((-1),[(2,4,9),(4,5,9)]), ((1023/1000),[(2,4,9)]), ((-1023/1000),[(2,5,9)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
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

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (1,2,3) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (3,4,7) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (3,4,9) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨7,3,4,5,9⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 3 5 2 4 7 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 4 8 1 2 3 5

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 4 9 2 3 5 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 4 9 2 3 7 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 7 9 1 2 4 5

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,4,5,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,3,4,7)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (1,4,5,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,3,5,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,3,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (2,7,8,9)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (1,4,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (2,4,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨4,1,3,5,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨5,1,2,4,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨5,3,4,7,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨9,1,2,5,8⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 2 5 1 3 4 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 3 8 0 1 2 5

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 7 8 1 2 3 4

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 7 8 1 4 5 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (1,4,7,9)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (2,3,7,9)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (2,4,5,7)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (3,4,5,9)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨1,0,2,3,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨1,0,4,5,9⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨2,1,5,8,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 5 9 2 4 7 8

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .fan (2,8,9) 7

def clause66 : Clause := [(relation66.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66]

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
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 15],⟨areaIndex (3,7,8),false,(220017/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 34, 28],⟨areaIndex (2,4,7),false,(491179/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 27, 18],⟨areaIndex (3,8,9),false,(447867/1000000)⟩⟩, .regular ⟨.polynomial 3,[50, 41, 47, 44, 17],⟨areaIndex (1,2,5),true,(112117/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 35, 44, 38, 14],⟨areaIndex (2,5,9),true,(13503/125000)⟩⟩, .regular ⟨.polynomial 5,[51, 31, 48, 44, 18],⟨areaIndex (1,3,8),true,(98631/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[41, 31, 38, 34, 11],⟨areaIndex (3,4,8),true,(23589/250000)⟩⟩, .regular ⟨.polynomial 7,[41, 23, 2, 32, 8],⟨areaIndex (2,5,8),true,(248421/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[41, 28, 38, 35, 7],⟨areaIndex (2,4,7),true,(78621/500000)⟩⟩, .regular ⟨.polynomial 9,[41, 29, 39, 2, 8],⟨areaIndex (2,4,8),true,(31563/200000)⟩⟩,
   .regular ⟨.polynomial 10,[27, 49, 29, 48, 31, 47, 19],⟨areaIndex (4,5,7),true,(26349/125000)⟩⟩, .regular ⟨.polynomial 11,[26, 49, 27, 48, 28, 5, 20],⟨areaIndex (5,7,8),true,(65159/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(65159/500000)⟩, ⟨areaIndex (4,5,7),true,(26349/125000)⟩, ⟨areaIndex (2,4,8),true,(31563/200000)⟩,
   ⟨areaIndex (2,4,7),true,(78621/500000)⟩, ⟨areaIndex (2,5,8),true,(248421/1000000)⟩, ⟨areaIndex (3,4,8),true,(23589/250000)⟩,
   ⟨areaIndex (1,3,8),true,(98631/1000000)⟩, ⟨areaIndex (2,5,9),true,(13503/125000)⟩, ⟨areaIndex (1,2,5),true,(112117/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(447867/1000000)⟩, ⟨areaIndex (2,4,7),false,(491179/1000000)⟩, ⟨areaIndex (3,7,8),false,(220017/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[37, 41, 28, 45, 36, 42, 9],⟨areaIndex (2,5,7),true,(44271/200000)⟩⟩, .regular ⟨.polynomial 13,[4, 42, 32],⟨areaIndex (2,4,9),true,(171621/500000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 37, 34],⟨areaIndex (3,4,7),true,(70089/250000)⟩⟩, .regular ⟨.polynomial 15,[40, 38, 3],⟨areaIndex (3,5,7),true,(158159/500000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 35, 33],⟨areaIndex (4,5,9),true,(49599/125000)⟩⟩, .regular ⟨.polynomial 17,[5, 34, 32],⟨areaIndex (5,8,9),true,(158159/500000)⟩⟩,
   .support 18 ⟨areaIndex (4,5,7), areaIndex (2,4,7), areaIndex (2,4,5), (1023/1000)⟩ [7, 16] ⟨areaIndex (2,4,5),true,(109583/1000000)⟩, .support 19 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [5, 19] ⟨areaIndex (2,5,9),true,(164347/1000000)⟩,
   .regular ⟨.polynomial 20,[61],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 21,[49],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 21,[56],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 22,[58],⟨areaIndex (2,4,5),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (2,5,9),true,(164347/1000000)⟩, ⟨areaIndex (2,4,5),true,(109583/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(158159/500000)⟩, ⟨areaIndex (4,5,9),true,(49599/125000)⟩, ⟨areaIndex (3,5,7),true,(158159/500000)⟩,
   ⟨areaIndex (3,4,7),true,(70089/250000)⟩, ⟨areaIndex (2,4,9),true,(171621/500000)⟩, ⟨areaIndex (2,5,7),true,(44271/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[30, 9, 15, 57, 0, 1],⟨areaIndex (4,5,7),false,(34129/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[3, 50, 17, 57, 60, 53],⟨areaIndex (3,4,8),true,(99767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[4, 51, 18, 58, 57, 50],⟨areaIndex (3,8,9),true,(44603/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, true⟩,[5, 52, 19, 59, 7, 28],⟨areaIndex (5,8,9),false,(466753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[29, 10, 1, 53, 69, 7, 68],⟨areaIndex (1,2,8),true,(53839/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[30, 11, 2, 54, 7, 60],⟨areaIndex (2,3,8),false,(27727/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[31, 12, 3, 55, 31],⟨areaIndex (3,8,9),false,(410549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,3,4, true⟩,[31, 48, 50, 20, 8, 33],⟨areaIndex (3,4,7),false,(63159/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,3,5, true⟩,[32, 49, 51, 21, 60, 33],⟨areaIndex (3,5,7),false,(258817/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[5, 48, 50, 21, 12, 4, 73],⟨areaIndex (1,2,7),true,(154439/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[64, 22],⟨areaIndex (2,3,5),true,(91271/125000)⟩⟩, .regular ⟨.polynomial 24,[1, 72, 68],⟨areaIndex (1,2,3),true,(340439/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(340439/1000000)⟩, ⟨areaIndex (2,3,5),true,(91271/125000)⟩, ⟨areaIndex (1,2,7),true,(154439/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(258817/500000)⟩, ⟨areaIndex (3,4,7),false,(63159/125000)⟩, ⟨areaIndex (3,8,9),false,(410549/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(27727/62500)⟩, ⟨areaIndex (1,2,8),true,(53839/250000)⟩, ⟨areaIndex (5,8,9),false,(466753/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(44603/200000)⟩, ⟨areaIndex (3,4,8),true,(99767/1000000)⟩, ⟨areaIndex (4,5,7),false,(34129/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 25,[10, 59, 56],⟨areaIndex (3,4,7),true,(285767/1000000)⟩⟩, .regular ⟨.polynomial 26,[11, 10, 55],⟨areaIndex (3,4,9),true,(207891/500000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 19, 17, 73, 16],⟨areaIndex (1,2,4),true,(254611/1000000)⟩⟩, .regular ⟨.polynomial 28,[74, 69, 72, 29, 9],⟨areaIndex (2,4,7),true,(22321/125000)⟩⟩,
   .regular ⟨.polynomial 5,[86, 14, 83, 79, 53],⟨areaIndex (1,3,8),true,(25007/250000)⟩⟩, .regular ⟨.polynomial 29,[2, 24, 77, 27, 48],⟨areaIndex (2,4,5),true,(76757/500000)⟩⟩,
   .regular ⟨.polynomial 29,[49, 18, 78, 28, 25],⟨areaIndex (1,2,4),false,(598303/1000000)⟩⟩, .regular ⟨.polynomial 30,[3, 60, 30, 62, 18],⟨areaIndex (2,7,9),true,(136221/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 61, 28, 63, 19],⟨areaIndex (3,7,9),true,(205081/1000000)⟩⟩, .regular ⟨.polynomial 10,[62, 84, 64, 83, 28, 82, 54],⟨areaIndex (4,5,7),true,(14147/62500)⟩⟩,
   .regular ⟨.polynomial 11,[61, 84, 28, 83, 63, 5, 55],⟨areaIndex (5,7,8),true,(135433/1000000)⟩⟩, .regular ⟨.polynomial 12,[72, 3, 29, 80, 71, 77, 16],⟨areaIndex (2,5,7),true,(6493/25000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(6493/25000)⟩, ⟨areaIndex (5,7,8),true,(135433/1000000)⟩, ⟨areaIndex (4,5,7),true,(14147/62500)⟩,
   ⟨areaIndex (3,7,9),true,(205081/1000000)⟩, ⟨areaIndex (2,7,9),true,(136221/1000000)⟩, ⟨areaIndex (1,2,4),false,(598303/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(76757/500000)⟩, ⟨areaIndex (1,3,8),true,(25007/250000)⟩, ⟨areaIndex (2,4,7),true,(22321/125000)⟩,
   ⟨areaIndex (1,2,4),true,(254611/1000000)⟩, ⟨areaIndex (3,4,9),true,(207891/500000)⟩, ⟨areaIndex (3,4,7),true,(285767/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[8, 73, 68, 13, 78, 76, 15],⟨areaIndex (2,4,8),true,(7199/40000)⟩⟩, .regular ⟨.polynomial 33,[13, 71, 87, 0, 28, 23, 27],⟨areaIndex (1,4,8),true,(186417/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[15, 68, 75, 36, 82, 33, 52],⟨areaIndex (2,5,8),true,(948/3125)⟩⟩, .regular ⟨.polynomial 35,[84, 69, 81, 13, 83, 70, 54],⟨areaIndex (3,7,8),true,(96571/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[13, 69, 88, 8, 31, 71, 28],⟨areaIndex (1,7,9),true,(209211/1000000)⟩⟩, .regular ⟨.polynomial 37,[65, 64, 36],⟨areaIndex (0,5,9),false,(29623/40000)⟩⟩,
   .regular ⟨.polynomial 38,[93, 91, 22],⟨areaIndex (1,4,7),true,(295543/1000000)⟩⟩, .regular ⟨.polynomial 39,[63, 62, 38],⟨areaIndex (1,5,9),false,(394867/500000)⟩⟩,
   .regular ⟨.polynomial 40,[34, 60, 80],⟨areaIndex (2,5,9),false,(653243/1000000)⟩⟩, .regular ⟨.polynomial 41,[90, 87, 5],⟨areaIndex (2,3,8),true,(282571/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[88, 14, 73],⟨areaIndex (2,8,9),true,(322221/1000000)⟩⟩, .regular ⟨.polynomial 15,[84, 7, 12],⟨areaIndex (3,5,7),true,(81251/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(81251/250000)⟩, ⟨areaIndex (2,8,9),true,(322221/1000000)⟩, ⟨areaIndex (2,3,8),true,(282571/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(653243/1000000)⟩, ⟨areaIndex (1,5,9),false,(394867/500000)⟩, ⟨areaIndex (1,4,7),true,(295543/1000000)⟩,
   ⟨areaIndex (0,5,9),false,(29623/40000)⟩, ⟨areaIndex (1,7,9),true,(209211/1000000)⟩, ⟨areaIndex (3,7,8),true,(96571/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(948/3125)⟩, ⟨areaIndex (1,4,8),true,(186417/1000000)⟩, ⟨areaIndex (2,4,8),true,(7199/40000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 16,[14, 79, 77],⟨areaIndex (4,5,9),true,(6443/15625)⟩⟩, .regular ⟨.polynomial 17,[14, 78, 76],⟨areaIndex (5,8,9),true,(321433/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[26],⟨areaIndex (1,2,5),true,(340439/1000000)⟩⟩, .regular ⟨.polynomial 21,[28],⟨areaIndex (3,4,5),false,(33729/125000)⟩⟩,
   .regular ⟨.polynomial 22,[22],⟨areaIndex (2,3,4),false,(423243/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[72, 84, 12, 10, 2, 41, 8],⟨areaIndex (2,5,7),false,(117171/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[44, 6, 18, 99, 42, 2],⟨areaIndex (4,5,7),false,(66067/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[45, 92, 16, 9, 45],⟨areaIndex (2,5,8),false,(531429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[46, 93, 17, 10, 103, 96],⟨areaIndex (3,4,8),true,(100133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[47, 94, 18, 11, 100, 93],⟨areaIndex (3,8,9),true,(225747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[40, 18, 100, 103, 31, 109, 20],⟨areaIndex (1,4,7),true,(310563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[41, 19, 101, 104, 106, 22],⟨areaIndex (2,4,7),true,(91607/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(91607/500000)⟩, ⟨areaIndex (1,4,7),true,(310563/1000000)⟩, ⟨areaIndex (3,8,9),true,(225747/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(100133/1000000)⟩, ⟨areaIndex (2,5,8),false,(531429/1000000)⟩, ⟨areaIndex (4,5,7),false,(66067/250000)⟩,
   ⟨areaIndex (2,5,7),false,(117171/250000)⟩, ⟨areaIndex (2,3,4),false,(423243/500000)⟩, ⟨areaIndex (3,4,5),false,(33729/125000)⟩,
   ⟨areaIndex (1,2,5),true,(340439/1000000)⟩, ⟨areaIndex (5,8,9),true,(321433/1000000)⟩, ⟨areaIndex (4,5,9),true,(6443/15625)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[73, 89, 27, 12, 36, 9, 112],⟨areaIndex (1,2,7),true,(91481/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,9, true⟩,[74, 11, 3, 98, 82, 17],⟨areaIndex (1,8,9),false,(133309/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[75, 12, 4, 99, 52, 105],⟨areaIndex (2,3,8),false,(437973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[76, 13, 5, 100, 76],⟨areaIndex (3,8,9),false,(202717/500000)⟩⟩,
   .regular ⟨.polynomial 23,[106, 29],⟨areaIndex (2,3,5),true,(735283/1000000)⟩⟩, .regular ⟨.polynomial 0,[25, 92],⟨areaIndex (3,5,9),true,(696421/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 115, 111],⟨areaIndex (1,2,3),true,(184481/500000)⟩⟩, .regular ⟨.polynomial 43,[8, 26, 98],⟨areaIndex (1,4,9),true,(306387/500000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 36, 99],⟨areaIndex (2,4,9),true,(82487/200000)⟩⟩, .regular ⟨.polynomial 25,[12, 29, 101],⟨areaIndex (3,4,7),true,(36213/125000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 40, 19, 117, 60],⟨areaIndex (1,2,4),true,(161469/500000)⟩⟩, .regular ⟨.polynomial 45,[20, 2, 123, 41, 40],⟨areaIndex (2,5,9),true,(12927/50000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(12927/50000)⟩, ⟨areaIndex (1,2,4),true,(161469/500000)⟩, ⟨areaIndex (3,4,7),true,(36213/125000)⟩,
   ⟨areaIndex (2,4,9),true,(82487/200000)⟩, ⟨areaIndex (1,4,9),true,(306387/500000)⟩, ⟨areaIndex (1,2,3),true,(184481/500000)⟩,
   ⟨areaIndex (3,5,9),true,(696421/1000000)⟩, ⟨areaIndex (2,3,5),true,(735283/1000000)⟩, ⟨areaIndex (3,8,9),false,(202717/500000)⟩,
   ⟨areaIndex (2,3,8),false,(437973/1000000)⟩, ⟨areaIndex (1,8,9),false,(133309/200000)⟩, ⟨areaIndex (1,2,7),true,(91481/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 28,[119, 114, 117, 35, 9],⟨areaIndex (2,4,7),true,(185581/1000000)⟩⟩, .regular ⟨.polynomial 46,[130, 24, 127, 5, 96],⟨areaIndex (1,4,5),true,(28561/250000)⟩⟩,
   .regular ⟨.polynomial 29,[93, 62, 0, 5, 25],⟨areaIndex (1,2,4),false,(54941/100000)⟩⟩, .regular ⟨.polynomial 47,[126, 26, 95, 89, 94],⟨areaIndex (3,4,5),true,(49809/500000)⟩⟩,
   .regular ⟨.polynomial 48,[34, 64, 130, 4, 27],⟨areaIndex (0,2,5),false,(24563/50000)⟩⟩, .regular ⟨.polynomial 49,[26, 28, 3, 5, 65],⟨areaIndex (1,5,9),true,(111057/200000)⟩⟩,
   .regular ⟨.polynomial 49,[27, 29, 4, 6, 34],⟨areaIndex (2,4,5),true,(215157/1000000)⟩⟩, .regular ⟨.polynomial 49,[35, 67, 5, 7, 30],⟨areaIndex (1,2,5),false,(25721/50000)⟩⟩,
   .regular ⟨.polynomial 50,[130, 30, 2, 117, 93],⟨areaIndex (1,5,8),true,(60341/200000)⟩⟩, .regular ⟨.polynomial 51,[94, 26, 5, 110, 32],⟨areaIndex (3,5,7),false,(502969/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 111, 46, 113, 27],⟨areaIndex (2,7,9),true,(39177/250000)⟩⟩, .regular ⟨.polynomial 31,[13, 112, 35, 114, 28],⟨areaIndex (3,7,9),true,(8653/40000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(8653/40000)⟩, ⟨areaIndex (2,7,9),true,(39177/250000)⟩, ⟨areaIndex (3,5,7),false,(502969/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(60341/200000)⟩, ⟨areaIndex (1,2,5),false,(25721/50000)⟩, ⟨areaIndex (2,4,5),true,(215157/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(111057/200000)⟩, ⟨areaIndex (0,2,5),false,(24563/50000)⟩, ⟨areaIndex (3,4,5),true,(49809/500000)⟩,
   ⟨areaIndex (1,2,4),false,(54941/100000)⟩, ⟨areaIndex (1,4,5),true,(28561/250000)⟩, ⟨areaIndex (2,4,7),true,(185581/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 52,[136, 34, 6, 37, 22],⟨areaIndex (2,5,9),true,(313283/1000000)⟩⟩, .regular ⟨.polynomial 10,[114, 136, 116, 135, 36, 134, 106],⟨areaIndex (4,5,7),true,(228407/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[115, 137, 117, 136, 37, 135, 31],⟨areaIndex (1,3,9),true,(608481/1000000)⟩⟩, .regular ⟨.polynomial 10,[32, 108, 116, 138, 38, 136, 118],⟨areaIndex (1,3,5),false,(880353/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[139, 52, 18, 37, 137, 9, 78],⟨areaIndex (1,4,7),true,(333483/1000000)⟩⟩, .regular ⟨.polynomial 12,[126, 6, 39, 134, 23, 131, 35],⟨areaIndex (3,8,9),true,(46613/200000)⟩⟩,
   .regular ⟨.polynomial 12,[127, 7, 40, 135, 24, 132, 26],⟨areaIndex (2,5,7),true,(10777/40000)⟩⟩, .regular ⟨.polynomial 32,[18, 128, 123, 26, 133, 15, 9],⟨areaIndex (2,4,8),true,(188689/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[151, 129, 41, 147, 148, 46, 15],⟨areaIndex (1,3,8),true,(135547/1000000)⟩⟩, .regular ⟨.polynomial 34,[28, 123, 130, 24, 47, 44, 107],⟨areaIndex (2,5,8),true,(64339/200000)⟩⟩,
   .regular ⟨.polynomial 34,[29, 124, 131, 25, 48, 45, 38],⟨areaIndex (3,4,9),true,(84021/200000)⟩⟩, .regular ⟨.polynomial 35,[140, 125, 137, 0, 49, 126, 110],⟨areaIndex (3,7,8),true,(97539/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(97539/1000000)⟩, ⟨areaIndex (3,4,9),true,(84021/200000)⟩, ⟨areaIndex (2,5,8),true,(64339/200000)⟩,
   ⟨areaIndex (1,3,8),true,(135547/1000000)⟩, ⟨areaIndex (2,4,8),true,(188689/1000000)⟩, ⟨areaIndex (2,5,7),true,(10777/40000)⟩,
   ⟨areaIndex (3,8,9),true,(46613/200000)⟩, ⟨areaIndex (1,4,7),true,(333483/1000000)⟩, ⟨areaIndex (1,3,5),false,(880353/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(608481/1000000)⟩, ⟨areaIndex (4,5,7),true,(228407/1000000)⟩, ⟨areaIndex (2,5,9),true,(313283/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 55,[29, 128, 147, 138, 25, 0, 43],⟨areaIndex (1,7,8),true,(19439/125000)⟩⟩, .regular ⟨.polynomial 56,[23, 124, 48, 0, 19, 129, 116],⟨areaIndex (5,7,8),true,(35331/250000)⟩⟩,
   .regular ⟨.polynomial 36,[27, 127, 24, 15, 47, 129, 86],⟨areaIndex (1,7,9),true,(6503/25000)⟩⟩, .regular ⟨.polynomial 37,[123, 122, 50],⟨areaIndex (0,5,9),false,(145003/200000)⟩⟩,
   .regular ⟨.polynomial 39,[120, 119, 51],⟨areaIndex (1,5,9),false,(387087/500000)⟩⟩, .regular ⟨.polynomial 57,[12, 2, 132],⟨areaIndex (1,4,9),true,(686603/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[92, 118, 36],⟨areaIndex (2,5,9),false,(325411/500000)⟩⟩, .regular ⟨.polynomial 41,[40, 145, 7],⟨areaIndex (2,3,7),false,(123717/500000)⟩⟩,
   .regular ⟨.polynomial 41,[149, 146, 8],⟨areaIndex (2,3,8),true,(283539/1000000)⟩⟩, .regular ⟨.polynomial 58,[1, 22, 21],⟨areaIndex (2,3,9),true,(125599/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[94, 15, 20],⟨areaIndex (2,4,7),true,(23979/125000)⟩⟩, .regular ⟨.polynomial 13,[0, 24, 138],⟨areaIndex (2,4,9),true,(22077/50000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(22077/50000)⟩, ⟨areaIndex (2,4,7),true,(23979/125000)⟩, ⟨areaIndex (2,3,9),true,(125599/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(283539/1000000)⟩, ⟨areaIndex (2,3,7),false,(123717/500000)⟩, ⟨areaIndex (2,5,9),false,(325411/500000)⟩,
   ⟨areaIndex (1,4,9),true,(686603/1000000)⟩, ⟨areaIndex (1,5,9),false,(387087/500000)⟩, ⟨areaIndex (0,5,9),false,(145003/200000)⟩,
   ⟨areaIndex (1,7,9),true,(6503/25000)⟩, ⟨areaIndex (5,7,8),true,(35331/250000)⟩, ⟨areaIndex (1,7,8),true,(19439/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 42,[150, 25, 135],⟨areaIndex (2,8,9),true,(85677/250000)⟩⟩, .regular ⟨.polynomial 60,[57, 122, 60],⟨areaIndex (3,4,9),false,(677347/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[53, 14, 142],⟨areaIndex (3,4,7),true,(18167/62500)⟩⟩, .regular ⟨.polynomial 15,[148, 15, 13],⟨areaIndex (3,5,7),true,(331863/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[26, 143, 141],⟨areaIndex (4,5,9),true,(414407/1000000)⟩⟩, .regular ⟨.polynomial 17,[15, 142, 140],⟨areaIndex (5,8,9),true,(81831/250000)⟩⟩,
   .regular ⟨.polynomial 20,[47],⟨areaIndex (1,2,5),true,(184481/500000)⟩⟩, .regular ⟨.polynomial 20,[35],⟨areaIndex (1,2,3),false,(25721/50000)⟩⟩,
   .regular ⟨.polynomial 21,[40],⟨areaIndex (2,3,5),false,(450191/500000)⟩⟩, .regular ⟨.polynomial 21,[52],⟨areaIndex (3,4,5),false,(264717/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[39],⟨areaIndex (2,3,4),false,(784843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,2, true⟩,[31, 156, 38, 26, 3, 39],⟨areaIndex (1,2,8),false,(460077/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(460077/1000000)⟩, ⟨areaIndex (2,3,4),false,(784843/1000000)⟩, ⟨areaIndex (3,4,5),false,(264717/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(450191/500000)⟩, ⟨areaIndex (1,2,3),false,(25721/50000)⟩, ⟨areaIndex (1,2,5),true,(184481/500000)⟩,
   ⟨areaIndex (5,8,9),true,(81831/250000)⟩, ⟨areaIndex (4,5,9),true,(414407/1000000)⟩, ⟨areaIndex (3,5,7),true,(331863/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(18167/62500)⟩, ⟨areaIndex (3,4,9),false,(677347/1000000)⟩, ⟨areaIndex (2,8,9),true,(85677/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,1,4, true⟩,[141, 36, 21, 169, 171, 18],⟨areaIndex (1,4,7),true,(11007/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[140, 152, 22, 0, 6, 109, 18],⟨areaIndex (2,5,7),false,(222243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[3, 11, 15, 167, 110, 4],⟨areaIndex (4,5,7),false,(259651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[6, 160, 29, 18, 6],⟨areaIndex (2,5,8),false,(523843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[7, 161, 30, 19, 171, 48],⟨areaIndex (3,4,8),true,(103053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, true⟩,[8, 162, 31, 20, 40, 138],⟨areaIndex (5,8,9),false,(444641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[139, 155, 42, 14, 59, 11, 178],⟨areaIndex (1,2,7),true,(49279/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,9, true⟩,[140, 13, 37, 164, 148, 26],⟨areaIndex (1,8,9),false,(658347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[141, 14, 38, 165, 11, 22],⟨areaIndex (2,3,8),false,(424533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[142, 15, 39, 166, 64, 44],⟨areaIndex (2,5,8),true,(329091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[143, 16, 40, 167, 146, 27],⟨areaIndex (2,8,9),false,(246463/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[144, 17, 41, 168, 144],⟨areaIndex (3,8,9),false,(399543/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(399543/1000000)⟩, ⟨areaIndex (2,8,9),false,(246463/500000)⟩, ⟨areaIndex (2,5,8),true,(329091/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(424533/1000000)⟩, ⟨areaIndex (1,8,9),false,(658347/1000000)⟩, ⟨areaIndex (1,2,7),true,(49279/250000)⟩,
   ⟨areaIndex (5,8,9),false,(444641/1000000)⟩, ⟨areaIndex (3,4,8),true,(103053/1000000)⟩, ⟨areaIndex (2,5,8),false,(523843/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(259651/1000000)⟩, ⟨areaIndex (2,5,7),false,(222243/500000)⟩, ⟨areaIndex (1,4,7),true,(11007/31250)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 23,[174, 34],⟨areaIndex (2,3,5),true,(370587/500000)⟩⟩, .regular ⟨.polynomial 0,[37, 160],⟨areaIndex (3,5,9),true,(697389/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 183, 179],⟨areaIndex (1,2,3),true,(95779/250000)⟩⟩, .regular ⟨.polynomial 43,[14, 36, 166],⟨areaIndex (1,4,9),true,(11021/15625)⟩⟩,
   .regular ⟨.polynomial 61,[195, 187, 193, 1, 61],⟨areaIndex (0,1,3),true,(48373/250000)⟩⟩, .regular ⟨.polynomial 62,[196, 50, 0, 189, 21],⟨areaIndex (0,1,9),true,(28997/200000)⟩⟩,
   .regular ⟨.polynomial 63,[194, 2, 0, 64, 37],⟨areaIndex (0,1,4),true,(53063/500000)⟩⟩, .regular ⟨.polynomial 27,[4, 60, 24, 186, 22],⟨areaIndex (1,2,4),true,(18797/50000)⟩⟩,
   .regular ⟨.polynomial 64,[25, 31, 192, 10, 20],⟨areaIndex (2,5,9),true,(341359/1000000)⟩⟩, .regular ⟨.polynomial 28,[188, 183, 186, 49, 12],⟨areaIndex (2,4,7),true,(38673/200000)⟩⟩,
   .regular ⟨.polynomial 46,[3, 29, 196, 6, 165],⟨areaIndex (1,4,5),true,(124491/1000000)⟩⟩, .regular ⟨.polynomial 29,[162, 131, 3, 30, 35],⟨areaIndex (1,4,5),false,(266967/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,5),false,(266967/1000000)⟩, ⟨areaIndex (1,4,5),true,(124491/1000000)⟩, ⟨areaIndex (2,4,7),true,(38673/200000)⟩,
   ⟨areaIndex (2,5,9),true,(341359/1000000)⟩, ⟨areaIndex (1,2,4),true,(18797/50000)⟩, ⟨areaIndex (0,1,4),true,(53063/500000)⟩,
   ⟨areaIndex (0,1,9),true,(28997/200000)⟩, ⟨areaIndex (0,1,3),true,(48373/250000)⟩, ⟨areaIndex (1,4,9),true,(11021/15625)⟩,
   ⟨areaIndex (1,2,3),true,(95779/250000)⟩, ⟨areaIndex (3,5,9),true,(697389/1000000)⟩, ⟨areaIndex (2,3,5),true,(370587/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 47,[195, 31, 0, 34, 163],⟨areaIndex (3,4,5),true,(15723/125000)⟩⟩, .regular ⟨.polynomial 48,[45, 133, 199, 4, 32],⟨areaIndex (0,2,5),false,(114687/250000)⟩⟩,
   .regular ⟨.polynomial 49,[31, 33, 3, 5, 134],⟨areaIndex (1,5,9),true,(12771/20000)⟩⟩, .regular ⟨.polynomial 49,[32, 34, 4, 6, 46],⟨areaIndex (2,4,5),true,(252393/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[47, 136, 5, 7, 35],⟨areaIndex (1,2,5),false,(469107/1000000)⟩⟩, .regular ⟨.polynomial 49,[48, 137, 34, 36, 8],⟨areaIndex (1,4,5),false,(123033/500000)⟩⟩,
   .regular ⟨.polynomial 50,[200, 36, 3, 187, 163],⟨areaIndex (1,5,8),true,(12621/40000)⟩⟩, .regular ⟨.polynomial 51,[164, 28, 6, 180, 38],⟨areaIndex (3,5,7),false,(121367/250000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 181, 61, 183, 29],⟨areaIndex (2,7,9),true,(82879/500000)⟩⟩, .regular ⟨.polynomial 52,[205, 39, 6, 44, 25],⟨areaIndex (2,5,9),true,(378641/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[183, 205, 185, 204, 41, 203, 175],⟨areaIndex (4,5,7),true,(228679/1000000)⟩⟩, .regular ⟨.polynomial 10,[32, 176, 184, 206, 42, 204, 186],⟨areaIndex (1,3,5),false,(843347/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,5),false,(843347/1000000)⟩, ⟨areaIndex (4,5,7),true,(228679/1000000)⟩, ⟨areaIndex (2,5,9),true,(378641/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(82879/500000)⟩, ⟨areaIndex (3,5,7),false,(121367/250000)⟩, ⟨areaIndex (1,5,8),true,(12621/40000)⟩,
   ⟨areaIndex (1,4,5),false,(123033/500000)⟩, ⟨areaIndex (1,2,5),false,(469107/1000000)⟩, ⟨areaIndex (2,4,5),true,(252393/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(12771/20000)⟩, ⟨areaIndex (0,2,5),false,(114687/250000)⟩, ⟨areaIndex (3,4,5),true,(15723/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 12,[193, 3, 42, 201, 22, 198, 34],⟨areaIndex (3,8,9),true,(124541/500000)⟩⟩, .regular ⟨.polynomial 12,[194, 4, 43, 202, 23, 199, 25],⟨areaIndex (2,5,7),true,(277101/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[16, 195, 190, 25, 200, 13, 6],⟨areaIndex (2,4,8),true,(203123/1000000)⟩⟩, .regular ⟨.polynomial 54,[218, 196, 44, 214, 215, 54, 13],⟨areaIndex (1,3,8),true,(37783/250000)⟩⟩,
   .regular ⟨.polynomial 34,[27, 190, 197, 52, 55, 47, 50],⟨areaIndex (2,5,8),true,(167929/500000)⟩⟩, .regular ⟨.polynomial 34,[28, 191, 198, 53, 56, 48, 37],⟨areaIndex (3,4,9),true,(108569/250000)⟩⟩,
   .regular ⟨.polynomial 35,[207, 192, 204, 0, 57, 193, 177],⟨areaIndex (3,7,8),true,(19879/200000)⟩⟩, .regular ⟨.polynomial 65,[195, 9, 205, 50, 4, 192, 37],⟨areaIndex (2,4,7),true,(52089/250000)⟩⟩,
   .regular ⟨.polynomial 55,[29, 196, 215, 206, 24, 1, 45],⟨areaIndex (1,7,8),true,(2211/12500)⟩⟩, .regular ⟨.polynomial 36,[25, 194, 22, 12, 50, 196, 153],⟨areaIndex (1,7,9),true,(293827/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[185, 19, 53],⟨areaIndex (1,4,5),true,(19827/125000)⟩⟩, .regular ⟨.polynomial 39,[17, 186, 54],⟨areaIndex (1,5,9),false,(363/500)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,5,9),false,(363/500)⟩, ⟨areaIndex (1,4,5),true,(19827/125000)⟩, ⟨areaIndex (1,7,9),true,(293827/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(2211/12500)⟩, ⟨areaIndex (2,4,7),true,(52089/250000)⟩, ⟨areaIndex (3,7,8),true,(19879/200000)⟩,
   ⟨areaIndex (3,4,9),true,(108569/250000)⟩, ⟨areaIndex (2,5,8),true,(167929/500000)⟩, ⟨areaIndex (1,3,8),true,(37783/250000)⟩,
   ⟨areaIndex (2,4,8),true,(203123/1000000)⟩, ⟨areaIndex (2,5,7),true,(277101/1000000)⟩, ⟨areaIndex (3,8,9),true,(124541/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 41,[213, 210, 5],⟨areaIndex (2,3,8),true,(57079/200000)⟩⟩, .regular ⟨.polynomial 42,[211, 16, 196],⟨areaIndex (2,8,9),true,(175879/500000)⟩⟩,
   .regular ⟨.polynomial 14,[45, 7, 202],⟨areaIndex (3,4,7),true,(36931/125000)⟩⟩, .regular ⟨.polynomial 16,[16, 202, 200],⟨areaIndex (4,5,9),true,(414679/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[37],⟨areaIndex (1,2,5),true,(95779/250000)⟩⟩, .regular ⟨.polynomial 20,[24],⟨areaIndex (1,2,3),false,(469107/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[29],⟨areaIndex (2,3,5),false,(109277/125000)⟩⟩, .regular ⟨.polynomial 22,[27],⟨areaIndex (2,3,4),false,(747607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,2, true⟩,[20, 213, 25, 16, 2, 27],⟨areaIndex (1,2,8),false,(417377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,9, true⟩,[21, 214, 26, 17, 198, 9],⟨areaIndex (1,8,9),false,(127543/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,2,9, false⟩,[0, 205, 12, 13, 230, 8],⟨areaIndex (2,7,9),true,(87817/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[3, 8, 15, 224, 3],⟨areaIndex (3,4,7),false,(446251/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(446251/1000000)⟩, ⟨areaIndex (2,7,9),true,(87817/500000)⟩, ⟨areaIndex (1,8,9),false,(127543/200000)⟩,
   ⟨areaIndex (1,2,8),false,(417377/1000000)⟩, ⟨areaIndex (2,3,4),false,(747607/1000000)⟩, ⟨areaIndex (2,3,5),false,(109277/125000)⟩,
   ⟨areaIndex (1,2,3),false,(469107/1000000)⟩, ⟨areaIndex (1,2,5),true,(95779/250000)⟩, ⟨areaIndex (4,5,9),true,(414679/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(36931/125000)⟩, ⟨areaIndex (2,8,9),true,(175879/500000)⟩, ⟨areaIndex (2,3,8),true,(57079/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[5, 217, 19, 11, 227, 35],⟨areaIndex (3,4,8),true,(114891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,8, false⟩,[50, 208, 2, 223, 12, 24],⟨areaIndex (3,7,8),true,(100839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[2, 214, 0, 1, 49, 34, 24],⟨areaIndex (2,5,8),true,(360617/1000000)⟩⟩, .regular ⟨.polynomial 66,[225, 4, 210],⟨areaIndex (2,8,9),true,(180817/500000)⟩⟩,
   .regular ⟨.polynomial 64,[11, 0, 236, 1, 7],⟨areaIndex (2,5,9),true,(412301/1000000)⟩⟩, .regular ⟨.polynomial 49,[12, 13, 18, 0, 173],⟨areaIndex (1,5,9),true,(7329/10000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(7329/10000)⟩, ⟨areaIndex (2,5,9),true,(412301/1000000)⟩, ⟨areaIndex (2,8,9),true,(180817/500000)⟩,
   ⟨areaIndex (2,5,8),true,(360617/1000000)⟩, ⟨areaIndex (3,7,8),true,(100839/1000000)⟩, ⟨areaIndex (3,4,8),true,(114891/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 18)
    (index := areaIndex (1,5,9)) (low := (7329/10000))
    (high := (363/500)) hb17
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmpmpmmStage0
