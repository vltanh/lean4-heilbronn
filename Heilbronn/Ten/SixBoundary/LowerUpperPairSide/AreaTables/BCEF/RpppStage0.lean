module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RpppStage0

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
   Bracket.fact (0,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,7,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (0,3,8) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(584057/1000000)⟩, ⟨areaIndex (2,4,5),false,(881867/1000000)⟩, ⟨areaIndex (1,4,9),false,(894341/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (1,2,4),false,(48513/62500)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩, ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩, ⟨areaIndex (0,2,4),false,(881867/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(415943/1000000)⟩, ⟨areaIndex (2,3,4),true,(118133/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(30274035889/125000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(37775002747/250000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (584057/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (440094394341/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881867/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (415943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118133/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (30274035889/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,2,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,2,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,2,4,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,1,2,7,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 2 1 4 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 3 1 2 4 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 3 1 2 4 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 3 1 4 7 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 4 0 2 3 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 8 0 2 4 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 4 0 1 3 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 0 1 2 4

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (1,2,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,2,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (1,3,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (3,4,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (4,7,8,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def terms28 : SignedPoly := [((1),[(2,4,5),(1,2,4)]), ((-105741/100000),[(2,4,5)]), ((105741/100000),[(1,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 4 5 0 1 2 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((1),[(1,3,4),(1,2,4)]), ((-105741/100000),[(1,3,4)]), ((105741/100000),[(2,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 1 2 9 3 4 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (2,4,7) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨4,1,2,3,7⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨7,1,2,4,8⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨7,1,4,8,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨8,1,3,4,7⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 0 2 1 3 4 9

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 0 3 1 2 4 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,3,4,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (2,4,7,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 32, 17],⟨areaIndex (0,2,8),false,(695867/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 31, 19],⟨areaIndex (1,4,7),false,(25263/62500)⟩⟩,
   .regular ⟨.polynomial 1,[6, 32, 28],⟨areaIndex (2,4,7),false,(9222/15625)⟩⟩, .regular ⟨.polynomial 2,[7, 28, 20],⟨areaIndex (1,2,8),false,(9222/15625)⟩⟩,
   .regular ⟨.polynomial 3,[47, 28, 45, 33, 8],⟨areaIndex (0,1,9),true,(95809/1000000)⟩⟩, .regular ⟨.polynomial 4,[36, 32, 34, 33, 7],⟨areaIndex (1,2,3),true,(72167/500000)⟩⟩,
   .regular ⟨.polynomial 5,[37, 29, 36, 31, 2],⟨areaIndex (1,4,7),true,(15501/125000)⟩⟩, .regular ⟨.polynomial 6,[43, 23, 42, 25, 8],⟨areaIndex (0,2,7),true,(10261/100000)⟩⟩,
   .regular ⟨.polynomial 7,[39, 28, 37, 30, 13],⟨areaIndex (2,4,9),true,(10883/100000)⟩⟩, .regular ⟨.polynomial 8,[31, 25, 30, 27, 10],⟨areaIndex (2,3,7),true,(144051/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[52, 23, 43, 38, 17],⟨areaIndex (1,3,7),true,(12569/100000)⟩⟩, .regular ⟨.polynomial 10,[47, 23, 45, 2, 17],⟨areaIndex (2,3,4),true,(4973/31250)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(4973/31250)⟩, ⟨areaIndex (1,3,7),true,(12569/100000)⟩, ⟨areaIndex (2,3,7),true,(144051/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(10883/100000)⟩, ⟨areaIndex (0,2,7),true,(10261/100000)⟩, ⟨areaIndex (1,4,7),true,(15501/125000)⟩,
   ⟨areaIndex (1,2,3),true,(72167/500000)⟩, ⟨areaIndex (0,1,9),true,(95809/1000000)⟩, ⟨areaIndex (1,2,8),false,(9222/15625)⟩,
   ⟨areaIndex (2,4,7),false,(9222/15625)⟩, ⟨areaIndex (1,4,7),false,(25263/62500)⟩, ⟨areaIndex (0,2,8),false,(695867/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[40, 29, 37, 0, 16],⟨areaIndex (3,4,8),true,(12777/125000)⟩⟩, .regular ⟨.polynomial 12,[44, 23, 6, 30, 10],⟨areaIndex (1,4,8),true,(64447/500000)⟩⟩,
   .regular ⟨.polynomial 13,[0, 5, 38, 31, 18],⟨areaIndex (4,8,9),true,(50611/500000)⟩⟩, .regular ⟨.polynomial 14,[4, 25, 38, 28, 13],⟨areaIndex (3,7,8),true,(9311/100000)⟩⟩,
   .regular ⟨.polynomial 15,[26, 59, 39, 52, 2, 8, 15],⟨areaIndex (1,4,7),true,(24837/200000)⟩⟩, .regular ⟨.polynomial 16,[48, 50, 35, 59, 0, 54, 24],⟨areaIndex (1,2,7),true,(1007/6250)⟩⟩,
   .regular ⟨.polynomial 17,[14, 25, 35, 60, 4, 55, 49],⟨areaIndex (0,3,8),false,(656713/1000000)⟩⟩, .regular ⟨.polynomial 18,[29, 61, 42, 53, 5, 52, 0],⟨areaIndex (1,4,7),true,(137931/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[57, 0, 10, 61, 53, 51, 23],⟨areaIndex (0,2,7),true,(126537/1000000)⟩⟩, .regular ⟨.polynomial 20,[57, 44, 39, 59, 0, 7, 17],⟨areaIndex (0,4,7),true,(180951/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[64, 40, 55, 53, 61, 10, 30],⟨areaIndex (1,3,7),true,(68887/500000)⟩⟩, .regular ⟨.polynomial 22,[66, 33, 59, 46, 64, 38, 27],⟨areaIndex (0,7,8),true,(13369/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(13369/125000)⟩, ⟨areaIndex (1,3,7),true,(68887/500000)⟩, ⟨areaIndex (0,4,7),true,(180951/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(126537/1000000)⟩, ⟨areaIndex (1,4,7),true,(137931/1000000)⟩, ⟨areaIndex (0,3,8),false,(656713/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(1007/6250)⟩, ⟨areaIndex (1,4,7),true,(24837/200000)⟩, ⟨areaIndex (3,7,8),true,(9311/100000)⟩,
   ⟨areaIndex (4,8,9),true,(50611/500000)⟩, ⟨areaIndex (1,4,8),true,(64447/500000)⟩, ⟨areaIndex (3,4,8),true,(12777/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[28, 10, 41],⟨areaIndex (1,2,8),false,(277157/500000)⟩⟩, .regular ⟨.polynomial 24,[7, 48, 40],⟨areaIndex (1,2,8),true,(4339/12500)⟩⟩,
   .regular ⟨.polynomial 25,[3, 49, 10],⟨areaIndex (1,3,8),true,(80971/250000)⟩⟩, .regular ⟨.polynomial 26,[14, 11, 37],⟨areaIndex (3,4,7),true,(144163/500000)⟩⟩,
   .regular ⟨.polynomial 27,[38, 13, 37],⟨areaIndex (4,7,9),true,(143611/500000)⟩⟩, .support 28 ⟨areaIndex (2,4,5), areaIndex (1,2,4), areaIndex (1,4,5), (105741/100000)⟩ [48, 33] ⟨areaIndex (1,4,5),true,(92279/500000)⟩,
   .support 29 ⟨areaIndex (1,3,4), areaIndex (1,2,4), areaIndex (2,3,4), (105741/100000)⟩ [58, 34] ⟨areaIndex (2,3,4),true,(92279/500000)⟩, .regular ⟨.polynomial 30,[45],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 31,[1],⟨areaIndex (2,4,5),false,(407721/500000)⟩⟩, .regular ⟨.polynomial 31,[52],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[41, 6, 12, 67, 77, 28, 65],⟨areaIndex (1,2,7),true,(21223/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[42, 7, 13, 68, 30, 62, 59],⟨areaIndex (1,7,9),true,(31959/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(31959/200000)⟩, ⟨areaIndex (1,2,7),true,(21223/125000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,4,5),false,(407721/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,4),true,(92279/500000)⟩,
   ⟨areaIndex (1,4,5),true,(92279/500000)⟩, ⟨areaIndex (4,7,9),true,(143611/500000)⟩, ⟨areaIndex (3,4,7),true,(144163/500000)⟩,
   ⟨areaIndex (1,3,8),true,(80971/250000)⟩, ⟨areaIndex (1,2,8),true,(4339/12500)⟩, ⟨areaIndex (1,2,8),false,(277157/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,1,4, false⟩,[40, 54, 16, 1, 40],⟨areaIndex (1,4,7),false,(5116/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,1,4, false⟩,[41, 54, 23, 11, 41],⟨areaIndex (1,4,8),false,(42011/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[42, 55, 24, 12, 66, 7],⟨areaIndex (3,4,8),true,(113797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,5, false⟩,[43, 56, 25, 13, 9, 58],⟨areaIndex (4,5,8),true,(27471/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,1,4, true⟩,[15, 55, 63, 5, 71, 26],⟨areaIndex (1,4,7),true,(31183/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[16, 56, 64, 6, 11, 60, 1],⟨areaIndex (4,5,7),true,(47733/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 53, 58, 32, 85, 84, 82],⟨areaIndex (0,1,7),true,(98957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 1, 59, 61, 12, 64],⟨areaIndex (2,3,7),true,(163361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 2, 60, 62, 10, 44],⟨areaIndex (3,4,7),false,(13627/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[0, 55, 29, 6, 87, 86, 2],⟨areaIndex (0,1,8),true,(27877/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[1, 56, 30, 7, 74, 5],⟨areaIndex (1,4,8),true,(94349/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,7, true⟩,[2, 57, 31, 8, 3, 65],⟨areaIndex (2,7,8),true,(94413/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(94413/1000000)⟩, ⟨areaIndex (1,4,8),true,(94349/500000)⟩, ⟨areaIndex (0,1,8),true,(27877/250000)⟩,
   ⟨areaIndex (3,4,7),false,(13627/31250)⟩, ⟨areaIndex (2,3,7),true,(163361/1000000)⟩, ⟨areaIndex (0,1,7),true,(98957/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(47733/200000)⟩, ⟨areaIndex (1,4,7),true,(31183/200000)⟩, ⟨areaIndex (4,5,8),true,(27471/200000)⟩,
   ⟨areaIndex (3,4,8),true,(113797/1000000)⟩, ⟨areaIndex (1,4,8),false,(42011/125000)⟩, ⟨areaIndex (1,4,7),false,(5116/15625)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[24, 58],⟨areaIndex (0,2,4),true,(353401/500000)⟩⟩, .regular ⟨.polynomial 33,[25, 59],⟨areaIndex (0,3,4),true,(353401/500000)⟩⟩,
   .regular ⟨.polynomial 2,[54, 3, 67],⟨areaIndex (1,2,8),false,(49451/100000)⟩⟩, .regular ⟨.polynomial 34,[68, 3, 61],⟨areaIndex (2,4,7),true,(280413/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[83, 75, 17, 5, 1],⟨areaIndex (1,4,7),true,(24413/125000)⟩⟩, .regular ⟨.polynomial 35,[96, 44, 4, 82, 57],⟨areaIndex (0,2,9),true,(97723/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[85, 74, 83, 23, 59],⟨areaIndex (2,4,9),true,(117731/1000000)⟩⟩, .regular ⟨.polynomial 8,[24, 71, 76, 3, 22],⟨areaIndex (2,3,7),true,(82041/500000)⟩⟩,
   .regular ⟨.polynomial 36,[93, 68, 6, 76, 22],⟨areaIndex (0,3,9),true,(288419/1000000)⟩⟩, .regular ⟨.polynomial 37,[51, 69, 85, 77, 23],⟨areaIndex (1,3,9),true,(254787/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[64, 24, 8, 3, 9],⟨areaIndex (3,4,9),false,(52667/200000)⟩⟩, .regular ⟨.polynomial 38,[63, 14, 6, 28, 87],⟨areaIndex (2,4,7),false,(435781/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(435781/1000000)⟩, ⟨areaIndex (3,4,9),false,(52667/200000)⟩, ⟨areaIndex (1,3,9),true,(254787/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(288419/1000000)⟩, ⟨areaIndex (2,3,7),true,(82041/500000)⟩, ⟨areaIndex (2,4,9),true,(117731/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(97723/1000000)⟩, ⟨areaIndex (1,4,7),true,(24413/125000)⟩, ⟨areaIndex (2,4,7),true,(280413/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(49451/100000)⟩, ⟨areaIndex (0,3,4),true,(353401/500000)⟩, ⟨areaIndex (0,2,4),true,(353401/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 11,[88, 77, 13, 29, 64],⟨areaIndex (3,4,8),true,(8001/62500)⟩⟩, .regular ⟨.polynomial 12,[92, 71, 8, 78, 1],⟨areaIndex (1,4,8),true,(94893/500000)⟩⟩,
   .regular ⟨.polynomial 13,[0, 7, 86, 79, 66],⟨areaIndex (4,8,9),true,(1749/15625)⟩⟩, .regular ⟨.polynomial 39,[91, 73, 10, 2, 18],⟨areaIndex (1,4,8),true,(102673/500000)⟩⟩,
   .regular ⟨.polynomial 40,[29, 74, 87, 12, 27],⟨areaIndex (2,7,8),true,(127871/1000000)⟩⟩, .regular ⟨.polynomial 41,[88, 36, 29, 75, 28],⟨areaIndex (7,8,9),true,(15871/125000)⟩⟩,
   .regular ⟨.polynomial 42,[39, 76, 89, 5, 28],⟨areaIndex (3,7,8),true,(62523/500000)⟩⟩, .regular ⟨.polynomial 43,[95, 13, 79, 110, 9, 18, 69],⟨areaIndex (0,2,3),true,(143431/500000)⟩⟩,
   .regular ⟨.polynomial 17,[17, 75, 85, 110, 4, 0, 99],⟨areaIndex (0,3,8),false,(499757/1000000)⟩⟩, .regular ⟨.polynomial 44,[100, 12, 14, 111, 98, 19, 71],⟨areaIndex (0,2,3),true,(317199/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[80, 112, 93, 20, 6, 103, 1],⟨areaIndex (1,4,7),true,(9893/50000)⟩⟩, .regular ⟨.polynomial 19,[1, 0, 15, 112, 104, 102, 74],⟨areaIndex (0,2,7),true,(161727/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(161727/1000000)⟩, ⟨areaIndex (1,4,7),true,(9893/50000)⟩, ⟨areaIndex (0,2,3),true,(317199/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(499757/1000000)⟩, ⟨areaIndex (0,2,3),true,(143431/500000)⟩, ⟨areaIndex (3,7,8),true,(62523/500000)⟩,
   ⟨areaIndex (7,8,9),true,(15871/125000)⟩, ⟨areaIndex (2,7,8),true,(127871/1000000)⟩, ⟨areaIndex (1,4,8),true,(102673/500000)⟩,
   ⟨areaIndex (4,8,9),true,(1749/15625)⟩, ⟨areaIndex (1,4,8),true,(94893/500000)⟩, ⟨areaIndex (3,4,8),true,(8001/62500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 20,[23, 95, 20, 26, 0, 8, 21],⟨areaIndex (0,4,7),true,(16457/62500)⟩⟩, .regular ⟨.polynomial 45,[23, 16, 14],⟨areaIndex (0,4,9),true,(365943/500000)⟩⟩,
   .regular ⟨.polynomial 23,[78, 10, 91],⟨areaIndex (1,2,8),false,(238931/500000)⟩⟩, .regular ⟨.polynomial 46,[92, 10, 85],⟨areaIndex (2,4,7),true,(313871/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[15, 9, 86],⟨areaIndex (3,4,7),true,(173031/500000)⟩⟩, .regular ⟨.polynomial 27,[87, 14, 11],⟨areaIndex (4,7,9),true,(5186/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[85, 1, 5, 111, 21, 4],⟨areaIndex (0,7,9),true,(84821/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[85, 1, 0, 6, 122, 110, 108],⟨areaIndex (1,2,7),true,(3263/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,1,4, false⟩,[84, 4, 9, 0, 84],⟨areaIndex (1,4,7),false,(50701/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(50701/200000)⟩, ⟨areaIndex (1,2,7),true,(3263/15625)⟩, ⟨areaIndex (0,7,9),true,(84821/500000)⟩,
   ⟨areaIndex (4,7,9),true,(5186/15625)⟩, ⟨areaIndex (3,4,7),true,(173031/500000)⟩, ⟨areaIndex (2,4,7),true,(313871/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(238931/500000)⟩, ⟨areaIndex (0,4,9),true,(365943/500000)⟩, ⟨areaIndex (0,4,7),true,(16457/62500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def zeroTest : BaryTest := ⟨(1,2,8), 7,4,7, false⟩

def zeroInputs : List Endpoint := [⟨areaIndex (1,2,8),false,(238931/500000)⟩, ⟨areaIndex (2,7,8),true,(127871/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(3263/15625)⟩, ⟨areaIndex (1,4,7),false,(50701/200000)⟩, ⟨areaIndex (2,4,7),true,(313871/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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
  have hsub : zeroInputs.all (state6.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb7 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-79737877/9557240000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RpppStage0
