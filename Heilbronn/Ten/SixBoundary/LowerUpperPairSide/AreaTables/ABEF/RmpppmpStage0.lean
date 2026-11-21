module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmpppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpppmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((1874/15625),(833157/1000000)), ((105669/1000000),(146879/250000)), ((503101/1000000),(440531/500000)), ((415953/1000000),(112729/125000)), ((503101/1000000),(440531/500000)), ((415953/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105669/1000000),(278681/500000)), ((25799/200000),(362041/500000)), ((135083/500000),(197019/250000)), ((508953/1000000),(907/1000)), ((168071/250000),(1)), ((1874/15625),(657189/1000000))]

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
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (4,8,9) true, Bracket.fact (0,8,9) false,
   Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422428165027/500000000000)⟩, ⟨areaIndex (3,4,5),false,(584047/1000000)⟩, ⟨areaIndex (2,5,9),false,(827531443089/1000000000000)⟩,
   ⟨areaIndex (2,4,9),false,(496899/1000000)⟩, ⟨areaIndex (2,4,5),false,(440531/500000)⟩, ⟨areaIndex (2,3,9),false,(48565417563/125000000000)⟩,
   ⟨areaIndex (2,3,4),false,(496899/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(440531/500000)⟩,
   ⟨areaIndex (0,2,3),false,(17873278657/20000000000)⟩, ⟨areaIndex (0,1,8),false,(8749687249/12500000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(415953/1000000)⟩, ⟨areaIndex (2,3,4),true,(59469/500000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (422428165027/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (584047/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (827531443089/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (496899/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (440531/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (48565417563/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (496899/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (440531/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (17873278657/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (8749687249/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (415953/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (59469/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,2,4,7,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,2,5,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 0 3 5 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 4 0 3 5 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 4 0 5 7 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 4 0 5 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 5 0 4 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 5 2 4 7 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 3 7 0 2 4 5

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 3 8 2 4 5 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 4 8 2 3 5 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 4 8 2 5 7 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 5 8 2 3 4 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 0 2 4 5

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 7 9 0 2 4 5

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,2,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,2,7,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,4,8,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,4,5,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,4,7,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,5,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,5,7,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,4,5,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (4,5,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def terms33 : SignedPoly := [((1),[(2,5,9),(2,5,8)]), ((1023/1000),[(2,5,9)]), ((-1023/1000),[(2,8,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 8) (e := 5) (sg := true) (by decide) (by decide +kernel)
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

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(4,7,8)]), ((-1),[(5,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,2,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,3,4) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,4,9) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (2,5,8) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (2,5,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (3,4,7) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (4,7,9) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨5,0,3,4,7⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,0,4,7,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨7,0,2,4,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 2 5 0 3 4 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 4 8 2 3 5 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (4,7,8,9)

def clause52 : Clause := [(relation52.index facts false).getD []]

def terms53 : SignedPoly := [((1),[(2,4,7),(3,4,7)]), ((-1023/1000),[(2,4,7)]), ((1023/1000),[(2,3,7)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms54 : SignedPoly := [((1),[(2,5,9),(2,3,9)]), ((110889/40000),[(2,5,9)]), ((110889/40000),[(2,3,5)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 9) (b := 3)
        (c := 4) (d := 5) (e := 2) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((833/1000) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (833/1000)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation55 : Relation := .fan (2,3,5) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 0 7 2 3 5 9

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 2 7 3 4 5 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 5 9 2 4 7 8

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (2,3,5,7)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (2,5,8,9)

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .fan (0,2,9) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨3,2,4,7,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨5,0,3,7,9⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨7,0,2,4,5⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 0 7 2 3 4 5

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 0 7 2 3 4 9

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 0 7 2 4 5 9

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 0 9 2 3 4 5

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 0 9 2 4 5 7

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 3 5 0 2 4 9

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 5 7 2 3 4 9

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (0,2,3,9)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (0,2,4,9)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (2,3,5,9)

def clause79 : Clause := [(relation79.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   clause53_holds S hs,
   clause54_holds S hs,
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 44, 38],⟨areaIndex (2,4,7),false,(347531/500000)⟩⟩, .regular ⟨.polynomial 1,[2, 19, 17],⟨areaIndex (4,5,8),false,(398047/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[48, 34, 46, 39, 9],⟨areaIndex (0,4,7),true,(130387/1000000)⟩⟩, .regular ⟨.polynomial 3,[49, 30, 46, 32, 12],⟨areaIndex (2,4,9),true,(109353/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[50, 27, 49, 29, 8],⟨areaIndex (0,2,7),true,(6419/62500)⟩⟩, .regular ⟨.polynomial 5,[34, 28, 33, 30, 9],⟨areaIndex (2,3,7),true,(144271/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[53, 23, 48, 33, 12],⟨areaIndex (0,3,9),true,(20887/200000)⟩⟩, .regular ⟨.polynomial 7,[35, 24, 34, 27, 13],⟨areaIndex (3,5,9),true,(130067/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[47, 33, 5, 34, 16],⟨areaIndex (4,5,7),true,(132153/1000000)⟩⟩, .regular ⟨.polynomial 9,[55, 23, 6, 33, 8],⟨areaIndex (0,4,8),true,(110303/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[36, 24, 34, 1, 9],⟨areaIndex (4,5,8),true,(5527/50000)⟩⟩, .regular ⟨.polynomial 11,[52, 36, 47, 40, 51, 37, 19],⟨areaIndex (3,5,7),true,(57629/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(57629/500000)⟩, ⟨areaIndex (4,5,8),true,(5527/50000)⟩, ⟨areaIndex (0,4,8),true,(110303/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(132153/1000000)⟩, ⟨areaIndex (3,5,9),true,(130067/1000000)⟩, ⟨areaIndex (0,3,9),true,(20887/200000)⟩,
   ⟨areaIndex (2,3,7),true,(144271/1000000)⟩, ⟨areaIndex (0,2,7),true,(6419/62500)⟩, ⟨areaIndex (2,4,9),true,(109353/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(130387/1000000)⟩, ⟨areaIndex (4,5,8),false,(398047/1000000)⟩, ⟨areaIndex (2,4,7),false,(347531/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[53, 36, 28, 58, 47, 41, 16],⟨areaIndex (0,3,8),true,(153/1600)⟩⟩, .regular ⟨.polynomial 13,[49, 9, 45, 39, 47, 38, 21],⟨areaIndex (5,7,9),true,(114247/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[49, 10, 25, 60, 48, 38, 18],⟨areaIndex (0,8,9),true,(47307/500000)⟩⟩, .regular ⟨.polynomial 15,[28, 60, 47, 41, 52, 38, 17],⟨areaIndex (0,4,7),true,(70351/500000)⟩⟩,
   .regular ⟨.polynomial 16,[41, 32, 30, 44, 40, 4, 17],⟨areaIndex (2,7,8),true,(32253/250000)⟩⟩, .regular ⟨.polynomial 17,[43, 57, 56, 11, 62, 36, 25],⟨areaIndex (3,5,7),true,(29483/250000)⟩⟩,
   .regular ⟨.polynomial 18,[44, 33, 39, 36, 14, 34, 18],⟨areaIndex (2,3,8),true,(119143/1000000)⟩⟩, .regular ⟨.polynomial 19,[47, 33, 1, 43, 42, 37, 17],⟨areaIndex (2,3,7),true,(29293/200000)⟩⟩,
   .regular ⟨.polynomial 20,[43, 32, 6, 44, 41, 34, 18],⟨areaIndex (2,7,9),true,(113607/1000000)⟩⟩, .regular ⟨.polynomial 21,[38, 43, 17, 37, 48, 10, 27],⟨areaIndex (5,8,9),true,(93373/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[48, 55, 61, 5, 67, 36, 30],⟨areaIndex (5,7,8),true,(96689/1000000)⟩⟩, .regular ⟨.polynomial 23,[49, 55, 62, 2, 68, 36, 31],⟨areaIndex (5,7,9),true,(14337/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(14337/125000)⟩, ⟨areaIndex (5,7,8),true,(96689/1000000)⟩, ⟨areaIndex (5,8,9),true,(93373/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(113607/1000000)⟩, ⟨areaIndex (2,3,7),true,(29293/200000)⟩, ⟨areaIndex (2,3,8),true,(119143/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(29483/250000)⟩, ⟨areaIndex (2,7,8),true,(32253/250000)⟩, ⟨areaIndex (0,4,7),true,(70351/500000)⟩,
   ⟨areaIndex (0,8,9),true,(47307/500000)⟩, ⟨areaIndex (5,7,9),true,(114247/1000000)⟩, ⟨areaIndex (0,3,8),true,(153/1600)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[19, 57, 7],⟨areaIndex (0,2,8),true,(81179/250000)⟩⟩, .regular ⟨.polynomial 25,[20, 57, 4],⟨areaIndex (0,2,9),true,(309311/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 11, 38],⟨areaIndex (0,4,9),true,(297917/1000000)⟩⟩, .regular ⟨.polynomial 27,[31, 51, 16],⟨areaIndex (2,5,8),false,(338761/500000)⟩⟩,
   .regular ⟨.polynomial 28,[52, 11, 42],⟨areaIndex (2,4,7),true,(78753/250000)⟩⟩, .regular ⟨.polynomial 29,[52, 12, 6],⟨areaIndex (2,5,8),true,(318701/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[53, 9, 6],⟨areaIndex (2,5,9),true,(321303/1000000)⟩⟩, .regular ⟨.polynomial 31,[49, 47, 20],⟨areaIndex (3,4,5),true,(14827/50000)⟩⟩,
   .regular ⟨.polynomial 32,[21, 44, 10],⟨areaIndex (4,5,9),true,(296913/1000000)⟩⟩, .support 33 ⟨areaIndex (2,5,9), areaIndex (2,5,8), areaIndex (2,8,9), (1023/1000)⟩ [2, 5] ⟨areaIndex (2,8,9),true,(108507/1000000)⟩,
   .regular ⟨.polynomial 34,[2],⟨areaIndex (2,3,5),false,(35173/50000)⟩⟩, .regular ⟨.polynomial 35,[61],⟨areaIndex (2,3,4),false,(153/500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(35173/50000)⟩, ⟨areaIndex (2,8,9),true,(108507/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(296913/1000000)⟩, ⟨areaIndex (3,4,5),true,(14827/50000)⟩, ⟨areaIndex (2,5,9),true,(321303/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(318701/1000000)⟩, ⟨areaIndex (2,4,7),true,(78753/250000)⟩, ⟨areaIndex (2,5,8),false,(338761/500000)⟩,
   ⟨areaIndex (0,4,9),true,(297917/1000000)⟩, ⟨areaIndex (0,2,9),true,(309311/1000000)⟩, ⟨areaIndex (0,2,8),true,(81179/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[46, 66, 69, 84, 10, 67, 2],⟨areaIndex (2,7,9),true,(123799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[45, 61, 27, 12, 30, 64, 54],⟨areaIndex (3,8,9),true,(94207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[45, 1, 70, 33, 79, 66, 30],⟨areaIndex (3,5,7),true,(141763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[46, 2, 71, 34, 26, 20, 1],⟨areaIndex (3,7,8),true,(97801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[47, 3, 72, 35, 79, 66, 7],⟨areaIndex (4,5,7),true,(101857/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[48, 4, 73, 36, 76, 11, 19],⟨areaIndex (5,7,8),true,(1233/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[7, 3, 65, 22, 71, 46],⟨areaIndex (2,4,7),false,(114261/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[8, 4, 66, 23, 7, 44],⟨areaIndex (3,4,7),false,(225401/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[48, 3, 67, 15, 90, 89],⟨areaIndex (0,2,7),true,(21301/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[49, 4, 68, 16, 53, 84],⟨areaIndex (0,4,7),false,(2199/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[50, 5, 69, 17, 75, 74],⟨areaIndex (2,3,7),true,(20159/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[51, 6, 70, 18, 43, 16],⟨areaIndex (2,7,9),true,(6321/50000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(6321/50000)⟩, ⟨areaIndex (2,3,7),true,(20159/125000)⟩, ⟨areaIndex (0,4,7),false,(2199/5000)⟩,
   ⟨areaIndex (0,2,7),true,(21301/200000)⟩, ⟨areaIndex (3,4,7),false,(225401/500000)⟩, ⟨areaIndex (2,4,7),false,(114261/200000)⟩,
   ⟨areaIndex (5,7,8),true,(1233/10000)⟩, ⟨areaIndex (4,5,7),true,(101857/500000)⟩, ⟨areaIndex (3,7,8),true,(97801/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(141763/1000000)⟩, ⟨areaIndex (3,8,9),true,(94207/1000000)⟩, ⟨areaIndex (2,7,9),true,(123799/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[52, 7, 71, 19, 75, 65, 40],⟨areaIndex (3,7,9),true,(26563/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[53, 8, 72, 20, 53],⟨areaIndex (4,5,7),false,(9461/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[54, 39, 20, 74, 77, 67, 42],⟨areaIndex (3,8,9),true,(6057/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[8, 65, 34, 75, 97, 35],⟨areaIndex (0,4,8),true,(135877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[9, 66, 35, 76, 78, 11],⟨areaIndex (4,5,8),true,(73067/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[54, 0, 69, 71, 93, 37, 89],⟨areaIndex (0,7,8),true,(20119/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[55, 1, 70, 72, 47, 27, 88],⟨areaIndex (0,8,9),true,(12849/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[56, 2, 71, 73, 6, 68, 31],⟨areaIndex (7,8,9),true,(135103/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 70],⟨areaIndex (0,2,4),true,(140089/200000)⟩⟩, .regular ⟨.polynomial 37,[71, 15],⟨areaIndex (2,4,5),true,(14463/20000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 98, 11],⟨areaIndex (0,2,3),true,(360777/1000000)⟩⟩, .regular ⟨.polynomial 39,[46, 7, 77],⟨areaIndex (0,3,4),true,(162251/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(162251/500000)⟩, ⟨areaIndex (0,2,3),true,(360777/1000000)⟩, ⟨areaIndex (2,4,5),true,(14463/20000)⟩,
   ⟨areaIndex (0,2,4),true,(140089/200000)⟩, ⟨areaIndex (7,8,9),true,(135103/1000000)⟩, ⟨areaIndex (0,8,9),true,(12849/100000)⟩,
   ⟨areaIndex (0,7,8),true,(20119/200000)⟩, ⟨areaIndex (4,5,8),true,(73067/500000)⟩, ⟨areaIndex (0,4,8),true,(135877/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(6057/62500)⟩, ⟨areaIndex (4,5,7),false,(9461/20000)⟩, ⟨areaIndex (3,7,9),true,(26563/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[8, 5, 72],⟨areaIndex (0,4,9),true,(357367/1000000)⟩⟩, .regular ⟨.polynomial 41,[84, 44, 19],⟨areaIndex (2,5,8),true,(10791/31250)⟩⟩,
   .regular ⟨.polynomial 42,[85, 14, 38],⟨areaIndex (2,5,9),true,(83529/250000)⟩⟩, .regular ⟨.polynomial 1,[81, 79, 10],⟨areaIndex (3,4,5),true,(166067/500000)⟩⟩,
   .regular ⟨.polynomial 43,[82, 24, 78],⟨areaIndex (3,4,7),true,(283801/1000000)⟩⟩, .regular ⟨.polynomial 44,[79, 77, 9],⟨areaIndex (4,7,9),true,(321103/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 98, 21, 5, 73],⟨areaIndex (0,4,7),true,(148707/1000000)⟩⟩, .regular ⟨.polynomial 4,[10, 90, 112, 38, 71],⟨areaIndex (0,2,7),true,(21437/200000)⟩⟩,
   .regular ⟨.polynomial 45,[97, 5, 95, 10, 33],⟨areaIndex (2,4,9),true,(152093/1000000)⟩⟩, .regular ⟨.polynomial 6,[10, 86, 9, 96, 33],⟨areaIndex (0,3,9),true,(208271/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[98, 87, 97, 6, 34],⟨areaIndex (3,5,9),true,(227359/1000000)⟩⟩, .regular ⟨.polynomial 9,[14, 85, 4, 95, 28],⟨areaIndex (0,4,8),true,(138229/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(138229/1000000)⟩, ⟨areaIndex (3,5,9),true,(227359/1000000)⟩, ⟨areaIndex (0,3,9),true,(208271/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(152093/1000000)⟩, ⟨areaIndex (0,2,7),true,(21437/200000)⟩, ⟨areaIndex (0,4,7),true,(148707/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(321103/1000000)⟩, ⟨areaIndex (3,4,7),true,(283801/1000000)⟩, ⟨areaIndex (3,4,5),true,(166067/500000)⟩,
   ⟨areaIndex (2,5,9),true,(83529/250000)⟩, ⟨areaIndex (2,5,8),true,(10791/31250)⟩, ⟨areaIndex (0,4,9),true,(357367/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[14, 89, 3, 8, 72],⟨areaIndex (2,3,4),true,(69697/500000)⟩⟩, .regular ⟨.polynomial 46,[15, 90, 4, 9, 37],⟨areaIndex (4,5,9),true,(384863/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 88, 98, 33, 31],⟨areaIndex (4,5,8),true,(150879/1000000)⟩⟩, .regular ⟨.polynomial 47,[114, 36, 111, 11, 25],⟨areaIndex (0,3,5),true,(46583/500000)⟩⟩,
   .regular ⟨.polynomial 48,[115, 52, 112, 2, 26],⟨areaIndex (0,5,9),true,(98211/1000000)⟩⟩, .regular ⟨.polynomial 49,[9, 11, 109, 48, 31],⟨areaIndex (2,7,9),true,(144869/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[2, 102, 94, 21, 113, 5, 82],⟨areaIndex (0,3,8),true,(49241/500000)⟩⟩, .regular ⟨.polynomial 13,[115, 10, 111, 21, 2, 50, 87],⟨areaIndex (5,7,9),true,(127499/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[20, 103, 15, 125, 120, 22, 45],⟨areaIndex (0,4,7),true,(88011/500000)⟩⟩, .regular ⟨.polynomial 16,[52, 97, 95, 109, 105, 42, 82],⟨areaIndex (2,7,8),true,(138967/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[24, 31, 19, 100, 13, 98, 82],⟨areaIndex (2,3,8),true,(17059/125000)⟩⟩, .regular ⟨.polynomial 51,[12, 107, 20, 101, 110, 8, 48],⟨areaIndex (4,8,9),true,(3767/40000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(3767/40000)⟩, ⟨areaIndex (2,3,8),true,(17059/125000)⟩, ⟨areaIndex (2,7,8),true,(138967/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(88011/500000)⟩, ⟨areaIndex (5,7,9),true,(127499/1000000)⟩, ⟨areaIndex (0,3,8),true,(49241/500000)⟩,
   ⟨areaIndex (2,7,9),true,(144869/1000000)⟩, ⟨areaIndex (0,5,9),true,(98211/1000000)⟩, ⟨areaIndex (0,3,5),true,(46583/500000)⟩,
   ⟨areaIndex (4,5,8),true,(150879/1000000)⟩, ⟨areaIndex (4,5,9),true,(384863/1000000)⟩, ⟨areaIndex (2,3,4),true,(69697/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 21,[101, 22, 15, 100, 111, 9, 48],⟨areaIndex (5,8,9),true,(197027/1000000)⟩⟩, .regular ⟨.polynomial 24,[17, 31, 3],⟨areaIndex (0,2,8),true,(346747/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[18, 118, 8],⟨areaIndex (0,2,9),true,(172527/500000)⟩⟩, .regular ⟨.polynomial 25,[19, 94, 119],⟨areaIndex (2,7,9),false,(98763/200000)⟩⟩,
   .regular ⟨.polynomial 28,[112, 6, 102],⟨areaIndex (2,4,7),true,(324967/1000000)⟩⟩, .regular ⟨.polynomial 29,[112, 7, 47],⟨areaIndex (2,5,8),true,(355267/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[113, 12, 10],⟨areaIndex (2,5,9),true,(45671/125000)⟩⟩, .regular ⟨.polynomial 31,[109, 107, 16],⟨areaIndex (3,4,5),true,(336879/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[17, 8, 7],⟨areaIndex (4,5,9),true,(442081/1000000)⟩⟩, .regular ⟨.polynomial 52,[107, 9, 37],⟨areaIndex (4,7,9),true,(161139/500000)⟩⟩,
   .support 53 ⟨areaIndex (2,4,7), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [5, 50] ⟨areaIndex (2,3,7),true,(45441/250000)⟩, .regular ⟨.polynomial 34,[3],⟨areaIndex (2,3,5),false,(663121/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(663121/1000000)⟩, ⟨areaIndex (2,3,7),true,(45441/250000)⟩, ⟨areaIndex (4,7,9),true,(161139/500000)⟩,
   ⟨areaIndex (4,5,9),true,(442081/1000000)⟩, ⟨areaIndex (3,4,5),true,(336879/1000000)⟩, ⟨areaIndex (2,5,9),true,(45671/125000)⟩,
   ⟨areaIndex (2,5,8),true,(355267/1000000)⟩, ⟨areaIndex (2,4,7),true,(324967/1000000)⟩, ⟨areaIndex (2,7,9),false,(98763/200000)⟩,
   ⟨areaIndex (0,2,9),true,(172527/500000)⟩, ⟨areaIndex (0,2,8),true,(346747/1000000)⟩, ⟨areaIndex (5,8,9),true,(197027/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 35,[23],⟨areaIndex (2,4,5),false,(430303/500000)⟩⟩, .regular ⟨.polynomial 35,[39],⟨areaIndex (2,3,4),false,(5537/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,9, false⟩,[106, 9, 17, 30, 11, 29],⟨areaIndex (2,7,9),true,(14577/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[107, 123, 27, 13, 29, 126, 116],⟨areaIndex (3,8,9),true,(105167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[107, 1, 132, 32, 24, 128, 29],⟨areaIndex (3,5,7),true,(78573/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[108, 2, 133, 33, 22, 18, 1],⟨areaIndex (3,7,8),true,(20921/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[109, 3, 134, 34, 141, 44, 9],⟨areaIndex (4,5,7),true,(231357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[110, 4, 135, 35, 138, 13, 18],⟨areaIndex (5,7,8),true,(144211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[8, 3, 127, 9, 31, 7],⟨areaIndex (2,4,7),false,(103283/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[9, 4, 128, 10, 7, 106],⟨areaIndex (3,4,7),false,(214669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,9, false⟩,[10, 5, 129, 11, 109, 123, 106],⟨areaIndex (4,7,9),false,(157717/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[10, 4, 130, 18, 50, 152],⟨areaIndex (0,2,7),true,(110809/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(110809/1000000)⟩, ⟨areaIndex (4,7,9),false,(157717/250000)⟩, ⟨areaIndex (3,4,7),false,(214669/500000)⟩,
   ⟨areaIndex (2,4,7),false,(103283/200000)⟩, ⟨areaIndex (5,7,8),true,(144211/1000000)⟩, ⟨areaIndex (4,5,7),true,(231357/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(20921/200000)⟩, ⟨areaIndex (3,5,7),true,(78573/500000)⟩, ⟨areaIndex (3,8,9),true,(105167/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(14577/100000)⟩, ⟨areaIndex (2,3,4),false,(5537/20000)⟩, ⟨areaIndex (2,4,5),false,(430303/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[11, 5, 131, 19, 116, 147],⟨areaIndex (0,4,7),false,(104511/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[12, 6, 132, 20, 40, 18],⟨areaIndex (2,7,9),true,(154399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[13, 7, 133, 21, 137, 127, 39],⟨areaIndex (3,7,9),true,(71867/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[14, 8, 134, 22, 14],⟨areaIndex (4,5,7),false,(442639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[15, 37, 22, 136, 139, 129, 41],⟨areaIndex (3,8,9),true,(107519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[8, 127, 31, 137, 56, 32],⟨areaIndex (0,4,8),true,(1973/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,2,9, true⟩,[9, 128, 32, 138, 117, 26],⟨areaIndex (2,8,9),false,(406859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[10, 129, 33, 139, 57, 12],⟨areaIndex (4,5,8),true,(85947/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[117, 0, 132, 134, 5, 22, 36],⟨areaIndex (7,8,9),true,(40823/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[117, 32, 33, 1, 36, 153, 149],⟨areaIndex (0,7,8),true,(112361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[11, 1, 34, 132, 157, 154, 41],⟨areaIndex (0,5,8),true,(11721/125000)⟩⟩, .support 54 ⟨areaIndex (2,5,9), areaIndex (2,3,9), areaIndex (2,3,5), (110889/40000)⟩ [23, 124] ⟨areaIndex (2,5,9),false,(154241/200000)⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(154241/200000)⟩, ⟨areaIndex (0,5,8),true,(11721/125000)⟩, ⟨areaIndex (0,7,8),true,(112361/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(40823/250000)⟩, ⟨areaIndex (4,5,8),true,(85947/500000)⟩, ⟨areaIndex (2,8,9),false,(406859/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(1973/12500)⟩, ⟨areaIndex (3,8,9),true,(107519/1000000)⟩, ⟨areaIndex (4,5,7),false,(442639/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(71867/500000)⟩, ⟨areaIndex (2,7,9),true,(154399/1000000)⟩, ⟨areaIndex (0,4,7),false,(104511/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 36,[2, 134],⟨areaIndex (0,2,4),true,(712211/1000000)⟩⟩, .regular ⟨.polynomial 37,[135, 17],⟨areaIndex (2,4,5),true,(744061/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[14, 162, 27],⟨areaIndex (0,2,3),true,(385573/1000000)⟩⟩, .regular ⟨.polynomial 39,[44, 9, 141],⟨areaIndex (0,3,4),true,(174661/500000)⟩⟩,
   .regular ⟨.polynomial 55,[29, 147, 23],⟨areaIndex (2,3,5),true,(43191/100000)⟩⟩, .regular ⟨.polynomial 41,[148, 43, 21],⟨areaIndex (2,5,8),true,(188089/500000)⟩⟩,
   .regular ⟨.polynomial 42,[149, 16, 46],⟨areaIndex (2,5,9),true,(187449/500000)⟩⟩, .regular ⟨.polynomial 1,[145, 143, 11],⟨areaIndex (3,4,5),true,(178947/500000)⟩⟩,
   .regular ⟨.polynomial 43,[146, 26, 142],⟨areaIndex (3,4,7),true,(58121/200000)⟩⟩, .regular ⟨.polynomial 44,[143, 45, 12],⟨areaIndex (4,7,9),true,(350467/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[9, 153, 175, 41, 33],⟨areaIndex (0,2,7),true,(1401/12500)⟩⟩, .regular ⟨.polynomial 45,[58, 4, 158, 9, 35],⟨areaIndex (2,4,9),true,(91579/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(91579/500000)⟩, ⟨areaIndex (0,2,7),true,(1401/12500)⟩, ⟨areaIndex (4,7,9),true,(350467/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(58121/200000)⟩, ⟨areaIndex (3,4,5),true,(178947/500000)⟩, ⟨areaIndex (2,5,9),true,(187449/500000)⟩,
   ⟨areaIndex (2,5,8),true,(188089/500000)⟩, ⟨areaIndex (2,3,5),true,(43191/100000)⟩, ⟨areaIndex (0,3,4),true,(174661/500000)⟩,
   ⟨areaIndex (0,2,3),true,(385573/1000000)⟩, ⟨areaIndex (2,4,5),true,(744061/1000000)⟩, ⟨areaIndex (0,2,4),true,(712211/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 6,[9, 149, 8, 159, 34],⟨areaIndex (0,3,9),true,(246867/1000000)⟩⟩, .regular ⟨.polynomial 7,[8, 150, 160, 5, 35],⟨areaIndex (3,5,9),true,(8291/31250)⟩⟩,
   .regular ⟨.polynomial 9,[13, 148, 53, 158, 29],⟨areaIndex (0,4,8),true,(159959/1000000)⟩⟩, .regular ⟨.polynomial 46,[13, 152, 3, 7, 135],⟨areaIndex (2,3,4),true,(159493/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[14, 153, 4, 8, 38],⟨areaIndex (4,5,9),true,(486721/1000000)⟩⟩, .regular ⟨.polynomial 10,[15, 151, 161, 34, 32],⟨areaIndex (4,5,8),true,(8783/50000)⟩⟩,
   .regular ⟨.polynomial 47,[177, 37, 174, 10, 26],⟨areaIndex (0,3,5),true,(108211/1000000)⟩⟩, .regular ⟨.polynomial 48,[178, 59, 175, 2, 27],⟨areaIndex (0,5,9),true,(129049/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[176, 10, 172, 37, 31],⟨areaIndex (5,7,9),true,(25887/200000)⟩⟩, .regular ⟨.polynomial 57,[52, 0, 164, 11, 29],⟨areaIndex (2,7,9),true,(8433/50000)⟩⟩,
   .regular ⟨.polynomial 58,[17, 174, 8, 11, 169, 178, 22],⟨areaIndex (0,3,7),true,(101857/1000000)⟩⟩, .regular ⟨.polynomial 12,[4, 167, 159, 22, 24, 7, 46],⟨areaIndex (0,3,8),true,(21207/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(21207/200000)⟩, ⟨areaIndex (0,3,7),true,(101857/1000000)⟩, ⟨areaIndex (2,7,9),true,(8433/50000)⟩,
   ⟨areaIndex (5,7,9),true,(25887/200000)⟩, ⟨areaIndex (0,5,9),true,(129049/1000000)⟩, ⟨areaIndex (0,3,5),true,(108211/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(8783/50000)⟩, ⟨areaIndex (4,5,9),true,(486721/1000000)⟩, ⟨areaIndex (2,3,4),true,(159493/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(159959/1000000)⟩, ⟨areaIndex (3,5,9),true,(8291/31250)⟩, ⟨areaIndex (0,3,9),true,(246867/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 13,[180, 12, 176, 22, 4, 55, 152],⟨areaIndex (5,7,9),true,(145469/1000000)⟩⟩, .regular ⟨.polynomial 50,[21, 168, 16, 190, 2, 23, 49],⟨areaIndex (0,4,7),true,(51009/250000)⟩⟩,
   .regular ⟨.polynomial 59,[18, 4, 12, 57, 163, 169, 146],⟨areaIndex (2,3,7),true,(91867/500000)⟩⟩, .regular ⟨.polynomial 18,[25, 34, 20, 165, 15, 163, 147],⟨areaIndex (2,3,8),true,(156121/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[14, 172, 21, 166, 175, 10, 52],⟨areaIndex (4,8,9),true,(57211/500000)⟩⟩, .regular ⟨.polynomial 21,[166, 23, 17, 165, 176, 11, 51],⟨areaIndex (5,8,9),true,(246901/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[61, 0, 164, 23, 174, 5, 150],⟨areaIndex (2,7,8),true,(152249/1000000)⟩⟩, .regular ⟨.polynomial 24,[20, 33, 0],⟨areaIndex (0,2,8),true,(37669/100000)⟩⟩,
   .regular ⟨.polynomial 61,[5, 175, 51],⟨areaIndex (2,3,5),true,(10847/25000)⟩⟩, .regular ⟨.polynomial 27,[56, 177, 15],⟨areaIndex (2,5,8),false,(295973/500000)⟩⟩,
   .regular ⟨.polynomial 28,[178, 3, 168],⟨areaIndex (2,4,7),true,(338249/1000000)⟩⟩, .regular ⟨.polynomial 29,[178, 4, 51],⟨areaIndex (2,5,8),true,(19473/50000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(19473/50000)⟩, ⟨areaIndex (2,4,7),true,(338249/1000000)⟩, ⟨areaIndex (2,5,8),false,(295973/500000)⟩,
   ⟨areaIndex (2,3,5),true,(10847/25000)⟩, ⟨areaIndex (0,2,8),true,(37669/100000)⟩, ⟨areaIndex (2,7,8),true,(152249/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(246901/1000000)⟩, ⟨areaIndex (4,8,9),true,(57211/500000)⟩, ⟨areaIndex (2,3,8),true,(156121/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(91867/500000)⟩, ⟨areaIndex (0,4,7),true,(51009/250000)⟩, ⟨areaIndex (5,7,9),true,(145469/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 30,[179, 14, 11],⟨areaIndex (2,5,9),true,(407129/1000000)⟩⟩, .regular ⟨.polynomial 62,[3, 42, 7],⟨areaIndex (2,5,9),false,(23497/31250)⟩⟩,
   .regular ⟨.polynomial 31,[176, 174, 20],⟨areaIndex (3,4,5),true,(18083/50000)⟩⟩, .regular ⟨.polynomial 32,[21, 10, 9],⟨areaIndex (4,5,9),true,(536983/1000000)⟩⟩,
   .support 53 ⟨areaIndex (2,4,7), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [5, 54] ⟨areaIndex (2,3,7),true,(19629/100000)⟩, .regular ⟨.polynomial 34,[2],⟨areaIndex (2,3,5),false,(31917/50000)⟩⟩,
   .regular ⟨.polynomial 35,[26],⟨areaIndex (2,4,5),false,(840507/1000000)⟩⟩, .regular ⟨.polynomial 35,[41],⟨areaIndex (2,3,4),false,(255939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[172, 188, 29, 12, 31, 191, 181],⟨areaIndex (3,8,9),true,(109241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[172, 23, 197, 34, 26, 12, 31],⟨areaIndex (3,5,7),true,(22153/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[173, 24, 198, 35, 22, 18, 1],⟨areaIndex (3,7,8),true,(7079/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[174, 25, 199, 36, 48, 11, 17],⟨areaIndex (5,7,8),true,(158123/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(158123/1000000)⟩, ⟨areaIndex (3,7,8),true,(7079/62500)⟩, ⟨areaIndex (3,5,7),true,(22153/125000)⟩,
   ⟨areaIndex (3,8,9),true,(109241/1000000)⟩, ⟨areaIndex (2,3,4),false,(255939/1000000)⟩, ⟨areaIndex (2,4,5),false,(840507/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(31917/50000)⟩, ⟨areaIndex (2,3,7),true,(19629/100000)⟩, ⟨areaIndex (4,5,9),true,(536983/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(18083/50000)⟩, ⟨areaIndex (2,5,9),false,(23497/31250)⟩, ⟨areaIndex (2,5,9),true,(407129/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[6, 2, 191, 7, 32, 5],⟨areaIndex (2,4,7),false,(92293/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[7, 3, 192, 8, 47, 10],⟨areaIndex (4,5,7),true,(51853/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[7, 0, 193, 15, 49, 215],⟨areaIndex (0,2,7),true,(11623/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[8, 1, 194, 16, 179, 210],⟨areaIndex (0,4,7),false,(391579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[9, 2, 195, 17, 40, 15],⟨areaIndex (2,7,9),true,(46027/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 3, 196, 18, 11, 14],⟨areaIndex (3,5,7),false,(270803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[11, 4, 197, 19, 11],⟨areaIndex (4,5,7),false,(204629/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[12, 5, 198, 20, 17, 15],⟨areaIndex (5,7,9),false,(3067/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[7, 190, 25, 200, 55, 30],⟨areaIndex (0,4,8),true,(184653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[8, 191, 26, 201, 55, 7],⟨areaIndex (4,5,8),true,(101101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,5,9, true⟩,[9, 192, 27, 202, 21, 178, 33],⟨areaIndex (5,8,9),false,(392959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[179, 29, 30, 1, 33, 215, 211],⟨areaIndex (0,7,8),true,(125449/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(125449/1000000)⟩, ⟨areaIndex (5,8,9),false,(392959/1000000)⟩, ⟨areaIndex (4,5,8),true,(101101/500000)⟩,
   ⟨areaIndex (0,4,8),true,(184653/1000000)⟩, ⟨areaIndex (5,7,9),false,(3067/10000)⟩, ⟨areaIndex (4,5,7),false,(204629/500000)⟩,
   ⟨areaIndex (3,5,7),false,(270803/1000000)⟩, ⟨areaIndex (2,7,9),true,(46027/250000)⟩, ⟨areaIndex (0,4,7),false,(391579/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(11623/100000)⟩, ⟨areaIndex (4,5,7),true,(51853/200000)⟩, ⟨areaIndex (2,4,7),false,(92293/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 36,[0, 194],⟨areaIndex (0,2,4),true,(725299/1000000)⟩⟩, .regular ⟨.polynomial 37,[195, 13],⟨areaIndex (2,4,5),true,(757973/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 39, 21],⟨areaIndex (0,2,3),true,(414377/1000000)⟩⟩, .regular ⟨.polynomial 63,[12, 215, 10],⟨areaIndex (0,2,9),true,(196669/500000)⟩⟩,
   .regular ⟨.polynomial 39,[40, 7, 202],⟨areaIndex (0,3,4),true,(47961/125000)⟩⟩, .regular ⟨.polynomial 55,[24, 208, 19],⟨areaIndex (2,3,5),true,(233257/500000)⟩⟩,
   .regular ⟨.polynomial 41,[209, 35, 18],⟨areaIndex (2,5,8),true,(100843/250000)⟩⟩, .regular ⟨.polynomial 42,[210, 14, 42],⟨areaIndex (2,5,9),true,(422577/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[206, 204, 10],⟨areaIndex (3,4,5),true,(194101/500000)⟩⟩, .regular ⟨.polynomial 43,[207, 22, 203],⟨areaIndex (3,4,7),true,(4676/15625)⟩⟩,
   .regular ⟨.polynomial 5,[54, 213, 4, 35, 27],⟨areaIndex (2,3,7),true,(51347/250000)⟩⟩, .regular ⟨.polynomial 45,[55, 3, 218, 9, 29],⟨areaIndex (2,4,9),true,(54003/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(54003/250000)⟩, ⟨areaIndex (2,3,7),true,(51347/250000)⟩, ⟨areaIndex (3,4,7),true,(4676/15625)⟩,
   ⟨areaIndex (3,4,5),true,(194101/500000)⟩, ⟨areaIndex (2,5,9),true,(422577/1000000)⟩, ⟨areaIndex (2,5,8),true,(100843/250000)⟩,
   ⟨areaIndex (2,3,5),true,(233257/500000)⟩, ⟨areaIndex (0,3,4),true,(47961/125000)⟩, ⟨areaIndex (0,2,9),true,(196669/500000)⟩,
   ⟨areaIndex (0,2,3),true,(414377/1000000)⟩, ⟨areaIndex (2,4,5),true,(757973/1000000)⟩, ⟨areaIndex (0,2,4),true,(725299/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 6,[9, 209, 7, 219, 28],⟨areaIndex (0,3,9),true,(289991/1000000)⟩⟩, .regular ⟨.polynomial 7,[7, 210, 220, 4, 29],⟨areaIndex (3,5,9),true,(19411/62500)⟩⟩,
   .regular ⟨.polynomial 64,[3, 211, 221, 4, 30],⟨areaIndex (3,7,9),true,(91687/500000)⟩⟩, .regular ⟨.polynomial 46,[13, 212, 3, 6, 195],⟨areaIndex (2,3,4),true,(182691/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[32, 196, 14, 213, 7],⟨areaIndex (2,4,9),false,(5866/15625)⟩⟩, .regular ⟨.polynomial 65,[1, 211, 221, 7, 28],⟨areaIndex (3,4,8),true,(97129/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 212, 222, 28, 29],⟨areaIndex (4,5,8),true,(102503/500000)⟩⟩, .regular ⟨.polynomial 47,[238, 33, 235, 10, 24],⟨areaIndex (0,3,5),true,(128487/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[0, 55, 236, 6, 26],⟨areaIndex (0,5,9),true,(175679/1000000)⟩⟩, .regular ⟨.polynomial 67,[19, 7, 13, 12, 39],⟨areaIndex (4,5,9),true,(625769/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[56, 225, 238, 47, 27],⟨areaIndex (0,2,7),true,(123229/1000000)⟩⟩, .regular ⟨.polynomial 69,[239, 8, 235, 37, 27],⟨areaIndex (0,3,7),true,(109343/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(109343/1000000)⟩, ⟨areaIndex (0,2,7),true,(123229/1000000)⟩, ⟨areaIndex (4,5,9),true,(625769/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(175679/1000000)⟩, ⟨areaIndex (0,3,5),true,(128487/1000000)⟩, ⟨areaIndex (4,5,8),true,(102503/500000)⟩,
   ⟨areaIndex (3,4,8),true,(97129/1000000)⟩, ⟨areaIndex (2,4,9),false,(5866/15625)⟩, ⟨areaIndex (2,3,4),true,(182691/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(91687/500000)⟩, ⟨areaIndex (3,5,9),true,(19411/62500)⟩, ⟨areaIndex (0,3,9),true,(289991/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 70,[8, 240, 15, 1, 22, 0, 42],⟨areaIndex (0,4,7),true,(7231/31250)⟩⟩, .regular ⟨.polynomial 71,[9, 237, 222, 2, 232, 0, 8],⟨areaIndex (0,3,7),true,(66551/500000)⟩⟩,
   .regular ⟨.polynomial 72,[24, 238, 4, 3, 14, 242, 34],⟨areaIndex (2,5,9),true,(428249/1000000)⟩⟩, .regular ⟨.polynomial 73,[11, 6, 18, 23, 25, 14, 45],⟨areaIndex (0,4,9),true,(633823/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[26, 240, 231, 0, 53, 7, 215],⟨areaIndex (4,5,7),true,(68033/250000)⟩⟩, .regular ⟨.polynomial 74,[27, 241, 232, 1, 54, 8, 34],⟨areaIndex (0,2,9),true,(461469/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[246, 18, 242, 28, 9, 55, 218],⟨areaIndex (5,7,9),true,(170253/1000000)⟩⟩, .regular ⟨.polynomial 50,[26, 234, 21, 256, 5, 29, 49],⟨areaIndex (0,4,7),true,(128773/500000)⟩⟩,
   .regular ⟨.polynomial 75,[31, 18, 20, 12, 2, 23, 50],⟨areaIndex (0,4,9),true,(677003/1000000)⟩⟩, .regular ⟨.polynomial 76,[17, 2, 230, 236, 240, 4, 39],⟨areaIndex (2,4,9),true,(60063/250000)⟩⟩,
   .regular ⟨.polynomial 21,[231, 27, 0, 230, 241, 15, 35],⟨areaIndex (2,3,4),true,(200841/1000000)⟩⟩, .regular ⟨.polynomial 21,[232, 28, 1, 231, 242, 16, 51],⟨areaIndex (5,8,9),true,(77091/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(77091/250000)⟩, ⟨areaIndex (2,3,4),true,(200841/1000000)⟩, ⟨areaIndex (2,4,9),true,(60063/250000)⟩,
   ⟨areaIndex (0,4,9),true,(677003/1000000)⟩, ⟨areaIndex (0,4,7),true,(128773/500000)⟩, ⟨areaIndex (5,7,9),true,(170253/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(461469/1000000)⟩, ⟨areaIndex (4,5,7),true,(68033/250000)⟩, ⟨areaIndex (0,4,9),true,(633823/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(428249/1000000)⟩, ⟨areaIndex (0,3,7),true,(66551/500000)⟩, ⟨areaIndex (0,4,7),true,(7231/31250)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 21,[52, 37, 233, 29, 2, 232, 17],⟨areaIndex (2,3,9),false,(49653/250000)⟩⟩, .regular ⟨.polynomial 60,[62, 1, 231, 10, 241, 6, 217],⟨areaIndex (2,7,8),true,(189339/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[8, 25, 1],⟨areaIndex (0,2,3),true,(34553/62500)⟩⟩, .regular ⟨.polynomial 78,[227, 6, 22],⟨areaIndex (0,2,9),false,(579483/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[228, 10, 7],⟨areaIndex (2,4,9),true,(25741/100000)⟩⟩, .regular ⟨.polynomial 79,[4, 14, 27],⟨areaIndex (2,3,5),true,(540213/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[246, 4, 236],⟨areaIndex (2,4,7),true,(375339/1000000)⟩⟩, .regular ⟨.polynomial 31,[25, 239, 24],⟨areaIndex (3,4,5),true,(79027/200000)⟩⟩,
   .regular ⟨.polynomial 34,[0],⟨areaIndex (2,3,5),false,(120973/200000)⟩⟩, .regular ⟨.polynomial 35,[10],⟨areaIndex (2,4,5),false,(799159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[234, 3, 14, 23, 7, 11],⟨areaIndex (2,3,7),true,(263607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,9, false⟩,[235, 4, 15, 24, 17, 6],⟨areaIndex (2,7,9),true,(232591/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(232591/1000000)⟩, ⟨areaIndex (2,3,7),true,(263607/1000000)⟩, ⟨areaIndex (2,4,5),false,(799159/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(120973/200000)⟩, ⟨areaIndex (3,4,5),true,(79027/200000)⟩, ⟨areaIndex (2,4,7),true,(375339/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(540213/1000000)⟩, ⟨areaIndex (2,4,9),true,(25741/100000)⟩, ⟨areaIndex (0,2,9),false,(579483/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(34553/62500)⟩, ⟨areaIndex (2,7,8),true,(189339/1000000)⟩, ⟨areaIndex (2,3,9),false,(49653/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[8, 0, 260, 25, 28, 6, 34],⟨areaIndex (3,5,7),true,(46657/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[4, 0, 252, 2, 14, 3],⟨areaIndex (2,4,7),false,(168593/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(168593/500000)⟩, ⟨areaIndex (3,5,7),true,(46657/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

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
  exact false_of_endpoints (l := 7) (u := 0)
    (index := areaIndex (2,4,7)) (low := (375339/1000000))
    (high := (168593/500000)) hb20
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpppmpStage0
