module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmmpppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmpppmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((393447/1000000),(168467/200000)), ((6133/40000),(589857/1000000)), ((278231/500000),(440319/500000)), ((575731/1000000),(907/1000)), ((278231/500000),(440319/500000)), ((575731/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((134563/500000),(393819/500000)), ((127867/1000000),(298497/500000)), ((6133/40000),(147863/250000)), ((21533/62500),(787583/1000000)), ((721461/1000000),(1)), ((63931/500000),(8392/15625))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,7) false,
   Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(5800055177/7812500000)⟩, ⟨areaIndex (2,4,9),false,(221769/500000)⟩, ⟨areaIndex (2,4,5),false,(440319/500000)⟩,
   ⟨areaIndex (2,3,5),false,(474124517/500000000)⟩, ⟨areaIndex (2,3,4),false,(221769/500000)⟩, ⟨areaIndex (1,5,9),false,(580640011/625000000)⟩,
   ⟨areaIndex (1,3,5),false,(39429631/40000000)⟩, ⟨areaIndex (0,2,9),false,(336238321943/500000000000)⟩, ⟨areaIndex (0,2,4),false,(440319/500000)⟩,
   ⟨areaIndex (0,2,3),false,(89928145627/100000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(2012444823/7812500000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(59681/500000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (5800055177/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (221769/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (440319/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (474124517/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (221769/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (580640011/625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (39429631/40000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (336238321943/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (440319/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (89928145627/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (2012444823/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (59681/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,5,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,5,7,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,7,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨7,2,5,8,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 7 2 3 5 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 4 0 3 5 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 8 1 5 7 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 5 7 0 2 4 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 5 9 1 2 3 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,3,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (2,4,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (2,5,8,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (3,5,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (5,7,8,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (2,5,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,7,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29]

theorem clauses_hold (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 24, 22],⟨areaIndex (4,5,7),false,(347319/500000)⟩⟩, .regular ⟨.polynomial 1,[1, 19, 13],⟨areaIndex (2,5,7),false,(46301/125000)⟩⟩,
   .regular ⟨.polynomial 1,[2, 24, 20],⟨areaIndex (5,7,9),false,(69551/125000)⟩⟩, .regular ⟨.polynomial 2,[3, 20, 14],⟨areaIndex (2,5,8),false,(46301/125000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 25, 15],⟨areaIndex (2,8,9),false,(69551/125000)⟩⟩, .regular ⟨.polynomial 3,[49, 31, 48, 36, 12],⟨areaIndex (1,2,3),true,(108837/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[50, 26, 47, 37, 13],⟨areaIndex (1,2,5),true,(108837/1000000)⟩⟩, .regular ⟨.polynomial 5,[28, 25, 27, 26, 2],⟨areaIndex (2,5,7),true,(131541/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[51, 38, 47, 2, 18],⟨areaIndex (2,3,7),true,(10779/100000)⟩⟩, .regular ⟨.polynomial 7,[36, 24, 35, 25, 13],⟨areaIndex (3,5,9),true,(20627/125000)⟩⟩,
   .regular ⟨.polynomial 8,[47, 33, 46, 35, 18],⟨areaIndex (4,5,8),true,(102753/1000000)⟩⟩, .regular ⟨.polynomial 9,[4, 23, 40, 3, 11],⟨areaIndex (1,5,7),true,(32773/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(32773/200000)⟩, ⟨areaIndex (4,5,8),true,(102753/1000000)⟩, ⟨areaIndex (3,5,9),true,(20627/125000)⟩,
   ⟨areaIndex (2,3,7),true,(10779/100000)⟩, ⟨areaIndex (2,5,7),true,(131541/1000000)⟩, ⟨areaIndex (1,2,5),true,(108837/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(108837/1000000)⟩, ⟨areaIndex (2,8,9),false,(69551/125000)⟩, ⟨areaIndex (2,5,8),false,(46301/125000)⟩,
   ⟨areaIndex (5,7,9),false,(69551/125000)⟩, ⟨areaIndex (2,5,7),false,(46301/125000)⟩, ⟨areaIndex (4,5,7),false,(347319/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[39, 24, 4, 2, 12],⟨areaIndex (3,5,7),true,(145023/500000)⟩⟩, .regular ⟨.polynomial 11,[38, 26, 5, 2, 12],⟨areaIndex (2,5,8),true,(28093/250000)⟩⟩,
   .regular ⟨.polynomial 12,[39, 25, 0, 28, 14],⟨areaIndex (4,5,8),true,(5037/40000)⟩⟩, .regular ⟨.polynomial 13,[7, 26, 35, 28, 12],⟨areaIndex (2,5,8),true,(137983/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 29, 35, 3, 14],⟨areaIndex (3,7,8),true,(49943/500000)⟩⟩, .regular ⟨.polynomial 15,[36, 29, 35, 30, 15],⟨areaIndex (7,8,9),true,(93399/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[41, 31, 37, 3, 14],⟨areaIndex (4,7,8),true,(50833/500000)⟩⟩, .regular ⟨.polynomial 17,[45, 33, 39, 34, 20],⟨areaIndex (3,5,9),true,(199527/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[0, 53, 40, 50, 46, 8, 23],⟨areaIndex (1,7,9),true,(12963/125000)⟩⟩, .regular ⟨.polynomial 19,[61, 44, 55, 49, 59, 46, 29],⟨areaIndex (3,5,8),true,(115359/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[34, 54, 1, 6, 51, 41, 17],⟨areaIndex (1,5,7),true,(47087/250000)⟩⟩, .regular ⟨.polynomial 21,[65, 36, 46, 58, 59, 15, 22],⟨areaIndex (0,2,8),true,(73939/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(73939/500000)⟩, ⟨areaIndex (1,5,7),true,(47087/250000)⟩, ⟨areaIndex (3,5,8),true,(115359/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(12963/125000)⟩, ⟨areaIndex (3,5,9),true,(199527/1000000)⟩, ⟨areaIndex (4,7,8),true,(50833/500000)⟩,
   ⟨areaIndex (7,8,9),true,(93399/1000000)⟩, ⟨areaIndex (3,7,8),true,(49943/500000)⟩, ⟨areaIndex (2,5,8),true,(137983/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(5037/40000)⟩, ⟨areaIndex (2,5,8),true,(28093/250000)⟩, ⟨areaIndex (3,5,7),true,(145023/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[18, 36, 54, 44, 57, 4, 29],⟨areaIndex (2,3,7),true,(122131/1000000)⟩⟩, .regular ⟨.polynomial 23,[0, 44, 8],⟨areaIndex (2,3,8),true,(315017/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[50, 45, 7],⟨areaIndex (2,4,8),true,(143833/500000)⟩⟩, .regular ⟨.polynomial 25,[11, 27, 38],⟨areaIndex (2,8,9),false,(20457/40000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 11, 41],⟨areaIndex (3,5,7),true,(61649/200000)⟩⟩, .regular ⟨.polynomial 27,[42, 40, 11],⟨areaIndex (5,7,9),true,(279399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[39, 4, 68, 6, 67, 55, 46],⟨areaIndex (4,5,8),true,(9697/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[37, 2, 8, 61, 62, 57, 51],⟨areaIndex (2,7,9),true,(149701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[34, 1, 16, 5, 34],⟨areaIndex (2,4,8),false,(587503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[0, 14, 52, 57, 58, 17],⟨areaIndex (2,5,7),true,(1317/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[34, 4, 2, 0, 34],⟨areaIndex (2,5,7),false,(78327/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,5,9, false⟩,[35, 5, 3, 1, 35],⟨areaIndex (5,7,9),false,(461007/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(461007/1000000)⟩, ⟨areaIndex (2,5,7),false,(78327/250000)⟩, ⟨areaIndex (2,5,7),true,(1317/10000)⟩,
   ⟨areaIndex (2,4,8),false,(587503/1000000)⟩, ⟨areaIndex (2,7,9),true,(149701/1000000)⟩, ⟨areaIndex (4,5,8),true,(9697/62500)⟩,
   ⟨areaIndex (5,7,9),true,(279399/1000000)⟩, ⟨areaIndex (3,5,7),true,(61649/200000)⟩, ⟨areaIndex (2,8,9),false,(20457/40000)⟩,
   ⟨areaIndex (2,4,8),true,(143833/500000)⟩, ⟨areaIndex (2,3,8),true,(315017/1000000)⟩, ⟨areaIndex (2,3,7),true,(122131/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[8, 18, 4, 55, 20, 56],⟨areaIndex (2,5,7),true,(166589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[1, 19, 48, 50, 0, 57],⟨areaIndex (2,5,8),true,(21701/125000)⟩⟩,
   .regular ⟨.polynomial 1,[38, 1, 6],⟨areaIndex (5,7,9),false,(213059/500000)⟩⟩, .regular ⟨.polynomial 2,[39, 1, 50],⟨areaIndex (2,8,9),false,(2379/5000)⟩⟩,
   .regular ⟨.polynomial 5,[2, 8, 60, 59, 0],⟨areaIndex (2,5,7),true,(190271/1000000)⟩⟩, .regular ⟨.polynomial 13,[0, 52, 61, 54, 2],⟨areaIndex (2,5,8),true,(192991/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[61, 12, 10, 55, 7],⟨areaIndex (7,8,9),true,(12737/100000)⟩⟩, .regular ⟨.polynomial 28,[2, 43, 11],⟨areaIndex (5,7,9),false,(100609/250000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 44, 55],⟨areaIndex (2,8,9),false,(456417/1000000)⟩⟩, .regular ⟨.polynomial 27,[58, 56, 2],⟨areaIndex (5,7,9),true,(31337/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[46, 0, 14, 5, 46],⟨areaIndex (2,5,7),false,(279337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[2, 4, 15, 66, 5, 67],⟨areaIndex (2,5,7),true,(204709/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(204709/1000000)⟩, ⟨areaIndex (2,5,7),false,(279337/1000000)⟩, ⟨areaIndex (5,7,9),true,(31337/100000)⟩,
   ⟨areaIndex (2,8,9),false,(456417/1000000)⟩, ⟨areaIndex (5,7,9),false,(100609/250000)⟩, ⟨areaIndex (7,8,9),true,(12737/100000)⟩,
   ⟨areaIndex (2,5,8),true,(192991/1000000)⟩, ⟨areaIndex (2,5,7),true,(190271/1000000)⟩, ⟨areaIndex (2,8,9),false,(2379/5000)⟩,
   ⟨areaIndex (5,7,9),false,(213059/500000)⟩, ⟨areaIndex (2,5,8),true,(21701/125000)⟩, ⟨areaIndex (2,5,7),true,(166589/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[4, 5, 59, 61, 0, 68],⟨areaIndex (2,5,8),true,(41537/200000)⟩⟩, .regular ⟨.polynomial 1,[49, 1, 17],⟨areaIndex (5,7,9),false,(193999/500000)⟩⟩,
   .regular ⟨.polynomial 2,[50, 1, 61],⟨areaIndex (2,8,9),false,(441723/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 19, 71, 70, 0],⟨areaIndex (2,5,7),true,(216499/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[0, 63, 72, 65, 2],⟨areaIndex (2,5,8),true,(218239/1000000)⟩⟩, .regular ⟨.polynomial 15,[72, 7, 21, 66, 6],⟨areaIndex (7,8,9),true,(15417/100000)⟩⟩,
   .regular ⟨.polynomial 25,[1, 54, 65],⟨areaIndex (2,8,9),false,(431169/1000000)⟩⟩, .regular ⟨.polynomial 29,[74, 23, 1],⟨areaIndex (2,8,9),true,(396871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,5, false⟩,[56, 67, 0, 3, 56],⟨areaIndex (2,5,8),false,(252537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,8, false⟩,[2, 3, 25, 76, 0, 68],⟨areaIndex (5,7,8),false,(90327/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(90327/1000000)⟩, ⟨areaIndex (2,5,8),false,(252537/1000000)⟩, ⟨areaIndex (2,8,9),true,(396871/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(431169/1000000)⟩, ⟨areaIndex (7,8,9),true,(15417/100000)⟩, ⟨areaIndex (2,5,8),true,(218239/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(216499/1000000)⟩, ⟨areaIndex (2,8,9),false,(441723/1000000)⟩, ⟨areaIndex (5,7,9),false,(193999/500000)⟩,
   ⟨areaIndex (2,5,8),true,(41537/200000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  exact false_of_endpoints (l := 71) (u := 0)
    (index := areaIndex (5,7,8)) (low := (93/1000))
    (high := (90327/1000000)) hb5
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmpppmpStage0
