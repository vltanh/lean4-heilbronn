module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rpmmmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmmmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(73251/250000)), ((21139/200000),(35261/62500)), ((52887/125000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(5029/8000)), ((21469/50000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((170127/500000),(907/1000)), ((78403/250000),(875357/1000000)), ((1443/10000),(645551/1000000)), ((441581/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(72619/125000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) false, Bracket.fact (1,4,8) false, Bracket.fact (1,3,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (0,3,8) true, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(926484807/1600000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,4),false,(106407176803/125000000000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83510728909/200000000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(5272644737/12500000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,4),true,(82524059349/250000000000)⟩, ⟨areaIndex (0,2,3),true,(15321410737/62500000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (926484807/1600000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (106407176803/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83510728909/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (5272644737/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (82524059349/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (15321410737/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 0 4 2 3 5 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 3 5 0 2 4 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 3 5 0 4 7 8

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 3 5 1 2 4 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 3 5 1 4 7 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 4 8 0 3 5 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (0,3,5,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,3,7,8)

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,4,7,8)

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (1,2,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,4,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (2,3,4,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation19 : Relation := .fan (0,3,4) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (0,3,5) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (1,2,4) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨4,0,3,7,8⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 1 4 2 3 5 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,3,4,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (3,4,5,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (1,3,8) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨3,1,2,8,9⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (1,3,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 28, 13],⟨areaIndex (0,3,8),false,(662841/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 11, 8],⟨areaIndex (3,4,8),false,(196527/500000)⟩⟩,
   .regular ⟨.polynomial 2,[29, 25, 28, 27, 3],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 3,[36, 12, 34, 16, 2],⟨areaIndex (3,4,7),true,(5521/50000)⟩⟩,
   .regular ⟨.polynomial 4,[29, 18, 25, 24, 7],⟨areaIndex (3,4,8),true,(116627/1000000)⟩⟩, .regular ⟨.polynomial 5,[24, 33, 15, 39, 22, 35, 9],⟨areaIndex (2,5,8),true,(112481/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[40, 16, 20, 38, 34, 25, 6],⟨areaIndex (0,2,8),true,(164887/1000000)⟩⟩, .regular ⟨.polynomial 7,[36, 17, 13, 39, 35, 18, 7],⟨areaIndex (0,7,8),true,(20911/200000)⟩⟩,
   .regular ⟨.polynomial 8,[35, 18, 22, 32, 29, 27, 8],⟨areaIndex (1,2,8),true,(179617/1000000)⟩⟩, .regular ⟨.polynomial 9,[31, 19, 15, 33, 30, 20, 9],⟨areaIndex (1,7,8),true,(127491/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[42, 16, 21, 38, 41, 17, 8],⟨areaIndex (0,5,7),true,(110023/1000000)⟩⟩, .regular ⟨.polynomial 11,[42, 0, 22],⟨areaIndex (0,3,5),true,(296023/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(296023/1000000)⟩, ⟨areaIndex (0,5,7),true,(110023/1000000)⟩, ⟨areaIndex (1,7,8),true,(127491/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(179617/1000000)⟩, ⟨areaIndex (0,7,8),true,(20911/200000)⟩, ⟨areaIndex (0,2,8),true,(164887/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(112481/1000000)⟩, ⟨areaIndex (3,4,8),true,(116627/1000000)⟩, ⟨areaIndex (3,4,7),true,(5521/50000)⟩,
   ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (3,4,8),false,(196527/500000)⟩, ⟨areaIndex (0,3,8),false,(662841/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[43, 4, 21],⟨areaIndex (0,3,8),true,(58111/200000)⟩⟩, .regular ⟨.polynomial 13,[41, 5, 19],⟨areaIndex (0,4,7),true,(58111/200000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 35, 28],⟨areaIndex (1,2,4),true,(365617/1000000)⟩⟩, .regular ⟨.polynomial 15,[36, 5, 21],⟨areaIndex (1,4,7),true,(313491/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[34, 31, 12],⟨areaIndex (2,3,4),true,(14821/50000)⟩⟩, .regular ⟨.polynomial 17,[31, 11, 24],⟨areaIndex (2,4,5),true,(298481/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[0],⟨areaIndex (2,3,4),false,(701519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,3, true⟩,[24, 33, 47, 12, 54, 23],⟨areaIndex (0,3,8),false,(636587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[24, 16, 6, 51, 58, 45],⟨areaIndex (1,3,7),true,(47849/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[25, 16, 49, 8, 60, 18, 6],⟨areaIndex (1,2,8),true,(46803/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[2, 31, 14, 53, 55, 17],⟨areaIndex (3,4,7),true,(4737/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,3, true⟩,[26, 37, 44, 1, 61, 58, 27],⟨areaIndex (0,3,8),false,(597849/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(597849/1000000)⟩, ⟨areaIndex (3,4,7),true,(4737/40000)⟩, ⟨areaIndex (1,2,8),true,(46803/250000)⟩,
   ⟨areaIndex (1,3,7),true,(47849/500000)⟩, ⟨areaIndex (0,3,8),false,(636587/1000000)⟩, ⟨areaIndex (2,3,4),false,(701519/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(298481/1000000)⟩, ⟨areaIndex (2,3,4),true,(14821/50000)⟩, ⟨areaIndex (1,4,7),true,(313491/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(365617/1000000)⟩, ⟨areaIndex (0,4,7),true,(58111/200000)⟩, ⟨areaIndex (0,3,8),true,(58111/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[27, 38, 45, 2, 49, 7],⟨areaIndex (3,4,8),true,(23743/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[27, 2, 9, 4, 61, 13, 55],⟨areaIndex (0,5,7),true,(164167/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[30, 57, 3],⟨areaIndex (0,4,7),false,(79677/125000)⟩⟩, .regular ⟨.polynomial 20,[58, 1, 38],⟨areaIndex (0,3,5),true,(350167/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 49, 42],⟨areaIndex (1,2,4),true,(93303/250000)⟩⟩, .regular ⟨.polynomial 1,[4, 39, 36],⟨areaIndex (3,4,5),true,(60943/200000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 53, 56, 55, 31],⟨areaIndex (1,2,3),true,(5549/50000)⟩⟩, .regular ⟨.polynomial 3,[64, 40, 62, 6, 7],⟨areaIndex (3,4,7),true,(15803/125000)⟩⟩,
   .regular ⟨.polynomial 22,[1, 44, 57, 48, 13],⟨areaIndex (1,3,9),true,(21343/200000)⟩⟩, .regular ⟨.polynomial 23,[70, 3, 63, 58, 37],⟨areaIndex (1,4,5),true,(113977/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[67, 40, 62, 2, 7],⟨areaIndex (3,4,8),true,(119701/1000000)⟩⟩, .regular ⟨.polynomial 25,[54, 56, 45, 6, 52, 1, 37],⟨areaIndex (2,5,8),true,(11779/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(11779/100000)⟩, ⟨areaIndex (3,4,8),true,(119701/1000000)⟩, ⟨areaIndex (1,4,5),true,(113977/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(21343/200000)⟩, ⟨areaIndex (3,4,7),true,(15803/125000)⟩, ⟨areaIndex (1,2,3),true,(5549/50000)⟩,
   ⟨areaIndex (3,4,5),true,(60943/200000)⟩, ⟨areaIndex (1,2,4),true,(93303/250000)⟩, ⟨areaIndex (0,3,5),true,(350167/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(79677/125000)⟩, ⟨areaIndex (0,5,7),true,(164167/1000000)⟩, ⟨areaIndex (3,4,8),true,(23743/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 7,[22, 46, 42, 8, 64, 47, 36],⟨areaIndex (0,7,8),true,(1473/12500)⟩⟩, .regular ⟨.polynomial 8,[8, 47, 51, 61, 58, 56, 37],⟨areaIndex (1,2,8),true,(48687/250000)⟩⟩,
   .regular ⟨.polynomial 9,[22, 48, 44, 62, 59, 49, 38],⟨areaIndex (1,7,8),true,(133031/1000000)⟩⟩, .regular ⟨.polynomial 26,[43, 70, 7],⟨areaIndex (0,4,7),false,(629417/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[71, 3, 49],⟨areaIndex (0,3,8),true,(1899/6250)⟩⟩, .regular ⟨.polynomial 13,[69, 4, 47],⟨areaIndex (0,4,7),true,(1899/6250)⟩⟩,
   .regular ⟨.polynomial 14,[4, 63, 56],⟨areaIndex (1,2,4),true,(95187/250000)⟩⟩, .regular ⟨.polynomial 15,[64, 4, 49],⟨areaIndex (1,4,7),true,(319031/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[58, 8, 51],⟨areaIndex (2,4,5),true,(30379/100000)⟩⟩, .regular ⟨.polynomial 18,[0],⟨areaIndex (2,3,4),false,(69621/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[50, 14, 4, 77, 84, 71],⟨areaIndex (1,3,7),true,(24637/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[51, 12, 75, 6, 86, 16, 4],⟨areaIndex (1,2,8),true,(12373/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(12373/62500)⟩, ⟨areaIndex (1,3,7),true,(24637/250000)⟩, ⟨areaIndex (2,3,4),false,(69621/100000)⟩,
   ⟨areaIndex (2,4,5),true,(30379/100000)⟩, ⟨areaIndex (1,4,7),true,(319031/1000000)⟩, ⟨areaIndex (1,2,4),true,(95187/250000)⟩,
   ⟨areaIndex (0,4,7),true,(1899/6250)⟩, ⟨areaIndex (0,3,8),true,(1899/6250)⟩, ⟨areaIndex (0,4,7),false,(629417/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(133031/1000000)⟩, ⟨areaIndex (1,2,8),true,(48687/250000)⟩, ⟨areaIndex (0,7,8),true,(1473/12500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[24, 57, 11, 79, 81, 13],⟨areaIndex (3,4,7),true,(126577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,4, false⟩,[9, 55, 12, 77, 82, 0],⟨areaIndex (3,4,8),true,(30311/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[52, 1, 6, 3, 86, 22, 80],⟨areaIndex (0,5,7),true,(9237/50000)⟩⟩, .regular ⟨.polynomial 19,[55, 82, 2],⟨areaIndex (0,4,7),false,(39329/62500)⟩⟩,
   .regular ⟨.polynomial 20,[83, 1, 63],⟨areaIndex (0,3,5),true,(18537/50000)⟩⟩, .regular ⟨.polynomial 21,[5, 74, 67],⟨areaIndex (1,2,4),true,(11999/31250)⟩⟩,
   .regular ⟨.polynomial 1,[4, 64, 61],⟨areaIndex (3,4,5),true,(76811/250000)⟩⟩, .regular ⟨.polynomial 2,[1, 22, 81, 80, 56],⟨areaIndex (1,2,3),true,(117987/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[89, 65, 87, 6, 32],⟨areaIndex (3,4,7),true,(126817/1000000)⟩⟩, .regular ⟨.polynomial 22,[1, 69, 82, 73, 11],⟨areaIndex (1,3,9),true,(21693/200000)⟩⟩,
   .regular ⟨.polynomial 23,[95, 3, 88, 83, 62],⟨areaIndex (1,4,5),true,(28573/250000)⟩⟩, .regular ⟨.polynomial 24,[92, 65, 87, 2, 7],⟨areaIndex (3,4,8),true,(121309/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(121309/1000000)⟩, ⟨areaIndex (1,4,5),true,(28573/250000)⟩, ⟨areaIndex (1,3,9),true,(21693/200000)⟩,
   ⟨areaIndex (3,4,7),true,(126817/1000000)⟩, ⟨areaIndex (1,2,3),true,(117987/1000000)⟩, ⟨areaIndex (3,4,5),true,(76811/250000)⟩,
   ⟨areaIndex (1,2,4),true,(11999/31250)⟩, ⟨areaIndex (0,3,5),true,(18537/50000)⟩, ⟨areaIndex (0,4,7),false,(39329/62500)⟩,
   ⟨areaIndex (0,5,7),true,(9237/50000)⟩, ⟨areaIndex (3,4,8),true,(30311/250000)⟩, ⟨areaIndex (3,4,7),true,(126577/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 25,[79, 81, 70, 6, 77, 1, 62],⟨areaIndex (2,5,8),true,(119007/1000000)⟩⟩, .regular ⟨.polynomial 7,[19, 71, 67, 8, 89, 72, 61],⟨areaIndex (0,7,8),true,(61639/500000)⟩⟩,
   .regular ⟨.polynomial 9,[18, 72, 68, 86, 83, 73, 62],⟨areaIndex (1,7,8),true,(133921/1000000)⟩⟩, .regular ⟨.polynomial 26,[67, 94, 6],⟨areaIndex (0,4,7),false,(19657/31250)⟩⟩,
   .regular ⟨.polynomial 12,[95, 2, 73],⟨areaIndex (0,3,8),true,(154639/500000)⟩⟩, .regular ⟨.polynomial 13,[93, 3, 71],⟨areaIndex (0,4,7),true,(154639/500000)⟩⟩,
   .regular ⟨.polynomial 15,[87, 3, 72],⟨areaIndex (1,4,7),true,(319921/1000000)⟩⟩, .regular ⟨.polynomial 17,[81, 6, 74],⟨areaIndex (2,4,5),true,(305007/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 78, 75],⟨areaIndex (3,4,5),true,(307309/1000000)⟩⟩, .regular ⟨.polynomial 28,[0],⟨areaIndex (2,3,5),false,(692691/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[2],⟨areaIndex (2,3,4),false,(694993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[75, 14, 5, 102, 109, 96],⟨areaIndex (1,3,7),true,(49309/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(49309/500000)⟩, ⟨areaIndex (2,3,4),false,(694993/1000000)⟩, ⟨areaIndex (2,3,5),false,(692691/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(307309/1000000)⟩, ⟨areaIndex (2,4,5),true,(305007/1000000)⟩, ⟨areaIndex (1,4,7),true,(319921/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(154639/500000)⟩, ⟨areaIndex (0,3,8),true,(154639/500000)⟩, ⟨areaIndex (0,4,7),false,(19657/31250)⟩,
   ⟨areaIndex (1,7,8),true,(133921/1000000)⟩, ⟨areaIndex (0,7,8),true,(61639/500000)⟩, ⟨areaIndex (2,5,8),true,(119007/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[76, 12, 100, 7, 111, 16, 18],⟨areaIndex (1,2,8),true,(25219/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[49, 82, 11, 104, 106, 13],⟨areaIndex (3,4,7),true,(126827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,4, false⟩,[10, 80, 12, 102, 107, 0],⟨areaIndex (3,4,8),true,(121357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[77, 1, 8, 3, 111, 22, 105],⟨areaIndex (0,5,7),true,(48089/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[76, 83, 86, 1, 5, 6],⟨areaIndex (2,3,8),false,(58289/100000)⟩⟩, .regular ⟨.polynomial 19,[81, 108, 3],⟨areaIndex (0,4,7),false,(314507/500000)⟩⟩,
   .regular ⟨.polynomial 20,[109, 2, 89],⟨areaIndex (0,3,5),true,(94589/250000)⟩⟩, .regular ⟨.polynomial 21,[6, 100, 93],⟨areaIndex (1,2,4),true,(48469/125000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 17, 89],⟨areaIndex (1,3,8),true,(325539/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 91, 88],⟨areaIndex (3,4,5),true,(307357/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 24, 108, 107, 83],⟨areaIndex (1,2,3),true,(59599/500000)⟩⟩, .regular ⟨.polynomial 3,[116, 92, 114, 8, 59],⟨areaIndex (3,4,7),true,(25367/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(25367/200000)⟩, ⟨areaIndex (1,2,3),true,(59599/500000)⟩, ⟨areaIndex (3,4,5),true,(307357/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(325539/1000000)⟩, ⟨areaIndex (1,2,4),true,(48469/125000)⟩, ⟨areaIndex (0,3,5),true,(94589/250000)⟩,
   ⟨areaIndex (0,4,7),false,(314507/500000)⟩, ⟨areaIndex (2,3,8),false,(58289/100000)⟩, ⟨areaIndex (0,5,7),true,(48089/250000)⟩,
   ⟨areaIndex (3,4,8),true,(121357/1000000)⟩, ⟨areaIndex (3,4,7),true,(126827/1000000)⟩, ⟨areaIndex (1,2,8),true,(25219/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 30,[1, 92, 3, 100, 7],⟨areaIndex (1,3,9),true,(108993/1000000)⟩⟩, .regular ⟨.polynomial 23,[122, 3, 115, 110, 89],⟨areaIndex (1,4,5),true,(57153/500000)⟩⟩,
   .regular ⟨.polynomial 24,[119, 92, 114, 2, 8],⟨areaIndex (3,4,8),true,(1517/12500)⟩⟩, .regular ⟨.polynomial 25,[106, 108, 97, 7, 104, 1, 89],⟨areaIndex (2,5,8),true,(23881/200000)⟩⟩,
   .regular ⟨.polynomial 7,[22, 98, 94, 9, 116, 99, 88],⟨areaIndex (0,7,8),true,(1003/8000)⟩⟩, .regular ⟨.polynomial 9,[22, 99, 95, 113, 110, 100, 89],⟨areaIndex (1,7,8),true,(134063/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[94, 121, 6],⟨areaIndex (0,4,7),false,(314503/500000)⟩⟩, .regular ⟨.polynomial 12,[122, 2, 100],⟨areaIndex (0,3,8),true,(2491/8000)⟩⟩,
   .regular ⟨.polynomial 13,[120, 3, 98],⟨areaIndex (0,4,7),true,(2491/8000)⟩⟩, .regular ⟨.polynomial 15,[114, 3, 99],⟨areaIndex (1,4,7),true,(320063/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[108, 6, 101],⟨areaIndex (2,4,5),true,(61081/200000)⟩⟩, .regular ⟨.polynomial 27,[8, 105, 102],⟨areaIndex (3,4,5),true,(1921/6250)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(1921/6250)⟩, ⟨areaIndex (2,4,5),true,(61081/200000)⟩, ⟨areaIndex (1,4,7),true,(320063/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(2491/8000)⟩, ⟨areaIndex (0,3,8),true,(2491/8000)⟩, ⟨areaIndex (0,4,7),false,(314503/500000)⟩,
   ⟨areaIndex (1,7,8),true,(134063/1000000)⟩, ⟨areaIndex (0,7,8),true,(1003/8000)⟩, ⟨areaIndex (2,5,8),true,(23881/200000)⟩,
   ⟨areaIndex (3,4,8),true,(1517/12500)⟩, ⟨areaIndex (1,4,5),true,(57153/500000)⟩, ⟨areaIndex (1,3,9),true,(108993/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 28,[0],⟨areaIndex (2,3,5),false,(4329/6250)⟩⟩, .regular ⟨.polynomial 18,[2],⟨areaIndex (2,3,4),false,(138919/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[102, 14, 5, 129, 136, 123],⟨areaIndex (1,3,7),true,(98621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[103, 12, 127, 7, 138, 16, 19],⟨areaIndex (1,2,8),true,(25499/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,4, false⟩,[9, 106, 11, 128, 133, 16],⟨areaIndex (3,4,8),true,(60681/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[103, 17, 7, 2, 137, 22, 131],⟨areaIndex (0,5,7),true,(97563/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[102, 109, 112, 1, 4, 5],⟨areaIndex (2,3,8),false,(582629/1000000)⟩⟩, .regular ⟨.polynomial 20,[134, 1, 114],⟨areaIndex (0,3,5),true,(190563/500000)⟩⟩,
   .regular ⟨.polynomial 21,[4, 125, 118],⟨areaIndex (1,2,4),true,(48749/125000)⟩⟩, .regular ⟨.polynomial 29,[6, 15, 114],⟨areaIndex (1,3,8),true,(81421/250000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 116, 113],⟨areaIndex (3,4,5),true,(153681/500000)⟩⟩, .regular ⟨.polynomial 2,[2, 22, 133, 132, 108],⟨areaIndex (1,2,3),true,(1197/10000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(1197/10000)⟩, ⟨areaIndex (3,4,5),true,(153681/500000)⟩, ⟨areaIndex (1,3,8),true,(81421/250000)⟩,
   ⟨areaIndex (1,2,4),true,(48749/125000)⟩, ⟨areaIndex (0,3,5),true,(190563/500000)⟩, ⟨areaIndex (2,3,8),false,(582629/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(97563/500000)⟩, ⟨areaIndex (3,4,8),true,(60681/500000)⟩, ⟨areaIndex (1,2,8),true,(25499/125000)⟩,
   ⟨areaIndex (1,3,7),true,(98621/1000000)⟩, ⟨areaIndex (2,3,4),false,(138919/200000)⟩, ⟨areaIndex (2,3,5),false,(4329/6250)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 30,[0, 116, 2, 124, 5],⟨areaIndex (1,3,9),true,(54653/500000)⟩⟩, .regular ⟨.polynomial 23,[146, 2, 139, 134, 113],⟨areaIndex (1,4,5),true,(114307/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[129, 131, 120, 5, 127, 0, 112],⟨areaIndex (2,5,8),true,(59819/500000)⟩⟩, .regular ⟨.polynomial 7,[18, 121, 117, 7, 139, 122, 111],⟨areaIndex (0,7,8),true,(126157/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[18, 122, 118, 136, 133, 123, 112],⟨areaIndex (1,7,8),true,(67043/500000)⟩⟩, .regular ⟨.polynomial 12,[144, 1, 122],⟨areaIndex (0,3,8),true,(312157/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[142, 2, 120],⟨areaIndex (0,4,7),true,(312157/1000000)⟩⟩, .regular ⟨.polynomial 31,[16, 2, 124],⟨areaIndex (1,3,8),true,(325707/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[137, 3, 122],⟨areaIndex (1,4,7),true,(160043/500000)⟩⟩, .regular ⟨.polynomial 17,[131, 6, 124],⟨areaIndex (2,4,5),true,(152819/500000)⟩⟩,
   .regular ⟨.polynomial 28,[11],⟨areaIndex (2,3,5),false,(346319/500000)⟩⟩, .regular ⟨.polynomial 18,[1],⟨areaIndex (2,3,4),false,(347181/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(347181/500000)⟩, ⟨areaIndex (2,3,5),false,(346319/500000)⟩, ⟨areaIndex (2,4,5),true,(152819/500000)⟩,
   ⟨areaIndex (1,4,7),true,(160043/500000)⟩, ⟨areaIndex (1,3,8),true,(325707/1000000)⟩, ⟨areaIndex (0,4,7),true,(312157/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(312157/1000000)⟩, ⟨areaIndex (1,7,8),true,(67043/500000)⟩, ⟨areaIndex (0,7,8),true,(126157/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(59819/500000)⟩, ⟨areaIndex (1,4,5),true,(114307/1000000)⟩, ⟨areaIndex (1,3,9),true,(54653/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[124, 19, 148, 6, 159, 12, 15],⟨areaIndex (1,2,8),true,(102571/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[123, 37, 4, 22, 157, 17, 151],⟨areaIndex (0,5,7),true,(49031/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[122, 129, 132, 21, 2, 3],⟨areaIndex (2,3,8),false,(291241/500000)⟩⟩, .regular ⟨.polynomial 20,[154, 1, 134],⟨areaIndex (0,3,5),true,(95531/250000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 145, 138],⟨areaIndex (1,2,4),true,(195571/500000)⟩⟩, .regular ⟨.polynomial 2,[0, 16, 151, 150, 126],⟨areaIndex (1,2,3),true,(119977/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[0, 134, 10, 142, 3],⟨areaIndex (1,3,9),true,(10947/100000)⟩⟩, .regular ⟨.polynomial 25,[146, 148, 137, 2, 144, 17, 129],⟨areaIndex (2,5,8),true,(59879/500000)⟩⟩,
   .regular ⟨.polynomial 7,[13, 138, 134, 4, 156, 139, 128],⟨areaIndex (0,7,8),true,(63221/500000)⟩⟩, .regular ⟨.polynomial 9,[12, 139, 135, 153, 150, 140, 129],⟨areaIndex (1,7,8),true,(13409/100000)⟩⟩,
   .regular ⟨.polynomial 12,[161, 1, 139],⟨areaIndex (0,3,8),true,(156221/500000)⟩⟩, .regular ⟨.polynomial 13,[159, 2, 137],⟨areaIndex (0,4,7),true,(156221/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(156221/500000)⟩, ⟨areaIndex (0,3,8),true,(156221/500000)⟩, ⟨areaIndex (1,7,8),true,(13409/100000)⟩,
   ⟨areaIndex (0,7,8),true,(63221/500000)⟩, ⟨areaIndex (2,5,8),true,(59879/500000)⟩, ⟨areaIndex (1,3,9),true,(10947/100000)⟩,
   ⟨areaIndex (1,2,3),true,(119977/1000000)⟩, ⟨areaIndex (1,2,4),true,(195571/500000)⟩, ⟨areaIndex (0,3,5),true,(95531/250000)⟩,
   ⟨areaIndex (2,3,8),false,(291241/500000)⟩, ⟨areaIndex (0,5,7),true,(49031/250000)⟩, ⟨areaIndex (1,2,8),true,(102571/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 31,[33, 2, 141],⟨areaIndex (1,3,8),true,(325711/1000000)⟩⟩, .regular ⟨.polynomial 15,[154, 3, 139],⟨areaIndex (1,4,7),true,(32009/100000)⟩⟩,
   .regular ⟨.polynomial 17,[148, 6, 141],⟨areaIndex (2,4,5),true,(152879/500000)⟩⟩, .regular ⟨.polynomial 18,[0],⟨areaIndex (2,3,4),false,(347121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[140, 35, 164, 5, 175, 10, 11],⟨areaIndex (1,2,8),true,(3214/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[139, 53, 3, 38, 173, 13, 167],⟨areaIndex (0,5,7),true,(196483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[138, 145, 148, 37, 2, 19],⟨areaIndex (2,3,8),false,(291203/500000)⟩⟩, .regular ⟨.polynomial 20,[170, 1, 150],⟨areaIndex (0,3,5),true,(382483/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 161, 154],⟨areaIndex (1,2,4),true,(24481/62500)⟩⟩, .regular ⟨.polynomial 2,[0, 14, 167, 166, 142],⟨areaIndex (1,2,3),true,(30029/250000)⟩⟩,
   .regular ⟨.polynomial 30,[0, 150, 9, 158, 3],⟨areaIndex (1,3,9),true,(109551/1000000)⟩⟩, .regular ⟨.polynomial 25,[162, 164, 153, 2, 160, 33, 145],⟨areaIndex (2,5,8),true,(23963/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(23963/200000)⟩, ⟨areaIndex (1,3,9),true,(109551/1000000)⟩, ⟨areaIndex (1,2,3),true,(30029/250000)⟩,
   ⟨areaIndex (1,2,4),true,(24481/62500)⟩, ⟨areaIndex (0,3,5),true,(382483/1000000)⟩, ⟨areaIndex (2,3,8),false,(291203/500000)⟩,
   ⟨areaIndex (0,5,7),true,(196483/1000000)⟩, ⟨areaIndex (1,2,8),true,(3214/15625)⟩, ⟨areaIndex (2,3,4),false,(347121/500000)⟩,
   ⟨areaIndex (2,4,5),true,(152879/500000)⟩, ⟨areaIndex (1,4,7),true,(32009/100000)⟩, ⟨areaIndex (1,3,8),true,(325711/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 7,[12, 154, 150, 4, 172, 155, 144],⟨areaIndex (0,7,8),true,(63273/500000)⟩⟩, .regular ⟨.polynomial 9,[11, 155, 151, 169, 166, 156, 145],⟨areaIndex (1,7,8),true,(134091/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[177, 1, 155],⟨areaIndex (0,3,8),true,(156273/500000)⟩⟩, .regular ⟨.polynomial 13,[175, 2, 153],⟨areaIndex (0,4,7),true,(156273/500000)⟩⟩,
   .regular ⟨.polynomial 31,[49, 2, 157],⟨areaIndex (1,3,8),true,(20357/62500)⟩⟩, .regular ⟨.polynomial 15,[170, 3, 155],⟨areaIndex (1,4,7),true,(320091/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[164, 6, 157],⟨areaIndex (2,4,5),true,(61163/200000)⟩⟩, .regular ⟨.polynomial 18,[0],⟨areaIndex (2,3,4),false,(138837/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[156, 51, 180, 5, 191, 10, 11],⟨areaIndex (1,2,8),true,(205951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[155, 69, 3, 54, 189, 13, 183],⟨areaIndex (0,5,7),true,(49153/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[154, 161, 164, 53, 2, 35],⟨areaIndex (2,3,8),false,(58237/100000)⟩⟩, .regular ⟨.polynomial 20,[186, 1, 166],⟨areaIndex (0,3,5),true,(95653/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(95653/250000)⟩, ⟨areaIndex (2,3,8),false,(58237/100000)⟩, ⟨areaIndex (0,5,7),true,(49153/250000)⟩,
   ⟨areaIndex (1,2,8),true,(205951/1000000)⟩, ⟨areaIndex (2,3,4),false,(138837/200000)⟩, ⟨areaIndex (2,4,5),true,(61163/200000)⟩,
   ⟨areaIndex (1,4,7),true,(320091/1000000)⟩, ⟨areaIndex (1,3,8),true,(20357/62500)⟩, ⟨areaIndex (0,4,7),true,(156273/500000)⟩,
   ⟨areaIndex (0,3,8),true,(156273/500000)⟩, ⟨areaIndex (1,7,8),true,(134091/1000000)⟩, ⟨areaIndex (0,7,8),true,(63273/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 21,[3, 177, 170],⟨areaIndex (1,2,4),true,(391951/1000000)⟩⟩, .regular ⟨.polynomial 2,[0, 14, 183, 182, 158],⟨areaIndex (1,2,3),true,(120183/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[0, 166, 9, 174, 3],⟨areaIndex (1,3,9),true,(10959/100000)⟩⟩, .regular ⟨.polynomial 7,[11, 169, 165, 3, 187, 170, 159],⟨areaIndex (0,7,8),true,(126583/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[191, 0, 169],⟨areaIndex (0,3,8),true,(312583/1000000)⟩⟩, .regular ⟨.polynomial 13,[189, 1, 167],⟨areaIndex (0,4,7),true,(312583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[166, 61, 190, 1, 201, 4, 5],⟨areaIndex (1,2,8),true,(103033/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[165, 79, 13, 64, 199, 7, 193],⟨areaIndex (0,5,7),true,(98329/500000)⟩⟩,
   .regular ⟨.polynomial 20,[195, 0, 175],⟨areaIndex (0,3,5),true,(191329/500000)⟩⟩, .regular ⟨.polynomial 21,[2, 186, 179],⟨areaIndex (1,2,4),true,(196033/500000)⟩⟩,
   .regular ⟨.polynomial 2,[0, 7, 192, 191, 167],⟨areaIndex (1,2,3),true,(60107/500000)⟩⟩, .regular ⟨.polynomial 7,[5, 177, 173, 2, 195, 178, 167],⟨areaIndex (0,7,8),true,(126597/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(126597/1000000)⟩, ⟨areaIndex (1,2,3),true,(60107/500000)⟩, ⟨areaIndex (1,2,4),true,(196033/500000)⟩,
   ⟨areaIndex (0,3,5),true,(191329/500000)⟩, ⟨areaIndex (0,5,7),true,(98329/500000)⟩, ⟨areaIndex (1,2,8),true,(103033/500000)⟩,
   ⟨areaIndex (0,4,7),true,(312583/1000000)⟩, ⟨areaIndex (0,3,8),true,(312583/1000000)⟩, ⟨areaIndex (0,7,8),true,(126583/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(10959/100000)⟩, ⟨areaIndex (1,2,3),true,(120183/1000000)⟩, ⟨areaIndex (1,2,4),true,(391951/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 12,[199, 0, 177],⟨areaIndex (0,3,8),true,(312597/1000000)⟩⟩, .regular ⟨.polynomial 13,[197, 1, 175],⟨areaIndex (0,4,7),true,(312597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[174, 69, 198, 1, 209, 3, 4],⟨areaIndex (1,2,8),true,(51529/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[173, 87, 21, 72, 207, 6, 201],⟨areaIndex (0,5,7),true,(98337/500000)⟩⟩,
   .regular ⟨.polynomial 20,[203, 0, 183],⟨areaIndex (0,3,5),true,(191337/500000)⟩⟩, .regular ⟨.polynomial 21,[2, 194, 187],⟨areaIndex (1,2,4),true,(98029/250000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 184, 180, 1, 202, 185, 174],⟨areaIndex (0,7,8),true,(126601/1000000)⟩⟩, .regular ⟨.polynomial 13,[203, 0, 181],⟨areaIndex (0,4,7),true,(312601/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(312601/1000000)⟩, ⟨areaIndex (0,7,8),true,(126601/1000000)⟩, ⟨areaIndex (1,2,4),true,(98029/250000)⟩,
   ⟨areaIndex (0,3,5),true,(191337/500000)⟩, ⟨areaIndex (0,5,7),true,(98337/500000)⟩, ⟨areaIndex (1,2,8),true,(51529/250000)⟩,
   ⟨areaIndex (0,4,7),true,(312597/1000000)⟩, ⟨areaIndex (0,3,8),true,(312597/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(191337/500000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(312601/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(98029/250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,4,7),true,(320091/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),false,(346319/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩]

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
  have hsub : exported.all (state14.contains) = true := by decide +kernel
  intro e he
  exact hb15 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmmmpmmStage0
