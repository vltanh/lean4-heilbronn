module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmmpmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmmpmpmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((96917/250000),(168467/200000)), ((75939/500000),(589857/1000000)), ((93/250),(440339/500000)), ((449719/1000000),(907/1000)), ((75939/500000),(440339/500000)), ((545333/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((160087/1000000),(47847/62500)), ((127601/1000000),(14923/25000)), ((308071/1000000),(907/1000)), ((66717/500000),(807987/1000000)), ((112577/200000),(1)), ((127601/1000000),(119149/157000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (1,5,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,4,9),false,(424061/500000)⟩, ⟨areaIndex (1,3,5),false,(492937673/500000000)⟩,
   ⟨areaIndex (1,3,4),false,(424061/500000)⟩, ⟨areaIndex (0,3,4),false,(301453909111/500000000000)⟩, ⟨areaIndex (0,2,3),false,(89928404287/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (424061/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (492937673/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (424061/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (301453909111/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (89928404287/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,1,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,2,3) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,3,4) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (1,3,4) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (1,4,9) 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 1 2 3 5 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 2 1 3 7 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 8 0 2 3 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 3 7 1 4 8 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 4 5 0 2 3 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 4 9 1 3 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 7 8 0 1 2 3

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 8 1 3 4 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,1,3,4)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,1,3,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,1,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (1,4,8,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,3,4,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,4,5,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (3,4,7,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(1,7,8)]), ((1),[(7,8,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (1,4,9) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (2,4,5) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨1,4,7,8,9⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 2 4 3 5 7 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 2 5 0 3 4 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 2 7 0 1 3 5

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (0,2,4,7)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,3,4,5)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (3,5,7,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 2 4 0 3 7 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 4 7 0 1 3 5

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,3,7,8)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (3,5,7) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 47, 31],⟨areaIndex (0,3,7),false,(694479/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 42, 31],⟨areaIndex (0,1,8),false,(694479/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 43, 24],⟨areaIndex (0,2,8),false,(142657/200000)⟩⟩, .regular ⟨.polynomial 3,[6, 34, 31],⟨areaIndex (3,4,7),false,(331061/500000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 34, 19],⟨areaIndex (1,4,8),false,(331061/500000)⟩⟩, .regular ⟨.polynomial 5,[6, 33, 29],⟨areaIndex (4,7,9),false,(331061/500000)⟩⟩,
   .regular ⟨.polynomial 6,[43, 35, 40, 39, 7],⟨areaIndex (1,2,3),true,(106693/1000000)⟩⟩, .regular ⟨.polynomial 7,[40, 32, 37, 35, 2],⟨areaIndex (1,3,7),true,(5527/50000)⟩⟩,
   .regular ⟨.polynomial 8,[54, 0, 50, 1, 14],⟨areaIndex (2,3,7),true,(15117/125000)⟩⟩, .regular ⟨.polynomial 9,[58, 30, 49, 2, 14],⟨areaIndex (1,3,9),true,(104871/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[59, 26, 53, 43, 12],⟨areaIndex (0,3,4),true,(130933/1000000)⟩⟩, .regular ⟨.polynomial 11,[57, 22, 52, 2, 10],⟨areaIndex (2,3,8),true,(10913/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(10913/100000)⟩, ⟨areaIndex (0,3,4),true,(130933/1000000)⟩, ⟨areaIndex (1,3,9),true,(104871/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(15117/125000)⟩, ⟨areaIndex (1,3,7),true,(5527/50000)⟩, ⟨areaIndex (1,2,3),true,(106693/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(331061/500000)⟩, ⟨areaIndex (1,4,8),false,(331061/500000)⟩, ⟨areaIndex (3,4,7),false,(331061/500000)⟩,
   ⟨areaIndex (0,2,8),false,(142657/200000)⟩, ⟨areaIndex (0,1,8),false,(694479/1000000)⟩, ⟨areaIndex (0,3,7),false,(694479/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[45, 23, 4, 27, 8],⟨areaIndex (1,3,8),true,(113003/1000000)⟩⟩, .regular ⟨.polynomial 13,[46, 20, 40, 27, 14],⟨areaIndex (3,4,8),true,(106693/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[27, 64, 31, 63, 5, 62, 14],⟨areaIndex (0,1,7),true,(105381/1000000)⟩⟩, .regular ⟨.polynomial 15,[26, 65, 40, 61, 2, 59, 12],⟨areaIndex (1,3,7),true,(3667/31250)⟩⟩,
   .regular ⟨.polynomial 16,[62, 41, 58, 51, 60, 3, 14],⟨areaIndex (2,3,7),true,(14543/100000)⟩⟩, .regular ⟨.polynomial 17,[44, 27, 24, 1, 43, 28, 13],⟨areaIndex (1,8,9),true,(76573/500000)⟩⟩,
   .regular ⟨.polynomial 18,[1, 57, 60, 38, 62, 34, 23],⟨areaIndex (4,5,7),true,(6951/62500)⟩⟩, .regular ⟨.polynomial 19,[3, 26, 30, 45, 44, 33, 13],⟨areaIndex (1,3,8),true,(127021/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[70, 31, 13, 58, 66, 45, 26],⟨areaIndex (2,7,8),true,(18879/200000)⟩⟩, .regular ⟨.polynomial 21,[35, 46, 47, 32, 11, 29, 24],⟨areaIndex (7,8,9),true,(97797/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[28, 26, 55],⟨areaIndex (0,1,4),false,(394693/500000)⟩⟩, .regular ⟨.polynomial 23,[29, 64, 3],⟨areaIndex (0,1,8),false,(330229/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(330229/500000)⟩, ⟨areaIndex (0,1,4),false,(394693/500000)⟩, ⟨areaIndex (7,8,9),true,(97797/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(18879/200000)⟩, ⟨areaIndex (1,3,8),true,(127021/1000000)⟩, ⟨areaIndex (4,5,7),true,(6951/62500)⟩,
   ⟨areaIndex (1,8,9),true,(76573/500000)⟩, ⟨areaIndex (2,3,7),true,(14543/100000)⟩, ⟨areaIndex (1,3,7),true,(3667/31250)⟩,
   ⟨areaIndex (0,1,7),true,(105381/1000000)⟩, ⟨areaIndex (3,4,8),true,(106693/1000000)⟩, ⟨areaIndex (1,3,8),true,(113003/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[9, 62, 49],⟨areaIndex (0,1,8),true,(291381/1000000)⟩⟩, .regular ⟨.polynomial 25,[26, 7, 32],⟨areaIndex (1,4,8),false,(75247/125000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 44, 12],⟨areaIndex (2,3,4),true,(308823/1000000)⟩⟩, .regular ⟨.polynomial 27,[46, 44, 8],⟨areaIndex (2,4,5),true,(4644/15625)⟩⟩,
   .regular ⟨.polynomial 28,[14, 39, 36],⟨areaIndex (3,4,7),true,(292693/1000000)⟩⟩, .regular ⟨.polynomial 29,[45],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 29,[53],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (2,4,5),false,(691177/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[4],⟨areaIndex (2,3,4),false,(10981/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[39, 13, 74, 8, 79, 26],⟨areaIndex (2,3,8),true,(27847/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[10, 59, 72, 19, 80, 27, 0],⟨areaIndex (2,3,7),true,(190141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[40, 0, 77, 79, 74, 7, 51],⟨areaIndex (4,5,7),true,(156357/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(156357/1000000)⟩, ⟨areaIndex (2,3,7),true,(190141/1000000)⟩, ⟨areaIndex (2,3,8),true,(27847/250000)⟩,
   ⟨areaIndex (2,3,4),false,(10981/15625)⟩, ⟨areaIndex (2,4,5),false,(691177/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,4,7),true,(292693/1000000)⟩, ⟨areaIndex (2,4,5),true,(4644/15625)⟩,
   ⟨areaIndex (2,3,4),true,(308823/1000000)⟩, ⟨areaIndex (1,4,8),false,(75247/125000)⟩, ⟨areaIndex (0,1,8),true,(291381/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[10, 44, 61, 64, 69, 16],⟨areaIndex (1,3,7),true,(3171/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,9, false⟩,[11, 45, 62, 65, 63, 19],⟨areaIndex (1,7,9),true,(32719/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 51, 55, 3, 88, 87, 86],⟨areaIndex (0,1,7),true,(2416/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[9, 52, 56, 4, 6, 8],⟨areaIndex (3,4,7),false,(547543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[0, 48, 51, 26, 73, 3],⟨areaIndex (1,3,8),true,(142591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 49, 52, 27, 31, 67, 3],⟨areaIndex (1,8,9),true,(210001/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[21, 53],⟨areaIndex (0,2,3),true,(138849/200000)⟩⟩, .regular ⟨.polynomial 32,[68, 21],⟨areaIndex (1,4,9),true,(697647/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[23, 55],⟨areaIndex (2,3,5),true,(138849/200000)⟩⟩, .regular ⟨.polynomial 0,[51, 6, 8],⟨areaIndex (0,3,7),false,(119803/200000)⟩⟩,
   .regular ⟨.polynomial 34,[47, 4, 53],⟨areaIndex (1,4,8),false,(545121/1000000)⟩⟩, .regular ⟨.polynomial 35,[66, 64, 11],⟨areaIndex (2,4,5),true,(342357/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(342357/1000000)⟩, ⟨areaIndex (1,4,8),false,(545121/1000000)⟩, ⟨areaIndex (0,3,7),false,(119803/200000)⟩,
   ⟨areaIndex (2,3,5),true,(138849/200000)⟩, ⟨areaIndex (1,4,9),true,(697647/1000000)⟩, ⟨areaIndex (0,2,3),true,(138849/200000)⟩,
   ⟨areaIndex (1,8,9),true,(210001/1000000)⟩, ⟨areaIndex (1,3,8),true,(142591/1000000)⟩, ⟨areaIndex (3,4,7),false,(547543/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(2416/15625)⟩, ⟨areaIndex (1,7,9),true,(32719/250000)⟩, ⟨areaIndex (1,3,7),true,(3171/25000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 36,[97, 87, 96, 37, 25],⟨areaIndex (0,3,5),true,(97187/1000000)⟩⟩, .regular ⟨.polynomial 6,[86, 39, 83, 82, 50],⟨areaIndex (1,2,3),true,(55299/500000)⟩⟩,
   .regular ⟨.polynomial 7,[83, 75, 9, 78, 3],⟨areaIndex (1,3,7),true,(71363/500000)⟩⟩, .regular ⟨.polynomial 37,[79, 9, 7, 76, 4],⟨areaIndex (1,7,9),true,(4839/31250)⟩⟩,
   .regular ⟨.polynomial 10,[101, 68, 3, 85, 54],⟨areaIndex (0,3,4),true,(3347/25000)⟩⟩, .regular ⟨.polynomial 11,[10, 64, 94, 18, 7],⟨areaIndex (2,3,8),true,(27461/200000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 68, 87, 75, 21],⟨areaIndex (1,3,9),true,(106473/1000000)⟩⟩, .regular ⟨.polynomial 12,[88, 66, 4, 41, 15],⟨areaIndex (1,3,8),true,(72843/500000)⟩⟩,
   .regular ⟨.polynomial 39,[101, 72, 95, 11, 24],⟨areaIndex (0,3,5),true,(52963/500000)⟩⟩, .regular ⟨.polynomial 40,[70, 75, 68, 9, 69, 76, 24],⟨areaIndex (5,7,8),true,(94531/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[5, 75, 29, 103, 100, 10, 28],⟨areaIndex (0,4,7),true,(2981/20000)⟩⟩, .regular ⟨.polynomial 42,[108, 76, 2, 95, 107, 24, 61],⟨areaIndex (0,2,7),true,(18679/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(18679/200000)⟩, ⟨areaIndex (0,4,7),true,(2981/20000)⟩, ⟨areaIndex (5,7,8),true,(94531/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(52963/500000)⟩, ⟨areaIndex (1,3,8),true,(72843/500000)⟩, ⟨areaIndex (1,3,9),true,(106473/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(27461/200000)⟩, ⟨areaIndex (0,3,4),true,(3347/25000)⟩, ⟨areaIndex (1,7,9),true,(4839/31250)⟩,
   ⟨areaIndex (1,3,7),true,(71363/500000)⟩, ⟨areaIndex (1,2,3),true,(55299/500000)⟩, ⟨areaIndex (0,3,5),true,(97187/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 20,[110, 71, 10, 98, 17, 85, 66],⟨areaIndex (2,7,8),true,(47417/500000)⟩⟩, .regular ⟨.polynomial 21,[75, 86, 17, 72, 6, 69, 64],⟨areaIndex (7,8,9),true,(24593/250000)⟩⟩,
   .regular ⟨.polynomial 23,[68, 103, 6],⟨areaIndex (0,1,8),false,(641793/1000000)⟩⟩, .regular ⟨.polynomial 43,[3, 4, 82],⟨areaIndex (0,2,4),true,(67089/200000)⟩⟩,
   .regular ⟨.polynomial 44,[97, 66, 33],⟨areaIndex (1,4,5),false,(149469/250000)⟩⟩, .regular ⟨.polynomial 45,[77, 76, 7],⟨areaIndex (3,5,7),true,(280531/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[21],⟨areaIndex (3,4,5),false,(61151/200000)⟩⟩, .regular ⟨.polynomial 30,[19],⟨areaIndex (2,3,4),false,(657643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[5, 93, 106, 29, 25, 18, 14],⟨areaIndex (2,3,7),true,(100803/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[74, 0, 111, 9, 108, 21, 85],⟨areaIndex (4,5,7),true,(85181/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[23, 78, 95, 98, 103, 14],⟨areaIndex (1,3,7),true,(71627/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[41, 5, 88, 2, 3, 4],⟨areaIndex (3,4,7),false,(102399/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(102399/200000)⟩, ⟨areaIndex (1,3,7),true,(71627/500000)⟩, ⟨areaIndex (4,5,7),true,(85181/500000)⟩,
   ⟨areaIndex (2,3,7),true,(100803/500000)⟩, ⟨areaIndex (2,3,4),false,(657643/1000000)⟩, ⟨areaIndex (3,4,5),false,(61151/200000)⟩,
   ⟨areaIndex (3,5,7),true,(280531/1000000)⟩, ⟨areaIndex (1,4,5),false,(149469/250000)⟩, ⟨areaIndex (0,2,4),true,(67089/200000)⟩,
   ⟨areaIndex (0,1,8),false,(641793/1000000)⟩, ⟨areaIndex (7,8,9),true,(24593/250000)⟩, ⟨areaIndex (2,7,8),true,(47417/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[0, 80, 83, 58, 105, 1],⟨areaIndex (1,3,8),true,(19489/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 81, 84, 59, 18, 29, 21],⟨areaIndex (1,8,9),true,(44787/200000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 85],⟨areaIndex (0,2,3),true,(173671/250000)⟩⟩, .regular ⟨.polynomial 32,[100, 13],⟨areaIndex (1,4,9),true,(349111/500000)⟩⟩,
   .regular ⟨.polynomial 33,[15, 87],⟨areaIndex (2,3,5),true,(173671/250000)⟩⟩, .regular ⟨.polynomial 0,[83, 38, 6],⟨areaIndex (0,3,7),false,(582601/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[79, 4, 85],⟨areaIndex (1,4,8),false,(531187/1000000)⟩⟩, .regular ⟨.polynomial 35,[98, 96, 9],⟨areaIndex (2,4,5),true,(178181/500000)⟩⟩,
   .regular ⟨.polynomial 6,[117, 25, 114, 113, 81],⟨areaIndex (1,2,3),true,(889/8000)⟩⟩, .regular ⟨.polynomial 7,[114, 106, 8, 109, 2],⟨areaIndex (1,3,7),true,(74401/500000)⟩⟩,
   .regular ⟨.polynomial 37,[110, 8, 6, 107, 3],⟨areaIndex (1,7,9),true,(3229/20000)⟩⟩, .regular ⟨.polynomial 11,[8, 94, 124, 14, 5],⟨areaIndex (2,3,8),true,(143073/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(143073/1000000)⟩, ⟨areaIndex (1,7,9),true,(3229/20000)⟩, ⟨areaIndex (1,3,7),true,(74401/500000)⟩,
   ⟨areaIndex (1,2,3),true,(889/8000)⟩, ⟨areaIndex (2,4,5),true,(178181/500000)⟩, ⟨areaIndex (1,4,8),false,(531187/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(582601/1000000)⟩, ⟨areaIndex (2,3,5),true,(173671/250000)⟩, ⟨areaIndex (1,4,9),true,(349111/500000)⟩,
   ⟨areaIndex (0,2,3),true,(173671/250000)⟩, ⟨areaIndex (1,8,9),true,(44787/200000)⟩, ⟨areaIndex (1,3,8),true,(19489/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 38,[3, 98, 117, 105, 16],⟨areaIndex (1,3,9),true,(1779/15625)⟩⟩, .regular ⟨.polynomial 12,[118, 96, 3, 71, 13],⟨areaIndex (1,3,8),true,(39267/250000)⟩⟩,
   .regular ⟨.polynomial 46,[134, 102, 125, 118, 21],⟨areaIndex (0,3,5),true,(61209/500000)⟩⟩, .regular ⟨.polynomial 47,[129, 105, 98, 23, 128, 106, 19],⟨areaIndex (0,7,8),true,(50021/500000)⟩⟩,
   .regular ⟨.polynomial 40,[22, 106, 99, 8, 100, 107, 20],⟨areaIndex (5,7,8),true,(103217/1000000)⟩⟩, .regular ⟨.polynomial 42,[138, 106, 2, 125, 137, 20, 91],⟨areaIndex (0,2,7),true,(3001/31250)⟩⟩,
   .regular ⟨.polynomial 48,[139, 20, 3, 118, 138, 61, 92],⟨areaIndex (0,4,7),true,(159083/1000000)⟩⟩, .regular ⟨.polynomial 20,[141, 102, 10, 3, 16, 116, 97],⟨areaIndex (2,7,8),true,(5989/62500)⟩⟩,
   .regular ⟨.polynomial 21,[106, 117, 16, 103, 7, 100, 95],⟨areaIndex (7,8,9),true,(19849/200000)⟩⟩, .regular ⟨.polynomial 23,[99, 134, 7],⟨areaIndex (0,1,8),false,(630411/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[55, 6, 119],⟨areaIndex (0,1,8),true,(173833/500000)⟩⟩, .regular ⟨.polynomial 43,[5, 4, 114],⟨areaIndex (0,2,4),true,(69623/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(69623/200000)⟩, ⟨areaIndex (0,1,8),true,(173833/500000)⟩, ⟨areaIndex (0,1,8),false,(630411/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(19849/200000)⟩, ⟨areaIndex (2,7,8),true,(5989/62500)⟩, ⟨areaIndex (0,4,7),true,(159083/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(3001/31250)⟩, ⟨areaIndex (5,7,8),true,(103217/1000000)⟩, ⟨areaIndex (0,7,8),true,(50021/500000)⟩,
   ⟨areaIndex (0,3,5),true,(61209/500000)⟩, ⟨areaIndex (1,3,8),true,(39267/250000)⟩, ⟨areaIndex (1,3,9),true,(1779/15625)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 49,[137, 8, 107],⟨areaIndex (0,3,7),true,(143021/500000)⟩⟩, .regular ⟨.polynomial 44,[130, 99, 30],⟨areaIndex (1,4,5),false,(597631/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[110, 109, 9],⟨areaIndex (3,5,7),true,(289217/1000000)⟩⟩, .regular ⟨.polynomial 29,[22],⟨areaIndex (3,4,5),false,(76329/250000)⟩⟩,
   .regular ⟨.polynomial 30,[20],⟨areaIndex (2,3,4),false,(321819/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[107, 15, 142, 6, 14, 133],⟨areaIndex (3,5,8),true,(95141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[8, 127, 14, 63, 27, 21, 18],⟨areaIndex (2,3,7),true,(205049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[108, 0, 6, 13, 142, 23, 119],⟨areaIndex (4,5,7),true,(176769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[25, 112, 129, 132, 137, 18],⟨areaIndex (1,3,7),true,(37251/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[75, 6, 122, 2, 110, 18],⟨areaIndex (0,3,7),false,(18003/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[76, 7, 123, 3, 5, 6],⟨areaIndex (3,4,7),false,(501157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[0, 115, 118, 93, 140, 2],⟨areaIndex (1,3,8),true,(160507/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(160507/1000000)⟩, ⟨areaIndex (3,4,7),false,(501157/1000000)⟩, ⟨areaIndex (0,3,7),false,(18003/31250)⟩,
   ⟨areaIndex (1,3,7),true,(37251/250000)⟩, ⟨areaIndex (4,5,7),true,(176769/1000000)⟩, ⟨areaIndex (2,3,7),true,(205049/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(95141/1000000)⟩, ⟨areaIndex (2,3,4),false,(321819/500000)⟩, ⟨areaIndex (3,4,5),false,(76329/250000)⟩,
   ⟨areaIndex (3,5,7),true,(289217/1000000)⟩, ⟨areaIndex (1,4,5),false,(597631/1000000)⟩, ⟨areaIndex (0,3,7),true,(143021/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 116, 119, 94, 23, 32, 25],⟨areaIndex (1,8,9),true,(232429/1000000)⟩⟩, .regular ⟨.polynomial 31,[17, 120],⟨areaIndex (0,2,3),true,(347837/500000)⟩⟩,
   .regular ⟨.polynomial 32,[135, 17],⟨areaIndex (1,4,9),true,(139819/200000)⟩⟩, .regular ⟨.polynomial 33,[19, 122],⟨areaIndex (2,3,5),true,(347837/500000)⟩⟩,
   .regular ⟨.polynomial 34,[113, 3, 119],⟨areaIndex (1,4,8),false,(522693/1000000)⟩⟩, .regular ⟨.polynomial 35,[132, 130, 9],⟨areaIndex (2,4,5),true,(362769/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[12, 125, 25],⟨areaIndex (3,5,7),true,(145679/500000)⟩⟩, .regular ⟨.polynomial 6,[152, 30, 149, 148, 116],⟨areaIndex (1,2,3),true,(56777/500000)⟩⟩,
   .regular ⟨.polynomial 7,[149, 141, 8, 144, 3],⟨areaIndex (1,3,7),true,(152037/1000000)⟩⟩, .regular ⟨.polynomial 37,[145, 8, 6, 142, 4],⟨areaIndex (1,7,9),true,(165741/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[31, 10, 159, 150, 124],⟨areaIndex (3,5,8),true,(95619/1000000)⟩⟩, .regular ⟨.polynomial 11,[9, 130, 160, 16, 13],⟨areaIndex (2,3,8),true,(29081/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(29081/200000)⟩, ⟨areaIndex (3,5,8),true,(95619/1000000)⟩, ⟨areaIndex (1,7,9),true,(165741/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(152037/1000000)⟩, ⟨areaIndex (1,2,3),true,(56777/500000)⟩, ⟨areaIndex (3,5,7),true,(145679/500000)⟩,
   ⟨areaIndex (2,4,5),true,(362769/1000000)⟩, ⟨areaIndex (1,4,8),false,(522693/1000000)⟩, ⟨areaIndex (2,3,5),true,(347837/500000)⟩,
   ⟨areaIndex (1,4,9),true,(139819/200000)⟩, ⟨areaIndex (0,2,3),true,(347837/500000)⟩, ⟨areaIndex (1,8,9),true,(232429/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 38,[4, 134, 153, 141, 19],⟨areaIndex (1,3,9),true,(29171/250000)⟩⟩, .regular ⟨.polynomial 12,[154, 132, 4, 107, 14],⟨areaIndex (1,3,8),true,(161153/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[170, 138, 161, 154, 24],⟨areaIndex (0,3,5),true,(30617/250000)⟩⟩, .regular ⟨.polynomial 47,[26, 141, 134, 27, 164, 142, 22],⟨areaIndex (0,7,8),true,(105067/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 142, 135, 10, 5, 143, 23],⟨areaIndex (5,7,8),true,(108331/1000000)⟩⟩, .regular ⟨.polynomial 42,[174, 142, 2, 161, 173, 22, 127],⟨areaIndex (0,2,7),true,(48181/500000)⟩⟩,
   .regular ⟨.polynomial 48,[175, 22, 3, 154, 174, 97, 128],⟨areaIndex (0,4,7),true,(81799/500000)⟩⟩, .regular ⟨.polynomial 20,[177, 138, 11, 3, 17, 152, 133],⟨areaIndex (2,7,8),true,(96853/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[142, 153, 17, 139, 7, 136, 131],⟨areaIndex (7,8,9),true,(99651/1000000)⟩⟩, .regular ⟨.polynomial 23,[135, 170, 7],⟨areaIndex (0,1,8),false,(313163/500000)⟩⟩,
   .regular ⟨.polynomial 24,[91, 6, 155],⟨areaIndex (0,1,8),true,(352691/1000000)⟩⟩, .regular ⟨.polynomial 43,[5, 4, 150],⟨areaIndex (0,2,4),true,(1103/3125)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(1103/3125)⟩, ⟨areaIndex (0,1,8),true,(352691/1000000)⟩, ⟨areaIndex (0,1,8),false,(313163/500000)⟩,
   ⟨areaIndex (7,8,9),true,(99651/1000000)⟩, ⟨areaIndex (2,7,8),true,(96853/1000000)⟩, ⟨areaIndex (0,4,7),true,(81799/500000)⟩,
   ⟨areaIndex (0,2,7),true,(48181/500000)⟩, ⟨areaIndex (5,7,8),true,(108331/1000000)⟩, ⟨areaIndex (0,7,8),true,(105067/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(30617/250000)⟩, ⟨areaIndex (1,3,8),true,(161153/1000000)⟩, ⟨areaIndex (1,3,9),true,(29171/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 49,[173, 8, 143],⟨areaIndex (0,3,7),true,(291067/1000000)⟩⟩, .regular ⟨.polynomial 44,[166, 135, 33],⟨areaIndex (1,4,5),false,(74649/125000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 145, 9],⟨areaIndex (3,5,7),true,(5939/20000)⟩⟩, .regular ⟨.polynomial 29,[23],⟨areaIndex (3,4,5),false,(152163/500000)⟩⟩,
   .regular ⟨.polynomial 30,[22],⟨areaIndex (2,3,4),false,(637231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[143, 15, 178, 6, 14, 169],⟨areaIndex (3,5,8),true,(47859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[8, 163, 14, 99, 28, 22, 18],⟨areaIndex (2,3,7),true,(207853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[144, 0, 6, 13, 178, 25, 155],⟨areaIndex (4,5,7),true,(90157/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[27, 148, 165, 168, 173, 18],⟨areaIndex (1,3,7),true,(19019/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[111, 6, 158, 2, 146, 18],⟨areaIndex (0,3,7),false,(286463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[112, 7, 159, 3, 5, 6],⟨areaIndex (3,4,7),false,(247801/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[0, 151, 154, 129, 176, 2],⟨areaIndex (1,3,8),true,(20373/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(20373/125000)⟩, ⟨areaIndex (3,4,7),false,(247801/500000)⟩, ⟨areaIndex (0,3,7),false,(286463/500000)⟩,
   ⟨areaIndex (1,3,7),true,(19019/125000)⟩, ⟨areaIndex (4,5,7),true,(90157/500000)⟩, ⟨areaIndex (2,3,7),true,(207853/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(47859/500000)⟩, ⟨areaIndex (2,3,4),false,(637231/1000000)⟩, ⟨areaIndex (3,4,5),false,(152163/500000)⟩,
   ⟨areaIndex (3,5,7),true,(5939/20000)⟩, ⟨areaIndex (1,4,5),false,(74649/125000)⟩, ⟨areaIndex (0,3,7),true,(291067/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 152, 155, 130, 23, 33, 26],⟨areaIndex (1,8,9),true,(118267/500000)⟩⟩, .regular ⟨.polynomial 31,[17, 156],⟨areaIndex (0,2,3),true,(696703/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[171, 17],⟨areaIndex (1,4,9),true,(699501/1000000)⟩⟩, .regular ⟨.polynomial 33,[19, 158],⟨areaIndex (2,3,5),true,(696703/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[149, 3, 155],⟨areaIndex (1,4,8),false,(129647/250000)⟩⟩, .regular ⟨.polynomial 35,[168, 166, 9],⟨areaIndex (2,4,5),true,(183157/500000)⟩⟩,
   .regular ⟨.polynomial 50,[12, 161, 25],⟨areaIndex (3,5,7),true,(297049/1000000)⟩⟩, .regular ⟨.polynomial 6,[188, 30, 185, 184, 152],⟨areaIndex (1,2,3),true,(28621/250000)⟩⟩,
   .regular ⟨.polynomial 7,[185, 177, 8, 180, 3],⟨areaIndex (1,3,7),true,(30737/200000)⟩⟩, .regular ⟨.polynomial 37,[181, 8, 6, 178, 4],⟨areaIndex (1,7,9),true,(83931/500000)⟩⟩,
   .regular ⟨.polynomial 51,[31, 10, 195, 186, 160],⟨areaIndex (3,5,8),true,(95973/1000000)⟩⟩, .regular ⟨.polynomial 11,[9, 166, 196, 16, 13],⟨areaIndex (2,3,8),true,(146831/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(146831/1000000)⟩, ⟨areaIndex (3,5,8),true,(95973/1000000)⟩, ⟨areaIndex (1,7,9),true,(83931/500000)⟩,
   ⟨areaIndex (1,3,7),true,(30737/200000)⟩, ⟨areaIndex (1,2,3),true,(28621/250000)⟩, ⟨areaIndex (3,5,7),true,(297049/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(183157/500000)⟩, ⟨areaIndex (1,4,8),false,(129647/250000)⟩, ⟨areaIndex (2,3,5),true,(696703/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(699501/1000000)⟩, ⟨areaIndex (0,2,3),true,(696703/1000000)⟩, ⟨areaIndex (1,8,9),true,(118267/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 38,[4, 170, 189, 177, 19],⟨areaIndex (1,3,9),true,(117993/1000000)⟩⟩, .regular ⟨.polynomial 12,[190, 168, 4, 143, 14],⟨areaIndex (1,3,8),true,(81657/500000)⟩⟩,
   .regular ⟨.polynomial 46,[206, 174, 197, 190, 24],⟨areaIndex (0,3,5),true,(61279/500000)⟩⟩, .regular ⟨.polynomial 47,[26, 177, 170, 27, 200, 178, 22],⟨areaIndex (0,7,8),true,(26891/250000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 178, 171, 10, 5, 179, 23],⟨areaIndex (5,7,8),true,(5541/50000)⟩⟩, .regular ⟨.polynomial 42,[210, 178, 2, 197, 209, 22, 163],⟨areaIndex (0,2,7),true,(19327/200000)⟩⟩,
   .regular ⟨.polynomial 48,[211, 22, 3, 190, 210, 133, 164],⟨areaIndex (0,4,7),true,(83051/500000)⟩⟩, .regular ⟨.polynomial 20,[213, 174, 11, 3, 17, 188, 169],⟨areaIndex (2,7,8),true,(97397/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[178, 189, 17, 175, 7, 172, 167],⟨areaIndex (7,8,9),true,(99839/1000000)⟩⟩, .regular ⟨.polynomial 23,[171, 206, 7],⟨areaIndex (0,1,8),false,(124833/200000)⟩⟩,
   .regular ⟨.polynomial 24,[127, 6, 191],⟨areaIndex (0,1,8),true,(88797/250000)⟩⟩, .regular ⟨.polynomial 43,[5, 4, 186],⟨areaIndex (0,2,4),true,(355737/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(355737/1000000)⟩, ⟨areaIndex (0,1,8),true,(88797/250000)⟩, ⟨areaIndex (0,1,8),false,(124833/200000)⟩,
   ⟨areaIndex (7,8,9),true,(99839/1000000)⟩, ⟨areaIndex (2,7,8),true,(97397/1000000)⟩, ⟨areaIndex (0,4,7),true,(83051/500000)⟩,
   ⟨areaIndex (0,2,7),true,(19327/200000)⟩, ⟨areaIndex (5,7,8),true,(5541/50000)⟩, ⟨areaIndex (0,7,8),true,(26891/250000)⟩,
   ⟨areaIndex (0,3,5),true,(61279/500000)⟩, ⟨areaIndex (1,3,8),true,(81657/500000)⟩, ⟨areaIndex (1,3,9),true,(117993/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 49,[209, 8, 179],⟨areaIndex (0,3,7),true,(73391/250000)⟩⟩, .regular ⟨.polynomial 44,[202, 171, 33],⟨areaIndex (1,4,5),false,(298101/500000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 181, 9],⟨areaIndex (3,5,7),true,(299793/1000000)⟩⟩, .regular ⟨.polynomial 29,[23],⟨areaIndex (3,4,5),false,(303297/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[22],⟨areaIndex (2,3,4),false,(316843/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[179, 15, 214, 6, 14, 205],⟨areaIndex (3,5,8),true,(19207/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[8, 199, 14, 135, 28, 22, 18],⟨areaIndex (2,3,7),true,(209247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[180, 0, 6, 13, 214, 25, 191],⟨areaIndex (4,5,7),true,(182221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[27, 184, 201, 204, 209, 18],⟨areaIndex (1,3,7),true,(9609/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[147, 6, 194, 2, 182, 18],⟨areaIndex (0,3,7),false,(285667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[148, 7, 195, 3, 5, 6],⟨areaIndex (3,4,7),false,(492489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[0, 187, 190, 165, 212, 2],⟨areaIndex (1,3,8),true,(164359/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(164359/1000000)⟩, ⟨areaIndex (3,4,7),false,(492489/1000000)⟩, ⟨areaIndex (0,3,7),false,(285667/500000)⟩,
   ⟨areaIndex (1,3,7),true,(9609/62500)⟩, ⟨areaIndex (4,5,7),true,(182221/1000000)⟩, ⟨areaIndex (2,3,7),true,(209247/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(19207/200000)⟩, ⟨areaIndex (2,3,4),false,(316843/500000)⟩, ⟨areaIndex (3,4,5),false,(303297/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(299793/1000000)⟩, ⟨areaIndex (1,4,5),false,(298101/500000)⟩, ⟨areaIndex (0,3,7),true,(73391/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 188, 191, 166, 23, 33, 26],⟨areaIndex (1,8,9),true,(119303/500000)⟩⟩, .regular ⟨.polynomial 31,[17, 192],⟨areaIndex (0,2,3),true,(697247/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[207, 17],⟨areaIndex (1,4,9),true,(699689/1000000)⟩⟩, .regular ⟨.polynomial 33,[19, 194],⟨areaIndex (2,3,5),true,(697247/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[185, 3, 191],⟨areaIndex (1,4,8),false,(129129/250000)⟩⟩, .regular ⟨.polynomial 35,[204, 202, 9],⟨areaIndex (2,4,5),true,(368221/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[12, 197, 25],⟨areaIndex (3,5,7),true,(59971/200000)⟩⟩, .regular ⟨.polynomial 6,[224, 30, 221, 220, 188],⟨areaIndex (1,2,3),true,(22983/200000)⟩⟩,
   .regular ⟨.polynomial 7,[221, 213, 8, 216, 3],⟨areaIndex (1,3,7),true,(154549/1000000)⟩⟩, .regular ⟨.polynomial 37,[217, 8, 6, 214, 4],⟨areaIndex (1,7,9),true,(84471/500000)⟩⟩,
   .regular ⟨.polynomial 51,[31, 10, 231, 222, 196],⟨areaIndex (3,5,8),true,(96181/1000000)⟩⟩, .regular ⟨.polynomial 11,[9, 202, 232, 16, 13],⟨areaIndex (2,3,8),true,(36889/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(36889/250000)⟩, ⟨areaIndex (3,5,8),true,(96181/1000000)⟩, ⟨areaIndex (1,7,9),true,(84471/500000)⟩,
   ⟨areaIndex (1,3,7),true,(154549/1000000)⟩, ⟨areaIndex (1,2,3),true,(22983/200000)⟩, ⟨areaIndex (3,5,7),true,(59971/200000)⟩,
   ⟨areaIndex (2,4,5),true,(368221/1000000)⟩, ⟨areaIndex (1,4,8),false,(129129/250000)⟩, ⟨areaIndex (2,3,5),true,(697247/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(699689/1000000)⟩, ⟨areaIndex (0,2,3),true,(697247/1000000)⟩, ⟨areaIndex (1,8,9),true,(119303/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 38,[4, 206, 225, 213, 19],⟨areaIndex (1,3,9),true,(29679/250000)⟩⟩, .regular ⟨.polynomial 12,[226, 204, 4, 179, 14],⟨areaIndex (1,3,8),true,(82267/500000)⟩⟩,
   .regular ⟨.polynomial 46,[242, 210, 233, 226, 24],⟨areaIndex (0,3,5),true,(61381/500000)⟩⟩, .regular ⟨.polynomial 47,[26, 213, 206, 27, 236, 214, 22],⟨areaIndex (0,7,8),true,(5447/50000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 214, 207, 10, 5, 215, 23],⟨areaIndex (5,7,8),true,(56081/500000)⟩⟩, .regular ⟨.polynomial 42,[246, 214, 2, 233, 245, 22, 199],⟨areaIndex (0,2,7),true,(19357/200000)⟩⟩,
   .regular ⟨.polynomial 48,[247, 22, 3, 226, 246, 169, 200],⟨areaIndex (0,4,7),true,(20933/125000)⟩⟩, .regular ⟨.polynomial 20,[249, 210, 11, 3, 17, 224, 205],⟨areaIndex (2,7,8),true,(97687/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[214, 225, 17, 211, 7, 208, 203],⟨areaIndex (7,8,9),true,(99939/1000000)⟩⟩, .regular ⟨.polynomial 23,[207, 242, 7],⟨areaIndex (0,1,8),false,(124589/200000)⟩⟩,
   .regular ⟨.polynomial 24,[163, 6, 227],⟨areaIndex (0,1,8),true,(89141/250000)⟩⟩, .regular ⟨.polynomial 43,[5, 4, 222],⟨areaIndex (0,2,4),true,(357249/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(357249/1000000)⟩, ⟨areaIndex (0,1,8),true,(89141/250000)⟩, ⟨areaIndex (0,1,8),false,(124589/200000)⟩,
   ⟨areaIndex (7,8,9),true,(99939/1000000)⟩, ⟨areaIndex (2,7,8),true,(97687/1000000)⟩, ⟨areaIndex (0,4,7),true,(20933/125000)⟩,
   ⟨areaIndex (0,2,7),true,(19357/200000)⟩, ⟨areaIndex (5,7,8),true,(56081/500000)⟩, ⟨areaIndex (0,7,8),true,(5447/50000)⟩,
   ⟨areaIndex (0,3,5),true,(61381/500000)⟩, ⟨areaIndex (1,3,8),true,(82267/500000)⟩, ⟨areaIndex (1,3,9),true,(29679/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 49,[245, 8, 215],⟨areaIndex (0,3,7),true,(14747/50000)⟩⟩, .regular ⟨.polynomial 44,[238, 207, 33],⟨areaIndex (1,4,5),false,(595173/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 217, 9],⟨areaIndex (3,5,7),true,(301343/1000000)⟩⟩, .regular ⟨.polynomial 29,[23],⟨areaIndex (3,4,5),false,(302753/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[22],⟨areaIndex (2,3,4),false,(631779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[215, 15, 250, 6, 14, 241],⟨areaIndex (3,5,8),true,(96243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[8, 235, 14, 171, 28, 22, 18],⟨areaIndex (2,3,7),true,(209953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[216, 0, 6, 13, 250, 25, 227],⟨areaIndex (4,5,7),true,(5727/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[27, 220, 237, 240, 245, 18],⟨areaIndex (1,3,7),true,(154581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[183, 6, 230, 2, 218, 18],⟨areaIndex (0,3,7),false,(142623/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[184, 7, 231, 3, 5, 6],⟨areaIndex (3,4,7),false,(122709/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[0, 223, 226, 201, 248, 2],⟨areaIndex (1,3,8),true,(33019/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(33019/200000)⟩, ⟨areaIndex (3,4,7),false,(122709/250000)⟩, ⟨areaIndex (0,3,7),false,(142623/250000)⟩,
   ⟨areaIndex (1,3,7),true,(154581/1000000)⟩, ⟨areaIndex (4,5,7),true,(5727/31250)⟩, ⟨areaIndex (2,3,7),true,(209953/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(96243/1000000)⟩, ⟨areaIndex (2,3,4),false,(631779/1000000)⟩, ⟨areaIndex (3,4,5),false,(302753/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(301343/1000000)⟩, ⟨areaIndex (1,4,5),false,(595173/1000000)⟩, ⟨areaIndex (0,3,7),true,(14747/50000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 224, 227, 202, 23, 33, 26],⟨areaIndex (1,8,9),true,(7491/31250)⟩⟩, .regular ⟨.polynomial 31,[17, 228],⟨areaIndex (0,2,3),true,(697537/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[243, 17],⟨areaIndex (1,4,9),true,(699789/1000000)⟩⟩, .regular ⟨.polynomial 33,[19, 230],⟨areaIndex (2,3,5),true,(697537/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[221, 3, 227],⟨areaIndex (1,4,8),false,(51541/100000)⟩⟩, .regular ⟨.polynomial 35,[240, 238, 9],⟨areaIndex (2,4,5),true,(23079/62500)⟩⟩,
   .regular ⟨.polynomial 50,[12, 233, 25],⟨areaIndex (3,5,7),true,(60281/200000)⟩⟩, .regular ⟨.polynomial 6,[260, 30, 257, 256, 224],⟨areaIndex (1,2,3),true,(7197/62500)⟩⟩,
   .regular ⟨.polynomial 7,[257, 249, 8, 252, 3],⟨areaIndex (1,3,7),true,(77507/500000)⟩⟩, .regular ⟨.polynomial 37,[253, 8, 6, 250, 4],⟨areaIndex (1,7,9),true,(84761/500000)⟩⟩,
   .regular ⟨.polynomial 51,[31, 10, 267, 258, 232],⟨areaIndex (3,5,8),true,(96321/1000000)⟩⟩, .regular ⟨.polynomial 11,[9, 238, 268, 16, 13],⟨areaIndex (2,3,8),true,(4623/31250)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(4623/31250)⟩, ⟨areaIndex (3,5,8),true,(96321/1000000)⟩, ⟨areaIndex (1,7,9),true,(84761/500000)⟩,
   ⟨areaIndex (1,3,7),true,(77507/500000)⟩, ⟨areaIndex (1,2,3),true,(7197/62500)⟩, ⟨areaIndex (3,5,7),true,(60281/200000)⟩,
   ⟨areaIndex (2,4,5),true,(23079/62500)⟩, ⟨areaIndex (1,4,8),false,(51541/100000)⟩, ⟨areaIndex (2,3,5),true,(697537/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(699789/1000000)⟩, ⟨areaIndex (0,2,3),true,(697537/1000000)⟩, ⟨areaIndex (1,8,9),true,(7491/31250)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 38,[4, 242, 261, 249, 19],⟨areaIndex (1,3,9),true,(119109/1000000)⟩⟩, .regular ⟨.polynomial 12,[262, 240, 4, 215, 14],⟨areaIndex (1,3,8),true,(165189/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[278, 246, 269, 262, 24],⟨areaIndex (0,3,5),true,(61487/500000)⟩⟩, .regular ⟨.polynomial 47,[26, 249, 242, 27, 272, 250, 22],⟨areaIndex (0,7,8),true,(54847/500000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 250, 243, 10, 5, 251, 23],⟨areaIndex (5,7,8),true,(112903/1000000)⟩⟩, .regular ⟨.polynomial 42,[282, 250, 2, 269, 281, 22, 235],⟨areaIndex (0,2,7),true,(12109/125000)⟩⟩,
   .regular ⟨.polynomial 48,[283, 22, 3, 262, 282, 205, 236],⟨areaIndex (0,4,7),true,(84109/500000)⟩⟩, .regular ⟨.polynomial 20,[285, 246, 11, 3, 17, 260, 241],⟨areaIndex (2,7,8),true,(48923/500000)⟩⟩,
   .regular ⟨.polynomial 21,[250, 261, 17, 247, 7, 244, 239],⟨areaIndex (7,8,9),true,(99993/1000000)⟩⟩, .regular ⟨.polynomial 23,[243, 278, 7],⟨areaIndex (0,1,8),false,(62229/100000)⟩⟩,
   .regular ⟨.polynomial 24,[199, 6, 263],⟨areaIndex (0,1,8),true,(178659/500000)⟩⟩, .regular ⟨.polynomial 43,[5, 4, 258],⟨areaIndex (0,2,4),true,(35809/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(35809/100000)⟩, ⟨areaIndex (0,1,8),true,(178659/500000)⟩, ⟨areaIndex (0,1,8),false,(62229/100000)⟩,
   ⟨areaIndex (7,8,9),true,(99993/1000000)⟩, ⟨areaIndex (2,7,8),true,(48923/500000)⟩, ⟨areaIndex (0,4,7),true,(84109/500000)⟩,
   ⟨areaIndex (0,2,7),true,(12109/125000)⟩, ⟨areaIndex (5,7,8),true,(112903/1000000)⟩, ⟨areaIndex (0,7,8),true,(54847/500000)⟩,
   ⟨areaIndex (0,3,5),true,(61487/500000)⟩, ⟨areaIndex (1,3,8),true,(165189/1000000)⟩, ⟨areaIndex (1,3,9),true,(119109/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 49,[281, 8, 251],⟨areaIndex (0,3,7),true,(147847/500000)⟩⟩, .regular ⟨.polynomial 44,[274, 243, 33],⟨areaIndex (1,4,5),false,(594629/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 253, 9],⟨areaIndex (3,5,7),true,(18889/62500)⟩⟩, .regular ⟨.polynomial 29,[23],⟨areaIndex (3,4,5),false,(302463/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[22],⟨areaIndex (2,3,4),false,(39421/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[251, 15, 286, 6, 14, 277],⟨areaIndex (3,5,8),true,(48187/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[8, 271, 14, 207, 28, 22, 18],⟨areaIndex (2,3,7),true,(105167/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[252, 0, 6, 13, 286, 25, 263],⟨areaIndex (4,5,7),true,(91919/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[27, 256, 273, 276, 281, 18],⟨areaIndex (1,3,7),true,(155031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[219, 6, 266, 2, 254, 18],⟨areaIndex (0,3,7),false,(570013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[220, 7, 267, 3, 5, 6],⟨areaIndex (3,4,7),false,(489937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[0, 259, 262, 237, 284, 2],⟨areaIndex (1,3,8),true,(20687/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(20687/125000)⟩, ⟨areaIndex (3,4,7),false,(489937/1000000)⟩, ⟨areaIndex (0,3,7),false,(570013/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(155031/1000000)⟩, ⟨areaIndex (4,5,7),true,(91919/500000)⟩, ⟨areaIndex (2,3,7),true,(105167/500000)⟩,
   ⟨areaIndex (3,5,8),true,(48187/500000)⟩, ⟨areaIndex (2,3,4),false,(39421/62500)⟩, ⟨areaIndex (3,4,5),false,(302463/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(18889/62500)⟩, ⟨areaIndex (1,4,5),false,(594629/1000000)⟩, ⟨areaIndex (0,3,7),true,(147847/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 260, 263, 238, 23, 33, 26],⟨areaIndex (1,8,9),true,(30039/125000)⟩⟩, .regular ⟨.polynomial 31,[17, 264],⟨areaIndex (0,2,3),true,(21803/31250)⟩⟩,
   .regular ⟨.polynomial 32,[279, 17],⟨areaIndex (1,4,9),true,(699843/1000000)⟩⟩, .regular ⟨.polynomial 33,[19, 266],⟨areaIndex (2,3,5),true,(21803/31250)⟩⟩,
   .regular ⟨.polynomial 34,[257, 3, 263],⟨areaIndex (1,4,8),false,(51481/100000)⟩⟩, .regular ⟨.polynomial 35,[276, 274, 9],⟨areaIndex (2,4,5),true,(184919/500000)⟩⟩,
   .regular ⟨.polynomial 50,[12, 269, 25],⟨areaIndex (3,5,7),true,(302277/1000000)⟩⟩, .regular ⟨.polynomial 6,[296, 30, 293, 292, 260],⟨areaIndex (1,2,3),true,(57641/500000)⟩⟩,
   .regular ⟨.polynomial 7,[293, 285, 8, 288, 3],⟨areaIndex (1,3,7),true,(155267/1000000)⟩⟩, .regular ⟨.polynomial 37,[289, 8, 6, 286, 4],⟨areaIndex (1,7,9),true,(84919/500000)⟩⟩,
   .regular ⟨.polynomial 51,[31, 10, 303, 294, 268],⟨areaIndex (3,5,8),true,(96417/1000000)⟩⟩, .regular ⟨.polynomial 11,[9, 274, 304, 16, 13],⟨areaIndex (2,3,8),true,(37037/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(37037/250000)⟩, ⟨areaIndex (3,5,8),true,(96417/1000000)⟩, ⟨areaIndex (1,7,9),true,(84919/500000)⟩,
   ⟨areaIndex (1,3,7),true,(155267/1000000)⟩, ⟨areaIndex (1,2,3),true,(57641/500000)⟩, ⟨areaIndex (3,5,7),true,(302277/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(184919/500000)⟩, ⟨areaIndex (1,4,8),false,(51481/100000)⟩, ⟨areaIndex (2,3,5),true,(21803/31250)⟩,
   ⟨areaIndex (1,4,9),true,(699843/1000000)⟩, ⟨areaIndex (0,2,3),true,(21803/31250)⟩, ⟨areaIndex (1,8,9),true,(30039/125000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 38,[4, 278, 297, 285, 19],⟨areaIndex (1,3,9),true,(59663/500000)⟩⟩, .regular ⟨.polynomial 12,[298, 276, 4, 251, 14],⟨areaIndex (1,3,8),true,(165547/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[314, 282, 305, 298, 24],⟨areaIndex (0,3,5),true,(61543/500000)⟩⟩, .regular ⟨.polynomial 47,[26, 285, 278, 27, 308, 286, 22],⟨areaIndex (0,7,8),true,(11011/100000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 286, 279, 10, 5, 287, 23],⟨areaIndex (5,7,8),true,(113317/1000000)⟩⟩, .regular ⟨.polynomial 42,[318, 286, 2, 305, 317, 22, 271],⟨areaIndex (0,2,7),true,(96919/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[319, 22, 3, 298, 318, 241, 272],⟨areaIndex (0,4,7),true,(21079/125000)⟩⟩, .regular ⟨.polynomial 20,[321, 282, 11, 3, 17, 296, 277],⟨areaIndex (2,7,8),true,(97933/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[286, 297, 17, 283, 7, 280, 275],⟨areaIndex (7,8,9),true,(100023/1000000)⟩⟩, .regular ⟨.polynomial 23,[279, 314, 7],⟨areaIndex (0,1,8),false,(155483/250000)⟩⟩,
   .regular ⟨.polynomial 24,[235, 6, 299],⟨areaIndex (0,1,8),true,(178867/500000)⟩⟩, .regular ⟨.polynomial 43,[5, 4, 294],⟨areaIndex (0,2,4),true,(358551/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(358551/1000000)⟩, ⟨areaIndex (0,1,8),true,(178867/500000)⟩, ⟨areaIndex (0,1,8),false,(155483/250000)⟩,
   ⟨areaIndex (7,8,9),true,(100023/1000000)⟩, ⟨areaIndex (2,7,8),true,(97933/1000000)⟩, ⟨areaIndex (0,4,7),true,(21079/125000)⟩,
   ⟨areaIndex (0,2,7),true,(96919/1000000)⟩, ⟨areaIndex (5,7,8),true,(113317/1000000)⟩, ⟨areaIndex (0,7,8),true,(11011/100000)⟩,
   ⟨areaIndex (0,3,5),true,(61543/500000)⟩, ⟨areaIndex (1,3,8),true,(165547/1000000)⟩, ⟨areaIndex (1,3,9),true,(59663/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 49,[317, 8, 287],⟨areaIndex (0,3,7),true,(29611/100000)⟩⟩, .regular ⟨.polynomial 44,[310, 279, 33],⟨areaIndex (1,4,5),false,(594339/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 289, 9],⟨areaIndex (3,5,7),true,(151367/500000)⟩⟩, .regular ⟨.polynomial 29,[23],⟨areaIndex (3,4,5),false,(9447/31250)⟩⟩,
   .regular ⟨.polynomial 30,[22],⟨areaIndex (2,3,4),false,(315081/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[287, 15, 322, 6, 14, 313],⟨areaIndex (3,5,8),true,(19289/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[8, 307, 14, 243, 28, 22, 18],⟨areaIndex (2,3,7),true,(210543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[288, 0, 6, 13, 322, 25, 299],⟨areaIndex (4,5,7),true,(36831/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[27, 292, 309, 312, 317, 18],⟨areaIndex (1,3,7),true,(38819/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[255, 6, 302, 2, 290, 18],⟨areaIndex (0,3,7),false,(71219/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[256, 7, 303, 3, 5, 6],⟨areaIndex (3,4,7),false,(244721/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[0, 295, 298, 273, 320, 2],⟨areaIndex (1,3,8),true,(165717/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(165717/1000000)⟩, ⟨areaIndex (3,4,7),false,(244721/500000)⟩, ⟨areaIndex (0,3,7),false,(71219/125000)⟩,
   ⟨areaIndex (1,3,7),true,(38819/250000)⟩, ⟨areaIndex (4,5,7),true,(36831/200000)⟩, ⟨areaIndex (2,3,7),true,(210543/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(19289/200000)⟩, ⟨areaIndex (2,3,4),false,(315081/500000)⟩, ⟨areaIndex (3,4,5),false,(9447/31250)⟩,
   ⟨areaIndex (3,5,7),true,(151367/500000)⟩, ⟨areaIndex (1,4,5),false,(594339/1000000)⟩, ⟨areaIndex (0,3,7),true,(29611/100000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 296, 299, 274, 23, 33, 26],⟨areaIndex (1,8,9),true,(120321/500000)⟩⟩, .regular ⟨.polynomial 31,[17, 300],⟨areaIndex (0,2,3),true,(697783/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[315, 17],⟨areaIndex (1,4,9),true,(699873/1000000)⟩⟩, .regular ⟨.polynomial 33,[19, 302],⟨areaIndex (2,3,5),true,(697783/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[293, 3, 299],⟨areaIndex (1,4,8),false,(6431/12500)⟩⟩, .regular ⟨.polynomial 35,[312, 310, 9],⟨areaIndex (2,4,5),true,(74031/200000)⟩⟩,
   .regular ⟨.polynomial 50,[12, 305, 25],⟨areaIndex (3,5,7),true,(151381/500000)⟩⟩, .regular ⟨.polynomial 6,[332, 30, 329, 328, 296],⟨areaIndex (1,2,3),true,(115353/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[329, 321, 8, 324, 3],⟨areaIndex (1,3,7),true,(77703/500000)⟩⟩, .regular ⟨.polynomial 37,[325, 8, 6, 322, 4],⟨areaIndex (1,7,9),true,(42503/250000)⟩⟩,
   .regular ⟨.polynomial 51,[31, 10, 339, 330, 304],⟨areaIndex (3,5,8),true,(96469/1000000)⟩⟩, .regular ⟨.polynomial 11,[9, 310, 340, 16, 13],⟨areaIndex (2,3,8),true,(29653/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(29653/200000)⟩, ⟨areaIndex (3,5,8),true,(96469/1000000)⟩, ⟨areaIndex (1,7,9),true,(42503/250000)⟩,
   ⟨areaIndex (1,3,7),true,(77703/500000)⟩, ⟨areaIndex (1,2,3),true,(115353/1000000)⟩, ⟨areaIndex (3,5,7),true,(151381/500000)⟩,
   ⟨areaIndex (2,4,5),true,(74031/200000)⟩, ⟨areaIndex (1,4,8),false,(6431/12500)⟩, ⟨areaIndex (2,3,5),true,(697783/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(699873/1000000)⟩, ⟨areaIndex (0,2,3),true,(697783/1000000)⟩, ⟨areaIndex (1,8,9),true,(120321/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 38,[4, 314, 333, 321, 19],⟨areaIndex (1,3,9),true,(23889/200000)⟩⟩, .regular ⟨.polynomial 12,[334, 312, 4, 287, 14],⟨areaIndex (1,3,8),true,(33149/200000)⟩⟩,
   .regular ⟨.polynomial 46,[350, 318, 341, 334, 24],⟨areaIndex (0,3,5),true,(61573/500000)⟩⟩, .regular ⟨.polynomial 47,[26, 321, 314, 27, 344, 322, 22],⟨areaIndex (0,7,8),true,(5517/50000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 322, 315, 10, 5, 323, 23],⟨areaIndex (5,7,8),true,(56773/500000)⟩⟩, .regular ⟨.polynomial 42,[354, 322, 2, 341, 353, 22, 307],⟨areaIndex (0,2,7),true,(6059/62500)⟩⟩,
   .regular ⟨.polynomial 48,[355, 22, 3, 334, 354, 277, 308],⟨areaIndex (0,4,7),true,(168861/1000000)⟩⟩, .regular ⟨.polynomial 20,[357, 318, 11, 3, 17, 332, 313],⟨areaIndex (2,7,8),true,(97981/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[322, 333, 17, 319, 7, 316, 311],⟨areaIndex (7,8,9),true,(100039/1000000)⟩⟩, .regular ⟨.polynomial 23,[315, 350, 7],⟨areaIndex (0,1,8),false,(310867/500000)⟩⟩,
   .regular ⟨.polynomial 24,[271, 6, 335],⟨areaIndex (0,1,8),true,(89491/250000)⟩⟩, .regular ⟨.polynomial 43,[5, 4, 330],⟨areaIndex (0,2,4),true,(71761/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(71761/200000)⟩, ⟨areaIndex (0,1,8),true,(89491/250000)⟩, ⟨areaIndex (0,1,8),false,(310867/500000)⟩,
   ⟨areaIndex (7,8,9),true,(100039/1000000)⟩, ⟨areaIndex (2,7,8),true,(97981/1000000)⟩, ⟨areaIndex (0,4,7),true,(168861/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(6059/62500)⟩, ⟨areaIndex (5,7,8),true,(56773/500000)⟩, ⟨areaIndex (0,7,8),true,(5517/50000)⟩,
   ⟨areaIndex (0,3,5),true,(61573/500000)⟩, ⟨areaIndex (1,3,8),true,(33149/200000)⟩, ⟨areaIndex (1,3,9),true,(23889/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 49,[353, 8, 323],⟨areaIndex (0,3,7),true,(14817/50000)⟩⟩, .regular ⟨.polynomial 45,[14, 324, 8],⟨areaIndex (3,5,7),true,(60603/200000)⟩⟩,
   .regular ⟨.polynomial 29,[22],⟨areaIndex (3,4,5),false,(302217/1000000)⟩⟩, .regular ⟨.polynomial 30,[21],⟨areaIndex (2,3,4),false,(125969/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[322, 14, 357, 5, 13, 348],⟨areaIndex (3,5,8),true,(24121/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[7, 342, 13, 278, 27, 21, 17],⟨areaIndex (2,3,7),true,(105329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[323, 0, 5, 12, 357, 24, 334],⟨areaIndex (4,5,7),true,(18433/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[26, 327, 344, 347, 352, 17],⟨areaIndex (1,3,7),true,(155411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[290, 6, 337, 2, 325, 17],⟨areaIndex (0,3,7),false,(71201/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[291, 7, 338, 3, 5, 6],⟨areaIndex (3,4,7),false,(48917/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[0, 330, 333, 308, 355, 2],⟨areaIndex (1,3,8),true,(82919/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 331, 334, 309, 22, 32, 25],⟨areaIndex (1,8,9),true,(240823/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(240823/1000000)⟩, ⟨areaIndex (1,3,8),true,(82919/500000)⟩, ⟨areaIndex (3,4,7),false,(48917/100000)⟩,
   ⟨areaIndex (0,3,7),false,(71201/125000)⟩, ⟨areaIndex (1,3,7),true,(155411/1000000)⟩, ⟨areaIndex (4,5,7),true,(18433/100000)⟩,
   ⟨areaIndex (2,3,7),true,(105329/500000)⟩, ⟨areaIndex (3,5,8),true,(24121/250000)⟩, ⟨areaIndex (2,3,4),false,(125969/200000)⟩,
   ⟨areaIndex (3,4,5),false,(302217/1000000)⟩, ⟨areaIndex (3,5,7),true,(60603/200000)⟩, ⟨areaIndex (0,3,7),true,(14817/50000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 31,[16, 335],⟨areaIndex (0,2,3),true,(697831/1000000)⟩⟩, .regular ⟨.polynomial 32,[350, 16],⟨areaIndex (1,4,9),true,(699889/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[18, 337],⟨areaIndex (2,3,5),true,(697831/1000000)⟩⟩, .regular ⟨.polynomial 34,[328, 3, 334],⟨areaIndex (1,4,8),false,(514299/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[347, 345, 9],⟨areaIndex (2,4,5),true,(37033/100000)⟩⟩, .regular ⟨.polynomial 50,[12, 340, 24],⟨areaIndex (3,5,7),true,(30303/100000)⟩⟩,
   .regular ⟨.polynomial 6,[367, 29, 364, 363, 331],⟨areaIndex (1,2,3),true,(1803/15625)⟩⟩, .regular ⟨.polynomial 7,[364, 356, 8, 359, 3],⟨areaIndex (1,3,7),true,(155483/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[360, 8, 6, 357, 4],⟨areaIndex (1,7,9),true,(170107/1000000)⟩⟩, .regular ⟨.polynomial 51,[30, 10, 374, 365, 339],⟨areaIndex (3,5,8),true,(96497/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[9, 345, 375, 16, 13],⟨areaIndex (2,3,8),true,(148329/1000000)⟩⟩, .regular ⟨.polynomial 38,[4, 349, 368, 356, 19],⟨areaIndex (1,3,9),true,(119511/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(119511/1000000)⟩, ⟨areaIndex (2,3,8),true,(148329/1000000)⟩, ⟨areaIndex (3,5,8),true,(96497/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(170107/1000000)⟩, ⟨areaIndex (1,3,7),true,(155483/1000000)⟩, ⟨areaIndex (1,2,3),true,(1803/15625)⟩,
   ⟨areaIndex (3,5,7),true,(30303/100000)⟩, ⟨areaIndex (2,4,5),true,(37033/100000)⟩, ⟨areaIndex (1,4,8),false,(514299/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(697831/1000000)⟩, ⟨areaIndex (1,4,9),true,(699889/1000000)⟩, ⟨areaIndex (0,2,3),true,(697831/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 12,[369, 347, 4, 322, 14],⟨areaIndex (1,3,8),true,(82927/500000)⟩⟩, .regular ⟨.polynomial 47,[24, 355, 348, 25, 378, 356, 21],⟨areaIndex (0,7,8),true,(110467/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 356, 349, 9, 4, 357, 22],⟨areaIndex (5,7,8),true,(113673/1000000)⟩⟩, .regular ⟨.polynomial 23,[345, 380, 2],⟨areaIndex (0,1,8),false,(4973/8000)⟩⟩,
   .regular ⟨.polynomial 24,[301, 2, 365],⟨areaIndex (0,1,8),true,(358091/1000000)⟩⟩, .regular ⟨.polynomial 49,[382, 3, 352],⟨areaIndex (0,3,7),true,(296467/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 353, 3],⟨areaIndex (3,5,7),true,(30317/100000)⟩⟩, .regular ⟨.polynomial 29,[16],⟨areaIndex (3,4,5),false,(302169/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[15],⟨areaIndex (2,3,4),false,(62967/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[5, 370, 7, 306, 20, 14, 10],⟨areaIndex (2,3,7),true,(105361/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[18, 354, 371, 374, 379, 9],⟨areaIndex (1,3,7),true,(77743/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[317, 4, 364, 1, 2, 3],⟨areaIndex (3,4,7),false,(489019/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(489019/1000000)⟩, ⟨areaIndex (1,3,7),true,(77743/500000)⟩, ⟨areaIndex (2,3,7),true,(105361/500000)⟩,
   ⟨areaIndex (2,3,4),false,(62967/100000)⟩, ⟨areaIndex (3,4,5),false,(302169/1000000)⟩, ⟨areaIndex (3,5,7),true,(30317/100000)⟩,
   ⟨areaIndex (0,3,7),true,(296467/1000000)⟩, ⟨areaIndex (0,1,8),true,(358091/1000000)⟩, ⟨areaIndex (0,1,8),false,(4973/8000)⟩,
   ⟨areaIndex (5,7,8),true,(113673/1000000)⟩, ⟨areaIndex (0,7,8),true,(110467/1000000)⟩, ⟨areaIndex (1,3,8),true,(82927/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[0, 356, 359, 334, 17, 385, 384],⟨areaIndex (1,2,8),true,(132631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 357, 360, 335, 13, 23, 16],⟨areaIndex (1,8,9),true,(60231/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(60231/250000)⟩, ⟨areaIndex (1,2,8),true,(132631/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(358091/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(697831/1000000)⟩, ⟨areaIndex (0,3,7),true,(296467/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(132631/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,3,7),true,(77743/500000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(699889/1000000)⟩, ⟨areaIndex (1,7,9),true,(170107/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(60231/250000)⟩, ⟨areaIndex (2,3,7),true,(105361/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(37033/100000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state29.contains) = true := by decide +kernel
  intro e he
  exact hb30 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmmpmpmmpStage0
