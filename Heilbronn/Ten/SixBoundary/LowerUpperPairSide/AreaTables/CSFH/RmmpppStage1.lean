module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmmppp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmpppStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((194461/500000),(168467/200000)), ((15219/100000),(589857/1000000)), ((6939/12500),(880669/1000000)), ((286699/500000),(907/1000)), ((6939/12500),(880669/1000000)), ((286699/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((33143/125000),(787669/1000000)), ((127659/1000000),(601947/1000000)), ((15219/100000),(595311/1000000)), ((339669/1000000),(787833/1000000)), ((358607/500000),(1)), ((127659/1000000),(269499/500000))]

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
   Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,8) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(880669/1000000)⟩, ⟨areaIndex (0,3,9),false,(779341/1000000)⟩, ⟨areaIndex (0,2,9),false,(8424332057/12500000000)⟩,
   ⟨areaIndex (0,2,4),false,(880669/1000000)⟩, ⟨areaIndex (0,2,3),false,(179856692177/200000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,4),true,(119331/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(20143307823/200000000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (880669/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (779341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (8424332057/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (880669/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179856692177/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (119331/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (20143307823/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,1,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,2,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,2,3,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 2 4 5 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 3 1 2 5 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 3 1 5 7 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 3 2 4 8 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 3 2 5 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 3 2 5 7 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 4 0 3 5 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 4 0 3 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 4 5 0 2 3 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 5 7 0 2 4 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,2,3,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,3,8,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,4,8,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,3,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (2,4,5,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (4,5,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def terms27 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,2,3) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,2,9) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,3,9) 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (2,4,5) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,8,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 0 8 2 3 4 5

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 0 9 2 3 7 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 0 9 2 4 7 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 1 3 0 2 7 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 7 8 0 2 4 5

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 7 8 1 2 3 5

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (0,3,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (2,4,7,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def terms43 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((-1),[(0,7,8)]), ((-1),[(1,7,8)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation45 : Relation := .fan (2,3,8) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 4 8 0 2 3 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   clause43_holds S hs,
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 47, 24],⟨areaIndex (0,3,7),false,(694479/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 47, 38],⟨areaIndex (1,3,8),false,(694479/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 44, 36],⟨areaIndex (2,4,8),false,(694669/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 21, 19],⟨areaIndex (4,5,7),false,(694669/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 33, 45, 41, 5],⟨areaIndex (0,2,8),true,(116109/1000000)⟩⟩, .regular ⟨.polynomial 5,[55, 25, 50, 31, 7],⟨areaIndex (1,2,3),true,(543/5000)⟩⟩,
   .regular ⟨.polynomial 6,[50, 26, 47, 28, 10],⟨areaIndex (2,4,9),true,(13599/125000)⟩⟩, .regular ⟨.polynomial 7,[51, 21, 2, 25, 4],⟨areaIndex (0,2,7),true,(54227/500000)⟩⟩,
   .regular ⟨.polynomial 8,[27, 22, 26, 23, 5],⟨areaIndex (2,5,7),true,(1317/12500)⟩⟩, .regular ⟨.polynomial 9,[54, 33, 47, 3, 14],⟨areaIndex (2,3,7),true,(21543/200000)⟩⟩,
   .regular ⟨.polynomial 10,[45, 27, 44, 29, 13],⟨areaIndex (4,5,8),true,(411/4000)⟩⟩, .regular ⟨.polynomial 11,[18, 55, 19, 54, 0, 3, 7],⟨areaIndex (0,2,8),true,(60701/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(60701/500000)⟩, ⟨areaIndex (4,5,8),true,(411/4000)⟩, ⟨areaIndex (2,3,7),true,(21543/200000)⟩,
   ⟨areaIndex (2,5,7),true,(1317/12500)⟩, ⟨areaIndex (0,2,7),true,(54227/500000)⟩, ⟨areaIndex (2,4,9),true,(13599/125000)⟩,
   ⟨areaIndex (1,2,3),true,(543/5000)⟩, ⟨areaIndex (0,2,8),true,(116109/1000000)⟩, ⟨areaIndex (4,5,7),false,(694669/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(694669/1000000)⟩, ⟨areaIndex (1,3,8),false,(694479/1000000)⟩, ⟨areaIndex (0,3,7),false,(694479/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[40, 50, 3, 61, 39, 51, 16],⟨areaIndex (1,5,7),true,(119779/1000000)⟩⟩, .regular ⟨.polynomial 13,[0, 50, 20, 62, 36, 52, 12],⟨areaIndex (1,5,8),true,(121429/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[31, 50, 27, 54, 7, 51, 18],⟨areaIndex (4,8,9),true,(4033/31250)⟩⟩, .regular ⟨.polynomial 15,[6, 52, 22, 60, 29, 54, 14],⟨areaIndex (2,5,8),true,(59749/500000)⟩⟩,
   .regular ⟨.polynomial 16,[23, 10, 30, 41, 0, 40, 14],⟨areaIndex (2,5,7),true,(123481/1000000)⟩⟩, .regular ⟨.polynomial 17,[56, 34, 49, 39, 54, 36, 20],⟨areaIndex (3,5,8),true,(115351/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[55, 11, 47, 40, 54, 35, 21],⟨areaIndex (3,8,9),true,(56239/500000)⟩⟩, .regular ⟨.polynomial 19,[40, 54, 56, 38, 7, 31, 23],⟨areaIndex (4,5,8),true,(56589/500000)⟩⟩,
   .regular ⟨.polynomial 20,[64, 27, 37, 53, 54, 3, 16],⟨areaIndex (0,2,8),true,(146793/1000000)⟩⟩, .regular ⟨.polynomial 21,[25, 0, 58],⟨areaIndex (2,3,8),false,(659491/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[59, 51, 3],⟨areaIndex (0,3,9),true,(149239/500000)⟩⟩, .regular ⟨.polynomial 23,[57, 52, 8],⟨areaIndex (0,4,9),true,(19691/62500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(19691/62500)⟩, ⟨areaIndex (0,3,9),true,(149239/500000)⟩, ⟨areaIndex (2,3,8),false,(659491/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(146793/1000000)⟩, ⟨areaIndex (4,5,8),true,(56589/500000)⟩, ⟨areaIndex (3,8,9),true,(56239/500000)⟩,
   ⟨areaIndex (3,5,8),true,(115351/1000000)⟩, ⟨areaIndex (2,5,7),true,(123481/1000000)⟩, ⟨areaIndex (2,5,8),true,(59749/500000)⟩,
   ⟨areaIndex (4,8,9),true,(4033/31250)⟩, ⟨areaIndex (1,5,8),true,(121429/1000000)⟩, ⟨areaIndex (1,5,7),true,(119779/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[14, 38, 33],⟨areaIndex (2,3,8),true,(58743/200000)⟩⟩, .regular ⟨.polynomial 25,[25, 43, 8],⟨areaIndex (4,5,7),false,(166047/250000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 34, 33],⟨areaIndex (4,5,7),true,(149589/500000)⟩⟩, .regular ⟨.polynomial 27,[21],⟨areaIndex (1,2,5),true,(543/5000)⟩⟩,
   .regular ⟨.polynomial 28,[40],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 29,[48],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[34, 5, 67, 9, 35, 24],⟨areaIndex (1,3,8),false,(634469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[35, 6, 68, 10, 66, 50, 43],⟨areaIndex (4,5,8),true,(9697/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[35, 49, 66, 11, 9, 52, 42],⟨areaIndex (3,8,9),true,(9881/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[2, 42, 56, 57, 59, 53, 46],⟨areaIndex (2,7,9),true,(120263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[5, 16, 18, 9, 84, 83, 82],⟨areaIndex (0,1,8),true,(86091/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[13, 44, 49, 25, 85, 84, 0],⟨areaIndex (0,1,7),true,(47671/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(47671/250000)⟩, ⟨areaIndex (0,1,8),true,(86091/500000)⟩, ⟨areaIndex (2,7,9),true,(120263/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(9881/62500)⟩, ⟨areaIndex (4,5,8),true,(9697/62500)⟩, ⟨areaIndex (1,3,8),false,(634469/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(543/5000)⟩,
   ⟨areaIndex (4,5,7),true,(149589/500000)⟩, ⟨areaIndex (4,5,7),false,(166047/250000)⟩, ⟨areaIndex (2,3,8),true,(58743/200000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[14, 45, 50, 26, 8, 61, 22],⟨areaIndex (1,5,7),true,(193247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[37, 10, 20, 55, 8, 49],⟨areaIndex (3,5,7),false,(671007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[38, 6, 22, 55, 38],⟨areaIndex (2,4,8),false,(606019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[0, 47, 53, 57, 83, 18],⟨areaIndex (0,2,7),true,(32257/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[1, 48, 54, 58, 59, 24],⟨areaIndex (2,5,7),true,(124839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 48, 50, 23, 90, 89, 5],⟨areaIndex (0,1,8),true,(193089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[16, 49, 50, 10, 86, 85, 2],⟨areaIndex (0,2,8),true,(5799/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[17, 50, 51, 11, 62, 2],⟨areaIndex (2,5,8),true,(1974/15625)⟩⟩,
   .regular ⟨.polynomial 0,[49, 8, 68],⟨areaIndex (0,3,7),false,(119359/200000)⟩⟩, .regular ⟨.polynomial 1,[50, 3, 82],⟨areaIndex (1,3,8),false,(59439/100000)⟩⟩,
   .regular ⟨.polynomial 30,[50, 3, 83],⟨areaIndex (2,3,8),false,(155179/250000)⟩⟩, .regular ⟨.polynomial 31,[7, 77, 13],⟨areaIndex (0,2,9),true,(342291/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(342291/1000000)⟩, ⟨areaIndex (2,3,8),false,(155179/250000)⟩, ⟨areaIndex (1,3,8),false,(59439/100000)⟩,
   ⟨areaIndex (0,3,7),false,(119359/200000)⟩, ⟨areaIndex (2,5,8),true,(1974/15625)⟩, ⟨areaIndex (0,2,8),true,(5799/31250)⟩,
   ⟨areaIndex (0,1,8),true,(193089/1000000)⟩, ⟨areaIndex (2,5,7),true,(124839/1000000)⟩, ⟨areaIndex (0,2,7),true,(32257/250000)⟩,
   ⟨areaIndex (2,4,8),false,(606019/1000000)⟩, ⟨areaIndex (3,5,7),false,(671007/1000000)⟩, ⟨areaIndex (1,5,7),true,(193247/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[85, 77, 15],⟨areaIndex (0,3,9),true,(10753/31250)⟩⟩, .regular ⟨.polynomial 33,[49, 5, 17],⟨areaIndex (2,4,8),false,(599181/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[64, 16, 56],⟨areaIndex (2,8,9),true,(306263/1000000)⟩⟩, .regular ⟨.polynomial 6,[95, 71, 3, 73, 55],⟨areaIndex (2,4,9),true,(11719/100000)⟩⟩,
   .regular ⟨.polynomial 8,[71, 66, 70, 8, 2],⟨areaIndex (2,5,7),true,(5093/40000)⟩⟩, .regular ⟨.polynomial 13,[16, 90, 60, 102, 76, 92, 8],⟨areaIndex (1,5,8),true,(76377/500000)⟩⟩,
   .regular ⟨.polynomial 14,[71, 5, 3, 94, 2, 91, 58],⟨areaIndex (4,8,9),true,(76587/500000)⟩⟩, .regular ⟨.polynomial 15,[2, 92, 62, 100, 69, 94, 10],⟨areaIndex (2,5,8),true,(142481/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[78, 88, 68, 13, 75, 93, 27],⟨areaIndex (0,4,8),true,(51211/500000)⟩⟩, .regular ⟨.polynomial 36,[47, 86, 71, 8, 32, 87, 59],⟨areaIndex (3,7,8),true,(102877/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[76, 87, 72, 34, 75, 88, 60],⟨areaIndex (4,7,8),true,(94809/1000000)⟩⟩, .regular ⟨.polynomial 38,[73, 108, 90, 53, 16, 83, 13],⟨areaIndex (0,2,7),true,(154611/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(154611/1000000)⟩, ⟨areaIndex (4,7,8),true,(94809/1000000)⟩, ⟨areaIndex (3,7,8),true,(102877/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(51211/500000)⟩, ⟨areaIndex (2,5,8),true,(142481/1000000)⟩, ⟨areaIndex (4,8,9),true,(76587/500000)⟩,
   ⟨areaIndex (1,5,8),true,(76377/500000)⟩, ⟨areaIndex (2,5,7),true,(5093/40000)⟩, ⟨areaIndex (2,4,9),true,(11719/100000)⟩,
   ⟨areaIndex (2,8,9),true,(306263/1000000)⟩, ⟨areaIndex (2,4,8),false,(599181/1000000)⟩, ⟨areaIndex (0,3,9),true,(10753/31250)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 16,[67, 54, 74, 85, 4, 84, 14],⟨areaIndex (2,5,7),true,(14787/100000)⟩⟩, .regular ⟨.polynomial 39,[105, 68, 96, 75, 104, 2, 61],⟨areaIndex (0,7,8),true,(291/3125)⟩⟩,
   .regular ⟨.polynomial 40,[56, 69, 87, 76, 34, 4, 33],⟨areaIndex (1,7,8),true,(94613/1000000)⟩⟩, .regular ⟨.polynomial 41,[100, 1, 5],⟨areaIndex (0,3,7),true,(288997/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[7, 93, 9],⟨areaIndex (0,4,9),true,(87149/250000)⟩⟩, .regular ⟨.polynomial 25,[65, 83, 4],⟨areaIndex (4,5,7),false,(639799/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[84, 80, 7],⟨areaIndex (2,4,8),true,(280809/1000000)⟩⟩, .regular ⟨.polynomial 26,[35, 8, 74],⟨areaIndex (4,5,7),true,(342961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[73, 92, 4, 32, 113, 62],⟨areaIndex (2,3,7),true,(27237/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[72, 2, 12, 26, 20, 89, 79],⟨areaIndex (3,8,9),true,(21633/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[24, 12, 7, 94, 96, 90, 19],⟨areaIndex (2,7,9),true,(126367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[24, 13, 85, 2, 121, 120, 29],⟨areaIndex (0,1,7),true,(200613/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(200613/1000000)⟩, ⟨areaIndex (2,7,9),true,(126367/1000000)⟩, ⟨areaIndex (3,8,9),true,(21633/125000)⟩,
   ⟨areaIndex (2,3,7),true,(27237/250000)⟩, ⟨areaIndex (4,5,7),true,(342961/1000000)⟩, ⟨areaIndex (2,4,8),true,(280809/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(639799/1000000)⟩, ⟨areaIndex (0,4,9),true,(87149/250000)⟩, ⟨areaIndex (0,3,7),true,(288997/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(94613/1000000)⟩, ⟨areaIndex (0,7,8),true,(291/3125)⟩, ⟨areaIndex (2,5,7),true,(14787/100000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[25, 14, 86, 3, 44, 97, 18],⟨areaIndex (1,5,7),true,(102029/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[73, 5, 12, 91, 44, 85],⟨areaIndex (3,5,7),false,(643313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[0, 81, 16, 56, 123, 122, 2],⟨areaIndex (0,1,8),true,(99589/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[9, 82, 16, 43, 119, 118, 15],⟨areaIndex (0,2,8),true,(1953/10000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 13],⟨areaIndex (0,1,3),true,(694583/1000000)⟩⟩, .regular ⟨.polynomial 44,[14, 84],⟨areaIndex (1,3,5),true,(694463/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[83, 6, 102],⟨areaIndex (0,3,7),false,(293433/500000)⟩⟩, .regular ⟨.polynomial 1,[84, 4, 116],⟨areaIndex (1,3,8),false,(588301/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[84, 4, 117],⟨areaIndex (2,3,8),false,(76373/125000)⟩⟩, .regular ⟨.polynomial 31,[21, 111, 10],⟨areaIndex (0,2,9),true,(186989/500000)⟩⟩,
   .regular ⟨.polynomial 32,[119, 111, 12],⟨areaIndex (0,3,9),true,(44883/125000)⟩⟩, .regular ⟨.polynomial 45,[14, 97, 25],⟨areaIndex (2,3,8),true,(12193/40000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(12193/40000)⟩, ⟨areaIndex (0,3,9),true,(44883/125000)⟩, ⟨areaIndex (0,2,9),true,(186989/500000)⟩,
   ⟨areaIndex (2,3,8),false,(76373/125000)⟩, ⟨areaIndex (1,3,8),false,(588301/1000000)⟩, ⟨areaIndex (0,3,7),false,(293433/500000)⟩,
   ⟨areaIndex (1,3,5),true,(694463/1000000)⟩, ⟨areaIndex (0,1,3),true,(694583/1000000)⟩, ⟨areaIndex (0,2,8),true,(1953/10000)⟩,
   ⟨areaIndex (0,1,8),true,(99589/500000)⟩, ⟨areaIndex (3,5,7),false,(643313/1000000)⟩, ⟨areaIndex (1,5,7),true,(102029/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 34,[98, 13, 90],⟨areaIndex (2,8,9),true,(312367/1000000)⟩⟩, .regular ⟨.polynomial 13,[12, 122, 92, 8, 22, 124, 6],⟨areaIndex (1,5,8),true,(157399/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[25, 123, 93, 131, 100, 125, 7],⟨areaIndex (2,5,8),true,(148147/1000000)⟩⟩, .regular ⟨.polynomial 35,[109, 119, 99, 11, 106, 124, 58],⟨areaIndex (0,4,8),true,(5171/50000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 117, 102, 5, 4, 118, 90],⟨areaIndex (3,7,8),true,(53323/500000)⟩⟩, .regular ⟨.polynomial 37,[107, 118, 103, 24, 22, 119, 91],⟨areaIndex (4,7,8),true,(49843/500000)⟩⟩,
   .regular ⟨.polynomial 38,[104, 13, 28, 84, 14, 114, 10],⟨areaIndex (0,2,7),true,(19733/125000)⟩⟩, .regular ⟨.polynomial 16,[98, 85, 105, 13, 4, 115, 11],⟨areaIndex (2,5,7),true,(150369/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[131, 25, 124, 114, 129, 111, 95],⟨areaIndex (3,5,8),true,(57771/500000)⟩⟩, .regular ⟨.polynomial 46,[113, 5, 10, 26, 11, 104, 97],⟨areaIndex (4,8,9),true,(161491/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[138, 101, 129, 108, 137, 4, 94],⟨areaIndex (0,7,8),true,(18727/200000)⟩⟩, .regular ⟨.polynomial 40,[89, 102, 17, 109, 67, 6, 66],⟨areaIndex (1,7,8),true,(11889/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(11889/125000)⟩, ⟨areaIndex (0,7,8),true,(18727/200000)⟩, ⟨areaIndex (4,8,9),true,(161491/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(57771/500000)⟩, ⟨areaIndex (2,5,7),true,(150369/1000000)⟩, ⟨areaIndex (0,2,7),true,(19733/125000)⟩,
   ⟨areaIndex (4,7,8),true,(49843/500000)⟩, ⟨areaIndex (3,7,8),true,(53323/500000)⟩, ⟨areaIndex (0,4,8),true,(5171/50000)⟩,
   ⟨areaIndex (2,5,8),true,(148147/1000000)⟩, ⟨areaIndex (1,5,8),true,(157399/1000000)⟩, ⟨areaIndex (2,8,9),true,(312367/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 41,[133, 1, 7],⟨areaIndex (0,3,7),true,(293281/1000000)⟩⟩, .regular ⟨.polynomial 23,[9, 126, 3],⟨areaIndex (0,4,9),true,(357911/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[29, 112, 9],⟨areaIndex (2,3,8),true,(154297/500000)⟩⟩, .regular ⟨.polynomial 25,[99, 117, 7],⟨areaIndex (4,5,7),false,(6373/10000)⟩⟩,
   .regular ⟨.polynomial 42,[118, 114, 10],⟨areaIndex (2,4,8),true,(142843/500000)⟩⟩, .regular ⟨.polynomial 26,[69, 11, 108],⟨areaIndex (4,5,7),true,(173919/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[107, 126, 5, 30, 147, 96],⟨areaIndex (2,3,7),true,(109477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[107, 4, 140, 27, 108, 97],⟨areaIndex (1,3,8),false,(18343/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[107, 3, 16, 28, 21, 124, 114],⟨areaIndex (3,8,9),true,(17931/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[1, 16, 9, 129, 131, 125, 20],⟨areaIndex (2,7,9),true,(31939/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[25, 17, 120, 3, 156, 29, 31],⟨areaIndex (0,1,7),true,(101797/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[26, 18, 121, 4, 79, 29, 21],⟨areaIndex (1,5,7),true,(5163/25000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(5163/25000)⟩, ⟨areaIndex (0,1,7),true,(101797/500000)⟩, ⟨areaIndex (2,7,9),true,(31939/250000)⟩,
   ⟨areaIndex (3,8,9),true,(17931/100000)⟩, ⟨areaIndex (1,3,8),false,(18343/31250)⟩, ⟨areaIndex (2,3,7),true,(109477/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(173919/500000)⟩, ⟨areaIndex (2,4,8),true,(142843/500000)⟩, ⟨areaIndex (4,5,7),false,(6373/10000)⟩,
   ⟨areaIndex (2,3,8),true,(154297/500000)⟩, ⟨areaIndex (0,4,9),true,(357911/1000000)⟩, ⟨areaIndex (0,3,7),true,(293281/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[108, 6, 16, 126, 79, 120],⟨areaIndex (3,5,7),false,(160119/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[0, 116, 20, 16, 32, 157, 2],⟨areaIndex (0,1,8),true,(200303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[10, 117, 20, 78, 154, 153, 19],⟨areaIndex (0,2,8),true,(98247/500000)⟩⟩, .regular ⟨.polynomial 43,[16, 15],⟨areaIndex (0,1,3),true,(695597/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 119],⟨areaIndex (1,3,5),true,(347481/500000)⟩⟩, .regular ⟨.polynomial 0,[118, 6, 137],⟨areaIndex (0,3,7),false,(116777/200000)⟩⟩,
   .regular ⟨.polynomial 30,[118, 3, 151],⟨areaIndex (2,3,8),false,(60979/100000)⟩⟩, .regular ⟨.polynomial 31,[24, 145, 9],⟨areaIndex (0,2,9),true,(18931/50000)⟩⟩,
   .regular ⟨.polynomial 32,[153, 145, 11],⟨areaIndex (0,3,9),true,(36531/100000)⟩⟩, .regular ⟨.polynomial 45,[14, 131, 28],⟨areaIndex (2,3,8),true,(309123/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[132, 12, 124],⟨areaIndex (2,8,9),true,(78439/250000)⟩⟩, .regular ⟨.polynomial 13,[11, 156, 126, 7, 23, 158, 5],⟨areaIndex (1,5,8),true,(39709/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(39709/250000)⟩, ⟨areaIndex (2,8,9),true,(78439/250000)⟩, ⟨areaIndex (2,3,8),true,(309123/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(36531/100000)⟩, ⟨areaIndex (0,2,9),true,(18931/50000)⟩, ⟨areaIndex (2,3,8),false,(60979/100000)⟩,
   ⟨areaIndex (0,3,7),false,(116777/200000)⟩, ⟨areaIndex (1,3,5),true,(347481/500000)⟩, ⟨areaIndex (0,1,3),true,(695597/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(98247/500000)⟩, ⟨areaIndex (0,1,8),true,(200303/1000000)⟩, ⟨areaIndex (3,5,7),false,(160119/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 15,[28, 157, 127, 165, 134, 159, 6],⟨areaIndex (2,5,8),true,(74651/500000)⟩⟩, .regular ⟨.polynomial 35,[143, 153, 133, 10, 140, 158, 92],⟨areaIndex (0,4,8),true,(103543/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 151, 136, 5, 4, 152, 124],⟨areaIndex (3,7,8),true,(54087/500000)⟩⟩, .regular ⟨.polynomial 37,[141, 152, 137, 25, 22, 153, 125],⟨areaIndex (4,7,8),true,(20329/200000)⟩⟩,
   .regular ⟨.polynomial 38,[138, 12, 29, 118, 13, 148, 20],⟨areaIndex (0,2,7),true,(79333/500000)⟩⟩, .regular ⟨.polynomial 16,[132, 119, 139, 12, 4, 149, 21],⟨areaIndex (2,5,7),true,(15097/100000)⟩⟩,
   .regular ⟨.polynomial 17,[165, 25, 158, 148, 163, 145, 129],⟨areaIndex (3,5,8),true,(116057/1000000)⟩⟩, .regular ⟨.polynomial 46,[147, 5, 10, 26, 11, 138, 131],⟨areaIndex (4,8,9),true,(33183/200000)⟩⟩,
   .regular ⟨.polynomial 39,[172, 135, 163, 142, 171, 4, 128],⟨areaIndex (0,7,8),true,(46921/500000)⟩⟩, .regular ⟨.polynomial 40,[123, 136, 16, 143, 101, 6, 100],⟨areaIndex (1,7,8),true,(47673/500000)⟩⟩,
   .regular ⟨.polynomial 41,[167, 1, 7],⟨areaIndex (0,3,7),true,(36877/125000)⟩⟩, .regular ⟨.polynomial 23,[9, 160, 3],⟨areaIndex (0,4,9),true,(181229/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(181229/500000)⟩, ⟨areaIndex (0,3,7),true,(36877/125000)⟩, ⟨areaIndex (1,7,8),true,(47673/500000)⟩,
   ⟨areaIndex (0,7,8),true,(46921/500000)⟩, ⟨areaIndex (4,8,9),true,(33183/200000)⟩, ⟨areaIndex (3,5,8),true,(116057/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(15097/100000)⟩, ⟨areaIndex (0,2,7),true,(79333/500000)⟩, ⟨areaIndex (4,7,8),true,(20329/200000)⟩,
   ⟨areaIndex (3,7,8),true,(54087/500000)⟩, ⟨areaIndex (0,4,8),true,(103543/1000000)⟩, ⟨areaIndex (2,5,8),true,(74651/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 24,[29, 146, 9],⟨areaIndex (2,3,8),true,(310651/1000000)⟩⟩, .regular ⟨.polynomial 25,[133, 151, 7],⟨areaIndex (4,5,7),false,(636699/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[152, 148, 10],⟨areaIndex (2,4,8),true,(57529/200000)⟩⟩, .regular ⟨.polynomial 26,[103, 11, 142],⟨areaIndex (4,5,7),true,(349797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[141, 160, 5, 29, 181, 130],⟨areaIndex (2,3,7),true,(109691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[141, 4, 174, 26, 142, 131],⟨areaIndex (1,3,8),false,(585807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[141, 3, 16, 27, 21, 158, 148],⟨areaIndex (3,8,9),true,(90971/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[1, 16, 9, 163, 165, 159, 20],⟨areaIndex (2,7,9),true,(64023/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[25, 17, 154, 3, 190, 28, 30],⟨areaIndex (0,1,7),true,(51051/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[26, 18, 155, 4, 113, 28, 21],⟨areaIndex (1,5,7),true,(207063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[142, 6, 16, 160, 113, 154],⟨areaIndex (3,5,7),false,(639793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[0, 150, 20, 16, 31, 191, 2],⟨areaIndex (0,1,8),true,(40153/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(40153/200000)⟩, ⟨areaIndex (3,5,7),false,(639793/1000000)⟩, ⟨areaIndex (1,5,7),true,(207063/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(51051/250000)⟩, ⟨areaIndex (2,7,9),true,(64023/500000)⟩, ⟨areaIndex (3,8,9),true,(90971/500000)⟩,
   ⟨areaIndex (1,3,8),false,(585807/1000000)⟩, ⟨areaIndex (2,3,7),true,(109691/1000000)⟩, ⟨areaIndex (4,5,7),true,(349797/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(57529/200000)⟩, ⟨areaIndex (4,5,7),false,(636699/1000000)⟩, ⟨areaIndex (2,3,8),true,(310651/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[10, 151, 20, 112, 188, 187, 19],⟨areaIndex (0,2,8),true,(196787/1000000)⟩⟩, .regular ⟨.polynomial 43,[16, 15],⟨areaIndex (0,1,3),true,(348019/500000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 153],⟨areaIndex (1,3,5),true,(173799/250000)⟩⟩, .regular ⟨.polynomial 0,[152, 6, 171],⟨areaIndex (0,3,7),false,(23331/40000)⟩⟩,
   .regular ⟨.polynomial 30,[152, 3, 185],⟨areaIndex (2,3,8),false,(609497/1000000)⟩⟩, .regular ⟨.polynomial 31,[24, 179, 9],⟨areaIndex (0,2,9),true,(5933/15625)⟩⟩,
   .regular ⟨.polynomial 32,[187, 179, 11],⟨areaIndex (0,3,9),true,(183971/500000)⟩⟩, .regular ⟨.polynomial 45,[14, 165, 28],⟨areaIndex (2,3,8),true,(62173/200000)⟩⟩,
   .regular ⟨.polynomial 34,[166, 12, 158],⟨areaIndex (2,8,9),true,(157023/500000)⟩⟩, .regular ⟨.polynomial 13,[11, 190, 160, 7, 23, 192, 5],⟨areaIndex (1,5,8),true,(39799/250000)⟩⟩,
   .regular ⟨.polynomial 15,[28, 191, 161, 199, 168, 193, 6],⟨areaIndex (2,5,8),true,(74777/500000)⟩⟩, .regular ⟨.polynomial 35,[177, 187, 167, 10, 174, 192, 126],⟨areaIndex (0,4,8),true,(103573/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(103573/1000000)⟩, ⟨areaIndex (2,5,8),true,(74777/500000)⟩, ⟨areaIndex (1,5,8),true,(39799/250000)⟩,
   ⟨areaIndex (2,8,9),true,(157023/500000)⟩, ⟨areaIndex (2,3,8),true,(62173/200000)⟩, ⟨areaIndex (0,3,9),true,(183971/500000)⟩,
   ⟨areaIndex (0,2,9),true,(5933/15625)⟩, ⟨areaIndex (2,3,8),false,(609497/1000000)⟩, ⟨areaIndex (0,3,7),false,(23331/40000)⟩,
   ⟨areaIndex (1,3,5),true,(173799/250000)⟩, ⟨areaIndex (0,1,3),true,(348019/500000)⟩, ⟨areaIndex (0,2,8),true,(196787/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 36,[19, 185, 170, 5, 4, 186, 158],⟨areaIndex (3,7,8),true,(108807/1000000)⟩⟩, .regular ⟨.polynomial 37,[175, 186, 171, 25, 22, 187, 159],⟨areaIndex (4,7,8),true,(102543/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[172, 12, 29, 152, 13, 182, 20],⟨areaIndex (0,2,7),true,(159137/1000000)⟩⟩, .regular ⟨.polynomial 16,[166, 153, 173, 12, 4, 183, 21],⟨areaIndex (2,5,7),true,(151349/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[199, 25, 192, 182, 197, 179, 163],⟨areaIndex (3,5,8),true,(14533/125000)⟩⟩, .regular ⟨.polynomial 46,[181, 5, 10, 26, 11, 172, 165],⟨areaIndex (4,8,9),true,(167669/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[206, 169, 197, 176, 205, 4, 162],⟨areaIndex (0,7,8),true,(93937/1000000)⟩⟩, .regular ⟨.polynomial 40,[157, 170, 16, 177, 135, 6, 134],⟨areaIndex (1,7,8),true,(19089/200000)⟩⟩,
   .regular ⟨.polynomial 41,[201, 1, 7],⟨areaIndex (0,3,7),true,(4621/15625)⟩⟩, .regular ⟨.polynomial 23,[9, 194, 3],⟨areaIndex (0,4,9),true,(182121/500000)⟩⟩,
   .regular ⟨.polynomial 24,[29, 180, 9],⟨areaIndex (2,3,8),true,(155749/500000)⟩⟩, .regular ⟨.polynomial 25,[167, 185, 7],⟨areaIndex (4,5,7),false,(3977/6250)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(3977/6250)⟩, ⟨areaIndex (2,3,8),true,(155749/500000)⟩, ⟨areaIndex (0,4,9),true,(182121/500000)⟩,
   ⟨areaIndex (0,3,7),true,(4621/15625)⟩, ⟨areaIndex (1,7,8),true,(19089/200000)⟩, ⟨areaIndex (0,7,8),true,(93937/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(167669/1000000)⟩, ⟨areaIndex (3,5,8),true,(14533/125000)⟩, ⟨areaIndex (2,5,7),true,(151349/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(159137/1000000)⟩, ⟨areaIndex (4,7,8),true,(102543/1000000)⟩, ⟨areaIndex (3,7,8),true,(108807/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 42,[186, 182, 10],⟨areaIndex (2,4,8),true,(288543/1000000)⟩⟩, .regular ⟨.polynomial 26,[137, 11, 176],⟨areaIndex (4,5,7),true,(70139/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[175, 194, 5, 29, 215, 164],⟨areaIndex (2,3,7),true,(109781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[175, 4, 208, 26, 176, 165],⟨areaIndex (1,3,8),false,(585521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[175, 3, 16, 27, 21, 192, 182],⟨areaIndex (3,8,9),true,(91541/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[1, 16, 9, 197, 199, 193, 20],⟨areaIndex (2,7,9),true,(128109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[25, 17, 188, 3, 224, 28, 30],⟨areaIndex (0,1,7),true,(25553/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[26, 18, 189, 4, 147, 28, 21],⟨areaIndex (1,5,7),true,(103609/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[176, 6, 16, 194, 147, 188],⟨areaIndex (3,5,7),false,(639363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[0, 184, 20, 16, 31, 225, 2],⟨areaIndex (0,1,8),true,(200977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[10, 185, 20, 146, 222, 221, 19],⟨areaIndex (0,2,8),true,(196963/1000000)⟩⟩, .regular ⟨.polynomial 43,[16, 15],⟨areaIndex (0,1,3),true,(87029/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(87029/125000)⟩, ⟨areaIndex (0,2,8),true,(196963/1000000)⟩, ⟨areaIndex (0,1,8),true,(200977/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(639363/1000000)⟩, ⟨areaIndex (1,5,7),true,(103609/500000)⟩, ⟨areaIndex (0,1,7),true,(25553/125000)⟩,
   ⟨areaIndex (2,7,9),true,(128109/1000000)⟩, ⟨areaIndex (3,8,9),true,(91541/500000)⟩, ⟨areaIndex (1,3,8),false,(585521/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(109781/1000000)⟩, ⟨areaIndex (4,5,7),true,(70139/200000)⟩, ⟨areaIndex (2,4,8),true,(288543/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 44,[16, 187],⟨areaIndex (1,3,5),true,(139059/200000)⟩⟩, .regular ⟨.polynomial 0,[186, 6, 205],⟨areaIndex (0,3,7),false,(116611/200000)⟩⟩,
   .regular ⟨.polynomial 30,[186, 3, 219],⟨areaIndex (2,3,8),false,(609321/1000000)⟩⟩, .regular ⟨.polynomial 31,[24, 213, 9],⟨areaIndex (0,2,9),true,(190123/500000)⟩⟩,
   .regular ⟨.polynomial 32,[221, 213, 11],⟨areaIndex (0,3,9),true,(184541/500000)⟩⟩, .regular ⟨.polynomial 45,[14, 199, 28],⟨areaIndex (2,3,8),true,(77897/250000)⟩⟩,
   .regular ⟨.polynomial 34,[200, 12, 192],⟨areaIndex (2,8,9),true,(314109/1000000)⟩⟩, .regular ⟨.polynomial 13,[11, 224, 194, 7, 23, 226, 5],⟨areaIndex (1,5,8),true,(4979/31250)⟩⟩,
   .regular ⟨.polynomial 15,[28, 225, 195, 233, 202, 227, 6],⟨areaIndex (2,5,8),true,(149671/1000000)⟩⟩, .regular ⟨.polynomial 35,[211, 221, 201, 10, 208, 226, 160],⟨areaIndex (0,4,8),true,(103591/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 219, 204, 5, 4, 220, 192],⟨areaIndex (3,7,8),true,(27269/250000)⟩⟩, .regular ⟨.polynomial 37,[209, 220, 205, 25, 22, 221, 193],⟨areaIndex (4,7,8),true,(102913/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(102913/1000000)⟩, ⟨areaIndex (3,7,8),true,(27269/250000)⟩, ⟨areaIndex (0,4,8),true,(103591/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(149671/1000000)⟩, ⟨areaIndex (1,5,8),true,(4979/31250)⟩, ⟨areaIndex (2,8,9),true,(314109/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(77897/250000)⟩, ⟨areaIndex (0,3,9),true,(184541/500000)⟩, ⟨areaIndex (0,2,9),true,(190123/500000)⟩,
   ⟨areaIndex (2,3,8),false,(609321/1000000)⟩, ⟨areaIndex (0,3,7),false,(116611/200000)⟩, ⟨areaIndex (1,3,5),true,(139059/200000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 38,[206, 12, 29, 186, 13, 216, 20],⟨areaIndex (0,2,7),true,(159291/1000000)⟩⟩, .regular ⟨.polynomial 16,[200, 187, 207, 12, 4, 217, 21],⟨areaIndex (2,5,7),true,(151457/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[233, 25, 226, 216, 231, 213, 197],⟨areaIndex (3,5,8),true,(116359/1000000)⟩⟩, .regular ⟨.polynomial 46,[215, 5, 10, 26, 11, 206, 199],⟨areaIndex (4,8,9),true,(168459/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[240, 203, 231, 210, 239, 4, 196],⟨areaIndex (0,7,8),true,(11747/125000)⟩⟩, .regular ⟨.polynomial 40,[191, 204, 16, 211, 169, 6, 168],⟨areaIndex (1,7,8),true,(1492/15625)⟩⟩,
   .regular ⟨.polynomial 41,[235, 1, 7],⟨areaIndex (0,3,7),true,(74013/250000)⟩⟩, .regular ⟨.polynomial 23,[9, 228, 3],⟨areaIndex (0,4,9),true,(7301/20000)⟩⟩,
   .regular ⟨.polynomial 24,[29, 214, 9],⟨areaIndex (2,3,8),true,(311857/1000000)⟩⟩, .regular ⟨.polynomial 25,[201, 219, 7],⟨areaIndex (4,5,7),false,(159053/250000)⟩⟩,
   .regular ⟨.polynomial 42,[220, 216, 10],⟨areaIndex (2,4,8),true,(288913/1000000)⟩⟩, .regular ⟨.polynomial 26,[171, 11, 210],⟨areaIndex (4,5,7),true,(70213/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(70213/200000)⟩, ⟨areaIndex (2,4,8),true,(288913/1000000)⟩, ⟨areaIndex (4,5,7),false,(159053/250000)⟩,
   ⟨areaIndex (2,3,8),true,(311857/1000000)⟩, ⟨areaIndex (0,4,9),true,(7301/20000)⟩, ⟨areaIndex (0,3,7),true,(74013/250000)⟩,
   ⟨areaIndex (1,7,8),true,(1492/15625)⟩, ⟨areaIndex (0,7,8),true,(11747/125000)⟩, ⟨areaIndex (4,8,9),true,(168459/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(116359/1000000)⟩, ⟨areaIndex (2,5,7),true,(151457/1000000)⟩, ⟨areaIndex (0,2,7),true,(159291/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[209, 228, 5, 29, 249, 198],⟨areaIndex (2,3,7),true,(109819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[209, 4, 242, 26, 210, 199],⟨areaIndex (1,3,8),false,(146337/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[209, 3, 16, 27, 21, 226, 216],⟨areaIndex (3,8,9),true,(183571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[1, 16, 9, 231, 233, 227, 20],⟨areaIndex (2,7,9),true,(128129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[25, 17, 222, 3, 258, 28, 30],⟨areaIndex (0,1,7),true,(204531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[26, 18, 223, 4, 181, 28, 21],⟨areaIndex (1,5,7),true,(207289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[210, 6, 16, 228, 181, 222],⟨areaIndex (3,5,7),false,(15981/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[0, 218, 20, 16, 31, 259, 2],⟨areaIndex (0,1,8),true,(201063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[10, 219, 20, 180, 256, 255, 19],⟨areaIndex (0,2,8),true,(197019/1000000)⟩⟩, .regular ⟨.polynomial 43,[16, 15],⟨areaIndex (0,1,3),true,(348157/500000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 221],⟨areaIndex (1,3,5),true,(347669/500000)⟩⟩, .regular ⟨.polynomial 0,[220, 6, 239],⟨areaIndex (0,3,7),false,(145737/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(145737/250000)⟩, ⟨areaIndex (1,3,5),true,(347669/500000)⟩, ⟨areaIndex (0,1,3),true,(348157/500000)⟩,
   ⟨areaIndex (0,2,8),true,(197019/1000000)⟩, ⟨areaIndex (0,1,8),true,(201063/1000000)⟩, ⟨areaIndex (3,5,7),false,(15981/25000)⟩,
   ⟨areaIndex (1,5,7),true,(207289/1000000)⟩, ⟨areaIndex (0,1,7),true,(204531/1000000)⟩, ⟨areaIndex (2,7,9),true,(128129/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(183571/1000000)⟩, ⟨areaIndex (1,3,8),false,(146337/250000)⟩, ⟨areaIndex (2,3,7),true,(109819/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 30,[220, 3, 253],⟨areaIndex (2,3,8),false,(121853/200000)⟩⟩, .regular ⟨.polynomial 31,[24, 247, 9],⟨areaIndex (0,2,9),true,(19021/50000)⟩⟩,
   .regular ⟨.polynomial 32,[255, 247, 11],⟨areaIndex (0,3,9),true,(369571/1000000)⟩⟩, .regular ⟨.polynomial 45,[14, 233, 28],⟨areaIndex (2,3,8),true,(62379/200000)⟩⟩,
   .regular ⟨.polynomial 34,[234, 12, 226],⟨areaIndex (2,8,9),true,(314129/1000000)⟩⟩, .regular ⟨.polynomial 13,[11, 258, 228, 7, 23, 260, 5],⟨areaIndex (1,5,8),true,(39847/250000)⟩⟩,
   .regular ⟨.polynomial 15,[28, 259, 229, 267, 236, 261, 6],⟨areaIndex (2,5,8),true,(29943/200000)⟩⟩, .regular ⟨.polynomial 35,[245, 255, 235, 10, 242, 260, 194],⟨areaIndex (0,4,8),true,(103597/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 253, 238, 5, 4, 254, 226],⟨areaIndex (3,7,8),true,(109191/1000000)⟩⟩, .regular ⟨.polynomial 37,[243, 254, 239, 25, 22, 255, 227],⟨areaIndex (4,7,8),true,(4123/40000)⟩⟩,
   .regular ⟨.polynomial 38,[240, 12, 29, 220, 13, 250, 20],⟨areaIndex (0,2,7),true,(19921/125000)⟩⟩, .regular ⟨.polynomial 16,[234, 221, 241, 12, 4, 251, 21],⟨areaIndex (2,5,7),true,(37879/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(37879/250000)⟩, ⟨areaIndex (0,2,7),true,(19921/125000)⟩, ⟨areaIndex (4,7,8),true,(4123/40000)⟩,
   ⟨areaIndex (3,7,8),true,(109191/1000000)⟩, ⟨areaIndex (0,4,8),true,(103597/1000000)⟩, ⟨areaIndex (2,5,8),true,(29943/200000)⟩,
   ⟨areaIndex (1,5,8),true,(39847/250000)⟩, ⟨areaIndex (2,8,9),true,(314129/1000000)⟩, ⟨areaIndex (2,3,8),true,(62379/200000)⟩,
   ⟨areaIndex (0,3,9),true,(369571/1000000)⟩, ⟨areaIndex (0,2,9),true,(19021/50000)⟩, ⟨areaIndex (2,3,8),false,(121853/200000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 17,[267, 25, 260, 250, 265, 247, 231],⟨areaIndex (3,5,8),true,(58199/500000)⟩⟩, .regular ⟨.polynomial 46,[249, 5, 10, 26, 11, 240, 233],⟨areaIndex (4,8,9),true,(168787/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[274, 237, 265, 244, 273, 4, 230],⟨areaIndex (0,7,8),true,(93993/1000000)⟩⟩, .regular ⟨.polynomial 40,[225, 238, 16, 245, 203, 6, 202],⟨areaIndex (1,7,8),true,(47753/500000)⟩⟩,
   .regular ⟨.polynomial 41,[269, 1, 7],⟨areaIndex (0,3,7),true,(37023/125000)⟩⟩, .regular ⟨.polynomial 23,[9, 262, 3],⟨areaIndex (0,4,9),true,(45673/125000)⟩⟩,
   .regular ⟨.polynomial 24,[29, 248, 9],⟨areaIndex (2,3,8),true,(31201/100000)⟩⟩, .regular ⟨.polynomial 25,[235, 253, 7],⟨areaIndex (4,5,7),false,(636153/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[254, 250, 10],⟨areaIndex (2,4,8),true,(11563/40000)⟩⟩, .regular ⟨.polynomial 26,[205, 11, 244],⟨areaIndex (4,5,7),true,(351227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[243, 262, 5, 29, 283, 232],⟨areaIndex (2,3,7),true,(21967/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[243, 4, 276, 26, 244, 233],⟨areaIndex (1,3,8),false,(585293/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(585293/1000000)⟩, ⟨areaIndex (2,3,7),true,(21967/200000)⟩, ⟨areaIndex (4,5,7),true,(351227/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(11563/40000)⟩, ⟨areaIndex (4,5,7),false,(636153/1000000)⟩, ⟨areaIndex (2,3,8),true,(31201/100000)⟩,
   ⟨areaIndex (0,4,9),true,(45673/125000)⟩, ⟨areaIndex (0,3,7),true,(37023/125000)⟩, ⟨areaIndex (1,7,8),true,(47753/500000)⟩,
   ⟨areaIndex (0,7,8),true,(93993/1000000)⟩, ⟨areaIndex (4,8,9),true,(168787/1000000)⟩, ⟨areaIndex (3,5,8),true,(58199/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[243, 3, 16, 27, 21, 260, 250],⟨areaIndex (3,8,9),true,(91891/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[1, 16, 9, 265, 267, 261, 20],⟨areaIndex (2,7,9),true,(16017/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[25, 17, 256, 3, 292, 28, 30],⟨areaIndex (0,1,7),true,(51143/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[26, 18, 257, 4, 215, 28, 21],⟨areaIndex (1,5,7),true,(207317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[244, 6, 16, 262, 215, 256],⟨areaIndex (3,5,7),false,(639173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[0, 252, 20, 16, 31, 293, 2],⟨areaIndex (0,1,8),true,(2011/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[10, 253, 20, 214, 290, 289, 19],⟨areaIndex (0,2,8),true,(197047/1000000)⟩⟩, .regular ⟨.polynomial 43,[16, 15],⟨areaIndex (0,1,3),true,(696349/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 255],⟨areaIndex (1,3,5),true,(173839/250000)⟩⟩, .regular ⟨.polynomial 0,[254, 6, 273],⟨areaIndex (0,3,7),false,(582907/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[254, 3, 287],⟨areaIndex (2,3,8),false,(609237/1000000)⟩⟩, .regular ⟨.polynomial 31,[24, 281, 9],⟨areaIndex (0,2,9),true,(47563/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(47563/125000)⟩, ⟨areaIndex (2,3,8),false,(609237/1000000)⟩, ⟨areaIndex (0,3,7),false,(582907/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(173839/250000)⟩, ⟨areaIndex (0,1,3),true,(696349/1000000)⟩, ⟨areaIndex (0,2,8),true,(197047/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(2011/10000)⟩, ⟨areaIndex (3,5,7),false,(639173/1000000)⟩, ⟨areaIndex (1,5,7),true,(207317/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(51143/250000)⟩, ⟨areaIndex (2,7,9),true,(16017/125000)⟩, ⟨areaIndex (3,8,9),true,(91891/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 32,[289, 281, 11],⟨areaIndex (0,3,9),true,(184891/500000)⟩⟩, .regular ⟨.polynomial 45,[14, 267, 28],⟨areaIndex (2,3,8),true,(156013/500000)⟩⟩,
   .regular ⟨.polynomial 34,[268, 12, 260],⟨areaIndex (2,8,9),true,(39267/125000)⟩⟩, .regular ⟨.polynomial 13,[11, 292, 262, 7, 23, 294, 5],⟨areaIndex (1,5,8),true,(159413/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[28, 293, 263, 301, 270, 295, 6],⟨areaIndex (2,5,8),true,(29947/200000)⟩⟩, .regular ⟨.polynomial 35,[279, 289, 269, 10, 276, 294, 228],⟨areaIndex (0,4,8),true,(103599/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 287, 272, 5, 4, 288, 260],⟨areaIndex (3,7,8),true,(109241/1000000)⟩⟩, .regular ⟨.polynomial 37,[277, 288, 273, 25, 22, 289, 261],⟨areaIndex (4,7,8),true,(12893/125000)⟩⟩,
   .regular ⟨.polynomial 38,[274, 12, 29, 254, 13, 284, 20],⟨areaIndex (0,2,7),true,(39849/250000)⟩⟩, .regular ⟨.polynomial 16,[268, 255, 275, 12, 4, 285, 21],⟨areaIndex (2,5,7),true,(9471/62500)⟩⟩,
   .regular ⟨.polynomial 17,[301, 25, 294, 284, 299, 281, 265],⟨areaIndex (3,5,8),true,(23283/200000)⟩⟩, .regular ⟨.polynomial 46,[283, 5, 10, 26, 11, 274, 267],⟨areaIndex (4,8,9),true,(16893/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(16893/100000)⟩, ⟨areaIndex (3,5,8),true,(23283/200000)⟩, ⟨areaIndex (2,5,7),true,(9471/62500)⟩,
   ⟨areaIndex (0,2,7),true,(39849/250000)⟩, ⟨areaIndex (4,7,8),true,(12893/125000)⟩, ⟨areaIndex (3,7,8),true,(109241/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(103599/1000000)⟩, ⟨areaIndex (2,5,8),true,(29947/200000)⟩, ⟨areaIndex (1,5,8),true,(159413/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(39267/125000)⟩, ⟨areaIndex (2,3,8),true,(156013/500000)⟩, ⟨areaIndex (0,3,9),true,(184891/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 39,[308, 271, 299, 278, 307, 4, 264],⟨areaIndex (0,7,8),true,(47/500)⟩⟩, .regular ⟨.polynomial 40,[259, 272, 16, 279, 237, 6, 236],⟨areaIndex (1,7,8),true,(47757/500000)⟩⟩,
   .regular ⟨.polynomial 41,[303, 1, 7],⟨areaIndex (0,3,7),true,(296241/1000000)⟩⟩, .regular ⟨.polynomial 23,[9, 296, 3],⟨areaIndex (0,4,9),true,(365529/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[29, 282, 9],⟨areaIndex (2,3,8),true,(78019/250000)⟩⟩, .regular ⟨.polynomial 25,[269, 287, 7],⟨areaIndex (4,5,7),false,(636133/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[288, 284, 10],⟨areaIndex (2,4,8),true,(36143/125000)⟩⟩, .regular ⟨.polynomial 26,[239, 11, 278],⟨areaIndex (4,5,7),true,(5489/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[277, 296, 5, 29, 317, 266],⟨areaIndex (2,3,7),true,(54921/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[277, 4, 310, 26, 278, 267],⟨areaIndex (1,3,8),false,(292633/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[277, 3, 16, 27, 21, 294, 284],⟨areaIndex (3,8,9),true,(183873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[1, 16, 9, 299, 301, 295, 20],⟨areaIndex (2,7,9),true,(64069/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(64069/500000)⟩, ⟨areaIndex (3,8,9),true,(183873/1000000)⟩, ⟨areaIndex (1,3,8),false,(292633/500000)⟩,
   ⟨areaIndex (2,3,7),true,(54921/500000)⟩, ⟨areaIndex (4,5,7),true,(5489/15625)⟩, ⟨areaIndex (2,4,8),true,(36143/125000)⟩,
   ⟨areaIndex (4,5,7),false,(636133/1000000)⟩, ⟨areaIndex (2,3,8),true,(78019/250000)⟩, ⟨areaIndex (0,4,9),true,(365529/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(296241/1000000)⟩, ⟨areaIndex (1,7,8),true,(47757/500000)⟩, ⟨areaIndex (0,7,8),true,(47/500)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[25, 17, 290, 3, 326, 28, 30],⟨areaIndex (0,1,7),true,(204591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[26, 18, 291, 4, 249, 28, 21],⟨areaIndex (1,5,7),true,(207329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[278, 6, 16, 296, 249, 290],⟨areaIndex (3,5,7),false,(639151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[0, 286, 20, 16, 31, 327, 2],⟨areaIndex (0,1,8),true,(40223/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[10, 287, 20, 248, 324, 323, 19],⟨areaIndex (0,2,8),true,(197057/1000000)⟩⟩, .regular ⟨.polynomial 43,[16, 15],⟨areaIndex (0,1,3),true,(174091/250000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 289],⟨areaIndex (1,3,5),true,(173841/250000)⟩⟩, .regular ⟨.polynomial 0,[288, 6, 307],⟨areaIndex (0,3,7),false,(72861/125000)⟩⟩,
   .regular ⟨.polynomial 30,[288, 3, 321],⟨areaIndex (2,3,8),false,(609227/1000000)⟩⟩, .regular ⟨.polynomial 31,[24, 315, 9],⟨areaIndex (0,2,9),true,(190267/500000)⟩⟩,
   .regular ⟨.polynomial 32,[323, 315, 11],⟨areaIndex (0,3,9),true,(369873/1000000)⟩⟩, .regular ⟨.polynomial 45,[14, 301, 28],⟨areaIndex (2,3,8),true,(312083/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(312083/1000000)⟩, ⟨areaIndex (0,3,9),true,(369873/1000000)⟩, ⟨areaIndex (0,2,9),true,(190267/500000)⟩,
   ⟨areaIndex (2,3,8),false,(609227/1000000)⟩, ⟨areaIndex (0,3,7),false,(72861/125000)⟩, ⟨areaIndex (1,3,5),true,(173841/250000)⟩,
   ⟨areaIndex (0,1,3),true,(174091/250000)⟩, ⟨areaIndex (0,2,8),true,(197057/1000000)⟩, ⟨areaIndex (0,1,8),true,(40223/200000)⟩,
   ⟨areaIndex (3,5,7),false,(639151/1000000)⟩, ⟨areaIndex (1,5,7),true,(207329/1000000)⟩, ⟨areaIndex (0,1,7),true,(204591/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 13,[10, 325, 295, 6, 22, 327, 4],⟨areaIndex (1,5,8),true,(159423/1000000)⟩⟩, .regular ⟨.polynomial 15,[27, 326, 296, 334, 303, 328, 5],⟨areaIndex (2,5,8),true,(149743/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[312, 322, 302, 9, 309, 327, 261],⟨areaIndex (0,4,8),true,(259/2500)⟩⟩, .regular ⟨.polynomial 36,[18, 320, 305, 4, 3, 321, 293],⟨areaIndex (3,7,8),true,(54631/500000)⟩⟩,
   .regular ⟨.polynomial 37,[310, 321, 306, 24, 21, 322, 294],⟨areaIndex (4,7,8),true,(103173/1000000)⟩⟩, .regular ⟨.polynomial 38,[307, 11, 28, 287, 12, 317, 19],⟨areaIndex (0,2,7),true,(9963/62500)⟩⟩,
   .regular ⟨.polynomial 16,[301, 288, 308, 11, 4, 318, 20],⟨areaIndex (2,5,7),true,(75773/500000)⟩⟩, .regular ⟨.polynomial 46,[315, 4, 8, 24, 9, 306, 299],⟨areaIndex (4,8,9),true,(168991/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[340, 303, 331, 310, 339, 3, 296],⟨areaIndex (0,7,8),true,(94003/1000000)⟩⟩, .regular ⟨.polynomial 40,[291, 304, 14, 311, 269, 5, 268],⟨areaIndex (1,7,8),true,(95517/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[335, 1, 6],⟨areaIndex (0,3,7),true,(59253/200000)⟩⟩, .regular ⟨.polynomial 23,[8, 328, 3],⟨areaIndex (0,4,9),true,(365591/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(365591/1000000)⟩, ⟨areaIndex (0,3,7),true,(59253/200000)⟩, ⟨areaIndex (1,7,8),true,(95517/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(94003/1000000)⟩, ⟨areaIndex (4,8,9),true,(168991/1000000)⟩, ⟨areaIndex (2,5,7),true,(75773/500000)⟩,
   ⟨areaIndex (0,2,7),true,(9963/62500)⟩, ⟨areaIndex (4,7,8),true,(103173/1000000)⟩, ⟨areaIndex (3,7,8),true,(54631/500000)⟩,
   ⟨areaIndex (0,4,8),true,(259/2500)⟩, ⟨areaIndex (2,5,8),true,(149743/1000000)⟩, ⟨areaIndex (1,5,8),true,(159423/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 25,[300, 318, 5],⟨areaIndex (4,5,7),false,(636123/1000000)⟩⟩, .regular ⟨.polynomial 42,[319, 315, 8],⟨areaIndex (2,4,8),true,(289173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[307, 326, 3, 25, 347, 296],⟨areaIndex (2,3,7),true,(21969/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[306, 1, 12, 22, 16, 323, 313],⟨areaIndex (3,8,9),true,(22989/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[19, 12, 318, 1, 354, 22, 24],⟨areaIndex (0,1,7),true,(102299/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[20, 13, 319, 2, 277, 22, 16],⟨areaIndex (1,5,7),true,(103667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 313, 13, 274, 350, 349, 12],⟨areaIndex (0,2,8),true,(98531/500000)⟩⟩, .regular ⟨.polynomial 43,[10, 9],⟨areaIndex (0,1,3),true,(69637/100000)⟩⟩,
   .regular ⟨.polynomial 44,[10, 315],⟨areaIndex (1,3,5),true,(695367/1000000)⟩⟩, .regular ⟨.polynomial 0,[314, 4, 333],⟨areaIndex (0,3,7),false,(582881/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[314, 3, 347],⟨areaIndex (2,3,8),false,(304611/500000)⟩⟩, .regular ⟨.polynomial 32,[348, 340, 7],⟨areaIndex (0,3,9),true,(46239/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(46239/125000)⟩, ⟨areaIndex (2,3,8),false,(304611/500000)⟩, ⟨areaIndex (0,3,7),false,(582881/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(695367/1000000)⟩, ⟨areaIndex (0,1,3),true,(69637/100000)⟩, ⟨areaIndex (0,2,8),true,(98531/500000)⟩,
   ⟨areaIndex (1,5,7),true,(103667/500000)⟩, ⟨areaIndex (0,1,7),true,(102299/500000)⟩, ⟨areaIndex (3,8,9),true,(22989/125000)⟩,
   ⟨areaIndex (2,3,7),true,(21969/200000)⟩, ⟨areaIndex (2,4,8),true,(289173/1000000)⟩, ⟨areaIndex (4,5,7),false,(636123/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 45,[9, 326, 20],⟨areaIndex (2,3,8),true,(312107/1000000)⟩⟩, .regular ⟨.polynomial 13,[7, 350, 320, 5, 15, 352, 3],⟨areaIndex (1,5,8),true,(39857/250000)⟩⟩,
   .regular ⟨.polynomial 36,[11, 343, 328, 2, 1, 344, 316],⟨areaIndex (3,7,8),true,(109271/1000000)⟩⟩, .regular ⟨.polynomial 37,[333, 344, 329, 15, 13, 345, 317],⟨areaIndex (4,7,8),true,(51593/500000)⟩⟩,
   .regular ⟨.polynomial 39,[360, 323, 351, 330, 359, 0, 316],⟨areaIndex (0,7,8),true,(18801/200000)⟩⟩, .regular ⟨.polynomial 41,[354, 0, 2],⟨areaIndex (0,3,7),true,(74069/250000)⟩⟩,
   .regular ⟨.polynomial 42,[336, 332, 2],⟨areaIndex (2,4,8),true,(144593/500000)⟩⟩, .regular ⟨.polynomial 26,[287, 3, 326],⟨areaIndex (4,5,7),true,(175669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[325, 344, 2, 15, 365, 314],⟨areaIndex (2,3,7),true,(54923/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[10, 6, 335, 0, 293, 12, 7],⟨areaIndex (1,5,7),true,(25917/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(25917/125000)⟩, ⟨areaIndex (2,3,7),true,(54923/500000)⟩, ⟨areaIndex (4,5,7),true,(175669/500000)⟩,
   ⟨areaIndex (2,4,8),true,(144593/500000)⟩, ⟨areaIndex (0,3,7),true,(74069/250000)⟩, ⟨areaIndex (0,7,8),true,(18801/200000)⟩,
   ⟨areaIndex (4,7,8),true,(51593/500000)⟩, ⟨areaIndex (3,7,8),true,(109271/1000000)⟩, ⟨areaIndex (1,5,8),true,(39857/250000)⟩,
   ⟨areaIndex (2,3,8),true,(312107/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(69637/100000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,3,7),true,(74069/250000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(46239/125000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(25917/125000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(144593/500000)⟩, ⟨areaIndex (4,5,7),true,(175669/500000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hsub : exported.all (state26.contains) = true := by decide +kernel
  intro e he
  exact hb27 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmpppStage1
