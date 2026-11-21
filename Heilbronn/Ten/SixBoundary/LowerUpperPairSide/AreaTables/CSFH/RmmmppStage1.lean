module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmmmpp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmppStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((587903/1000000),(881577/1000000)), ((638727/1000000),(907/1000)), ((587903/1000000),(881577/1000000)), ((638727/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(788577/1000000)), ((119863/1000000),(117717/200000)), ((21133/200000),(597053/1000000)), ((262043/1000000),(379177/500000)), ((744899/1000000),(1)), ((119863/1000000),(26969/50000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,8) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (0,2,9),false,(7924556293/12500000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩, ⟨areaIndex (0,1,4),false,(1541688559/2000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(638727/1000000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(142888316427/500000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(1093542163/10000000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (7924556293/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8906457837/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (1541688559/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (638727/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (142888316427/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (1093542163/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 3 2 4 5 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 3 2 4 8 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 4 2 5 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 9 2 3 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 9 2 4 7 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 4 0 3 8 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 5 7 0 2 4 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,2,3,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,8,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,4,8,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,3,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (2,4,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (4,5,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def terms21 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,2,9) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,3,9) 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (2,4,5) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 0 3 2 5 7 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 0 8 2 3 4 5

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 7 8 0 2 4 5

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,2,4,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,4,5,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def terms33 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation35 : Relation := .fan (0,2,3) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 2 4 0 3 5 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (0,4,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .fan (2,3,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (1,2,3,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,3,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   clause33_holds S hs,
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 40, 16],⟨areaIndex (0,4,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 40, 33],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 18, 16],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 3,[47, 36, 46, 44, 8],⟨areaIndex (0,2,5),true,(94949/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[45, 22, 42, 26, 8],⟨areaIndex (2,4,9),true,(109563/1000000)⟩⟩, .regular ⟨.polynomial 5,[22, 17, 21, 18, 3],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 21, 38, 23, 9],⟨areaIndex (4,5,8),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 7,[24, 14, 1, 0, 4],⟨areaIndex (2,5,8),true,(27079/250000)⟩⟩,
   .regular ⟨.polynomial 8,[25, 43, 0, 45, 23, 44, 12],⟨areaIndex (4,5,8),true,(57449/500000)⟩⟩, .regular ⟨.polynomial 9,[24, 43, 19, 46, 4, 44, 13],⟨areaIndex (4,8,9),true,(66547/500000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 42, 17, 51, 22, 43, 9],⟨areaIndex (2,5,8),true,(119291/1000000)⟩⟩, .regular ⟨.polynomial 11,[31, 38, 23, 45, 30, 39, 13],⟨areaIndex (3,7,8),true,(95499/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(95499/1000000)⟩, ⟨areaIndex (2,5,8),true,(119291/1000000)⟩, ⟨areaIndex (4,8,9),true,(66547/500000)⟩,
   ⟨areaIndex (4,5,8),true,(57449/500000)⟩, ⟨areaIndex (2,5,8),true,(27079/250000)⟩, ⟨areaIndex (4,5,8),true,(25661/250000)⟩,
   ⟨areaIndex (2,5,7),true,(105223/1000000)⟩, ⟨areaIndex (2,4,9),true,(109563/1000000)⟩, ⟨areaIndex (0,2,5),true,(94949/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(695577/1000000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (0,4,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[28, 39, 24, 43, 27, 40, 14],⟨areaIndex (4,7,8),true,(96493/1000000)⟩⟩, .regular ⟨.polynomial 13,[48, 8, 40, 35, 47, 28, 16],⟨areaIndex (3,8,9),true,(28087/250000)⟩⟩,
   .regular ⟨.polynomial 14,[55, 21, 29, 44, 46, 8, 11],⟨areaIndex (0,2,8),true,(901/6250)⟩⟩, .regular ⟨.polynomial 15,[19, 0, 50],⟨areaIndex (2,3,8),false,(326743/500000)⟩⟩,
   .regular ⟨.polynomial 16,[51, 43, 2],⟨areaIndex (0,3,9),true,(74587/250000)⟩⟩, .regular ⟨.polynomial 17,[49, 44, 7],⟨areaIndex (0,4,9),true,(159547/500000)⟩⟩,
   .regular ⟨.polynomial 18,[38, 30, 6],⟨areaIndex (2,3,8),true,(281499/1000000)⟩⟩, .regular ⟨.polynomial 19,[35, 31, 6],⟨areaIndex (2,4,8),true,(282493/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 7, 27],⟨areaIndex (4,5,7),true,(304391/1000000)⟩⟩, .regular ⟨.polynomial 21,[47],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 22,[31],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 23,[40],⟨areaIndex (2,3,4),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (4,5,7),true,(304391/1000000)⟩, ⟨areaIndex (2,4,8),true,(282493/1000000)⟩, ⟨areaIndex (2,3,8),true,(281499/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(159547/500000)⟩, ⟨areaIndex (0,3,9),true,(74587/250000)⟩, ⟨areaIndex (2,3,8),false,(326743/500000)⟩,
   ⟨areaIndex (0,2,8),true,(901/6250)⟩, ⟨areaIndex (3,8,9),true,(28087/250000)⟩, ⟨areaIndex (4,7,8),true,(96493/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[28, 5, 59, 9, 57, 41, 33],⟨areaIndex (4,5,8),true,(31151/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[28, 5, 57, 10, 8, 43, 33],⟨areaIndex (3,8,9),true,(158801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[10, 14, 38, 46, 47, 15],⟨areaIndex (2,5,7),true,(57871/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[27, 6, 0, 43, 31, 64, 63],⟨areaIndex (0,3,7),false,(655589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[28, 7, 1, 44, 28],⟨areaIndex (4,5,7),false,(134567/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[29, 4, 18, 9, 29],⟨areaIndex (2,4,8),false,(606531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[0, 17, 42, 46, 71, 15],⟨areaIndex (0,2,7),true,(25703/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[1, 18, 43, 47, 48, 20],⟨areaIndex (2,5,7),true,(62351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 39, 19, 7, 73, 28, 1],⟨areaIndex (0,2,8),true,(2319/12500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[4, 40, 20, 8, 50, 1],⟨areaIndex (2,5,8),true,(15599/125000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 62, 45],⟨areaIndex (0,2,9),true,(62903/200000)⟩⟩, .regular ⟨.polynomial 25,[70, 62, 9],⟨areaIndex (0,3,9),true,(344801/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(344801/1000000)⟩, ⟨areaIndex (0,2,9),true,(62903/200000)⟩, ⟨areaIndex (2,5,8),true,(15599/125000)⟩,
   ⟨areaIndex (0,2,8),true,(2319/12500)⟩, ⟨areaIndex (2,5,7),true,(62351/500000)⟩, ⟨areaIndex (0,2,7),true,(25703/200000)⟩,
   ⟨areaIndex (2,4,8),false,(606531/1000000)⟩, ⟨areaIndex (4,5,7),false,(134567/200000)⟩, ⟨areaIndex (0,3,7),false,(655589/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(57871/500000)⟩, ⟨areaIndex (3,8,9),true,(158801/1000000)⟩, ⟨areaIndex (4,5,8),true,(31151/200000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 26,[36, 2, 11],⟨areaIndex (2,4,8),false,(60103/100000)⟩⟩, .regular ⟨.polynomial 4,[78, 55, 2, 59, 41],⟨areaIndex (2,4,9),true,(22857/200000)⟩⟩,
   .regular ⟨.polynomial 5,[55, 50, 54, 4, 1],⟨areaIndex (2,5,7),true,(25339/200000)⟩⟩, .regular ⟨.polynomial 27,[82, 56, 72, 17, 40],⟨areaIndex (0,2,5),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 9,[20, 4, 50, 77, 2, 75, 44],⟨areaIndex (4,8,9),true,(4861/31250)⟩⟩, .regular ⟨.polynomial 28,[2, 76, 48, 83, 53, 77, 13],⟨areaIndex (2,5,8),true,(64807/500000)⟩⟩,
   .regular ⟨.polynomial 29,[64, 71, 51, 9, 59, 77, 19],⟨areaIndex (0,4,8),true,(25581/250000)⟩⟩, .regular ⟨.polynomial 11,[63, 70, 55, 7, 24, 71, 45],⟨areaIndex (3,7,8),true,(52759/500000)⟩⟩,
   .regular ⟨.polynomial 12,[60, 71, 56, 26, 24, 72, 46],⟨areaIndex (4,7,8),true,(101893/1000000)⟩⟩, .regular ⟨.polynomial 30,[86, 52, 78, 57, 5, 0, 45],⟨areaIndex (0,7,8),true,(47443/500000)⟩⟩,
   .regular ⟨.polynomial 31,[49, 13, 3],⟨areaIndex (2,4,8),false,(593733/1000000)⟩⟩, .regular ⟨.polynomial 17,[4, 74, 6],⟨areaIndex (0,4,9),true,(87719/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(87719/250000)⟩, ⟨areaIndex (2,4,8),false,(593733/1000000)⟩, ⟨areaIndex (0,7,8),true,(47443/500000)⟩,
   ⟨areaIndex (4,7,8),true,(101893/1000000)⟩, ⟨areaIndex (3,7,8),true,(52759/500000)⟩, ⟨areaIndex (0,4,8),true,(25581/250000)⟩,
   ⟨areaIndex (2,5,8),true,(64807/500000)⟩, ⟨areaIndex (4,8,9),true,(4861/31250)⟩, ⟨areaIndex (0,2,5),true,(25661/250000)⟩,
   ⟨areaIndex (2,5,7),true,(25339/200000)⟩, ⟨areaIndex (2,4,9),true,(22857/200000)⟩, ⟨areaIndex (2,4,8),false,(60103/100000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 18,[68, 60, 4],⟨areaIndex (2,3,8),true,(145759/500000)⟩⟩, .regular ⟨.polynomial 32,[49, 65, 10],⟨areaIndex (4,5,7),false,(330941/500000)⟩⟩,
   .regular ⟨.polynomial 19,[66, 62, 5],⟨areaIndex (2,4,8),true,(287893/1000000)⟩⟩, .support 33 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [61, 4] ⟨areaIndex (2,4,9),true,(7317/62500)⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[56, 3, 87, 19, 55, 74],⟨areaIndex (2,4,8),false,(290613/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[56, 2, 10, 20, 17, 71, 61],⟨areaIndex (3,8,9),true,(175229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[1, 9, 66, 70, 95, 21],⟨areaIndex (0,2,7),true,(140729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 10, 67, 71, 72, 13],⟨areaIndex (2,5,7),true,(131783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[6, 63, 11, 31, 97, 16, 1],⟨areaIndex (0,2,8),true,(24337/125000)⟩⟩, .regular ⟨.polynomial 34,[11, 69],⟨areaIndex (0,2,4),true,(43421/62500)⟩⟩,
   .regular ⟨.polynomial 0,[61, 3, 74],⟨areaIndex (0,4,7),false,(80981/125000)⟩⟩, .regular ⟨.polynomial 25,[94, 86, 5],⟨areaIndex (0,3,9),true,(361229/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(361229/1000000)⟩, ⟨areaIndex (0,4,7),false,(80981/125000)⟩, ⟨areaIndex (0,2,4),true,(43421/62500)⟩,
   ⟨areaIndex (0,2,8),true,(24337/125000)⟩, ⟨areaIndex (2,5,7),true,(131783/1000000)⟩, ⟨areaIndex (0,2,7),true,(140729/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(175229/1000000)⟩, ⟨areaIndex (2,4,8),false,(290613/500000)⟩, ⟨areaIndex (2,4,9),true,(7317/62500)⟩,
   ⟨areaIndex (2,4,8),true,(287893/1000000)⟩, ⟨areaIndex (4,5,7),false,(330941/500000)⟩, ⟨areaIndex (2,3,8),true,(145759/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 2,[60, 76, 4],⟨areaIndex (4,5,7),false,(328397/500000)⟩⟩, .regular ⟨.polynomial 9,[10, 1, 71, 98, 9, 96, 65],⟨areaIndex (4,8,9),true,(40811/250000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 19, 69, 4, 74, 95, 3],⟨areaIndex (2,5,8),true,(26779/200000)⟩⟩, .regular ⟨.polynomial 29,[85, 92, 72, 6, 80, 98, 40],⟨areaIndex (0,4,8),true,(20653/200000)⟩⟩,
   .regular ⟨.polynomial 11,[84, 91, 76, 4, 15, 92, 66],⟨areaIndex (3,7,8),true,(54699/500000)⟩⟩, .regular ⟨.polynomial 12,[81, 92, 77, 17, 14, 93, 67],⟨areaIndex (4,7,8),true,(107347/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 73, 99, 78, 26, 0, 66],⟨areaIndex (0,7,8),true,(95599/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 94, 5],⟨areaIndex (0,4,9),true,(359509/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[88, 80, 3],⟨areaIndex (2,3,8),true,(147699/500000)⟩⟩, .regular ⟨.polynomial 19,[85, 81, 3],⟨areaIndex (2,4,8),true,(293347/1000000)⟩⟩,
   .support 33 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [80, 17] ⟨areaIndex (2,4,9),true,(120483/1000000)⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[75, 2, 106, 14, 74, 93],⟨areaIndex (2,4,8),false,(142731/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(142731/250000)⟩, ⟨areaIndex (2,4,9),true,(120483/1000000)⟩, ⟨areaIndex (2,4,8),true,(293347/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(147699/500000)⟩, ⟨areaIndex (0,4,9),true,(359509/1000000)⟩, ⟨areaIndex (0,7,8),true,(95599/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(107347/1000000)⟩, ⟨areaIndex (3,7,8),true,(54699/500000)⟩, ⟨areaIndex (0,4,8),true,(20653/200000)⟩,
   ⟨areaIndex (2,5,8),true,(26779/200000)⟩, ⟨areaIndex (4,8,9),true,(40811/250000)⟩, ⟨areaIndex (4,5,7),false,(328397/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[75, 2, 8, 15, 12, 90, 80],⟨areaIndex (3,8,9),true,(182253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[1, 7, 85, 89, 15, 16],⟨areaIndex (0,2,7),true,(72441/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 8, 86, 90, 91, 11],⟨areaIndex (2,5,7),true,(67429/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[14, 82, 9, 50, 17, 35, 1],⟨areaIndex (0,2,8),true,(98249/500000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 88],⟨areaIndex (0,2,4),true,(695449/1000000)⟩⟩, .regular ⟨.polynomial 35,[81, 1, 112],⟨areaIndex (2,3,8),false,(150287/250000)⟩⟩,
   .regular ⟨.polynomial 0,[81, 4, 94],⟨areaIndex (0,4,7),false,(128739/200000)⟩⟩, .regular ⟨.polynomial 25,[114, 106, 6],⟨areaIndex (0,3,9),true,(368253/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[80, 96, 5],⟨areaIndex (4,5,7),false,(653719/1000000)⟩⟩, .regular ⟨.polynomial 36,[4, 93, 5, 97, 9],⟨areaIndex (0,2,7),true,(36323/250000)⟩⟩,
   .regular ⟨.polynomial 9,[12, 2, 92, 119, 11, 117, 86],⟨areaIndex (4,8,9),true,(269/1600)⟩⟩, .regular ⟨.polynomial 10,[8, 19, 90, 6, 95, 116, 4],⟨areaIndex (2,5,8),true,(33887/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(33887/250000)⟩, ⟨areaIndex (4,8,9),true,(269/1600)⟩, ⟨areaIndex (0,2,7),true,(36323/250000)⟩,
   ⟨areaIndex (4,5,7),false,(653719/1000000)⟩, ⟨areaIndex (0,3,9),true,(368253/1000000)⟩, ⟨areaIndex (0,4,7),false,(128739/200000)⟩,
   ⟨areaIndex (2,3,8),false,(150287/250000)⟩, ⟨areaIndex (0,2,4),true,(695449/1000000)⟩, ⟨areaIndex (0,2,8),true,(98249/500000)⟩,
   ⟨areaIndex (2,5,7),true,(67429/500000)⟩, ⟨areaIndex (0,2,7),true,(72441/500000)⟩, ⟨areaIndex (3,8,9),true,(182253/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 29,[106, 113, 93, 8, 101, 119, 61],⟨areaIndex (0,4,8),true,(2069/20000)⟩⟩, .regular ⟨.polynomial 11,[105, 112, 97, 5, 16, 113, 87],⟨areaIndex (3,7,8),true,(110997/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[102, 113, 98, 18, 16, 114, 88],⟨areaIndex (4,7,8),true,(54707/500000)⟩⟩, .regular ⟨.polynomial 37,[123, 17, 116, 109, 122, 104, 90],⟨areaIndex (3,5,8),true,(2333/20000)⟩⟩,
   .regular ⟨.polynomial 30,[11, 95, 121, 100, 48, 1, 88],⟨areaIndex (0,7,8),true,(47957/500000)⟩⟩, .regular ⟨.polynomial 38,[4, 0, 2],⟨areaIndex (0,4,7),true,(154389/500000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 117, 7],⟨areaIndex (0,4,9),true,(14583/40000)⟩⟩, .regular ⟨.polynomial 18,[111, 103, 5],⟨areaIndex (2,3,8),true,(296997/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[108, 104, 5],⟨areaIndex (2,4,8),true,(147707/500000)⟩⟩, .regular ⟨.polynomial 20,[68, 6, 100],⟨areaIndex (4,5,7),true,(358169/1000000)⟩⟩,
   .support 33 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [104, 22] ⟨areaIndex (2,4,9),true,(123293/1000000)⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[99, 3, 130, 19, 98, 117],⟨areaIndex (2,4,8),false,(5689/10000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(5689/10000)⟩, ⟨areaIndex (2,4,9),true,(123293/1000000)⟩, ⟨areaIndex (4,5,7),true,(358169/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(147707/500000)⟩, ⟨areaIndex (2,3,8),true,(296997/1000000)⟩, ⟨areaIndex (0,4,9),true,(14583/40000)⟩,
   ⟨areaIndex (0,4,7),true,(154389/500000)⟩, ⟨areaIndex (0,7,8),true,(47957/500000)⟩, ⟨areaIndex (3,5,8),true,(2333/20000)⟩,
   ⟨areaIndex (4,7,8),true,(54707/500000)⟩, ⟨areaIndex (3,7,8),true,(110997/1000000)⟩, ⟨areaIndex (0,4,8),true,(2069/20000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,0,3, false⟩,[99, 112, 6, 14, 100, 133],⟨areaIndex (0,3,7),false,(15797/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[100, 4, 12, 21, 17, 115, 105],⟨areaIndex (3,8,9),true,(46309/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[75, 10, 14, 6, 76, 122],⟨areaIndex (1,5,8),true,(131337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[21, 13, 111, 119, 77, 123, 0],⟨areaIndex (1,5,7),true,(237097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[100, 6, 25, 116, 77, 109],⟨areaIndex (3,5,7),false,(131669/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[5, 14, 113, 117, 24, 25],⟨areaIndex (0,2,7),true,(145809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[6, 15, 114, 118, 119, 18],⟨areaIndex (2,5,7),true,(135609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 110, 17, 15, 127, 3],⟨areaIndex (1,5,8),true,(132239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[23, 111, 17, 79, 27, 64, 2],⟨areaIndex (0,2,8),true,(98631/500000)⟩⟩, .regular ⟨.polynomial 39,[16, 117],⟨areaIndex (0,2,3),true,(173941/250000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 118],⟨areaIndex (0,2,4),true,(173941/250000)⟩⟩, .regular ⟨.polynomial 35,[111, 2, 142],⟨areaIndex (2,3,8),false,(9381/15625)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(9381/15625)⟩, ⟨areaIndex (0,2,4),true,(173941/250000)⟩, ⟨areaIndex (0,2,3),true,(173941/250000)⟩,
   ⟨areaIndex (0,2,8),true,(98631/500000)⟩, ⟨areaIndex (1,5,8),true,(132239/1000000)⟩, ⟨areaIndex (2,5,7),true,(135609/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(145809/1000000)⟩, ⟨areaIndex (3,5,7),false,(131669/200000)⟩, ⟨areaIndex (1,5,7),true,(237097/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(131337/1000000)⟩, ⟨areaIndex (3,8,9),true,(46309/250000)⟩, ⟨areaIndex (0,3,7),false,(15797/25000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 25,[143, 135, 10],⟨areaIndex (0,3,9),true,(92809/250000)⟩⟩, .regular ⟨.polynomial 2,[109, 125, 6],⟨areaIndex (4,5,7),false,(81621/125000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 122, 5, 126, 14],⟨areaIndex (0,2,7),true,(29197/200000)⟩⟩, .regular ⟨.polynomial 9,[18, 2, 121, 148, 16, 146, 115],⟨areaIndex (4,8,9),true,(170263/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 147, 119, 6, 124, 148, 15],⟨areaIndex (2,5,8),true,(136049/1000000)⟩⟩, .regular ⟨.polynomial 29,[135, 142, 122, 8, 130, 148, 90],⟨areaIndex (0,4,8),true,(12941/125000)⟩⟩,
   .regular ⟨.polynomial 11,[134, 141, 126, 5, 22, 142, 116],⟨areaIndex (3,7,8),true,(111669/1000000)⟩⟩, .regular ⟨.polynomial 12,[131, 142, 127, 24, 22, 143, 117],⟨areaIndex (4,7,8),true,(5523/50000)⟩⟩,
   .regular ⟨.polynomial 37,[152, 23, 145, 138, 151, 133, 119],⟨areaIndex (3,5,8),true,(29217/250000)⟩⟩, .regular ⟨.polynomial 30,[10, 124, 150, 129, 77, 1, 117],⟨areaIndex (0,7,8),true,(9607/100000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 0, 2],⟨areaIndex (0,4,7),true,(155029/500000)⟩⟩, .regular ⟨.polynomial 17,[5, 146, 7],⟨areaIndex (0,4,9),true,(366791/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(366791/1000000)⟩, ⟨areaIndex (0,4,7),true,(155029/500000)⟩, ⟨areaIndex (0,7,8),true,(9607/100000)⟩,
   ⟨areaIndex (3,5,8),true,(29217/250000)⟩, ⟨areaIndex (4,7,8),true,(5523/50000)⟩, ⟨areaIndex (3,7,8),true,(111669/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(12941/125000)⟩, ⟨areaIndex (2,5,8),true,(136049/1000000)⟩, ⟨areaIndex (4,8,9),true,(170263/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(29197/200000)⟩, ⟨areaIndex (4,5,7),false,(81621/125000)⟩, ⟨areaIndex (0,3,9),true,(92809/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 18,[140, 132, 5],⟨areaIndex (2,3,8),true,(297669/1000000)⟩⟩, .regular ⟨.polynomial 19,[137, 133, 5],⟨areaIndex (2,4,8),true,(14823/50000)⟩⟩,
   .regular ⟨.polynomial 20,[97, 6, 129],⟨areaIndex (4,5,7),true,(71843/200000)⟩⟩, .support 33 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [133, 27] ⟨areaIndex (2,4,9),true,(24769/200000)⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[128, 3, 159, 19, 127, 146],⟨areaIndex (2,4,8),false,(284021/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,3, false⟩,[128, 141, 6, 14, 129, 162],⟨areaIndex (0,3,7),false,(315547/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[129, 142, 7, 15, 20, 148],⟨areaIndex (2,3,7),true,(5813/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[130, 5, 13, 22, 18, 145, 135],⟨areaIndex (3,8,9),true,(93283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[20, 13, 140, 1, 106, 152, 24],⟨areaIndex (1,5,7),true,(237991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[129, 6, 26, 145, 106, 138],⟨areaIndex (3,5,7),false,(657493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[5, 14, 142, 146, 23, 25],⟨areaIndex (0,2,7),true,(73103/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[6, 15, 143, 147, 148, 18],⟨areaIndex (2,5,7),true,(27179/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(27179/200000)⟩, ⟨areaIndex (0,2,7),true,(73103/500000)⟩, ⟨areaIndex (3,5,7),false,(657493/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(237991/1000000)⟩, ⟨areaIndex (3,8,9),true,(93283/500000)⟩, ⟨areaIndex (2,3,7),true,(5813/62500)⟩,
   ⟨areaIndex (0,3,7),false,(315547/500000)⟩, ⟨areaIndex (2,4,8),false,(284021/500000)⟩, ⟨areaIndex (2,4,9),true,(24769/200000)⟩,
   ⟨areaIndex (4,5,7),true,(71843/200000)⟩, ⟨areaIndex (2,4,8),true,(14823/50000)⟩, ⟨areaIndex (2,3,8),true,(297669/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 139, 17, 15, 156, 3],⟨areaIndex (1,5,8),true,(16581/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[23, 140, 17, 108, 26, 93, 2],⟨areaIndex (0,2,8),true,(197511/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 146],⟨areaIndex (0,2,3),true,(8699/12500)⟩⟩, .regular ⟨.polynomial 34,[17, 147],⟨areaIndex (0,2,4),true,(8699/12500)⟩⟩,
   .regular ⟨.polynomial 35,[140, 2, 171],⟨areaIndex (2,3,8),false,(120027/200000)⟩⟩, .regular ⟨.polynomial 25,[172, 164, 9],⟨areaIndex (0,3,9),true,(186283/500000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 150, 23],⟨areaIndex (2,3,8),true,(297677/1000000)⟩⟩, .regular ⟨.polynomial 2,[139, 155, 7],⟨areaIndex (4,5,7),false,(326341/500000)⟩⟩,
   .regular ⟨.polynomial 41,[5, 156, 9, 162, 143],⟨areaIndex (2,3,7),true,(46527/500000)⟩⟩, .regular ⟨.polynomial 36,[5, 153, 7, 157, 16],⟨areaIndex (0,2,7),true,(4571/31250)⟩⟩,
   .regular ⟨.polynomial 9,[20, 4, 152, 179, 18, 177, 146],⟨areaIndex (4,8,9),true,(171199/1000000)⟩⟩, .regular ⟨.polynomial 28,[11, 178, 150, 8, 155, 179, 17],⟨areaIndex (2,5,8),true,(136283/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(136283/1000000)⟩, ⟨areaIndex (4,8,9),true,(171199/1000000)⟩, ⟨areaIndex (0,2,7),true,(4571/31250)⟩,
   ⟨areaIndex (2,3,7),true,(46527/500000)⟩, ⟨areaIndex (4,5,7),false,(326341/500000)⟩, ⟨areaIndex (2,3,8),true,(297677/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(186283/500000)⟩, ⟨areaIndex (2,3,8),false,(120027/200000)⟩, ⟨areaIndex (0,2,4),true,(8699/12500)⟩,
   ⟨areaIndex (0,2,3),true,(8699/12500)⟩, ⟨areaIndex (0,2,8),true,(197511/1000000)⟩, ⟨areaIndex (1,5,8),true,(16581/125000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 29,[166, 173, 153, 10, 161, 179, 121],⟨areaIndex (0,4,8),true,(51777/500000)⟩⟩, .regular ⟨.polynomial 11,[4, 172, 157, 7, 6, 173, 147],⟨areaIndex (3,7,8),true,(27993/250000)⟩⟩,
   .regular ⟨.polynomial 12,[162, 173, 158, 26, 24, 174, 148],⟨areaIndex (4,7,8),true,(55469/500000)⟩⟩, .regular ⟨.polynomial 37,[183, 25, 176, 169, 182, 164, 150],⟨areaIndex (3,5,8),true,(116979/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 155, 181, 160, 108, 1, 148],⟨areaIndex (0,7,8),true,(48071/500000)⟩⟩, .regular ⟨.polynomial 38,[4, 0, 2],⟨areaIndex (0,4,7),true,(155317/500000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 177, 7],⟨areaIndex (0,4,9),true,(367753/1000000)⟩⟩, .regular ⟨.polynomial 42,[176, 174, 10],⟨areaIndex (1,2,3),true,(139527/500000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 164, 6],⟨areaIndex (2,3,8),true,(149013/500000)⟩⟩, .regular ⟨.polynomial 19,[169, 165, 6],⟨areaIndex (2,4,8),true,(148469/500000)⟩⟩,
   .regular ⟨.polynomial 20,[129, 7, 161],⟨areaIndex (4,5,7),true,(359693/1000000)⟩⟩, .support 33 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [165, 30] ⟨areaIndex (2,4,9),true,(124079/1000000)⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(124079/1000000)⟩, ⟨areaIndex (4,5,7),true,(359693/1000000)⟩, ⟨areaIndex (2,4,8),true,(148469/500000)⟩,
   ⟨areaIndex (2,3,8),true,(149013/500000)⟩, ⟨areaIndex (1,2,3),true,(139527/500000)⟩, ⟨areaIndex (0,4,9),true,(367753/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(155317/500000)⟩, ⟨areaIndex (0,7,8),true,(48071/500000)⟩, ⟨areaIndex (3,5,8),true,(116979/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(55469/500000)⟩, ⟨areaIndex (3,7,8),true,(27993/250000)⟩, ⟨areaIndex (0,4,8),true,(51777/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 21,[4],⟨areaIndex (1,2,5),true,(139527/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[161, 4, 192, 23, 160, 179],⟨areaIndex (2,4,8),false,(567763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,3, false⟩,[161, 174, 8, 16, 162, 195],⟨areaIndex (0,3,7),false,(630769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[162, 175, 9, 17, 24, 181],⟨areaIndex (2,3,7),true,(93063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[163, 6, 15, 26, 22, 178, 168],⟨areaIndex (3,8,9),true,(37433/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[24, 15, 173, 1, 4, 185, 28],⟨areaIndex (1,5,7),true,(59597/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[162, 7, 30, 178, 139, 171],⟨areaIndex (3,5,7),false,(657169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[5, 16, 175, 179, 27, 29],⟨areaIndex (0,2,7),true,(18293/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[6, 17, 176, 180, 181, 20],⟨areaIndex (2,5,7),true,(17/125)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 172, 19, 17, 189, 3],⟨areaIndex (1,5,8),true,(16603/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[26, 173, 19, 141, 30, 126, 2],⟨areaIndex (0,2,8),true,(197607/1000000)⟩⟩, .regular ⟨.polynomial 39,[18, 179],⟨areaIndex (0,2,3),true,(86999/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(86999/125000)⟩, ⟨areaIndex (0,2,8),true,(197607/1000000)⟩, ⟨areaIndex (1,5,8),true,(16603/125000)⟩,
   ⟨areaIndex (2,5,7),true,(17/125)⟩, ⟨areaIndex (0,2,7),true,(18293/125000)⟩, ⟨areaIndex (3,5,7),false,(657169/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(59597/250000)⟩, ⟨areaIndex (3,8,9),true,(37433/200000)⟩, ⟨areaIndex (2,3,7),true,(93063/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(630769/1000000)⟩, ⟨areaIndex (2,4,8),false,(567763/1000000)⟩, ⟨areaIndex (1,2,5),true,(139527/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 34,[19, 180],⟨areaIndex (0,2,4),true,(86999/125000)⟩⟩, .regular ⟨.polynomial 35,[173, 2, 204],⟨areaIndex (2,3,8),false,(600039/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[205, 197, 9],⟨areaIndex (0,3,9),true,(74633/200000)⟩⟩, .regular ⟨.polynomial 40,[11, 183, 25],⟨areaIndex (2,3,8),true,(59607/200000)⟩⟩,
   .regular ⟨.polynomial 2,[172, 188, 7],⟨areaIndex (4,5,7),false,(652577/1000000)⟩⟩, .regular ⟨.polynomial 41,[5, 189, 9, 195, 176],⟨areaIndex (2,3,7),true,(2327/25000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 186, 7, 190, 16],⟨areaIndex (0,2,7),true,(36593/250000)⟩⟩, .regular ⟨.polynomial 27,[218, 192, 208, 18, 176],⟨areaIndex (0,2,5),true,(2053/20000)⟩⟩,
   .regular ⟨.polynomial 9,[22, 5, 186, 213, 20, 211, 180],⟨areaIndex (4,8,9),true,(171623/1000000)⟩⟩, .regular ⟨.polynomial 28,[12, 212, 184, 9, 189, 213, 18],⟨areaIndex (2,5,8),true,(136379/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[200, 207, 187, 11, 195, 213, 155],⟨areaIndex (0,4,8),true,(25891/250000)⟩⟩, .regular ⟨.polynomial 11,[5, 206, 191, 8, 7, 207, 181],⟨areaIndex (3,7,8),true,(28029/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(28029/250000)⟩, ⟨areaIndex (0,4,8),true,(25891/250000)⟩, ⟨areaIndex (2,5,8),true,(136379/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(171623/1000000)⟩, ⟨areaIndex (0,2,5),true,(2053/20000)⟩, ⟨areaIndex (0,2,7),true,(36593/250000)⟩,
   ⟨areaIndex (2,3,7),true,(2327/25000)⟩, ⟨areaIndex (4,5,7),false,(652577/1000000)⟩, ⟨areaIndex (2,3,8),true,(59607/200000)⟩,
   ⟨areaIndex (0,3,9),true,(74633/200000)⟩, ⟨areaIndex (2,3,8),false,(600039/1000000)⟩, ⟨areaIndex (0,2,4),true,(86999/125000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 12,[196, 207, 192, 29, 26, 208, 182],⟨areaIndex (4,7,8),true,(2223/20000)⟩⟩, .regular ⟨.polynomial 37,[217, 27, 210, 203, 216, 198, 184],⟨areaIndex (3,5,8),true,(117029/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 189, 215, 194, 6, 1, 182],⟨areaIndex (0,7,8),true,(3847/40000)⟩⟩, .regular ⟨.polynomial 38,[4, 0, 2],⟨areaIndex (0,4,7),true,(310889/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 211, 7],⟨areaIndex (0,4,9),true,(368187/1000000)⟩⟩, .regular ⟨.polynomial 42,[210, 208, 11],⟨areaIndex (1,2,3),true,(6977/25000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 198, 6],⟨areaIndex (2,3,8),true,(74549/250000)⟩⟩, .regular ⟨.polynomial 19,[203, 199, 6],⟨areaIndex (2,4,8),true,(5943/20000)⟩⟩,
   .regular ⟨.polynomial 20,[163, 7, 195],⟨areaIndex (4,5,7),true,(71981/200000)⟩⟩, .support 33 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [199, 31] ⟨areaIndex (2,4,9),true,(24831/200000)⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (1,2,5),true,(6977/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[195, 4, 226, 24, 194, 213],⟨areaIndex (2,4,8),false,(113531/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(113531/200000)⟩, ⟨areaIndex (1,2,5),true,(6977/25000)⟩, ⟨areaIndex (2,4,9),true,(24831/200000)⟩,
   ⟨areaIndex (4,5,7),true,(71981/200000)⟩, ⟨areaIndex (2,4,8),true,(5943/20000)⟩, ⟨areaIndex (2,3,8),true,(74549/250000)⟩,
   ⟨areaIndex (1,2,3),true,(6977/25000)⟩, ⟨areaIndex (0,4,9),true,(368187/1000000)⟩, ⟨areaIndex (0,4,7),true,(310889/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(3847/40000)⟩, ⟨areaIndex (3,5,8),true,(117029/1000000)⟩, ⟨areaIndex (4,7,8),true,(2223/20000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,0,3, false⟩,[195, 208, 8, 17, 196, 229],⟨areaIndex (0,3,7),false,(126131/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[196, 209, 9, 18, 25, 215],⟨areaIndex (2,3,7),true,(23271/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[197, 6, 15, 27, 23, 212, 202],⟨areaIndex (3,8,9),true,(93717/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[25, 15, 207, 1, 4, 219, 29],⟨areaIndex (1,5,7),true,(238561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[196, 7, 31, 212, 173, 205],⟨areaIndex (3,5,7),false,(13141/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[5, 16, 209, 213, 28, 30],⟨areaIndex (0,2,7),true,(183/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[6, 17, 210, 214, 215, 20],⟨areaIndex (2,5,7),true,(68021/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 206, 19, 17, 223, 3],⟨areaIndex (1,5,8),true,(132897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[27, 207, 19, 175, 31, 24, 2],⟨areaIndex (0,2,8),true,(3953/20000)⟩⟩, .regular ⟨.polynomial 39,[18, 213],⟨areaIndex (0,2,3),true,(27841/40000)⟩⟩,
   .regular ⟨.polynomial 34,[19, 214],⟨areaIndex (0,2,4),true,(27841/40000)⟩⟩, .regular ⟨.polynomial 35,[207, 2, 238],⟨areaIndex (2,3,8),false,(149999/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(149999/250000)⟩, ⟨areaIndex (0,2,4),true,(27841/40000)⟩, ⟨areaIndex (0,2,3),true,(27841/40000)⟩,
   ⟨areaIndex (0,2,8),true,(3953/20000)⟩, ⟨areaIndex (1,5,8),true,(132897/1000000)⟩, ⟨areaIndex (2,5,7),true,(68021/500000)⟩,
   ⟨areaIndex (0,2,7),true,(183/1250)⟩, ⟨areaIndex (3,5,7),false,(13141/20000)⟩, ⟨areaIndex (1,5,7),true,(238561/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(93717/500000)⟩, ⟨areaIndex (2,3,7),true,(23271/250000)⟩, ⟨areaIndex (0,3,7),false,(126131/200000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 25,[239, 231, 9],⟨areaIndex (0,3,9),true,(186717/500000)⟩⟩, .regular ⟨.polynomial 40,[11, 217, 25],⟨areaIndex (2,3,8),true,(1491/5000)⟩⟩,
   .regular ⟨.polynomial 2,[206, 222, 7],⟨areaIndex (4,5,7),false,(130507/200000)⟩⟩, .regular ⟨.polynomial 41,[5, 223, 9, 229, 210],⟨areaIndex (2,3,7),true,(93091/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 220, 7, 224, 16],⟨areaIndex (0,2,7),true,(36603/250000)⟩⟩, .regular ⟨.polynomial 27,[252, 226, 242, 18, 210],⟨areaIndex (0,2,5),true,(25663/250000)⟩⟩,
   .regular ⟨.polynomial 9,[22, 5, 220, 247, 20, 245, 214],⟨areaIndex (4,8,9),true,(17181/100000)⟩⟩, .regular ⟨.polynomial 28,[12, 246, 218, 9, 223, 247, 18],⟨areaIndex (2,5,8),true,(27283/200000)⟩⟩,
   .regular ⟨.polynomial 29,[234, 241, 221, 11, 229, 247, 189],⟨areaIndex (0,4,8),true,(6473/62500)⟩⟩, .regular ⟨.polynomial 11,[5, 240, 225, 8, 7, 241, 215],⟨areaIndex (3,7,8),true,(56091/500000)⟩⟩,
   .regular ⟨.polynomial 12,[230, 241, 226, 29, 26, 242, 216],⟨areaIndex (4,7,8),true,(27811/250000)⟩⟩, .regular ⟨.polynomial 37,[251, 27, 244, 237, 250, 232, 218],⟨areaIndex (3,5,8),true,(117051/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(117051/1000000)⟩, ⟨areaIndex (4,7,8),true,(27811/250000)⟩, ⟨areaIndex (3,7,8),true,(56091/500000)⟩,
   ⟨areaIndex (0,4,8),true,(6473/62500)⟩, ⟨areaIndex (2,5,8),true,(27283/200000)⟩, ⟨areaIndex (4,8,9),true,(17181/100000)⟩,
   ⟨areaIndex (0,2,5),true,(25663/250000)⟩, ⟨areaIndex (0,2,7),true,(36603/250000)⟩, ⟨areaIndex (2,3,7),true,(93091/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(130507/200000)⟩, ⟨areaIndex (2,3,8),true,(1491/5000)⟩, ⟨areaIndex (0,3,9),true,(186717/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 30,[13, 223, 249, 228, 6, 1, 216],⟨areaIndex (0,7,8),true,(96189/1000000)⟩⟩, .regular ⟨.polynomial 38,[4, 0, 2],⟨areaIndex (0,4,7),true,(311001/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 245, 7],⟨areaIndex (0,4,9),true,(184189/500000)⟩⟩, .regular ⟨.polynomial 42,[244, 242, 11],⟨areaIndex (1,2,3),true,(279091/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 232, 6],⟨areaIndex (2,3,8),true,(298273/1000000)⟩⟩, .regular ⟨.polynomial 19,[237, 233, 6],⟨areaIndex (2,4,8),true,(74311/250000)⟩⟩,
   .regular ⟨.polynomial 20,[197, 7, 229],⟨areaIndex (4,5,7),true,(359999/1000000)⟩⟩, .support 33 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [233, 31] ⟨areaIndex (2,4,9),true,(24837/200000)⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (1,2,5),true,(279091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[229, 4, 260, 24, 228, 247],⟨areaIndex (2,4,8),false,(567607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,3, false⟩,[229, 242, 8, 17, 230, 263],⟨areaIndex (0,3,7),false,(63061/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[230, 243, 9, 18, 25, 249],⟨areaIndex (2,3,7),true,(93093/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(93093/1000000)⟩, ⟨areaIndex (0,3,7),false,(63061/100000)⟩, ⟨areaIndex (2,4,8),false,(567607/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(279091/1000000)⟩, ⟨areaIndex (2,4,9),true,(24837/200000)⟩, ⟨areaIndex (4,5,7),true,(359999/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(74311/250000)⟩, ⟨areaIndex (2,3,8),true,(298273/1000000)⟩, ⟨areaIndex (1,2,3),true,(279091/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(184189/500000)⟩, ⟨areaIndex (0,4,7),true,(311001/1000000)⟩, ⟨areaIndex (0,7,8),true,(96189/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[231, 6, 15, 27, 23, 246, 236],⟨areaIndex (3,8,9),true,(93777/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[25, 15, 241, 1, 4, 253, 29],⟨areaIndex (1,5,7),true,(47727/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[230, 7, 31, 246, 207, 239],⟨areaIndex (3,5,7),false,(328501/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[5, 16, 243, 247, 28, 30],⟨areaIndex (0,2,7),true,(18303/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[6, 17, 244, 248, 249, 20],⟨areaIndex (2,5,7),true,(136059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 240, 19, 17, 257, 3],⟨areaIndex (1,5,8),true,(2077/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[27, 241, 19, 209, 31, 24, 2],⟨areaIndex (0,2,8),true,(49417/250000)⟩⟩, .regular ⟨.polynomial 39,[18, 247],⟨areaIndex (0,2,3),true,(696039/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[19, 248],⟨areaIndex (0,2,4),true,(696039/1000000)⟩⟩, .regular ⟨.polynomial 35,[241, 2, 272],⟨areaIndex (2,3,8),false,(299989/500000)⟩⟩,
   .regular ⟨.polynomial 25,[273, 265, 9],⟨areaIndex (0,3,9),true,(186777/500000)⟩⟩, .regular ⟨.polynomial 40,[11, 251, 25],⟨areaIndex (2,3,8),true,(11931/40000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(11931/40000)⟩, ⟨areaIndex (0,3,9),true,(186777/500000)⟩, ⟨areaIndex (2,3,8),false,(299989/500000)⟩,
   ⟨areaIndex (0,2,4),true,(696039/1000000)⟩, ⟨areaIndex (0,2,3),true,(696039/1000000)⟩, ⟨areaIndex (0,2,8),true,(49417/250000)⟩,
   ⟨areaIndex (1,5,8),true,(2077/15625)⟩, ⟨areaIndex (2,5,7),true,(136059/1000000)⟩, ⟨areaIndex (0,2,7),true,(18303/125000)⟩,
   ⟨areaIndex (3,5,7),false,(328501/500000)⟩, ⟨areaIndex (1,5,7),true,(47727/200000)⟩, ⟨areaIndex (3,8,9),true,(93777/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 2,[240, 256, 7],⟨areaIndex (4,5,7),false,(326259/500000)⟩⟩, .regular ⟨.polynomial 41,[5, 257, 9, 263, 244],⟨areaIndex (2,3,7),true,(11637/125000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 254, 7, 258, 16],⟨areaIndex (0,2,7),true,(14643/100000)⟩⟩, .regular ⟨.polynomial 27,[286, 260, 276, 18, 244],⟨areaIndex (0,2,5),true,(51327/500000)⟩⟩,
   .regular ⟨.polynomial 9,[22, 5, 254, 281, 20, 279, 248],⟨areaIndex (4,8,9),true,(42973/250000)⟩⟩, .regular ⟨.polynomial 28,[12, 280, 252, 9, 257, 281, 18],⟨areaIndex (2,5,8),true,(136429/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[268, 275, 255, 11, 263, 281, 223],⟨areaIndex (0,4,8),true,(10357/100000)⟩⟩, .regular ⟨.polynomial 11,[5, 274, 259, 8, 7, 275, 249],⟨areaIndex (3,7,8),true,(112211/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[264, 275, 260, 29, 26, 276, 250],⟨areaIndex (4,7,8),true,(55643/500000)⟩⟩, .regular ⟨.polynomial 37,[285, 27, 278, 271, 284, 266, 252],⟨areaIndex (3,5,8),true,(117061/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 257, 283, 262, 6, 1, 250],⟨areaIndex (0,7,8),true,(24049/250000)⟩⟩, .regular ⟨.polynomial 38,[4, 0, 2],⟨areaIndex (0,4,7),true,(77763/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(77763/250000)⟩, ⟨areaIndex (0,7,8),true,(24049/250000)⟩, ⟨areaIndex (3,5,8),true,(117061/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(55643/500000)⟩, ⟨areaIndex (3,7,8),true,(112211/1000000)⟩, ⟨areaIndex (0,4,8),true,(10357/100000)⟩,
   ⟨areaIndex (2,5,8),true,(136429/1000000)⟩, ⟨areaIndex (4,8,9),true,(42973/250000)⟩, ⟨areaIndex (0,2,5),true,(51327/500000)⟩,
   ⟨areaIndex (0,2,7),true,(14643/100000)⟩, ⟨areaIndex (2,3,7),true,(11637/125000)⟩, ⟨areaIndex (4,5,7),false,(326259/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 17,[5, 279, 7],⟨areaIndex (0,4,9),true,(184231/500000)⟩⟩, .regular ⟨.polynomial 42,[278, 276, 11],⟨areaIndex (1,2,3),true,(34887/125000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 266, 6],⟨areaIndex (2,3,8),true,(298307/1000000)⟩⟩, .regular ⟨.polynomial 19,[271, 267, 6],⟨areaIndex (2,4,8),true,(148643/500000)⟩⟩,
   .regular ⟨.polynomial 20,[231, 7, 263],⟨areaIndex (4,5,7),true,(360041/1000000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (1,2,5),true,(34887/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[262, 3, 293, 23, 261, 280],⟨areaIndex (2,4,8),false,(567587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[262, 275, 7, 16, 23, 281],⟨areaIndex (2,3,7),true,(93097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[263, 4, 13, 25, 21, 278, 268],⟨areaIndex (3,8,9),true,(23451/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[23, 13, 273, 1, 3, 285, 27],⟨areaIndex (1,5,7),true,(119333/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[262, 5, 29, 278, 239, 271],⟨areaIndex (3,5,7),false,(656983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[4, 14, 275, 279, 26, 28],⟨areaIndex (0,2,7),true,(29287/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(29287/200000)⟩, ⟨areaIndex (3,5,7),false,(656983/1000000)⟩, ⟨areaIndex (1,5,7),true,(119333/500000)⟩,
   ⟨areaIndex (3,8,9),true,(23451/125000)⟩, ⟨areaIndex (2,3,7),true,(93097/1000000)⟩, ⟨areaIndex (2,4,8),false,(567587/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(34887/125000)⟩, ⟨areaIndex (4,5,7),true,(360041/1000000)⟩, ⟨areaIndex (2,4,8),true,(148643/500000)⟩,
   ⟨areaIndex (2,3,8),true,(298307/1000000)⟩, ⟨areaIndex (1,2,3),true,(34887/125000)⟩, ⟨areaIndex (0,4,9),true,(184231/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[5, 15, 276, 280, 281, 18],⟨areaIndex (2,5,7),true,(136067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 272, 17, 15, 289, 3],⟨areaIndex (1,5,8),true,(132941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[25, 273, 17, 241, 29, 22, 2],⟨areaIndex (0,2,8),true,(49419/250000)⟩⟩, .regular ⟨.polynomial 39,[16, 279],⟨areaIndex (0,2,3),true,(348023/500000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 280],⟨areaIndex (0,2,4),true,(348023/500000)⟩⟩, .regular ⟨.polynomial 35,[273, 2, 304],⟨areaIndex (2,3,8),false,(59997/100000)⟩⟩,
   .regular ⟨.polynomial 25,[305, 297, 9],⟨areaIndex (0,3,9),true,(46701/125000)⟩⟩, .regular ⟨.polynomial 40,[11, 283, 23],⟨areaIndex (2,3,8),true,(74577/250000)⟩⟩,
   .regular ⟨.polynomial 2,[272, 288, 7],⟨areaIndex (4,5,7),false,(65251/100000)⟩⟩, .regular ⟨.polynomial 41,[5, 289, 9, 295, 276],⟨areaIndex (2,3,7),true,(46549/500000)⟩⟩,
   .regular ⟨.polynomial 11,[0, 301, 286, 3, 2, 302, 276],⟨areaIndex (3,7,8),true,(3507/31250)⟩⟩, .regular ⟨.polynomial 12,[291, 302, 287, 22, 19, 303, 277],⟨areaIndex (4,7,8),true,(22261/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(22261/200000)⟩, ⟨areaIndex (3,7,8),true,(3507/31250)⟩, ⟨areaIndex (2,3,7),true,(46549/500000)⟩,
   ⟨areaIndex (4,5,7),false,(65251/100000)⟩, ⟨areaIndex (2,3,8),true,(74577/250000)⟩, ⟨areaIndex (0,3,9),true,(46701/125000)⟩,
   ⟨areaIndex (2,3,8),false,(59997/100000)⟩, ⟨areaIndex (0,2,4),true,(348023/500000)⟩, ⟨areaIndex (0,2,3),true,(348023/500000)⟩,
   ⟨areaIndex (0,2,8),true,(49419/250000)⟩, ⟨areaIndex (1,5,8),true,(132941/1000000)⟩, ⟨areaIndex (2,5,7),true,(136067/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 37,[312, 20, 305, 298, 311, 293, 279],⟨areaIndex (3,5,8),true,(58533/500000)⟩⟩, .regular ⟨.polynomial 30,[8, 284, 310, 289, 33, 1, 277],⟨areaIndex (0,7,8),true,(96199/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[313, 0, 3],⟨areaIndex (0,3,7),true,(301423/1000000)⟩⟩, .regular ⟨.polynomial 42,[304, 302, 5],⟨areaIndex (1,2,3),true,(139549/500000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 292, 5],⟨areaIndex (2,3,8),true,(149161/500000)⟩⟩, .regular ⟨.polynomial 19,[297, 293, 5],⟨areaIndex (2,4,8),true,(59461/200000)⟩⟩,
   .regular ⟨.polynomial 20,[257, 6, 289],⟨areaIndex (4,5,7),true,(18003/50000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (1,2,5),true,(139549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[288, 3, 319, 17, 287, 306],⟨areaIndex (2,4,8),false,(283789/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[15, 10, 297, 11, 1, 309, 19],⟨areaIndex (1,5,7),true,(5967/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[286, 3, 21, 302, 263, 295],⟨areaIndex (3,5,7),false,(328487/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[2, 11, 299, 303, 18, 20],⟨areaIndex (0,2,7),true,(3661/25000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(3661/25000)⟩, ⟨areaIndex (3,5,7),false,(328487/500000)⟩, ⟨areaIndex (1,5,7),true,(5967/25000)⟩,
   ⟨areaIndex (2,4,8),false,(283789/500000)⟩, ⟨areaIndex (1,2,5),true,(139549/500000)⟩, ⟨areaIndex (4,5,7),true,(18003/50000)⟩,
   ⟨areaIndex (2,4,8),true,(59461/200000)⟩, ⟨areaIndex (2,3,8),true,(149161/500000)⟩, ⟨areaIndex (1,2,3),true,(139549/500000)⟩,
   ⟨areaIndex (0,3,7),true,(301423/1000000)⟩, ⟨areaIndex (0,7,8),true,(96199/1000000)⟩, ⟨areaIndex (3,5,8),true,(58533/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 295, 13, 11, 312, 2],⟨areaIndex (1,5,8),true,(132947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[16, 296, 13, 264, 20, 45, 1],⟨areaIndex (0,2,8),true,(197679/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(197679/1000000)⟩, ⟨areaIndex (1,5,8),true,(132947/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(348023/500000)⟩, ⟨areaIndex (0,2,8),true,(197679/1000000)⟩, ⟨areaIndex (0,3,7),true,(301423/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(46701/125000)⟩, ⟨areaIndex (1,5,8),true,(132947/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,4,8),true,(59461/200000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state24.contains) = true := by decide +kernel
  intro e he
  exact hb25 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmppStage1
