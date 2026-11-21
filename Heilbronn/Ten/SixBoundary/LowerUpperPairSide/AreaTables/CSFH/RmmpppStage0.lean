module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21133/200000),(907/1000)), ((119863/1000000),(448587/500000)), ((21133/200000),(907/1000)), ((119863/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(119149/157000))]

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
   Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,8,9) false, Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(20131564659/200000000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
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
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179868435341/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (20131564659/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation14 : Relation := .six 0 3 2 5 7 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 3 2 5 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 4 0 3 5 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 4 0 3 8 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 4 5 0 2 3 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 5 7 0 2 4 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,2,3,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,8,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,3,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (2,4,5,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (4,5,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def terms25 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,2,3) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,2,9) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,3,9) 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (2,4,5) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,8,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (4,5,7) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 0 3 2 4 8 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 0 8 2 3 4 5

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 0 9 2 3 7 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 1 3 0 2 7 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 7 8 1 2 3 5

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (0,3,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,4,8,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,3,8) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 0 9 2 4 7 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 4 8 0 2 3 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 7 8 0 2 4 5

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (2,4,7,8)

def clause45 : Clause := [(relation45.index facts false).getD []]

def terms46 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((-1),[(0,7,8)]), ((-1),[(1,7,8)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation49 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49]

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
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 47, 24],⟨areaIndex (0,3,7),false,(694479/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 47, 38],⟨areaIndex (1,3,8),false,(694479/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 44, 36],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 21, 19],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 33, 45, 41, 5],⟨areaIndex (0,2,8),true,(114959/1000000)⟩⟩, .regular ⟨.polynomial 5,[55, 25, 50, 31, 7],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 6,[50, 26, 47, 28, 10],⟨areaIndex (2,4,9),true,(108503/1000000)⟩⟩, .regular ⟨.polynomial 7,[51, 21, 2, 25, 4],⟨areaIndex (0,2,7),true,(108159/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[27, 22, 26, 23, 5],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩, .regular ⟨.polynomial 9,[54, 33, 47, 3, 14],⟨areaIndex (2,3,7),true,(106721/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[45, 27, 44, 29, 13],⟨areaIndex (4,5,8),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 11,[18, 55, 19, 54, 0, 3, 7],⟨areaIndex (0,2,8),true,(3787/31250)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(3787/31250)⟩, ⟨areaIndex (4,5,8),true,(25661/250000)⟩, ⟨areaIndex (2,3,7),true,(106721/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(105223/1000000)⟩, ⟨areaIndex (0,2,7),true,(108159/1000000)⟩, ⟨areaIndex (2,4,9),true,(108503/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(52731/500000)⟩, ⟨areaIndex (0,2,8),true,(114959/1000000)⟩, ⟨areaIndex (4,5,7),false,(695577/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (1,3,8),false,(694479/1000000)⟩, ⟨areaIndex (0,3,7),false,(694479/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[40, 50, 3, 61, 39, 51, 16],⟨areaIndex (1,5,7),true,(59833/500000)⟩⟩, .regular ⟨.polynomial 13,[0, 50, 20, 62, 36, 52, 12],⟨areaIndex (1,5,8),true,(60707/500000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 51, 21, 59, 28, 53, 13],⟨areaIndex (2,5,8),true,(2987/25000)⟩⟩, .regular ⟨.polynomial 15,[22, 9, 29, 40, 0, 39, 13],⟨areaIndex (2,5,7),true,(61529/500000)⟩⟩,
   .regular ⟨.polynomial 16,[55, 33, 48, 38, 53, 35, 19],⟨areaIndex (3,5,8),true,(115137/1000000)⟩⟩, .regular ⟨.polynomial 17,[54, 10, 46, 39, 53, 34, 20],⟨areaIndex (3,8,9),true,(28059/250000)⟩⟩,
   .regular ⟨.polynomial 18,[39, 53, 55, 37, 6, 30, 22],⟨areaIndex (4,5,8),true,(28287/250000)⟩⟩, .regular ⟨.polynomial 19,[63, 26, 36, 52, 53, 3, 15],⟨areaIndex (0,2,8),true,(29309/200000)⟩⟩,
   .regular ⟨.polynomial 20,[24, 0, 57],⟨areaIndex (2,3,8),false,(329899/500000)⟩⟩, .regular ⟨.polynomial 21,[58, 50, 3],⟨areaIndex (0,3,9),true,(74559/250000)⟩⟩,
   .regular ⟨.polynomial 22,[12, 36, 31],⟨areaIndex (2,3,8),true,(292721/1000000)⟩⟩, .regular ⟨.polynomial 23,[23, 41, 7],⟨areaIndex (4,5,7),false,(665519/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(665519/1000000)⟩, ⟨areaIndex (2,3,8),true,(292721/1000000)⟩, ⟨areaIndex (0,3,9),true,(74559/250000)⟩,
   ⟨areaIndex (2,3,8),false,(329899/500000)⟩, ⟨areaIndex (0,2,8),true,(29309/200000)⟩, ⟨areaIndex (4,5,8),true,(28287/250000)⟩,
   ⟨areaIndex (3,8,9),true,(28059/250000)⟩, ⟨areaIndex (3,5,8),true,(115137/1000000)⟩, ⟨areaIndex (2,5,7),true,(61529/500000)⟩,
   ⟨areaIndex (2,5,8),true,(2987/25000)⟩, ⟨areaIndex (1,5,8),true,(60707/500000)⟩, ⟨areaIndex (1,5,7),true,(59833/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[5, 32, 31],⟨areaIndex (4,5,7),true,(74787/250000)⟩⟩, .regular ⟨.polynomial 25,[19],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 26,[38],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 27,[46],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[32, 5, 65, 8, 33, 22],⟨areaIndex (1,3,8),false,(158763/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[33, 6, 66, 9, 64, 48, 41],⟨areaIndex (4,5,8),true,(38787/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[33, 47, 64, 10, 8, 50, 40],⟨areaIndex (3,8,9),true,(2468/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[2, 40, 54, 55, 57, 51, 44],⟨areaIndex (2,7,9),true,(60119/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[5, 15, 17, 9, 82, 81, 80],⟨areaIndex (0,1,8),true,(17217/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[12, 42, 47, 23, 83, 82, 0],⟨areaIndex (0,1,7),true,(190517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[13, 43, 48, 24, 8, 59, 20],⟨areaIndex (1,5,7),true,(190997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[35, 10, 19, 53, 8, 47],⟨areaIndex (3,5,7),false,(67173/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(67173/100000)⟩, ⟨areaIndex (1,5,7),true,(190997/1000000)⟩, ⟨areaIndex (0,1,7),true,(190517/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(17217/100000)⟩, ⟨areaIndex (2,7,9),true,(60119/500000)⟩, ⟨areaIndex (3,8,9),true,(2468/15625)⟩,
   ⟨areaIndex (4,5,8),true,(38787/250000)⟩, ⟨areaIndex (1,3,8),false,(158763/250000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(52731/500000)⟩, ⟨areaIndex (4,5,7),true,(74787/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[36, 6, 21, 53, 36],⟨areaIndex (2,4,8),false,(606949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[0, 45, 51, 55, 81, 17],⟨areaIndex (0,2,7),true,(16099/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[1, 46, 52, 56, 57, 23],⟨areaIndex (2,5,7),true,(24929/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 46, 48, 22, 88, 87, 5],⟨areaIndex (0,1,8),true,(96461/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[16, 47, 48, 10, 84, 83, 2],⟨areaIndex (0,2,8),true,(11583/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[17, 48, 49, 11, 60, 2],⟨areaIndex (2,5,8),true,(126037/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[47, 8, 66],⟨areaIndex (0,3,7),false,(298481/500000)⟩⟩, .regular ⟨.polynomial 1,[48, 3, 80],⟨areaIndex (1,3,8),false,(594557/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[48, 3, 81],⟨areaIndex (2,3,8),false,(124203/200000)⟩⟩, .regular ⟨.polynomial 29,[7, 75, 13],⟨areaIndex (0,2,9),true,(34203/100000)⟩⟩,
   .regular ⟨.polynomial 30,[83, 75, 15],⟨areaIndex (0,3,9),true,(21497/62500)⟩⟩, .regular ⟨.polynomial 31,[47, 5, 17],⟨areaIndex (2,4,8),false,(75049/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(75049/125000)⟩, ⟨areaIndex (0,3,9),true,(21497/62500)⟩, ⟨areaIndex (0,2,9),true,(34203/100000)⟩,
   ⟨areaIndex (2,3,8),false,(124203/200000)⟩, ⟨areaIndex (1,3,8),false,(594557/1000000)⟩, ⟨areaIndex (0,3,7),false,(298481/500000)⟩,
   ⟨areaIndex (2,5,8),true,(126037/1000000)⟩, ⟨areaIndex (0,2,8),true,(11583/62500)⟩, ⟨areaIndex (0,1,8),true,(96461/500000)⟩,
   ⟨areaIndex (2,5,7),true,(24929/200000)⟩, ⟨areaIndex (0,2,7),true,(16099/125000)⟩, ⟨areaIndex (2,4,8),false,(606949/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[62, 16, 54],⟨areaIndex (2,8,9),true,(153119/500000)⟩⟩, .regular ⟨.polynomial 33,[19, 57, 56],⟨areaIndex (4,5,7),true,(85287/250000)⟩⟩,
   .regular ⟨.polynomial 6,[94, 70, 4, 72, 54],⟨areaIndex (2,4,9),true,(116803/1000000)⟩⟩, .regular ⟨.polynomial 8,[70, 65, 69, 9, 3],⟨areaIndex (2,5,7),true,(63511/500000)⟩⟩,
   .regular ⟨.polynomial 13,[17, 89, 59, 101, 75, 91, 9],⟨areaIndex (1,5,8),true,(3809/25000)⟩⟩, .regular ⟨.polynomial 34,[70, 6, 4, 93, 2, 90, 57],⟨areaIndex (4,8,9),true,(4783/31250)⟩⟩,
   .regular ⟨.polynomial 14,[2, 91, 61, 99, 68, 93, 11],⟨areaIndex (2,5,8),true,(71197/500000)⟩⟩, .regular ⟨.polynomial 35,[77, 87, 67, 14, 74, 92, 28],⟨areaIndex (0,4,8),true,(20461/200000)⟩⟩,
   .regular ⟨.polynomial 36,[46, 85, 70, 9, 33, 86, 58],⟨areaIndex (3,7,8),true,(99619/1000000)⟩⟩, .regular ⟨.polynomial 37,[71, 106, 88, 51, 16, 81, 13],⟨areaIndex (0,2,7),true,(154039/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[65, 52, 72, 83, 3, 82, 14],⟨areaIndex (2,5,7),true,(36831/250000)⟩⟩, .regular ⟨.polynomial 38,[53, 66, 84, 73, 33, 2, 32],⟨areaIndex (1,7,8),true,(23389/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(23389/250000)⟩, ⟨areaIndex (2,5,7),true,(36831/250000)⟩, ⟨areaIndex (0,2,7),true,(154039/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(99619/1000000)⟩, ⟨areaIndex (0,4,8),true,(20461/200000)⟩, ⟨areaIndex (2,5,8),true,(71197/500000)⟩,
   ⟨areaIndex (4,8,9),true,(4783/31250)⟩, ⟨areaIndex (1,5,8),true,(3809/25000)⟩, ⟨areaIndex (2,5,7),true,(63511/500000)⟩,
   ⟨areaIndex (2,4,9),true,(116803/1000000)⟩, ⟨areaIndex (4,5,7),true,(85287/250000)⟩, ⟨areaIndex (2,8,9),true,(153119/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[97, 91, 3],⟨areaIndex (0,3,7),true,(285619/1000000)⟩⟩, .regular ⟨.polynomial 40,[5, 90, 7],⟨areaIndex (0,4,9),true,(348361/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[62, 80, 3],⟨areaIndex (4,5,7),false,(641253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[68, 87, 2, 29, 108, 57],⟨areaIndex (2,3,7),true,(53757/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[67, 81, 8, 23, 17, 84, 74],⟨areaIndex (3,8,9),true,(8621/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[21, 8, 5, 89, 91, 85, 16],⟨areaIndex (2,7,9),true,(63177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[21, 9, 80, 2, 116, 115, 26],⟨areaIndex (0,1,7),true,(200301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[22, 10, 81, 3, 41, 92, 14],⟨areaIndex (1,5,7),true,(201717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[68, 18, 9, 86, 41, 80],⟨areaIndex (3,5,7),false,(161051/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[0, 76, 12, 52, 118, 117, 2],⟨areaIndex (0,1,8),true,(9947/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[7, 77, 78, 40, 114, 113, 12],⟨areaIndex (0,2,8),true,(19493/100000)⟩⟩, .regular ⟨.polynomial 0,[76, 4, 95],⟨areaIndex (0,3,7),false,(293589/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(293589/500000)⟩, ⟨areaIndex (0,2,8),true,(19493/100000)⟩, ⟨areaIndex (0,1,8),true,(9947/50000)⟩,
   ⟨areaIndex (3,5,7),false,(161051/250000)⟩, ⟨areaIndex (1,5,7),true,(201717/1000000)⟩, ⟨areaIndex (0,1,7),true,(200301/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(63177/500000)⟩, ⟨areaIndex (3,8,9),true,(8621/50000)⟩, ⟨areaIndex (2,3,7),true,(53757/500000)⟩,
   ⟨areaIndex (4,5,7),false,(641253/1000000)⟩, ⟨areaIndex (0,4,9),true,(348361/1000000)⟩, ⟨areaIndex (0,3,7),true,(285619/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 1,[77, 2, 109],⟨areaIndex (1,3,8),false,(588539/1000000)⟩⟩, .regular ⟨.polynomial 28,[77, 2, 110],⟨areaIndex (2,3,8),false,(611413/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[16, 104, 8],⟨areaIndex (0,2,9),true,(373393/1000000)⟩⟩, .regular ⟨.polynomial 30,[112, 104, 10],⟨areaIndex (0,3,9),true,(17921/50000)⟩⟩,
   .regular ⟨.polynomial 41,[12, 90, 19],⟨areaIndex (2,3,8),true,(300133/1000000)⟩⟩, .regular ⟨.polynomial 32,[91, 11, 83],⟨areaIndex (2,8,9),true,(156177/500000)⟩⟩,
   .regular ⟨.polynomial 13,[10, 115, 85, 127, 18, 117, 6],⟨areaIndex (1,5,8),true,(31337/200000)⟩⟩, .regular ⟨.polynomial 14,[20, 116, 86, 124, 93, 118, 7],⟨areaIndex (2,5,8),true,(73991/500000)⟩⟩,
   .regular ⟨.polynomial 35,[102, 112, 92, 9, 99, 117, 53],⟨areaIndex (0,4,8),true,(103289/1000000)⟩⟩, .regular ⟨.polynomial 36,[17, 110, 95, 5, 4, 111, 83],⟨areaIndex (3,7,8),true,(102657/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[100, 111, 96, 20, 99, 112, 84],⟨areaIndex (4,7,8),true,(24133/250000)⟩⟩, .regular ⟨.polynomial 37,[97, 132, 114, 77, 12, 107, 10],⟨areaIndex (0,2,7),true,(39283/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(39283/250000)⟩, ⟨areaIndex (4,7,8),true,(24133/250000)⟩, ⟨areaIndex (3,7,8),true,(102657/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(103289/1000000)⟩, ⟨areaIndex (2,5,8),true,(73991/500000)⟩, ⟨areaIndex (1,5,8),true,(31337/200000)⟩,
   ⟨areaIndex (2,8,9),true,(156177/500000)⟩, ⟨areaIndex (2,3,8),true,(300133/1000000)⟩, ⟨areaIndex (0,3,9),true,(17921/50000)⟩,
   ⟨areaIndex (0,2,9),true,(373393/1000000)⟩, ⟨areaIndex (2,3,8),false,(611413/1000000)⟩, ⟨areaIndex (1,3,8),false,(588539/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 15,[91, 78, 98, 109, 4, 108, 11],⟨areaIndex (2,5,7),true,(149713/1000000)⟩⟩, .regular ⟨.polynomial 43,[105, 4, 9, 102, 10, 96, 89],⟨areaIndex (4,8,9),true,(40121/250000)⟩⟩,
   .regular ⟨.polynomial 44,[130, 93, 121, 100, 129, 3, 86],⟨areaIndex (0,7,8),true,(46603/500000)⟩⟩, .regular ⟨.polynomial 38,[81, 94, 112, 101, 61, 5, 60],⟨areaIndex (1,7,8),true,(9391/100000)⟩⟩,
   .regular ⟨.polynomial 39,[125, 1, 6],⟨areaIndex (0,3,7),true,(288863/1000000)⟩⟩, .regular ⟨.polynomial 40,[8, 118, 3],⟨areaIndex (0,4,9),true,(356773/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[26, 104, 8],⟨areaIndex (2,3,8),true,(303171/1000000)⟩⟩, .regular ⟨.polynomial 23,[91, 109, 6],⟨areaIndex (4,5,7),false,(39929/62500)⟩⟩,
   .regular ⟨.polynomial 45,[110, 106, 9],⟨areaIndex (2,4,8),true,(70633/250000)⟩⟩, .regular ⟨.polynomial 24,[63, 10, 100],⟨areaIndex (4,5,7),true,(8617/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[99, 118, 5, 27, 139, 88],⟨areaIndex (2,3,7),true,(53951/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[99, 4, 132, 24, 100, 89],⟨areaIndex (1,3,8),false,(293841/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(293841/500000)⟩, ⟨areaIndex (2,3,7),true,(53951/500000)⟩, ⟨areaIndex (4,5,7),true,(8617/25000)⟩,
   ⟨areaIndex (2,4,8),true,(70633/250000)⟩, ⟨areaIndex (4,5,7),false,(39929/62500)⟩, ⟨areaIndex (2,3,8),true,(303171/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(356773/1000000)⟩, ⟨areaIndex (0,3,7),true,(288863/1000000)⟩, ⟨areaIndex (1,7,8),true,(9391/100000)⟩,
   ⟨areaIndex (0,7,8),true,(46603/500000)⟩, ⟨areaIndex (4,8,9),true,(40121/250000)⟩, ⟨areaIndex (2,5,7),true,(149713/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[99, 3, 15, 25, 20, 116, 106],⟨areaIndex (3,8,9),true,(178063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[1, 15, 9, 121, 123, 117, 19],⟨areaIndex (2,7,9),true,(3991/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[24, 16, 112, 3, 148, 147, 28],⟨areaIndex (0,1,7),true,(25389/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[25, 17, 113, 4, 73, 124, 20],⟨areaIndex (1,5,7),true,(102011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[100, 6, 15, 118, 73, 112],⟨areaIndex (3,5,7),false,(320747/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[0, 108, 19, 84, 150, 149, 2],⟨areaIndex (0,1,8),true,(49973/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[10, 109, 19, 72, 146, 145, 18],⟨areaIndex (0,2,8),true,(98031/500000)⟩⟩, .regular ⟨.polynomial 0,[108, 4, 127],⟨areaIndex (0,3,7),false,(584367/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[109, 2, 141],⟨areaIndex (1,3,8),false,(587587/1000000)⟩⟩, .regular ⟨.polynomial 28,[109, 2, 142],⟨areaIndex (2,3,8),false,(610281/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[22, 136, 8],⟨areaIndex (0,2,9),true,(94461/250000)⟩⟩, .regular ⟨.polynomial 30,[144, 136, 10],⟨areaIndex (0,3,9),true,(364063/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(364063/1000000)⟩, ⟨areaIndex (0,2,9),true,(94461/250000)⟩, ⟨areaIndex (2,3,8),false,(610281/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(587587/1000000)⟩, ⟨areaIndex (0,3,7),false,(584367/1000000)⟩, ⟨areaIndex (0,2,8),true,(98031/500000)⟩,
   ⟨areaIndex (0,1,8),true,(49973/250000)⟩, ⟨areaIndex (3,5,7),false,(320747/500000)⟩, ⟨areaIndex (1,5,7),true,(102011/500000)⟩,
   ⟨areaIndex (0,1,7),true,(25389/125000)⟩, ⟨areaIndex (2,7,9),true,(3991/31250)⟩, ⟨areaIndex (3,8,9),true,(178063/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 41,[13, 122, 26],⟨areaIndex (2,3,8),true,(303559/1000000)⟩⟩, .regular ⟨.polynomial 32,[123, 11, 115],⟨areaIndex (2,8,9),true,(19607/62500)⟩⟩,
   .regular ⟨.polynomial 13,[10, 147, 117, 159, 22, 149, 6],⟨areaIndex (1,5,8),true,(78931/500000)⟩⟩, .regular ⟨.polynomial 14,[26, 148, 118, 156, 125, 150, 7],⟨areaIndex (2,5,8),true,(74537/500000)⟩⟩,
   .regular ⟨.polynomial 35,[134, 144, 124, 9, 131, 149, 85],⟨areaIndex (0,4,8),true,(20681/200000)⟩⟩, .regular ⟨.polynomial 36,[18, 142, 127, 5, 4, 143, 115],⟨areaIndex (3,7,8),true,(25981/250000)⟩⟩,
   .regular ⟨.polynomial 42,[132, 143, 128, 24, 21, 144, 116],⟨areaIndex (4,7,8),true,(98133/1000000)⟩⟩, .regular ⟨.polynomial 37,[129, 164, 28, 109, 12, 139, 10],⟨areaIndex (0,2,7),true,(78801/500000)⟩⟩,
   .regular ⟨.polynomial 15,[123, 110, 130, 141, 4, 140, 11],⟨areaIndex (2,5,7),true,(9383/62500)⟩⟩, .regular ⟨.polynomial 16,[156, 24, 149, 139, 154, 136, 120],⟨areaIndex (3,5,8),true,(115509/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[138, 5, 10, 25, 11, 129, 122],⟨areaIndex (4,8,9),true,(164137/1000000)⟩⟩, .regular ⟨.polynomial 44,[163, 126, 154, 133, 162, 4, 119],⟨areaIndex (0,7,8),true,(747/8000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(747/8000)⟩, ⟨areaIndex (4,8,9),true,(164137/1000000)⟩, ⟨areaIndex (3,5,8),true,(115509/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(9383/62500)⟩, ⟨areaIndex (0,2,7),true,(78801/500000)⟩, ⟨areaIndex (4,7,8),true,(98133/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(25981/250000)⟩, ⟨areaIndex (0,4,8),true,(20681/200000)⟩, ⟨areaIndex (2,5,8),true,(74537/500000)⟩,
   ⟨areaIndex (1,5,8),true,(78931/500000)⟩, ⟨areaIndex (2,8,9),true,(19607/62500)⟩, ⟨areaIndex (2,3,8),true,(303559/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 38,[114, 127, 145, 134, 94, 6, 93],⟨areaIndex (1,7,8),true,(94057/1000000)⟩⟩, .regular ⟨.polynomial 39,[158, 1, 7],⟨areaIndex (0,3,7),true,(290299/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 151, 3],⟨areaIndex (0,4,9),true,(180271/500000)⟩⟩, .regular ⟨.polynomial 22,[28, 137, 9],⟨areaIndex (2,3,8),true,(152413/500000)⟩⟩,
   .regular ⟨.polynomial 23,[124, 142, 7],⟨areaIndex (4,5,7),false,(638449/1000000)⟩⟩, .regular ⟨.polynomial 45,[143, 139, 10],⟨areaIndex (2,4,8),true,(284133/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[96, 11, 133],⟨areaIndex (4,5,7),true,(346281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[132, 151, 5, 28, 172, 121],⟨areaIndex (2,3,7),true,(54037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[132, 4, 165, 25, 133, 122],⟨areaIndex (1,3,8),false,(293287/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[132, 3, 16, 26, 21, 149, 139],⟨areaIndex (3,8,9),true,(180363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[1, 16, 9, 154, 156, 150, 20],⟨areaIndex (2,7,9),true,(127993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[25, 17, 145, 3, 181, 180, 29],⟨areaIndex (0,1,7),true,(40703/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(40703/200000)⟩, ⟨areaIndex (2,7,9),true,(127993/1000000)⟩, ⟨areaIndex (3,8,9),true,(180363/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(293287/500000)⟩, ⟨areaIndex (2,3,7),true,(54037/500000)⟩, ⟨areaIndex (4,5,7),true,(346281/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(284133/1000000)⟩, ⟨areaIndex (4,5,7),false,(638449/1000000)⟩, ⟨areaIndex (2,3,8),true,(152413/500000)⟩,
   ⟨areaIndex (0,4,9),true,(180271/500000)⟩, ⟨areaIndex (0,3,7),true,(290299/1000000)⟩, ⟨areaIndex (1,7,8),true,(94057/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[26, 18, 146, 4, 106, 157, 21],⟨areaIndex (1,5,7),true,(51107/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[133, 6, 16, 151, 106, 145],⟨areaIndex (3,5,7),false,(10016/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[0, 141, 20, 16, 183, 182, 2],⟨areaIndex (0,1,8),true,(200107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[10, 142, 20, 105, 179, 178, 19],⟨areaIndex (0,2,8),true,(196243/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[16, 15],⟨areaIndex (0,1,3),true,(347141/500000)⟩⟩, .regular ⟨.polynomial 0,[142, 5, 161],⟨areaIndex (0,3,7),false,(145991/250000)⟩⟩,
   .regular ⟨.polynomial 28,[142, 2, 175],⟨areaIndex (2,3,8),false,(6101/10000)⟩⟩, .regular ⟨.polynomial 29,[23, 169, 8],⟨areaIndex (0,2,9),true,(75719/200000)⟩⟩,
   .regular ⟨.polynomial 30,[177, 169, 10],⟨areaIndex (0,3,9),true,(366363/1000000)⟩⟩, .regular ⟨.polynomial 41,[13, 155, 27],⟨areaIndex (2,3,8),true,(152499/500000)⟩⟩,
   .regular ⟨.polynomial 32,[156, 11, 148],⟨areaIndex (2,8,9),true,(313993/1000000)⟩⟩, .regular ⟨.polynomial 13,[10, 180, 150, 6, 22, 182, 5],⟨areaIndex (1,5,8),true,(19763/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(19763/125000)⟩, ⟨areaIndex (2,8,9),true,(313993/1000000)⟩, ⟨areaIndex (2,3,8),true,(152499/500000)⟩,
   ⟨areaIndex (0,3,9),true,(366363/1000000)⟩, ⟨areaIndex (0,2,9),true,(75719/200000)⟩, ⟨areaIndex (2,3,8),false,(6101/10000)⟩,
   ⟨areaIndex (0,3,7),false,(145991/250000)⟩, ⟨areaIndex (0,1,3),true,(347141/500000)⟩, ⟨areaIndex (0,2,8),true,(196243/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(200107/1000000)⟩, ⟨areaIndex (3,5,7),false,(10016/15625)⟩, ⟨areaIndex (1,5,7),true,(51107/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 14,[27, 181, 151, 189, 158, 183, 6],⟨areaIndex (2,5,8),true,(149243/1000000)⟩⟩, .regular ⟨.polynomial 35,[167, 177, 157, 9, 164, 182, 118],⟨areaIndex (0,4,8),true,(1616/15625)⟩⟩,
   .regular ⟨.polynomial 36,[18, 175, 160, 5, 4, 176, 148],⟨areaIndex (3,7,8),true,(1632/15625)⟩⟩, .regular ⟨.polynomial 42,[165, 176, 161, 24, 21, 177, 149],⟨areaIndex (4,7,8),true,(24713/250000)⟩⟩,
   .regular ⟨.polynomial 37,[162, 11, 28, 142, 12, 172, 19],⟨areaIndex (0,2,7),true,(78989/500000)⟩⟩, .regular ⟨.polynomial 15,[156, 143, 163, 174, 4, 173, 20],⟨areaIndex (2,5,7),true,(30083/200000)⟩⟩,
   .regular ⟨.polynomial 16,[189, 24, 182, 172, 187, 169, 153],⟨areaIndex (3,5,8),true,(57839/500000)⟩⟩, .regular ⟨.polynomial 43,[171, 5, 10, 25, 11, 162, 155],⟨areaIndex (4,8,9),true,(165591/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[196, 159, 187, 166, 195, 4, 152],⟨areaIndex (0,7,8),true,(1869/20000)⟩⟩, .regular ⟨.polynomial 38,[147, 160, 178, 167, 127, 6, 126],⟨areaIndex (1,7,8),true,(47059/500000)⟩⟩,
   .regular ⟨.polynomial 39,[191, 1, 7],⟨areaIndex (0,3,7),true,(145449/500000)⟩⟩, .regular ⟨.polynomial 40,[9, 184, 3],⟨areaIndex (0,4,9),true,(72403/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(72403/200000)⟩, ⟨areaIndex (0,3,7),true,(145449/500000)⟩, ⟨areaIndex (1,7,8),true,(47059/500000)⟩,
   ⟨areaIndex (0,7,8),true,(1869/20000)⟩, ⟨areaIndex (4,8,9),true,(165591/1000000)⟩, ⟨areaIndex (3,5,8),true,(57839/500000)⟩,
   ⟨areaIndex (2,5,7),true,(30083/200000)⟩, ⟨areaIndex (0,2,7),true,(78989/500000)⟩, ⟨areaIndex (4,7,8),true,(24713/250000)⟩,
   ⟨areaIndex (3,7,8),true,(1632/15625)⟩, ⟨areaIndex (0,4,8),true,(1616/15625)⟩, ⟨areaIndex (2,5,8),true,(149243/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 22,[28, 170, 9],⟨areaIndex (2,3,8),true,(152761/500000)⟩⟩, .regular ⟨.polynomial 23,[157, 175, 7],⟨areaIndex (4,5,7),false,(319081/500000)⟩⟩,
   .regular ⟨.polynomial 45,[176, 172, 10],⟨areaIndex (2,4,8),true,(71213/250000)⟩⟩, .regular ⟨.polynomial 24,[129, 11, 166],⟨areaIndex (4,5,7),true,(347/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[165, 184, 5, 28, 205, 154],⟨areaIndex (2,3,7),true,(54073/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[165, 4, 198, 25, 166, 155],⟨areaIndex (1,3,8),false,(586397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[165, 3, 16, 26, 21, 182, 172],⟨areaIndex (3,8,9),true,(11333/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[1, 16, 9, 187, 189, 183, 20],⟨areaIndex (2,7,9),true,(8003/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[25, 17, 178, 3, 214, 27, 29],⟨areaIndex (0,1,7),true,(203641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[26, 18, 179, 4, 139, 190, 21],⟨areaIndex (1,5,7),true,(102253/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[166, 6, 16, 184, 139, 178],⟨areaIndex (3,5,7),false,(320349/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[0, 174, 20, 16, 30, 215, 2],⟨areaIndex (0,1,8),true,(100127/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(100127/500000)⟩, ⟨areaIndex (3,5,7),false,(320349/500000)⟩, ⟨areaIndex (1,5,7),true,(102253/500000)⟩,
   ⟨areaIndex (0,1,7),true,(203641/1000000)⟩, ⟨areaIndex (2,7,9),true,(8003/62500)⟩, ⟨areaIndex (3,8,9),true,(11333/62500)⟩,
   ⟨areaIndex (1,3,8),false,(586397/1000000)⟩, ⟨areaIndex (2,3,7),true,(54073/500000)⟩, ⟨areaIndex (4,5,7),true,(347/1000)⟩,
   ⟨areaIndex (2,4,8),true,(71213/250000)⟩, ⟨areaIndex (4,5,7),false,(319081/500000)⟩, ⟨areaIndex (2,3,8),true,(152761/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[10, 175, 20, 138, 212, 211, 19],⟨areaIndex (0,2,8),true,(196381/1000000)⟩⟩, .regular ⟨.polynomial 46,[16, 15],⟨areaIndex (0,1,3),true,(347209/500000)⟩⟩,
   .regular ⟨.polynomial 0,[175, 5, 194],⟨areaIndex (0,3,7),false,(291919/500000)⟩⟩, .regular ⟨.polynomial 28,[175, 2, 208],⟨areaIndex (2,3,8),false,(304981/500000)⟩⟩,
   .regular ⟨.polynomial 29,[23, 202, 8],⟨areaIndex (0,2,9),true,(189513/500000)⟩⟩, .regular ⟨.polynomial 30,[210, 202, 10],⟨areaIndex (0,3,9),true,(11479/31250)⟩⟩,
   .regular ⟨.polynomial 41,[13, 188, 27],⟨areaIndex (2,3,8),true,(152797/500000)⟩⟩, .regular ⟨.polynomial 32,[189, 11, 181],⟨areaIndex (2,8,9),true,(4907/15625)⟩⟩,
   .regular ⟨.polynomial 13,[10, 213, 183, 6, 22, 215, 5],⟨areaIndex (1,5,8),true,(79091/500000)⟩⟩, .regular ⟨.polynomial 14,[27, 214, 184, 222, 191, 216, 6],⟨areaIndex (2,5,8),true,(149321/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[200, 210, 190, 9, 197, 215, 151],⟨areaIndex (0,4,8),true,(51719/500000)⟩⟩, .regular ⟨.polynomial 36,[18, 208, 193, 5, 4, 209, 181],⟨areaIndex (3,7,8),true,(104667/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(104667/1000000)⟩, ⟨areaIndex (0,4,8),true,(51719/500000)⟩, ⟨areaIndex (2,5,8),true,(149321/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(79091/500000)⟩, ⟨areaIndex (2,8,9),true,(4907/15625)⟩, ⟨areaIndex (2,3,8),true,(152797/500000)⟩,
   ⟨areaIndex (0,3,9),true,(11479/31250)⟩, ⟨areaIndex (0,2,9),true,(189513/500000)⟩, ⟨areaIndex (2,3,8),false,(304981/500000)⟩,
   ⟨areaIndex (0,3,7),false,(291919/500000)⟩, ⟨areaIndex (0,1,3),true,(347209/500000)⟩, ⟨areaIndex (0,2,8),true,(196381/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 42,[198, 209, 194, 24, 21, 210, 182],⟨areaIndex (4,7,8),true,(49573/500000)⟩⟩, .regular ⟨.polynomial 37,[195, 11, 28, 175, 12, 205, 19],⟨areaIndex (0,2,7),true,(158083/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[189, 176, 196, 207, 4, 206, 20],⟨areaIndex (2,5,7),true,(18809/125000)⟩⟩, .regular ⟨.polynomial 16,[222, 24, 215, 205, 220, 202, 186],⟨areaIndex (3,5,8),true,(57877/500000)⟩⟩,
   .regular ⟨.polynomial 43,[204, 5, 10, 25, 11, 195, 188],⟨areaIndex (4,8,9),true,(41559/250000)⟩⟩, .regular ⟨.polynomial 44,[229, 192, 220, 199, 228, 4, 185],⟨areaIndex (0,7,8),true,(93481/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[180, 193, 211, 200, 160, 6, 159],⟨areaIndex (1,7,8),true,(94143/1000000)⟩⟩, .regular ⟨.polynomial 39,[224, 1, 7],⟨areaIndex (0,3,7),true,(72787/250000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 217, 3],⟨areaIndex (0,4,9),true,(181337/500000)⟩⟩, .regular ⟨.polynomial 22,[28, 203, 9],⟨areaIndex (2,3,8),true,(305813/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[190, 208, 7],⟨areaIndex (4,5,7),false,(127621/200000)⟩⟩, .regular ⟨.polynomial 45,[209, 205, 10],⟨areaIndex (2,4,8),true,(142573/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(142573/500000)⟩, ⟨areaIndex (4,5,7),false,(127621/200000)⟩, ⟨areaIndex (2,3,8),true,(305813/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(181337/500000)⟩, ⟨areaIndex (0,3,7),true,(72787/250000)⟩, ⟨areaIndex (1,7,8),true,(94143/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(93481/1000000)⟩, ⟨areaIndex (4,8,9),true,(41559/250000)⟩, ⟨areaIndex (3,5,8),true,(57877/500000)⟩,
   ⟨areaIndex (2,5,7),true,(18809/125000)⟩, ⟨areaIndex (0,2,7),true,(158083/1000000)⟩, ⟨areaIndex (4,7,8),true,(49573/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 24,[162, 11, 199],⟨areaIndex (4,5,7),true,(173647/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[198, 217, 5, 28, 238, 187],⟨areaIndex (2,3,7),true,(6761/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[198, 4, 231, 25, 199, 188],⟨areaIndex (1,3,8),false,(293131/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[198, 3, 16, 26, 21, 215, 205],⟨areaIndex (3,8,9),true,(181731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[1, 16, 9, 220, 222, 216, 20],⟨areaIndex (2,7,9),true,(25613/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[25, 17, 211, 3, 247, 27, 29],⟨areaIndex (0,1,7),true,(101859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[26, 18, 212, 4, 172, 223, 21],⟨areaIndex (1,5,7),true,(40909/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[199, 6, 16, 217, 172, 211],⟨areaIndex (3,5,7),false,(320317/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[0, 207, 20, 16, 30, 248, 2],⟨areaIndex (0,1,8),true,(25039/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[10, 208, 20, 171, 245, 244, 19],⟨areaIndex (0,2,8),true,(3069/15625)⟩⟩,
   .regular ⟨.polynomial 46,[16, 15],⟨areaIndex (0,1,3),true,(347237/500000)⟩⟩, .regular ⟨.polynomial 0,[208, 5, 227],⟨areaIndex (0,3,7),false,(583761/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(583761/1000000)⟩, ⟨areaIndex (0,1,3),true,(347237/500000)⟩, ⟨areaIndex (0,2,8),true,(3069/15625)⟩,
   ⟨areaIndex (0,1,8),true,(25039/125000)⟩, ⟨areaIndex (3,5,7),false,(320317/500000)⟩, ⟨areaIndex (1,5,7),true,(40909/200000)⟩,
   ⟨areaIndex (0,1,7),true,(101859/500000)⟩, ⟨areaIndex (2,7,9),true,(25613/200000)⟩, ⟨areaIndex (3,8,9),true,(181731/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(293131/500000)⟩, ⟨areaIndex (2,3,7),true,(6761/62500)⟩, ⟨areaIndex (4,5,7),true,(173647/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 28,[208, 2, 241],⟨areaIndex (2,3,8),false,(609927/1000000)⟩⟩, .regular ⟨.polynomial 29,[23, 235, 8],⟨areaIndex (0,2,9),true,(94787/250000)⟩⟩,
   .regular ⟨.polynomial 30,[243, 235, 10],⟨areaIndex (0,3,9),true,(367731/1000000)⟩⟩, .regular ⟨.polynomial 41,[13, 221, 27],⟨areaIndex (2,3,8),true,(305843/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[222, 11, 214],⟨areaIndex (2,8,9),true,(62813/200000)⟩⟩, .regular ⟨.polynomial 13,[10, 246, 216, 6, 22, 248, 5],⟨areaIndex (1,5,8),true,(79111/500000)⟩⟩,
   .regular ⟨.polynomial 14,[27, 247, 217, 255, 224, 249, 6],⟨areaIndex (2,5,8),true,(2987/20000)⟩⟩, .regular ⟨.polynomial 35,[233, 243, 223, 9, 230, 248, 184],⟨areaIndex (0,4,8),true,(51721/500000)⟩⟩,
   .regular ⟨.polynomial 36,[18, 241, 226, 5, 4, 242, 214],⟨areaIndex (3,7,8),true,(104759/1000000)⟩⟩, .regular ⟨.polynomial 42,[231, 242, 227, 24, 21, 243, 215],⟨areaIndex (4,7,8),true,(49637/500000)⟩⟩,
   .regular ⟨.polynomial 37,[228, 11, 28, 208, 12, 238, 19],⟨areaIndex (0,2,7),true,(158139/1000000)⟩⟩, .regular ⟨.polynomial 15,[222, 209, 229, 240, 4, 239, 20],⟨areaIndex (2,5,7),true,(9407/62500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(9407/62500)⟩, ⟨areaIndex (0,2,7),true,(158139/1000000)⟩, ⟨areaIndex (4,7,8),true,(49637/500000)⟩,
   ⟨areaIndex (3,7,8),true,(104759/1000000)⟩, ⟨areaIndex (0,4,8),true,(51721/500000)⟩, ⟨areaIndex (2,5,8),true,(2987/20000)⟩,
   ⟨areaIndex (1,5,8),true,(79111/500000)⟩, ⟨areaIndex (2,8,9),true,(62813/200000)⟩, ⟨areaIndex (2,3,8),true,(305843/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(367731/1000000)⟩, ⟨areaIndex (0,2,9),true,(94787/250000)⟩, ⟨areaIndex (2,3,8),false,(609927/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 16,[255, 24, 248, 238, 253, 235, 219],⟨areaIndex (3,5,8),true,(23157/200000)⟩⟩, .regular ⟨.polynomial 43,[237, 5, 10, 25, 11, 228, 221],⟨areaIndex (4,8,9),true,(166497/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[262, 225, 253, 232, 261, 4, 218],⟨areaIndex (0,7,8),true,(18699/200000)⟩⟩, .regular ⟨.polynomial 38,[213, 226, 244, 233, 193, 6, 192],⟨areaIndex (1,7,8),true,(47077/500000)⟩⟩,
   .regular ⟨.polynomial 39,[257, 1, 7],⟨areaIndex (0,3,7),true,(145627/500000)⟩⟩, .regular ⟨.polynomial 40,[9, 250, 3],⟨areaIndex (0,4,9),true,(362939/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[28, 236, 9],⟨areaIndex (2,3,8),true,(61187/200000)⟩⟩, .regular ⟨.polynomial 23,[223, 241, 7],⟨areaIndex (4,5,7),false,(127613/200000)⟩⟩,
   .regular ⟨.polynomial 45,[242, 238, 10],⟨areaIndex (2,4,8),true,(142637/500000)⟩⟩, .regular ⟨.polynomial 24,[195, 11, 232],⟨areaIndex (4,5,7),true,(173711/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[231, 250, 5, 28, 271, 220],⟨areaIndex (2,3,7),true,(108189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[231, 4, 264, 25, 232, 221],⟨areaIndex (1,3,8),false,(146557/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(146557/250000)⟩, ⟨areaIndex (2,3,7),true,(108189/1000000)⟩, ⟨areaIndex (4,5,7),true,(173711/500000)⟩,
   ⟨areaIndex (2,4,8),true,(142637/500000)⟩, ⟨areaIndex (4,5,7),false,(127613/200000)⟩, ⟨areaIndex (2,3,8),true,(61187/200000)⟩,
   ⟨areaIndex (0,4,9),true,(362939/1000000)⟩, ⟨areaIndex (0,3,7),true,(145627/500000)⟩, ⟨areaIndex (1,7,8),true,(47077/500000)⟩,
   ⟨areaIndex (0,7,8),true,(18699/200000)⟩, ⟨areaIndex (4,8,9),true,(166497/1000000)⟩, ⟨areaIndex (3,5,8),true,(23157/200000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[231, 3, 16, 26, 21, 248, 238],⟨areaIndex (3,8,9),true,(181901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[1, 16, 9, 253, 255, 249, 20],⟨areaIndex (2,7,9),true,(12807/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[25, 17, 244, 3, 280, 27, 29],⟨areaIndex (0,1,7),true,(101873/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[26, 18, 245, 4, 205, 256, 21],⟨areaIndex (1,5,7),true,(204559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[232, 6, 16, 250, 205, 244],⟨areaIndex (3,5,7),false,(160147/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[0, 240, 20, 16, 30, 281, 2],⟨areaIndex (0,1,8),true,(100169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[10, 241, 20, 204, 278, 277, 19],⟨areaIndex (0,2,8),true,(49109/250000)⟩⟩, .regular ⟨.polynomial 46,[16, 15],⟨areaIndex (0,1,3),true,(694499/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[16, 243],⟨areaIndex (1,3,5),true,(173501/250000)⟩⟩, .regular ⟨.polynomial 0,[242, 6, 261],⟨areaIndex (0,3,7),false,(583733/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[242, 3, 275],⟨areaIndex (2,3,8),false,(609907/1000000)⟩⟩, .regular ⟨.polynomial 29,[24, 269, 9],⟨areaIndex (0,2,9),true,(379209/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(379209/1000000)⟩, ⟨areaIndex (2,3,8),false,(609907/1000000)⟩, ⟨areaIndex (0,3,7),false,(583733/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(173501/250000)⟩, ⟨areaIndex (0,1,3),true,(694499/1000000)⟩, ⟨areaIndex (0,2,8),true,(49109/250000)⟩,
   ⟨areaIndex (0,1,8),true,(100169/500000)⟩, ⟨areaIndex (3,5,7),false,(160147/250000)⟩, ⟨areaIndex (1,5,7),true,(204559/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(101873/500000)⟩, ⟨areaIndex (2,7,9),true,(12807/100000)⟩, ⟨areaIndex (3,8,9),true,(181901/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 30,[277, 269, 11],⟨areaIndex (0,3,9),true,(367901/1000000)⟩⟩, .regular ⟨.polynomial 41,[14, 255, 28],⟨areaIndex (2,3,8),true,(76487/250000)⟩⟩,
   .regular ⟨.polynomial 32,[256, 12, 248],⟨areaIndex (2,8,9),true,(31407/100000)⟩⟩, .regular ⟨.polynomial 13,[11, 280, 250, 7, 23, 282, 5],⟨areaIndex (1,5,8),true,(158237/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[28, 281, 251, 289, 258, 283, 6],⟨areaIndex (2,5,8),true,(149363/1000000)⟩⟩, .regular ⟨.polynomial 35,[267, 277, 257, 10, 264, 282, 218],⟨areaIndex (0,4,8),true,(25861/250000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 275, 260, 5, 4, 276, 248],⟨areaIndex (3,7,8),true,(104797/1000000)⟩⟩, .regular ⟨.polynomial 42,[265, 276, 261, 25, 22, 277, 249],⟨areaIndex (4,7,8),true,(49663/500000)⟩⟩,
   .regular ⟨.polynomial 37,[262, 12, 29, 242, 13, 272, 20],⟨areaIndex (0,2,7),true,(79079/500000)⟩⟩, .regular ⟨.polynomial 15,[256, 243, 263, 12, 4, 273, 21],⟨areaIndex (2,5,7),true,(150523/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[289, 25, 282, 272, 287, 269, 253],⟨areaIndex (3,5,8),true,(115799/1000000)⟩⟩, .regular ⟨.polynomial 43,[271, 5, 10, 26, 11, 262, 255],⟨areaIndex (4,8,9),true,(166609/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(166609/1000000)⟩, ⟨areaIndex (3,5,8),true,(115799/1000000)⟩, ⟨areaIndex (2,5,7),true,(150523/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(79079/500000)⟩, ⟨areaIndex (4,7,8),true,(49663/500000)⟩, ⟨areaIndex (3,7,8),true,(104797/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(25861/250000)⟩, ⟨areaIndex (2,5,8),true,(149363/1000000)⟩, ⟨areaIndex (1,5,8),true,(158237/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(31407/100000)⟩, ⟨areaIndex (2,3,8),true,(76487/250000)⟩, ⟨areaIndex (0,3,9),true,(367901/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 44,[296, 259, 287, 266, 295, 4, 252],⟨areaIndex (0,7,8),true,(187/2000)⟩⟩, .regular ⟨.polynomial 38,[247, 260, 16, 267, 227, 6, 226],⟨areaIndex (1,7,8),true,(94159/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[291, 1, 7],⟨areaIndex (0,3,7),true,(291297/1000000)⟩⟩, .regular ⟨.polynomial 40,[9, 284, 3],⟨areaIndex (0,4,9),true,(363053/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[29, 270, 9],⟨areaIndex (2,3,8),true,(152993/500000)⟩⟩, .regular ⟨.polynomial 23,[257, 275, 7],⟨areaIndex (4,5,7),false,(319027/500000)⟩⟩,
   .regular ⟨.polynomial 45,[276, 272, 10],⟨areaIndex (2,4,8),true,(142663/500000)⟩⟩, .regular ⟨.polynomial 24,[229, 11, 266],⟨areaIndex (4,5,7),true,(173737/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[265, 284, 5, 29, 305, 254],⟨areaIndex (2,3,7),true,(54097/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[265, 4, 298, 26, 266, 255],⟨areaIndex (1,3,8),false,(18319/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[266, 5, 299, 27, 265, 284],⟨areaIndex (2,4,8),false,(571993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[266, 4, 17, 28, 22, 283, 273],⟨areaIndex (3,8,9),true,(45493/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(45493/250000)⟩, ⟨areaIndex (2,4,8),false,(571993/1000000)⟩, ⟨areaIndex (1,3,8),false,(18319/31250)⟩,
   ⟨areaIndex (2,3,7),true,(54097/500000)⟩, ⟨areaIndex (4,5,7),true,(173737/500000)⟩, ⟨areaIndex (2,4,8),true,(142663/500000)⟩,
   ⟨areaIndex (4,5,7),false,(319027/500000)⟩, ⟨areaIndex (2,3,8),true,(152993/500000)⟩, ⟨areaIndex (0,4,9),true,(363053/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(291297/1000000)⟩, ⟨areaIndex (1,7,8),true,(94159/1000000)⟩, ⟨areaIndex (0,7,8),true,(187/2000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[2, 17, 10, 288, 290, 284, 21],⟨areaIndex (2,7,9),true,(16009/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[26, 18, 279, 4, 315, 29, 31],⟨areaIndex (0,1,7),true,(203759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[27, 19, 280, 5, 240, 29, 22],⟨areaIndex (1,5,7),true,(102283/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[267, 7, 17, 285, 240, 279],⟨areaIndex (3,5,7),false,(10009/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[0, 275, 21, 17, 32, 316, 2],⟨areaIndex (0,1,8),true,(50087/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[11, 276, 21, 239, 313, 312, 20],⟨areaIndex (0,2,8),true,(98221/500000)⟩⟩,
   .regular ⟨.polynomial 46,[17, 16],⟨areaIndex (0,1,3),true,(694509/1000000)⟩⟩, .regular ⟨.polynomial 47,[17, 278],⟨areaIndex (1,3,5),true,(694009/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[277, 6, 296],⟨areaIndex (0,3,7),false,(14593/25000)⟩⟩, .regular ⟨.polynomial 28,[277, 3, 310],⟨areaIndex (2,3,8),false,(609901/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[25, 304, 9],⟨areaIndex (0,2,9),true,(37923/100000)⟩⟩, .regular ⟨.polynomial 30,[312, 304, 11],⟨areaIndex (0,3,9),true,(91993/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(91993/250000)⟩, ⟨areaIndex (0,2,9),true,(37923/100000)⟩, ⟨areaIndex (2,3,8),false,(609901/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(14593/25000)⟩, ⟨areaIndex (1,3,5),true,(694009/1000000)⟩, ⟨areaIndex (0,1,3),true,(694509/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(98221/500000)⟩, ⟨areaIndex (0,1,8),true,(50087/250000)⟩, ⟨areaIndex (3,5,7),false,(10009/15625)⟩,
   ⟨areaIndex (1,5,7),true,(102283/500000)⟩, ⟨areaIndex (0,1,7),true,(203759/1000000)⟩, ⟨areaIndex (2,7,9),true,(16009/125000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 41,[15, 290, 29],⟨areaIndex (2,3,8),true,(305991/1000000)⟩⟩, .regular ⟨.polynomial 32,[291, 12, 283],⟨areaIndex (2,8,9),true,(39259/125000)⟩⟩,
   .regular ⟨.polynomial 13,[11, 315, 285, 7, 24, 317, 5],⟨areaIndex (1,5,8),true,(39561/250000)⟩⟩, .regular ⟨.polynomial 14,[29, 316, 286, 324, 293, 318, 6],⟨areaIndex (2,5,8),true,(18671/125000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 309, 294, 4, 3, 310, 282],⟨areaIndex (3,7,8),true,(104813/1000000)⟩⟩, .regular ⟨.polynomial 42,[299, 310, 295, 25, 22, 311, 283],⟨areaIndex (4,7,8),true,(99349/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[296, 11, 29, 276, 12, 306, 20],⟨areaIndex (0,2,7),true,(158167/1000000)⟩⟩, .regular ⟨.polynomial 15,[290, 277, 297, 11, 3, 307, 21],⟨areaIndex (2,5,7),true,(15053/100000)⟩⟩,
   .regular ⟨.polynomial 43,[304, 38, 8, 25, 9, 295, 288],⟨areaIndex (4,8,9),true,(33331/200000)⟩⟩, .regular ⟨.polynomial 44,[329, 292, 320, 299, 328, 3, 285],⟨areaIndex (0,7,8),true,(93503/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[280, 293, 14, 300, 260, 5, 259],⟨areaIndex (1,7,8),true,(94161/1000000)⟩⟩, .regular ⟨.polynomial 39,[324, 1, 6],⟨areaIndex (0,3,7),true,(72829/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(72829/250000)⟩, ⟨areaIndex (1,7,8),true,(94161/1000000)⟩, ⟨areaIndex (0,7,8),true,(93503/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(33331/200000)⟩, ⟨areaIndex (2,5,7),true,(15053/100000)⟩, ⟨areaIndex (0,2,7),true,(158167/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(99349/1000000)⟩, ⟨areaIndex (3,7,8),true,(104813/1000000)⟩, ⟨areaIndex (2,5,8),true,(18671/125000)⟩,
   ⟨areaIndex (1,5,8),true,(39561/250000)⟩, ⟨areaIndex (2,8,9),true,(39259/125000)⟩, ⟨areaIndex (2,3,8),true,(305991/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 40,[42, 317, 3],⟨areaIndex (0,4,9),true,(363099/1000000)⟩⟩, .regular ⟨.polynomial 22,[28, 303, 8],⟨areaIndex (2,3,8),true,(306007/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[290, 308, 6],⟨areaIndex (4,5,7),false,(638047/1000000)⟩⟩, .regular ⟨.polynomial 45,[309, 305, 9],⟨areaIndex (2,4,8),true,(285349/1000000)⟩⟩,
   .support 48 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [14, 29] ⟨areaIndex (2,4,9),true,(138463/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[298, 317, 5, 27, 338, 287],⟨areaIndex (2,3,7),true,(27049/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[298, 4, 331, 24, 299, 288],⟨areaIndex (1,3,8),false,(293101/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[298, 3, 49, 25, 19, 315, 305],⟨areaIndex (3,8,9),true,(91001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[22, 15, 310, 2, 346, 25, 27],⟨areaIndex (0,1,7),true,(203763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[23, 16, 311, 3, 271, 25, 18],⟨areaIndex (1,5,7),true,(204569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[7, 305, 16, 268, 342, 341, 15],⟨areaIndex (0,2,8),true,(98223/500000)⟩⟩, .regular ⟨.polynomial 46,[13, 12],⟨areaIndex (0,1,3),true,(347257/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(347257/500000)⟩, ⟨areaIndex (0,2,8),true,(98223/500000)⟩, ⟨areaIndex (1,5,7),true,(204569/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(203763/1000000)⟩, ⟨areaIndex (3,8,9),true,(91001/500000)⟩, ⟨areaIndex (1,3,8),false,(293101/500000)⟩,
   ⟨areaIndex (2,3,7),true,(27049/250000)⟩, ⟨areaIndex (2,4,9),true,(138463/1000000)⟩, ⟨areaIndex (2,4,8),true,(285349/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(638047/1000000)⟩, ⟨areaIndex (2,3,8),true,(306007/1000000)⟩, ⟨areaIndex (0,4,9),true,(363099/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 47,[13, 307],⟨areaIndex (1,3,5),true,(694011/1000000)⟩⟩, .regular ⟨.polynomial 0,[306, 4, 325],⟨areaIndex (0,3,7),false,(145929/250000)⟩⟩,
   .regular ⟨.polynomial 28,[306, 3, 339],⟨areaIndex (2,3,8),false,(609897/1000000)⟩⟩, .regular ⟨.polynomial 30,[340, 332, 7],⟨areaIndex (0,3,9),true,(184001/500000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 318, 23],⟨areaIndex (2,3,8),true,(306009/1000000)⟩⟩, .regular ⟨.polynomial 49,[355, 12, 349, 331, 307],⟨areaIndex (1,2,4),true,(55777/500000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 343, 313, 6, 19, 345, 4],⟨areaIndex (1,5,8),true,(158247/1000000)⟩⟩, .regular ⟨.polynomial 14,[23, 344, 314, 352, 321, 346, 5],⟨areaIndex (2,5,8),true,(149371/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[330, 340, 320, 9, 327, 345, 281],⟨areaIndex (0,4,8),true,(20689/200000)⟩⟩, .regular ⟨.polynomial 36,[15, 338, 323, 5, 4, 339, 311],⟨areaIndex (3,7,8),true,(5241/50000)⟩⟩,
   .regular ⟨.polynomial 42,[328, 339, 324, 21, 18, 340, 312],⟨areaIndex (4,7,8),true,(49679/500000)⟩⟩, .regular ⟨.polynomial 15,[318, 305, 325, 10, 3, 335, 16],⟨areaIndex (2,5,7),true,(37633/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(37633/250000)⟩, ⟨areaIndex (4,7,8),true,(49679/500000)⟩, ⟨areaIndex (3,7,8),true,(5241/50000)⟩,
   ⟨areaIndex (0,4,8),true,(20689/200000)⟩, ⟨areaIndex (2,5,8),true,(149371/1000000)⟩, ⟨areaIndex (1,5,8),true,(158247/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(55777/500000)⟩, ⟨areaIndex (2,3,8),true,(306009/1000000)⟩, ⟨areaIndex (0,3,9),true,(184001/500000)⟩,
   ⟨areaIndex (2,3,8),false,(609897/1000000)⟩, ⟨areaIndex (0,3,7),false,(145929/250000)⟩, ⟨areaIndex (1,3,5),true,(694011/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 44,[356, 319, 347, 326, 355, 1, 312],⟨areaIndex (0,7,8),true,(1461/15625)⟩⟩, .regular ⟨.polynomial 39,[350, 0, 3],⟨areaIndex (0,3,7),true,(72831/250000)⟩⟩,
   .regular ⟨.polynomial 23,[314, 332, 2],⟨areaIndex (4,5,7),false,(127609/200000)⟩⟩, .regular ⟨.polynomial 45,[333, 329, 4],⟨areaIndex (2,4,8),true,(142679/500000)⟩⟩,
   .regular ⟨.polynomial 24,[286, 5, 323],⟨areaIndex (4,5,7),true,(173753/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[322, 341, 3, 20, 362, 311],⟨areaIndex (2,3,7),true,(108197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[321, 2, 9, 19, 14, 338, 328],⟨areaIndex (3,8,9),true,(36403/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[16, 9, 333, 1, 293, 18, 12],⟨areaIndex (1,5,7),true,(20457/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 327, 9, 290, 14, 294, 347],⟨areaIndex (1,2,8),true,(19529/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(19529/200000)⟩, ⟨areaIndex (1,5,7),true,(20457/100000)⟩, ⟨areaIndex (3,8,9),true,(36403/200000)⟩,
   ⟨areaIndex (2,3,7),true,(108197/1000000)⟩, ⟨areaIndex (4,5,7),true,(173753/500000)⟩, ⟨areaIndex (2,4,8),true,(142679/500000)⟩,
   ⟨areaIndex (4,5,7),false,(127609/200000)⟩, ⟨areaIndex (0,3,7),true,(72831/250000)⟩, ⟨areaIndex (0,7,8),true,(1461/15625)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(347257/500000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,3,7),true,(72831/250000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(184001/500000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(19529/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(20457/100000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(142679/500000)⟩,
   ⟨areaIndex (3,8,9),true,(36403/200000)⟩, ⟨areaIndex (4,5,7),true,(173753/500000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmpppStage0
