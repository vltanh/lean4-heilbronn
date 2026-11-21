module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(692393/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((42747/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((79249/250000),(907/1000)), ((119863/1000000),(865791/1000000)), ((21133/200000),(645551/1000000)), ((212863/1000000),(177089/200000)), ((71/100),(1)), ((119863/1000000),(595037/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false,
   Bracket.fact (1,3,7) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,9),false,(82022071/125000000)⟩, ⟨areaIndex (0,2,3),false,(881585595239/1000000000000)⟩,
   ⟨areaIndex (0,1,9),false,(34105147879/50000000000)⟩, ⟨areaIndex (0,1,3),false,(818980441199/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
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
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (82022071/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (881585595239/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (34105147879/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (818980441199/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((-1),[(0,7,8)]), ((-1),[(1,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,1,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,1,3) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,3,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,1,7,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 3 0 7 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 5 0 1 3 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 5 8 0 1 2 3

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 5 8 0 1 3 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 8 0 1 3 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 8 0 2 3 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,1,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,5,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (3,7,8,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def terms21 : SignedPoly := [((-1),[(0,1,3),(0,3,9)]), ((-105741/100000),[(0,1,3)]), ((105741/100000),[(0,1,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 0 1 2 9 3 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms22 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms23 : SignedPoly := [((1),[(0,5,7),(0,3,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,3,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 5) (c := 4) (d := 3) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms24 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .plucker ⟨0,1,3,7,8⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨1,0,2,3,9⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨7,0,3,8,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨8,0,1,5,7⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,3,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,3,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,5,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (1,5,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def terms35 : SignedPoly := [((-1),[(0,1,7),(0,7,9)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .plucker ⟨7,0,1,3,5⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 0 7 1 2 3 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 0 8 1 3 5 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 1 3 0 2 5 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (0,1,3,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def terms42 : SignedPoly := [((1),[(3,8,9),(1,3,8)]), ((-1023/1000),[(3,8,9)]), ((-1023/1000),[(1,3,9)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation43 : Relation := .fan (1,3,5) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨0,1,3,7,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨7,0,1,2,3⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,2,3,7)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,2,5,7)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (0,2,3) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (2,3,5) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 0 8 2 3 5 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 3 7 0 1 2 9

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (1,5,7) 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨7,0,1,2,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨7,0,1,8,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (0,2,5,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 23],⟨areaIndex (1,7,8),false,(219131/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 29, 19],⟨areaIndex (0,1,7),false,(446981/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 34, 29],⟨areaIndex (1,3,8),false,(632981/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 25, 13],⟨areaIndex (0,3,7),false,(601137/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[39, 30, 38, 33, 9],⟨areaIndex (0,1,9),true,(73211/500000)⟩⟩, .regular ⟨.polynomial 5,[32, 27, 31, 28, 1],⟨areaIndex (0,8,9),true,(60877/500000)⟩⟩,
   .regular ⟨.polynomial 6,[41, 21, 37, 26, 10],⟨areaIndex (1,2,3),true,(111541/1000000)⟩⟩, .regular ⟨.polynomial 7,[38, 25, 35, 0, 14],⟨areaIndex (2,3,7),true,(58403/500000)⟩⟩,
   .regular ⟨.polynomial 8,[42, 23, 34, 1, 13],⟨areaIndex (1,3,9),true,(80509/500000)⟩⟩, .regular ⟨.polynomial 9,[37, 0, 35, 27, 16],⟨areaIndex (3,7,9),true,(133661/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[27, 19, 26, 21, 9],⟨areaIndex (3,5,8),true,(78939/500000)⟩⟩, .regular ⟨.polynomial 11,[6, 26, 37, 31, 12],⟨areaIndex (0,2,9),true,(111031/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(111031/1000000)⟩, ⟨areaIndex (3,5,8),true,(78939/500000)⟩, ⟨areaIndex (3,7,9),true,(133661/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(80509/500000)⟩, ⟨areaIndex (2,3,7),true,(58403/500000)⟩, ⟨areaIndex (1,2,3),true,(111541/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(60877/500000)⟩, ⟨areaIndex (0,1,9),true,(73211/500000)⟩, ⟨areaIndex (0,3,7),false,(601137/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(632981/1000000)⟩, ⟨areaIndex (0,1,7),false,(446981/1000000)⟩, ⟨areaIndex (1,7,8),false,(219131/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[35, 3, 20, 46, 6, 30, 9],⟨areaIndex (0,7,9),true,(143511/1000000)⟩⟩, .regular ⟨.polynomial 13,[11, 13, 31, 43, 41, 34, 47],⟨areaIndex (2,5,7),false,(571933/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[48, 28, 32, 44, 42, 35, 14],⟨areaIndex (0,1,7),true,(591/2500)⟩⟩, .regular ⟨.polynomial 14,[50, 4, 8, 39, 49, 28, 20],⟨areaIndex (1,5,8),true,(1588/15625)⟩⟩,
   .regular ⟨.polynomial 15,[50, 25, 34, 40, 44, 0, 14],⟨areaIndex (3,5,8),true,(113591/500000)⟩⟩, .regular ⟨.polynomial 16,[51, 25, 8, 40, 12, 28, 20],⟨areaIndex (1,7,8),true,(118319/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[49, 26, 33, 41, 6, 29, 21],⟨areaIndex (2,7,8),true,(53051/500000)⟩⟩, .regular ⟨.polynomial 18,[26, 4, 37],⟨areaIndex (0,3,7),false,(489581/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[33, 1, 29],⟨areaIndex (2,5,7),true,(146051/500000)⟩⟩, .regular ⟨.polynomial 20,[32, 11, 29],⟨areaIndex (3,8,9),true,(319661/1000000)⟩⟩,
   .support 21 ⟨areaIndex (0,1,3), areaIndex (0,3,9), areaIndex (0,1,9), (105741/100000)⟩ [56, 25] ⟨areaIndex (0,1,9),true,(35477/200000)⟩, .support 22 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [48, 9] ⟨areaIndex (0,2,5),true,(61509/500000)⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(61509/500000)⟩, ⟨areaIndex (0,1,9),true,(35477/200000)⟩, ⟨areaIndex (3,8,9),true,(319661/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(146051/500000)⟩, ⟨areaIndex (0,3,7),false,(489581/1000000)⟩, ⟨areaIndex (2,7,8),true,(53051/500000)⟩,
   ⟨areaIndex (1,7,8),true,(118319/1000000)⟩, ⟨areaIndex (3,5,8),true,(113591/500000)⟩, ⟨areaIndex (1,5,8),true,(1588/15625)⟩,
   ⟨areaIndex (0,1,7),true,(591/2500)⟩, ⟨areaIndex (2,5,7),false,(571933/1000000)⟩, ⟨areaIndex (0,7,9),true,(143511/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.support 23 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [49, 4] ⟨areaIndex (0,3,5),true,(145477/1000000)⟩, .regular ⟨.polynomial 24,[18],⟨areaIndex (1,2,5),true,(111541/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[38],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[34, 45, 55, 12, 4, 30],⟨areaIndex (0,7,9),false,(92293/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[35, 46, 56, 13, 4, 2, 1],⟨areaIndex (2,5,7),false,(110763/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[36, 47, 57, 14, 4, 48],⟨areaIndex (3,5,7),true,(126471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[10, 41, 53, 57, 56, 17],⟨areaIndex (0,8,9),true,(39773/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[34, 9, 0, 58, 66, 24, 51],⟨areaIndex (1,2,8),true,(96747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,3, true⟩,[35, 10, 1, 59, 39, 23],⟨areaIndex (1,3,8),false,(268833/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[36, 11, 2, 60, 36],⟨areaIndex (3,8,9),false,(107009/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[7, 4, 13, 26, 69, 68, 67],⟨areaIndex (0,1,7),true,(286553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[1, 43, 25, 46, 61, 4],⟨areaIndex (0,7,9),true,(40093/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(40093/250000)⟩, ⟨areaIndex (0,1,7),true,(286553/1000000)⟩, ⟨areaIndex (3,8,9),false,(107009/200000)⟩,
   ⟨areaIndex (1,3,8),false,(268833/500000)⟩, ⟨areaIndex (1,2,8),true,(96747/1000000)⟩, ⟨areaIndex (0,8,9),true,(39773/250000)⟩,
   ⟨areaIndex (3,5,7),true,(126471/500000)⟩, ⟨areaIndex (2,5,7),false,(110763/250000)⟩, ⟨areaIndex (0,7,9),false,(92293/250000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(111541/1000000)⟩, ⟨areaIndex (0,3,5),true,(145477/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[2, 44, 26, 47, 29, 4, 56],⟨areaIndex (1,2,7),true,(48579/500000)⟩⟩, .regular ⟨.polynomial 0,[60, 19],⟨areaIndex (0,1,3),true,(718169/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[61, 19],⟨areaIndex (0,2,3),true,(22061/31250)⟩⟩, .regular ⟨.polynomial 1,[46, 4, 57],⟨areaIndex (0,3,7),false,(109857/250000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 63, 5, 67, 0],⟨areaIndex (0,1,8),true,(106319/500000)⟩⟩, .regular ⟨.polynomial 5,[68, 5, 67, 64, 1],⟨areaIndex (0,8,9),true,(90409/500000)⟩⟩,
   .regular ⟨.polynomial 28,[77, 33, 4, 62, 48],⟨areaIndex (1,2,3),true,(119871/1000000)⟩⟩, .regular ⟨.polynomial 8,[5, 58, 69, 0, 48],⟨areaIndex (1,3,9),true,(1361/8000)⟩⟩,
   .regular ⟨.polynomial 9,[72, 0, 70, 62, 51],⟨areaIndex (3,7,9),true,(136763/1000000)⟩⟩, .regular ⟨.polynomial 29,[73, 53, 68, 0, 17],⟨areaIndex (3,7,8),true,(3273/31250)⟩⟩,
   .regular ⟨.polynomial 30,[5, 55, 69, 30, 45],⟨areaIndex (0,5,8),true,(133377/1000000)⟩⟩, .regular ⟨.polynomial 11,[24, 62, 73, 67, 48],⟨areaIndex (0,2,9),true,(115121/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(115121/1000000)⟩, ⟨areaIndex (0,5,8),true,(133377/1000000)⟩, ⟨areaIndex (3,7,8),true,(3273/31250)⟩,
   ⟨areaIndex (3,7,9),true,(136763/1000000)⟩, ⟨areaIndex (1,3,9),true,(1361/8000)⟩, ⟨areaIndex (1,2,3),true,(119871/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(90409/500000)⟩, ⟨areaIndex (0,1,8),true,(106319/500000)⟩, ⟨areaIndex (0,3,7),false,(109857/250000)⟩,
   ⟨areaIndex (0,2,3),true,(22061/31250)⟩, ⟨areaIndex (0,1,3),true,(718169/1000000)⟩, ⟨areaIndex (1,2,7),true,(48579/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 12,[71, 4, 56, 10, 6, 66, 15],⟨areaIndex (0,7,9),true,(46231/250000)⟩⟩, .regular ⟨.polynomial 14,[84, 32, 6, 2, 11, 62, 54],⟨areaIndex (1,5,8),true,(58931/500000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 59, 68, 3, 78, 0, 48],⟨areaIndex (3,5,8),true,(125371/500000)⟩⟩, .regular ⟨.polynomial 16,[13, 59, 7, 74, 28, 5, 54],⟨areaIndex (1,7,8),true,(64277/500000)⟩⟩,
   .regular ⟨.polynomial 17,[13, 60, 67, 75, 4, 6, 55],⟨areaIndex (2,7,8),true,(109713/1000000)⟩⟩, .regular ⟨.polynomial 31,[80, 76, 7],⟨areaIndex (0,3,7),true,(18171/62500)⟩⟩,
   .regular ⟨.polynomial 32,[0, 57, 9],⟨areaIndex (0,7,9),false,(179819/500000)⟩⟩, .regular ⟨.polynomial 33,[8, 78, 64],⟨areaIndex (0,5,7),true,(319377/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 4, 65],⟨areaIndex (1,5,7),true,(42427/125000)⟩⟩, .regular ⟨.polynomial 19,[70, 4, 66],⟨areaIndex (2,5,7),true,(295713/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 13, 66],⟨areaIndex (3,8,9),true,(334499/1000000)⟩⟩, .support 22 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [3, 30] ⟨areaIndex (0,2,5),true,(181057/1000000)⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(181057/1000000)⟩, ⟨areaIndex (3,8,9),true,(334499/1000000)⟩, ⟨areaIndex (2,5,7),true,(295713/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(42427/125000)⟩, ⟨areaIndex (0,5,7),true,(319377/1000000)⟩, ⟨areaIndex (0,7,9),false,(179819/500000)⟩,
   ⟨areaIndex (0,3,7),true,(18171/62500)⟩, ⟨areaIndex (2,7,8),true,(109713/1000000)⟩, ⟨areaIndex (1,7,8),true,(64277/500000)⟩,
   ⟨areaIndex (3,5,8),true,(125371/500000)⟩, ⟨areaIndex (1,5,8),true,(58931/500000)⟩, ⟨areaIndex (0,7,9),true,(46231/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.support 35 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [25, 5] ⟨areaIndex (0,1,9),true,(92907/500000)⟩, .support 23 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [5, 21] ⟨areaIndex (0,3,5),true,(182189/1000000)⟩,
   .regular ⟨.polynomial 24,[19],⟨areaIndex (1,2,5),true,(119871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[70, 81, 9, 28, 70],⟨areaIndex (0,1,7),false,(87049/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[71, 82, 10, 29, 99, 69],⟨areaIndex (0,2,7),false,(435501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[72, 83, 11, 30, 4, 68],⟨areaIndex (0,7,9),false,(176179/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[73, 84, 12, 31, 27, 23],⟨areaIndex (2,3,7),true,(61359/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[74, 85, 13, 32, 7, 4, 40],⟨areaIndex (2,5,7),false,(418909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[75, 86, 14, 33, 6, 87],⟨areaIndex (3,5,7),true,(16691/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,9, true⟩,[76, 87, 15, 34, 95, 25],⟨areaIndex (3,7,9),true,(139201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[30, 24, 93, 97, 96, 21],⟨areaIndex (0,8,9),true,(93007/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[31, 25, 94, 98, 106, 28, 34],⟨areaIndex (1,2,8),true,(49783/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(49783/500000)⟩, ⟨areaIndex (0,8,9),true,(93007/500000)⟩, ⟨areaIndex (3,7,9),true,(139201/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(16691/62500)⟩, ⟨areaIndex (2,5,7),false,(418909/1000000)⟩, ⟨areaIndex (2,3,7),true,(61359/500000)⟩,
   ⟨areaIndex (0,7,9),false,(176179/500000)⟩, ⟨areaIndex (0,2,7),false,(435501/1000000)⟩, ⟨areaIndex (0,1,7),false,(87049/200000)⟩,
   ⟨areaIndex (1,2,5),true,(119871/1000000)⟩, ⟨areaIndex (0,3,5),true,(182189/1000000)⟩, ⟨areaIndex (0,1,9),true,(92907/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,1,3, true⟩,[75, 13, 1, 99, 79, 28],⟨areaIndex (1,3,8),false,(508579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[76, 14, 2, 100, 76],⟨areaIndex (3,8,9),false,(508123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[47, 5, 16, 7, 109, 36, 107],⟨areaIndex (0,1,7),true,(148413/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[48, 6, 17, 8, 48],⟨areaIndex (3,5,7),false,(488569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[2, 84, 6, 30, 33, 4, 96],⟨areaIndex (1,2,7),true,(24929/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,9, false⟩,[3, 85, 7, 31, 3],⟨areaIndex (3,7,9),false,(310387/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[101, 26],⟨areaIndex (0,1,3),true,(182101/250000)⟩⟩, .regular ⟨.polynomial 26,[102, 26],⟨areaIndex (0,2,3),true,(709563/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[34, 89],⟨areaIndex (1,3,5),true,(352293/500000)⟩⟩, .regular ⟨.polynomial 1,[88, 6, 99],⟨areaIndex (0,3,7),false,(85831/200000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 105, 7, 109, 0],⟨areaIndex (0,1,8),true,(55543/250000)⟩⟩, .regular ⟨.polynomial 5,[110, 34, 109, 106, 1],⟨areaIndex (0,8,9),true,(190467/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(190467/1000000)⟩, ⟨areaIndex (0,1,8),true,(55543/250000)⟩, ⟨areaIndex (0,3,7),false,(85831/200000)⟩,
   ⟨areaIndex (1,3,5),true,(352293/500000)⟩, ⟨areaIndex (0,2,3),true,(709563/1000000)⟩, ⟨areaIndex (0,1,3),true,(182101/250000)⟩,
   ⟨areaIndex (3,7,9),false,(310387/1000000)⟩, ⟨areaIndex (1,2,7),true,(24929/250000)⟩, ⟨areaIndex (3,5,7),false,(488569/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(148413/500000)⟩, ⟨areaIndex (3,8,9),false,(508123/1000000)⟩, ⟨areaIndex (1,3,8),false,(508579/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 28,[119, 40, 5, 104, 90],⟨areaIndex (1,2,3),true,(30627/250000)⟩⟩, .regular ⟨.polynomial 8,[6, 100, 111, 0, 90],⟨areaIndex (1,3,9),true,(173281/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[32, 0, 112, 104, 93],⟨areaIndex (3,7,9),true,(70161/500000)⟩⟩, .regular ⟨.polynomial 9,[94, 9, 113, 105, 33],⟨areaIndex (1,3,9),false,(652341/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[34, 31, 32, 106, 24],⟨areaIndex (3,5,7),true,(147483/500000)⟩⟩, .regular ⟨.polynomial 29,[35, 97, 112, 2, 23],⟨areaIndex (3,7,8),true,(113771/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[7, 99, 113, 40, 89],⟨areaIndex (0,5,8),true,(144311/1000000)⟩⟩, .regular ⟨.polynomial 11,[30, 106, 117, 111, 3],⟨areaIndex (0,2,9),true,(125429/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[7, 43, 107, 17, 112, 38, 27],⟨areaIndex (1,3,9),true,(177491/1000000)⟩⟩, .regular ⟨.polynomial 39,[12, 116, 36, 120, 111, 2, 17],⟨areaIndex (0,1,8),true,(226197/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[34, 112, 36, 15, 38, 9, 96],⟨areaIndex (0,2,7),true,(34257/125000)⟩⟩, .regular ⟨.polynomial 12,[118, 2, 103, 16, 11, 113, 22],⟨areaIndex (0,7,9),true,(200483/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(200483/1000000)⟩, ⟨areaIndex (0,2,7),true,(34257/125000)⟩, ⟨areaIndex (0,1,8),true,(226197/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(177491/1000000)⟩, ⟨areaIndex (0,2,9),true,(125429/1000000)⟩, ⟨areaIndex (0,5,8),true,(144311/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(113771/1000000)⟩, ⟨areaIndex (3,5,7),true,(147483/500000)⟩, ⟨areaIndex (1,3,9),false,(652341/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(70161/500000)⟩, ⟨areaIndex (1,3,9),true,(173281/1000000)⟩, ⟨areaIndex (1,2,3),true,(30627/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 14,[131, 45, 11, 5, 17, 109, 101],⟨areaIndex (1,5,8),true,(24669/200000)⟩⟩, .regular ⟨.polynomial 15,[18, 106, 115, 6, 43, 0, 33],⟨areaIndex (3,5,8),true,(268867/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[19, 106, 5, 121, 37, 8, 101],⟨areaIndex (1,7,8),true,(2092/15625)⟩⟩, .regular ⟨.polynomial 17,[19, 107, 114, 122, 7, 9, 102],⟨areaIndex (2,7,8),true,(112951/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[107, 6, 127],⟨areaIndex (1,3,8),false,(62473/125000)⟩⟩, .regular ⟨.polynomial 31,[128, 124, 11],⟨areaIndex (0,3,7),true,(299771/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 105, 15],⟨areaIndex (0,7,9),false,(86761/250000)⟩⟩, .regular ⟨.polynomial 32,[1, 106, 7],⟨areaIndex (3,7,9),false,(286883/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[13, 127, 113],⟨areaIndex (0,5,7),true,(330311/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 6, 114],⟨areaIndex (1,5,7),true,(350233/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[119, 6, 115],⟨areaIndex (2,5,7),true,(298951/1000000)⟩⟩, .regular ⟨.polynomial 20,[17, 20, 115],⟨areaIndex (3,8,9),true,(347093/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(347093/1000000)⟩, ⟨areaIndex (2,5,7),true,(298951/1000000)⟩, ⟨areaIndex (1,5,7),true,(350233/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(330311/1000000)⟩, ⟨areaIndex (3,7,9),false,(286883/1000000)⟩, ⟨areaIndex (0,7,9),false,(86761/250000)⟩,
   ⟨areaIndex (0,3,7),true,(299771/1000000)⟩, ⟨areaIndex (1,3,8),false,(62473/125000)⟩, ⟨areaIndex (2,7,8),true,(112951/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(2092/15625)⟩, ⟨areaIndex (3,5,8),true,(268867/1000000)⟩, ⟨areaIndex (1,5,8),true,(24669/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.support 22 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [3, 40] ⟨areaIndex (0,2,5),true,(195051/1000000)⟩, .support 35 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [34, 6] ⟨areaIndex (0,1,9),true,(19613/100000)⟩,
   .support 42 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [2, 9] ⟨areaIndex (1,3,9),true,(177521/1000000)⟩, .regular ⟨.polynomial 24,[26],⟨areaIndex (1,2,5),true,(30627/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[119, 130, 10, 37, 119],⟨areaIndex (0,1,7),false,(42621/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[120, 131, 11, 38, 148, 118],⟨areaIndex (0,2,7),false,(1699/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[121, 132, 12, 39, 4, 117],⟨areaIndex (0,7,9),false,(337849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[122, 133, 13, 40, 35, 30],⟨areaIndex (2,3,7),true,(15677/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[123, 134, 14, 41, 7, 4, 89],⟨areaIndex (2,5,7),false,(202513/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,9, true⟩,[124, 135, 15, 42, 143, 6],⟨areaIndex (3,7,9),true,(28757/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[36, 28, 141, 145, 144, 22],⟨areaIndex (0,8,9),true,(96919/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[37, 29, 142, 146, 154, 34, 42],⟨areaIndex (1,2,8),true,(100849/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(100849/1000000)⟩, ⟨areaIndex (0,8,9),true,(96919/500000)⟩, ⟨areaIndex (3,7,9),true,(28757/200000)⟩,
   ⟨areaIndex (2,5,7),false,(202513/500000)⟩, ⟨areaIndex (2,3,7),true,(15677/125000)⟩, ⟨areaIndex (0,7,9),false,(337849/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(1699/4000)⟩, ⟨areaIndex (0,1,7),false,(42621/100000)⟩, ⟨areaIndex (1,2,5),true,(30627/250000)⟩,
   ⟨areaIndex (1,3,9),true,(177521/1000000)⟩, ⟨areaIndex (0,1,9),true,(19613/100000)⟩, ⟨areaIndex (0,2,5),true,(195051/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,1,3, true⟩,[123, 12, 1, 147, 127, 9],⟨areaIndex (1,3,8),false,(99913/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[124, 13, 2, 148, 124],⟨areaIndex (3,8,9),false,(500299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[95, 33, 15, 6, 95],⟨areaIndex (3,5,7),false,(482633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,1, false⟩,[1, 131, 5, 33, 44, 29, 13],⟨areaIndex (0,1,7),true,(151857/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[2, 132, 6, 34, 39, 4, 144],⟨areaIndex (1,2,7),true,(5037/50000)⟩⟩, .regular ⟨.polynomial 0,[148, 26],⟨areaIndex (0,1,3),true,(366869/500000)⟩⟩,
   .regular ⟨.polynomial 26,[149, 26],⟨areaIndex (0,2,3),true,(712801/1000000)⟩⟩, .regular ⟨.polynomial 1,[134, 3, 145],⟨areaIndex (0,3,7),false,(422267/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[146, 22, 39],⟨areaIndex (1,3,5),true,(738199/1000000)⟩⟩, .regular ⟨.polynomial 27,[3, 152, 5, 156, 1],⟨areaIndex (0,1,8),true,(28561/125000)⟩⟩,
   .regular ⟨.polynomial 44,[17, 133, 4, 34, 28],⟨areaIndex (0,1,9),false,(314213/500000)⟩⟩, .regular ⟨.polynomial 5,[158, 35, 157, 154, 3],⟨areaIndex (0,8,9),true,(197/1000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(197/1000)⟩, ⟨areaIndex (0,1,9),false,(314213/500000)⟩, ⟨areaIndex (0,1,8),true,(28561/125000)⟩,
   ⟨areaIndex (1,3,5),true,(738199/1000000)⟩, ⟨areaIndex (0,3,7),false,(422267/1000000)⟩, ⟨areaIndex (0,2,3),true,(712801/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(366869/500000)⟩, ⟨areaIndex (1,2,7),true,(5037/50000)⟩, ⟨areaIndex (0,1,7),true,(151857/500000)⟩,
   ⟨areaIndex (3,5,7),false,(482633/1000000)⟩, ⟨areaIndex (3,8,9),false,(500299/1000000)⟩, ⟨areaIndex (1,3,8),false,(99913/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 28,[167, 21, 6, 152, 1],⟨areaIndex (1,2,3),true,(16857/125000)⟩⟩, .regular ⟨.polynomial 8,[7, 148, 159, 0, 138],⟨areaIndex (1,3,9),true,(45891/250000)⟩⟩,
   .regular ⟨.polynomial 9,[32, 0, 160, 152, 141],⟨areaIndex (3,7,9),true,(145997/1000000)⟩⟩, .regular ⟨.polynomial 9,[142, 31, 161, 153, 33],⟨areaIndex (1,3,9),false,(284233/500000)⟩⟩,
   .regular ⟨.polynomial 45,[41, 154, 34, 11, 23],⟨areaIndex (2,3,7),true,(65327/500000)⟩⟩, .regular ⟨.polynomial 37,[35, 31, 32, 155, 24],⟨areaIndex (3,5,7),true,(318407/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[36, 146, 161, 3, 23],⟨areaIndex (3,7,8),true,(61353/500000)⟩⟩, .regular ⟨.polynomial 30,[9, 148, 162, 42, 138],⟨areaIndex (0,5,8),true,(149319/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[30, 155, 166, 160, 4],⟨areaIndex (0,2,9),true,(145623/1000000)⟩⟩, .regular ⟨.polynomial 38,[8, 45, 156, 17, 161, 39, 27],⟨areaIndex (1,3,9),true,(97893/500000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 165, 36, 169, 160, 2, 19],⟨areaIndex (0,1,8),true,(47701/200000)⟩⟩, .regular ⟨.polynomial 40,[34, 161, 36, 17, 38, 10, 145],⟨areaIndex (0,2,7),true,(56967/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(56967/200000)⟩, ⟨areaIndex (0,1,8),true,(47701/200000)⟩, ⟨areaIndex (1,3,9),true,(97893/500000)⟩,
   ⟨areaIndex (0,2,9),true,(145623/1000000)⟩, ⟨areaIndex (0,5,8),true,(149319/1000000)⟩, ⟨areaIndex (3,7,8),true,(61353/500000)⟩,
   ⟨areaIndex (3,5,7),true,(318407/1000000)⟩, ⟨areaIndex (2,3,7),true,(65327/500000)⟩, ⟨areaIndex (1,3,9),false,(284233/500000)⟩,
   ⟨areaIndex (3,7,9),true,(145997/1000000)⟩, ⟨areaIndex (1,3,9),true,(45891/250000)⟩, ⟨areaIndex (1,2,3),true,(16857/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 12,[167, 2, 152, 18, 12, 162, 23],⟨areaIndex (0,7,9),true,(41943/200000)⟩⟩, .regular ⟨.polynomial 14,[180, 47, 12, 5, 19, 158, 150],⟨areaIndex (1,5,8),true,(128607/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[20, 155, 164, 6, 44, 0, 33],⟨areaIndex (3,5,8),true,(283139/1000000)⟩⟩, .regular ⟨.polynomial 16,[21, 155, 5, 170, 37, 8, 150],⟨areaIndex (1,7,8),true,(140397/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[21, 156, 163, 171, 7, 9, 151],⟨areaIndex (2,7,8),true,(58953/500000)⟩⟩, .regular ⟨.polynomial 41,[156, 6, 176],⟨areaIndex (1,3,8),false,(121869/250000)⟩⟩,
   .regular ⟨.polynomial 46,[6, 48, 13],⟨areaIndex (0,2,3),true,(35763/50000)⟩⟩, .regular ⟨.polynomial 47,[7, 46, 34],⟨areaIndex (0,2,5),true,(5253/25000)⟩⟩,
   .regular ⟨.polynomial 31,[179, 175, 13],⟨areaIndex (0,3,7),true,(154353/500000)⟩⟩, .regular ⟨.polynomial 32,[0, 156, 18],⟨areaIndex (0,7,9),false,(166217/500000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 157, 9],⟨areaIndex (3,7,9),false,(67179/250000)⟩⟩, .regular ⟨.polynomial 33,[15, 178, 164],⟨areaIndex (0,5,7),true,(335319/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(335319/1000000)⟩, ⟨areaIndex (3,7,9),false,(67179/250000)⟩, ⟨areaIndex (0,7,9),false,(166217/500000)⟩,
   ⟨areaIndex (0,3,7),true,(154353/500000)⟩, ⟨areaIndex (0,2,5),true,(5253/25000)⟩, ⟨areaIndex (0,2,3),true,(35763/50000)⟩,
   ⟨areaIndex (1,3,8),false,(121869/250000)⟩, ⟨areaIndex (2,7,8),true,(58953/500000)⟩, ⟨areaIndex (1,7,8),true,(140397/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(283139/1000000)⟩, ⟨areaIndex (1,5,8),true,(128607/1000000)⟩, ⟨areaIndex (0,7,9),true,(41943/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 34,[10, 8, 165],⟨areaIndex (1,5,7),true,(90501/250000)⟩⟩, .regular ⟨.polynomial 19,[170, 8, 166],⟨areaIndex (2,5,7),true,(151953/500000)⟩⟩,
   .regular ⟨.polynomial 20,[19, 23, 166],⟨areaIndex (3,8,9),true,(361703/1000000)⟩⟩, .support 35 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [35, 5] ⟨areaIndex (0,1,9),true,(205019/1000000)⟩,
   .regular ⟨.polynomial 24,[27],⟨areaIndex (1,2,5),true,(16857/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[168, 179, 8, 37, 168],⟨areaIndex (0,1,7),false,(16691/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[169, 180, 9, 38, 197, 167],⟨areaIndex (0,2,7),false,(414117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[170, 181, 10, 39, 3, 166],⟨areaIndex (0,7,9),false,(323771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[171, 182, 11, 40, 13, 31],⟨areaIndex (2,3,7),true,(66027/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[172, 183, 12, 41, 13, 4, 138],⟨areaIndex (2,5,7),false,(96857/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,9, true⟩,[173, 184, 13, 42, 192, 24],⟨areaIndex (3,7,9),true,(152607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[39, 28, 190, 194, 193, 22],⟨areaIndex (0,8,9),true,(99517/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(99517/500000)⟩, ⟨areaIndex (3,7,9),true,(152607/1000000)⟩, ⟨areaIndex (2,5,7),false,(96857/250000)⟩,
   ⟨areaIndex (2,3,7),true,(66027/500000)⟩, ⟨areaIndex (0,7,9),false,(323771/1000000)⟩, ⟨areaIndex (0,2,7),false,(414117/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(16691/40000)⟩, ⟨areaIndex (1,2,5),true,(16857/125000)⟩, ⟨areaIndex (0,1,9),true,(205019/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(361703/1000000)⟩, ⟨areaIndex (2,5,7),true,(151953/500000)⟩, ⟨areaIndex (1,5,7),true,(90501/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,2,3, true⟩,[171, 1, 23, 15, 173, 183],⟨areaIndex (2,3,7),false,(132243/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[172, 10, 1, 196, 172],⟨areaIndex (3,8,9),false,(495103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[143, 32, 12, 5, 143],⟨areaIndex (3,5,7),false,(1472/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,7, false⟩,[5, 180, 22, 184, 6, 0],⟨areaIndex (3,7,8),false,(533/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,1, false⟩,[2, 180, 5, 33, 46, 29, 12],⟨areaIndex (0,1,7),true,(157327/500000)⟩⟩, .regular ⟨.polynomial 0,[196, 25],⟨areaIndex (0,1,3),true,(740247/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[181, 1, 192],⟨areaIndex (0,3,7),false,(411327/1000000)⟩⟩, .regular ⟨.polynomial 48,[31, 22, 10],⟨areaIndex (0,2,3),true,(145119/200000)⟩⟩,
   .regular ⟨.polynomial 43,[194, 19, 38],⟨areaIndex (1,3,5),true,(773411/1000000)⟩⟩, .regular ⟨.polynomial 49,[12, 19, 39],⟨areaIndex (2,3,5),true,(754367/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 181, 4, 33, 25],⟨areaIndex (0,1,9),false,(56109/100000)⟩⟩, .regular ⟨.polynomial 5,[206, 34, 205, 202, 4],⟨areaIndex (0,8,9),true,(204327/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(204327/1000000)⟩, ⟨areaIndex (0,1,9),false,(56109/100000)⟩, ⟨areaIndex (2,3,5),true,(754367/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(773411/1000000)⟩, ⟨areaIndex (0,2,3),true,(145119/200000)⟩, ⟨areaIndex (0,3,7),false,(411327/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(740247/1000000)⟩, ⟨areaIndex (0,1,7),true,(157327/500000)⟩, ⟨areaIndex (3,7,8),false,(533/2500)⟩,
   ⟨areaIndex (3,5,7),false,(1472/3125)⟩, ⟨areaIndex (3,8,9),false,(495103/1000000)⟩, ⟨areaIndex (2,3,7),false,(132243/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 28,[215, 38, 6, 200, 1],⟨areaIndex (1,2,3),true,(77573/500000)⟩⟩, .regular ⟨.polynomial 7,[5, 199, 28, 0, 188],⟨areaIndex (2,3,7),true,(35219/250000)⟩⟩,
   .regular ⟨.polynomial 8,[8, 197, 208, 1, 187],⟨areaIndex (1,3,9),true,(200223/1000000)⟩⟩, .regular ⟨.polynomial 9,[30, 0, 209, 201, 190],⟨areaIndex (3,7,9),true,(154279/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[191, 29, 210, 202, 31],⟨areaIndex (1,3,9),false,(503817/1000000)⟩⟩, .regular ⟨.polynomial 37,[32, 28, 29, 203, 23],⟨areaIndex (3,5,7),true,(342549/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[33, 194, 209, 2, 22],⟨areaIndex (3,7,8),true,(132987/1000000)⟩⟩, .regular ⟨.polynomial 50,[214, 196, 210, 40, 15],⟨areaIndex (0,5,8),true,(6563/40000)⟩⟩,
   .regular ⟨.polynomial 11,[28, 203, 214, 208, 3],⟨areaIndex (0,2,9),true,(3319/20000)⟩⟩, .regular ⟨.polynomial 38,[8, 44, 204, 16, 209, 36, 26],⟨areaIndex (1,3,9),true,(109279/500000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 213, 33, 217, 208, 2, 19],⟨areaIndex (0,1,8),true,(51313/200000)⟩⟩, .regular ⟨.polynomial 51,[13, 214, 33, 218, 9, 3, 20],⟨areaIndex (0,2,8),true,(258011/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(258011/1000000)⟩, ⟨areaIndex (0,1,8),true,(51313/200000)⟩, ⟨areaIndex (1,3,9),true,(109279/500000)⟩,
   ⟨areaIndex (0,2,9),true,(3319/20000)⟩, ⟨areaIndex (0,5,8),true,(6563/40000)⟩, ⟨areaIndex (3,7,8),true,(132987/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(342549/1000000)⟩, ⟨areaIndex (1,3,9),false,(503817/1000000)⟩, ⟨areaIndex (3,7,9),true,(154279/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(200223/1000000)⟩, ⟨areaIndex (2,3,7),true,(35219/250000)⟩, ⟨areaIndex (1,2,3),true,(77573/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 40,[40, 210, 34, 18, 36, 11, 194],⟨areaIndex (0,2,7),true,(299473/1000000)⟩⟩, .regular ⟨.polynomial 12,[216, 3, 201, 19, 13, 211, 43],⟨areaIndex (0,7,9),true,(2219/10000)⟩⟩,
   .regular ⟨.polynomial 13,[20, 36, 212, 42, 41, 33, 167],⟨areaIndex (0,1,7),true,(78869/250000)⟩⟩, .regular ⟨.polynomial 52,[230, 11, 215, 42, 6, 213, 26],⟨areaIndex (0,1,9),true,(221149/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[231, 49, 15, 8, 22, 209, 201],⟨areaIndex (1,5,8),true,(136833/1000000)⟩⟩, .regular ⟨.polynomial 15,[23, 206, 215, 9, 44, 0, 35],⟨areaIndex (3,5,8),true,(302781/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[24, 206, 8, 221, 2, 11, 201],⟨areaIndex (1,7,8),true,(30129/200000)⟩⟩, .regular ⟨.polynomial 17,[23, 207, 214, 222, 10, 12, 202],⟨areaIndex (2,7,8),true,(62377/500000)⟩⟩,
   .regular ⟨.polynomial 18,[207, 5, 218],⟨areaIndex (0,3,7),false,(82101/200000)⟩⟩, .regular ⟨.polynomial 46,[8, 48, 19],⟨areaIndex (0,2,3),true,(149811/200000)⟩⟩,
   .regular ⟨.polynomial 47,[9, 46, 36],⟨areaIndex (0,2,5),true,(61841/250000)⟩⟩, .regular ⟨.polynomial 31,[230, 226, 16],⟨areaIndex (0,3,7),true,(318987/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(318987/1000000)⟩, ⟨areaIndex (0,2,5),true,(61841/250000)⟩, ⟨areaIndex (0,2,3),true,(149811/200000)⟩,
   ⟨areaIndex (0,3,7),false,(82101/200000)⟩, ⟨areaIndex (2,7,8),true,(62377/500000)⟩, ⟨areaIndex (1,7,8),true,(30129/200000)⟩,
   ⟨areaIndex (3,5,8),true,(302781/1000000)⟩, ⟨areaIndex (1,5,8),true,(136833/1000000)⟩, ⟨areaIndex (0,1,9),true,(221149/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(78869/250000)⟩, ⟨areaIndex (0,7,9),true,(2219/10000)⟩, ⟨areaIndex (0,2,7),true,(299473/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 32,[0, 10, 20],⟨areaIndex (0,3,9),true,(347583/500000)⟩⟩, .regular ⟨.polynomial 32,[1, 208, 11],⟨areaIndex (3,7,9),false,(197/800)⟩⟩,
   .regular ⟨.polynomial 33,[18, 229, 215],⟨areaIndex (0,5,7),true,(14003/40000)⟩⟩, .regular ⟨.polynomial 34,[10, 8, 216],⟨areaIndex (1,5,7),true,(190239/500000)⟩⟩,
   .regular ⟨.polynomial 19,[221, 8, 217],⟨areaIndex (2,5,7),true,(155377/500000)⟩⟩, .regular ⟨.polynomial 24,[28],⟨areaIndex (1,2,5),true,(77573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[217, 228, 6, 15, 217],⟨areaIndex (0,1,7),false,(203497/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[218, 229, 7, 16, 246, 216],⟨areaIndex (0,2,7),false,(401883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[219, 230, 8, 17, 10, 31],⟨areaIndex (2,3,7),true,(145487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[220, 231, 9, 18, 10, 3, 186],⟨areaIndex (2,5,7),false,(181109/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[221, 232, 10, 19, 25, 234, 229],⟨areaIndex (2,7,9),true,(101283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,9, true⟩,[222, 233, 11, 20, 10, 25],⟨areaIndex (3,7,9),true,(82033/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(82033/500000)⟩, ⟨areaIndex (2,7,9),true,(101283/1000000)⟩, ⟨areaIndex (2,5,7),false,(181109/500000)⟩,
   ⟨areaIndex (2,3,7),true,(145487/1000000)⟩, ⟨areaIndex (0,2,7),false,(401883/1000000)⟩, ⟨areaIndex (0,1,7),false,(203497/500000)⟩,
   ⟨areaIndex (1,2,5),true,(77573/500000)⟩, ⟨areaIndex (2,5,7),true,(155377/500000)⟩, ⟨areaIndex (1,5,7),true,(190239/500000)⟩,
   ⟨areaIndex (0,5,7),true,(14003/40000)⟩, ⟨areaIndex (3,7,9),false,(197/800)⟩, ⟨areaIndex (0,3,9),true,(347583/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,1,7, true⟩,[15, 29, 239, 243, 5, 234],⟨areaIndex (1,7,8),false,(50379/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, false⟩,[16, 30, 240, 244, 220, 11],⟨areaIndex (3,8,9),false,(486273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,9, true⟩,[221, 2, 24, 14, 221],⟨areaIndex (0,7,9),false,(76021/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[222, 3, 25, 15, 254, 38, 239],⟨areaIndex (1,2,7),true,(110519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[193, 34, 11, 7, 193],⟨areaIndex (3,5,7),false,(450759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[7, 230, 21, 234, 11, 13],⟨areaIndex (1,5,8),true,(68761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,5, false⟩,[8, 231, 22, 235, 8],⟨areaIndex (2,5,8),false,(9029/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,7, false⟩,[9, 232, 23, 236, 10, 2],⟨areaIndex (3,7,8),false,(181939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,1, false⟩,[6, 232, 8, 37, 50, 33, 28],⟨areaIndex (0,1,7),true,(2659/8000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[7, 233, 9, 38, 23, 33, 36],⟨areaIndex (0,2,7),true,(30853/100000)⟩⟩,
   .regular ⟨.polynomial 0,[249, 27],⟨areaIndex (0,1,3),true,(150099/200000)⟩⟩, .regular ⟨.polynomial 48,[1, 23, 14],⟨areaIndex (0,2,3),true,(193251/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(193251/250000)⟩, ⟨areaIndex (0,1,3),true,(150099/200000)⟩, ⟨areaIndex (0,2,7),true,(30853/100000)⟩,
   ⟨areaIndex (0,1,7),true,(2659/8000)⟩, ⟨areaIndex (3,7,8),false,(181939/1000000)⟩, ⟨areaIndex (2,5,8),false,(9029/62500)⟩,
   ⟨areaIndex (1,5,8),true,(68761/500000)⟩, ⟨areaIndex (3,5,7),false,(450759/1000000)⟩, ⟨areaIndex (1,2,7),true,(110519/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(76021/250000)⟩, ⟨areaIndex (3,8,9),false,(486273/1000000)⟩, ⟨areaIndex (1,7,8),false,(50379/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 3,[24, 34, 12],⟨areaIndex (0,3,9),true,(704953/1000000)⟩⟩, .regular ⟨.polynomial 53,[7, 30, 238],⟨areaIndex (1,5,7),true,(381167/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[17, 21, 44],⟨areaIndex (2,3,5),true,(79879/100000)⟩⟩, .regular ⟨.polynomial 44,[20, 234, 4, 37, 27],⟨areaIndex (0,1,9),false,(482231/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[267, 42, 5, 252, 0],⟨areaIndex (1,2,3),true,(37377/200000)⟩⟩, .regular ⟨.polynomial 7,[5, 251, 29, 0, 240],⟨areaIndex (2,3,7),true,(160569/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[241, 28, 5, 252, 30],⟨areaIndex (1,3,9),false,(85341/200000)⟩⟩, .regular ⟨.polynomial 54,[10, 20, 41, 15, 23],⟨areaIndex (1,7,9),true,(36197/250000)⟩⟩,
   .regular ⟨.polynomial 37,[32, 6, 29, 254, 15],⟨areaIndex (0,1,7),true,(170983/500000)⟩⟩, .regular ⟨.polynomial 55,[0, 245, 260, 1, 20],⟨areaIndex (0,7,9),true,(224637/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[34, 23, 0, 4, 26],⟨areaIndex (3,7,9),true,(170143/1000000)⟩⟩, .regular ⟨.polynomial 29,[35, 247, 262, 0, 20],⟨areaIndex (3,7,8),true,(149593/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(149593/1000000)⟩, ⟨areaIndex (3,7,9),true,(170143/1000000)⟩, ⟨areaIndex (0,7,9),true,(224637/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(170983/500000)⟩, ⟨areaIndex (1,7,9),true,(36197/250000)⟩, ⟨areaIndex (1,3,9),false,(85341/200000)⟩,
   ⟨areaIndex (2,3,7),true,(160569/1000000)⟩, ⟨areaIndex (1,2,3),true,(37377/200000)⟩, ⟨areaIndex (0,1,9),false,(482231/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(79879/100000)⟩, ⟨areaIndex (1,5,7),true,(381167/1000000)⟩, ⟨areaIndex (0,3,9),true,(704953/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 50,[267, 249, 263, 42, 16],⟨areaIndex (0,5,8),true,(202307/1000000)⟩⟩, .regular ⟨.polynomial 11,[45, 256, 12, 261, 6],⟨areaIndex (0,2,9),true,(201843/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 265, 33, 269, 8, 1, 21],⟨areaIndex (0,2,8),true,(60197/200000)⟩⟩, .regular ⟨.polynomial 17,[15, 251, 258, 266, 1, 3, 246],⟨areaIndex (2,7,8),true,(140677/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[1, 3, 21],⟨areaIndex (0,2,5),true,(89707/250000)⟩⟩, .regular ⟨.polynomial 31,[272, 268, 5],⟨areaIndex (0,3,7),true,(335593/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[259, 2, 255],⟨areaIndex (2,5,7),true,(326677/1000000)⟩⟩, .regular ⟨.polynomial 24,[14],⟨areaIndex (1,2,5),true,(37377/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[255, 266, 2, 11, 3, 0, 221],⟨areaIndex (2,5,7),false,(157509/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(157509/500000)⟩, ⟨areaIndex (1,2,5),true,(37377/200000)⟩, ⟨areaIndex (2,5,7),true,(326677/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(335593/1000000)⟩, ⟨areaIndex (0,2,5),true,(89707/250000)⟩, ⟨areaIndex (2,7,8),true,(140677/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(60197/200000)⟩, ⟨areaIndex (0,2,9),true,(201843/1000000)⟩, ⟨areaIndex (0,5,8),true,(202307/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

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
  have hb21 := replay_sound hs hx hr hb20 steps20_checked
  exact false_of_endpoints (l := 2) (u := 0)
    (index := areaIndex (2,5,7)) (low := (326677/1000000))
    (high := (157509/500000)) hb21
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmpStage0
