module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmpmpmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmpmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((249829/1000000),(907/1000)), ((119863/1000000),(807987/1000000)), ((21133/200000),(645551/1000000)), ((277727/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(595037/1000000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123580509/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (173907727/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179868435341/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,5,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,5,9) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨9,3,5,7,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 2 1 3 5 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 8 1 3 5 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 8 2 3 5 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 8 9 2 3 5 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (2,3,5,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,3,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (3,5,7,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (3,7,8,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def terms21 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-105741/100000),[(1,3,5)]), ((-105741/100000),[(1,5,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 5 1 2 9 3 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 3 5 7 8 9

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

def relation28 : Relation := .affine (2,3,5,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (2,3,4,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,4,5) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 1 7 2 3 5 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   clause33_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 14, 10],⟨areaIndex (3,5,7),false,(628107/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 18, 10],⟨areaIndex (3,8,9),false,(628107/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[32, 26, 31, 28, 8],⟨areaIndex (2,5,9),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 3,[29, 25, 28, 26, 6],⟨areaIndex (2,5,7),true,(20813/200000)⟩⟩,
   .regular ⟨.polynomial 4,[35, 20, 32, 28, 6],⟨areaIndex (1,3,9),true,(133709/1000000)⟩⟩, .regular ⟨.polynomial 5,[32, 21, 0, 23, 10],⟨areaIndex (3,7,9),true,(102857/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[36, 24, 34, 2, 8],⟨areaIndex (1,5,7),true,(50843/500000)⟩⟩, .regular ⟨.polynomial 7,[37, 23, 35, 4, 9],⟨areaIndex (1,5,9),true,(35667/250000)⟩⟩,
   .regular ⟨.polynomial 8,[36, 19, 1, 25, 7],⟨areaIndex (1,5,8),true,(29453/250000)⟩⟩, .regular ⟨.polynomial 9,[35, 20, 5, 26, 8],⟨areaIndex (2,5,8),true,(29541/250000)⟩⟩,
   .regular ⟨.polynomial 10,[27, 20, 26, 21, 9],⟨areaIndex (5,8,9),true,(58263/500000)⟩⟩, .regular ⟨.polynomial 11,[40, 27, 3, 35, 15],⟨areaIndex (2,5,9),true,(22107/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(22107/200000)⟩, ⟨areaIndex (5,8,9),true,(58263/500000)⟩, ⟨areaIndex (2,5,8),true,(29541/250000)⟩,
   ⟨areaIndex (1,5,8),true,(29453/250000)⟩, ⟨areaIndex (1,5,9),true,(35667/250000)⟩, ⟨areaIndex (1,5,7),true,(50843/500000)⟩,
   ⟨areaIndex (3,7,9),true,(102857/1000000)⟩, ⟨areaIndex (1,3,9),true,(133709/1000000)⟩, ⟨areaIndex (2,5,7),true,(20813/200000)⟩,
   ⟨areaIndex (2,5,9),true,(52731/500000)⟩, ⟨areaIndex (3,8,9),false,(628107/1000000)⟩, ⟨areaIndex (3,5,7),false,(628107/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[28, 20, 6, 1, 10],⟨areaIndex (5,7,9),true,(60919/500000)⟩⟩, .regular ⟨.polynomial 13,[41, 48, 29, 50, 8, 49, 20],⟨areaIndex (1,5,9),true,(78679/500000)⟩⟩,
   .regular ⟨.polynomial 14,[42, 22, 0, 29, 9, 25, 14],⟨areaIndex (1,7,8),true,(112529/1000000)⟩⟩, .regular ⟨.polynomial 15,[41, 23, 3, 30, 39, 26, 15],⟨areaIndex (2,7,8),true,(10253/100000)⟩⟩,
   .regular ⟨.polynomial 16,[42, 24, 34, 36, 41, 5, 14],⟨areaIndex (2,5,7),true,(161319/1000000)⟩⟩, .regular ⟨.polynomial 17,[19, 18, 33],⟨areaIndex (2,5,9),false,(765727/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[43, 2, 33],⟨areaIndex (2,3,8),true,(28853/100000)⟩⟩, .regular ⟨.polynomial 19,[19, 13, 6],⟨areaIndex (3,5,7),false,(147353/250000)⟩⟩,
   .regular ⟨.polynomial 20,[35, 14, 28],⟨areaIndex (3,8,9),true,(288857/1000000)⟩⟩, .support 21 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (105741/100000)⟩ [49, 21] ⟨areaIndex (1,5,9),true,(39921/250000)⟩,
   .regular ⟨.polynomial 22,[41],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[0, 40, 13, 4, 0],⟨areaIndex (2,3,8),false,(173959/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(173959/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,5,9),true,(39921/250000)⟩,
   ⟨areaIndex (3,8,9),true,(288857/1000000)⟩, ⟨areaIndex (3,5,7),false,(147353/250000)⟩, ⟨areaIndex (2,3,8),true,(28853/100000)⟩,
   ⟨areaIndex (2,5,9),false,(765727/1000000)⟩, ⟨areaIndex (2,5,7),true,(161319/1000000)⟩, ⟨areaIndex (2,7,8),true,(10253/100000)⟩,
   ⟨areaIndex (1,7,8),true,(112529/1000000)⟩, ⟨areaIndex (1,5,9),true,(78679/500000)⟩, ⟨areaIndex (5,7,9),true,(60919/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[0, 39, 8, 49, 54, 52, 15],⟨areaIndex (1,5,7),true,(23109/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 36, 40, 42, 53, 0],⟨areaIndex (1,5,8),true,(8667/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[6, 37, 41, 43, 52, 9],⟨areaIndex (2,5,8),true,(26991/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[7, 38, 42, 44, 43, 14],⟨areaIndex (5,8,9),true,(64363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[28, 0, 7, 45, 5, 52],⟨areaIndex (2,3,8),false,(649351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[29, 1, 8, 46, 29],⟨areaIndex (3,8,9),false,(592381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[0, 38, 24, 45, 58, 4, 8],⟨areaIndex (1,5,7),true,(229153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 39, 25, 46, 57, 4, 19],⟨areaIndex (2,5,7),true,(1651/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[2, 40, 26, 47, 48, 4],⟨areaIndex (5,7,9),true,(16413/125000)⟩⟩, .regular ⟨.polynomial 23,[18, 44],⟨areaIndex (1,3,5),true,(712379/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[18, 45],⟨areaIndex (2,3,5),true,(35119/50000)⟩⟩, .regular ⟨.polynomial 0,[35, 29, 2],⟨areaIndex (3,5,7),false,(289973/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(289973/500000)⟩, ⟨areaIndex (2,3,5),true,(35119/50000)⟩, ⟨areaIndex (1,3,5),true,(712379/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(16413/125000)⟩, ⟨areaIndex (2,5,7),true,(1651/8000)⟩, ⟨areaIndex (1,5,7),true,(229153/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(592381/1000000)⟩, ⟨areaIndex (2,3,8),false,(649351/1000000)⟩, ⟨areaIndex (5,8,9),true,(64363/500000)⟩,
   ⟨areaIndex (2,5,8),true,(26991/200000)⟩, ⟨areaIndex (1,5,8),true,(8667/62500)⟩, ⟨areaIndex (1,5,7),true,(23109/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 2,[66, 60, 65, 1, 18],⟨areaIndex (1,2,3),true,(96601/1000000)⟩⟩, .regular ⟨.polynomial 25,[0, 55, 64, 2, 42],⟨areaIndex (2,3,7),true,(93189/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 54, 4, 62, 15],⟨areaIndex (1,3,9),true,(146959/1000000)⟩⟩, .regular ⟨.polynomial 5,[66, 55, 0, 57, 44],⟨areaIndex (3,7,9),true,(106591/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[57, 7, 56, 51, 4],⟨areaIndex (5,8,9),true,(26469/200000)⟩⟩, .regular ⟨.polynomial 11,[70, 57, 19, 65, 45],⟨areaIndex (2,5,9),true,(112783/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 77, 58, 79, 3, 78, 49],⟨areaIndex (1,5,9),true,(40157/250000)⟩⟩, .regular ⟨.polynomial 26,[54, 67, 51, 8, 2, 5, 14],⟨areaIndex (5,7,9),true,(132907/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[10, 52, 1, 59, 5, 55, 44],⟨areaIndex (1,7,8),true,(29129/250000)⟩⟩, .regular ⟨.polynomial 15,[10, 53, 3, 60, 69, 56, 45],⟨areaIndex (2,7,8),true,(1621/15625)⟩⟩,
   .regular ⟨.polynomial 17,[23, 47, 62],⟨areaIndex (2,5,9),false,(707323/1000000)⟩⟩, .regular ⟨.polynomial 19,[47, 7, 3],⟨areaIndex (3,5,7),false,(574609/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(574609/1000000)⟩, ⟨areaIndex (2,5,9),false,(707323/1000000)⟩, ⟨areaIndex (2,7,8),true,(1621/15625)⟩,
   ⟨areaIndex (1,7,8),true,(29129/250000)⟩, ⟨areaIndex (5,7,9),true,(132907/1000000)⟩, ⟨areaIndex (1,5,9),true,(40157/250000)⟩,
   ⟨areaIndex (2,5,9),true,(112783/1000000)⟩, ⟨areaIndex (5,8,9),true,(26469/200000)⟩, ⟨areaIndex (3,7,9),true,(106591/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(146959/1000000)⟩, ⟨areaIndex (2,3,7),true,(93189/1000000)⟩, ⟨areaIndex (1,2,3),true,(96601/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 20,[63, 8, 56],⟨areaIndex (3,8,9),true,(292591/1000000)⟩⟩, .support 21 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (105741/100000)⟩ [15, 49] ⟨areaIndex (1,5,9),true,(163913/1000000)⟩,
   .regular ⟨.polynomial 27,[13],⟨areaIndex (1,2,5),true,(96601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 62, 66, 68, 17, 20],⟨areaIndex (1,5,8),true,(76193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 63, 67, 69, 17, 20],⟨areaIndex (2,5,8),true,(147081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[5, 64, 68, 70, 69, 9],⟨areaIndex (5,8,9),true,(66917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[54, 0, 5, 71, 31, 78],⟨areaIndex (2,3,8),false,(32183/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[55, 1, 6, 72, 55],⟨areaIndex (3,8,9),false,(587273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[0, 64, 16, 71, 22, 4, 6],⟨areaIndex (1,5,7),true,(242891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 65, 17, 72, 22, 4, 15],⟨areaIndex (2,5,7),true,(26547/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[2, 66, 18, 73, 74, 4],⟨areaIndex (5,7,9),true,(8387/62500)⟩⟩, .regular ⟨.polynomial 23,[14, 70],⟨areaIndex (1,3,5),true,(358183/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(358183/500000)⟩, ⟨areaIndex (5,7,9),true,(8387/62500)⟩, ⟨areaIndex (2,5,7),true,(26547/125000)⟩,
   ⟨areaIndex (1,5,7),true,(242891/1000000)⟩, ⟨areaIndex (3,8,9),false,(587273/1000000)⟩, ⟨areaIndex (2,3,8),false,(32183/50000)⟩,
   ⟨areaIndex (5,8,9),true,(66917/500000)⟩, ⟨areaIndex (2,5,8),true,(147081/1000000)⟩, ⟨areaIndex (1,5,8),true,(76193/500000)⟩,
   ⟨areaIndex (1,2,5),true,(96601/1000000)⟩, ⟨areaIndex (1,5,9),true,(163913/1000000)⟩, ⟨areaIndex (3,8,9),true,(292591/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 24,[14, 71],⟨areaIndex (2,3,5),true,(351797/500000)⟩⟩, .regular ⟨.polynomial 0,[61, 21, 2],⟨areaIndex (3,5,7),false,(143331/250000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 86, 91, 1, 15],⟨areaIndex (1,2,3),true,(10521/100000)⟩⟩, .regular ⟨.polynomial 25,[0, 81, 90, 2, 68],⟨areaIndex (2,3,7),true,(5983/62500)⟩⟩,
   .regular ⟨.polynomial 4,[1, 80, 4, 88, 41],⟨areaIndex (1,3,9),true,(30791/200000)⟩⟩, .regular ⟨.polynomial 5,[92, 81, 0, 83, 70],⟨areaIndex (3,7,9),true,(54281/500000)⟩⟩,
   .regular ⟨.polynomial 10,[83, 7, 82, 77, 4],⟨areaIndex (5,8,9),true,(67171/500000)⟩⟩, .regular ⟨.polynomial 11,[96, 83, 17, 91, 71],⟨areaIndex (2,5,9),true,(113341/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[79, 92, 76, 7, 1, 4, 13],⟨areaIndex (5,7,9),true,(33769/250000)⟩⟩, .regular ⟨.polynomial 14,[9, 77, 19, 84, 4, 80, 69],⟨areaIndex (1,7,8),true,(59073/500000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 78, 2, 85, 94, 81, 70],⟨areaIndex (2,7,8),true,(51973/500000)⟩⟩, .regular ⟨.polynomial 19,[71, 5, 2],⟨areaIndex (3,5,7),false,(570469/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(570469/1000000)⟩, ⟨areaIndex (2,7,8),true,(51973/500000)⟩, ⟨areaIndex (1,7,8),true,(59073/500000)⟩,
   ⟨areaIndex (5,7,9),true,(33769/250000)⟩, ⟨areaIndex (2,5,9),true,(113341/1000000)⟩, ⟨areaIndex (5,8,9),true,(67171/500000)⟩,
   ⟨areaIndex (3,7,9),true,(54281/500000)⟩, ⟨areaIndex (1,3,9),true,(30791/200000)⟩, ⟨areaIndex (2,3,7),true,(5983/62500)⟩,
   ⟨areaIndex (1,2,3),true,(10521/100000)⟩, ⟨areaIndex (3,5,7),false,(143331/250000)⟩, ⟨areaIndex (2,3,5),true,(351797/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 20,[87, 6, 80],⟨areaIndex (3,8,9),true,(147281/500000)⟩⟩, .support 21 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (105741/100000)⟩ [13, 73] ⟨areaIndex (1,5,9),true,(164831/1000000)⟩,
   .regular ⟨.polynomial 27,[11],⟨areaIndex (1,2,5),true,(10521/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 86, 90, 92, 15, 18],⟨areaIndex (1,5,8),true,(156381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 87, 91, 93, 15, 18],⟨areaIndex (2,5,8),true,(37331/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[5, 88, 92, 94, 93, 8],⟨areaIndex (5,8,9),true,(135159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[78, 0, 5, 95, 55, 102],⟨areaIndex (2,3,8),false,(80273/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[79, 1, 6, 96, 79],⟨areaIndex (3,8,9),false,(146487/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[0, 88, 14, 95, 20, 4, 6],⟨areaIndex (1,5,7),true,(246601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 89, 15, 96, 20, 4, 13],⟨areaIndex (2,5,7),true,(213691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[2, 90, 16, 97, 98, 4],⟨areaIndex (5,7,9),true,(135191/1000000)⟩⟩, .regular ⟨.polynomial 23,[13, 94],⟨areaIndex (1,3,5),true,(179499/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(179499/250000)⟩, ⟨areaIndex (5,7,9),true,(135191/1000000)⟩, ⟨areaIndex (2,5,7),true,(213691/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(246601/1000000)⟩, ⟨areaIndex (3,8,9),false,(146487/250000)⟩, ⟨areaIndex (2,3,8),false,(80273/125000)⟩,
   ⟨areaIndex (5,8,9),true,(135159/1000000)⟩, ⟨areaIndex (2,5,8),true,(37331/250000)⟩, ⟨areaIndex (1,5,8),true,(156381/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(10521/100000)⟩, ⟨areaIndex (1,5,9),true,(164831/1000000)⟩, ⟨areaIndex (3,8,9),true,(147281/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 24,[13, 95],⟨areaIndex (2,3,5),true,(175949/250000)⟩⟩, .regular ⟨.polynomial 0,[85, 19, 2],⟨areaIndex (3,5,7),false,(285177/500000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 110, 115, 1, 39],⟨areaIndex (1,2,3),true,(106369/1000000)⟩⟩, .regular ⟨.polynomial 25,[0, 105, 114, 2, 92],⟨areaIndex (2,3,7),true,(48037/500000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 104, 4, 112, 65],⟨areaIndex (1,3,9),true,(155009/1000000)⟩⟩, .regular ⟨.polynomial 5,[116, 105, 0, 107, 94],⟨areaIndex (3,7,9),true,(108859/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[15, 106, 6, 22, 67],⟨areaIndex (1,5,9),true,(6809/40000)⟩⟩, .regular ⟨.polynomial 10,[108, 8, 107, 102, 5],⟨areaIndex (5,8,9),true,(27041/200000)⟩⟩,
   .regular ⟨.polynomial 11,[121, 108, 1, 116, 96],⟨areaIndex (2,5,9),true,(4567/40000)⟩⟩, .regular ⟨.polynomial 26,[104, 117, 101, 8, 1, 5, 14],⟨areaIndex (5,7,9),true,(67809/500000)⟩⟩,
   .regular ⟨.polynomial 14,[10, 102, 3, 109, 5, 105, 94],⟨areaIndex (1,7,8),true,(59587/500000)⟩⟩, .regular ⟨.polynomial 15,[10, 103, 2, 110, 119, 106, 95],⟨areaIndex (2,7,8),true,(20813/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(20813/200000)⟩, ⟨areaIndex (1,7,8),true,(59587/500000)⟩, ⟨areaIndex (5,7,9),true,(67809/500000)⟩,
   ⟨areaIndex (2,5,9),true,(4567/40000)⟩, ⟨areaIndex (5,8,9),true,(27041/200000)⟩, ⟨areaIndex (1,5,9),true,(6809/40000)⟩,
   ⟨areaIndex (3,7,9),true,(108859/1000000)⟩, ⟨areaIndex (1,3,9),true,(155009/1000000)⟩, ⟨areaIndex (2,3,7),true,(48037/500000)⟩,
   ⟨areaIndex (1,2,3),true,(106369/1000000)⟩, ⟨areaIndex (3,5,7),false,(285177/500000)⟩, ⟨areaIndex (2,3,5),true,(175949/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 19,[96, 6, 2],⟨areaIndex (3,5,7),false,(56963/100000)⟩⟩, .regular ⟨.polynomial 20,[112, 7, 105],⟨areaIndex (3,8,9),true,(294859/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[11],⟨areaIndex (1,2,5),true,(106369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 110, 114, 116, 15, 18],⟨areaIndex (1,5,8),true,(157483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 111, 115, 117, 15, 18],⟨areaIndex (2,5,8),true,(4681/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[4, 112, 116, 118, 117, 7],⟨areaIndex (5,8,9),true,(67723/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[102, 0, 4, 119, 79, 126],⟨areaIndex (2,3,8),false,(80233/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[103, 1, 5, 120, 103],⟨areaIndex (3,8,9),false,(585661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[0, 112, 14, 119, 20, 4, 13],⟨areaIndex (1,5,7),true,(3883/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 113, 15, 120, 20, 4, 12],⟨areaIndex (2,5,7),true,(26803/125000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 117],⟨areaIndex (1,3,5),true,(44939/62500)⟩⟩, .regular ⟨.polynomial 24,[11, 118],⟨areaIndex (2,3,5),true,(140783/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(140783/200000)⟩, ⟨areaIndex (1,3,5),true,(44939/62500)⟩, ⟨areaIndex (2,5,7),true,(26803/125000)⟩,
   ⟨areaIndex (1,5,7),true,(3883/15625)⟩, ⟨areaIndex (3,8,9),false,(585661/1000000)⟩, ⟨areaIndex (2,3,8),false,(80233/125000)⟩,
   ⟨areaIndex (5,8,9),true,(67723/500000)⟩, ⟨areaIndex (2,5,8),true,(4681/31250)⟩, ⟨areaIndex (1,5,8),true,(157483/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(106369/1000000)⟩, ⟨areaIndex (3,8,9),true,(294859/1000000)⟩, ⟨areaIndex (3,5,7),false,(56963/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 2,[9, 132, 137, 0, 61],⟨areaIndex (1,2,3),true,(106537/1000000)⟩⟩, .regular ⟨.polynomial 25,[0, 127, 136, 1, 114],⟨areaIndex (2,3,7),true,(24033/250000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 126, 3, 134, 87],⟨areaIndex (1,3,9),true,(155243/1000000)⟩⟩, .regular ⟨.polynomial 5,[138, 127, 0, 129, 116],⟨areaIndex (3,7,9),true,(4357/40000)⟩⟩,
   .regular ⟨.polynomial 7,[13, 128, 5, 19, 89],⟨areaIndex (1,5,9),true,(171901/1000000)⟩⟩, .regular ⟨.polynomial 11,[142, 129, 0, 137, 117],⟨areaIndex (2,5,9),true,(114397/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[125, 138, 122, 6, 12, 4, 11],⟨areaIndex (5,7,9),true,(135751/1000000)⟩⟩, .regular ⟨.polynomial 14,[8, 123, 2, 130, 4, 126, 115],⟨areaIndex (1,7,8),true,(119509/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 124, 2, 131, 140, 127, 116],⟨areaIndex (2,7,8),true,(13013/125000)⟩⟩, .regular ⟨.polynomial 19,[117, 5, 2],⟨areaIndex (3,5,7),false,(569431/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[133, 6, 126],⟨areaIndex (3,8,9),true,(11797/40000)⟩⟩, .regular ⟨.polynomial 27,[10],⟨areaIndex (1,2,5),true,(106537/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(106537/1000000)⟩, ⟨areaIndex (3,8,9),true,(11797/40000)⟩, ⟨areaIndex (3,5,7),false,(569431/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(13013/125000)⟩, ⟨areaIndex (1,7,8),true,(119509/1000000)⟩, ⟨areaIndex (5,7,9),true,(135751/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(114397/1000000)⟩, ⟨areaIndex (1,5,9),true,(171901/1000000)⟩, ⟨areaIndex (3,7,9),true,(4357/40000)⟩,
   ⟨areaIndex (1,3,9),true,(155243/1000000)⟩, ⟨areaIndex (2,3,7),true,(24033/250000)⟩, ⟨areaIndex (1,2,3),true,(106537/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 131, 135, 137, 13, 15],⟨areaIndex (1,5,8),true,(79009/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 132, 136, 138, 13, 15],⟨areaIndex (2,5,8),true,(149983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[4, 133, 137, 139, 138, 7],⟨areaIndex (5,8,9),true,(27103/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[123, 0, 4, 140, 100, 147],⟨areaIndex (2,3,8),false,(641787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[124, 1, 5, 141, 124],⟨areaIndex (3,8,9),false,(73199/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[0, 133, 13, 140, 18, 4, 12],⟨areaIndex (1,5,7),true,(124659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 134, 14, 141, 18, 4, 12],⟨areaIndex (2,5,7),true,(214639/1000000)⟩⟩, .regular ⟨.polynomial 23,[11, 138],⟨areaIndex (1,3,5),true,(719359/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[11, 139],⟨areaIndex (2,3,5),true,(351977/500000)⟩⟩, .regular ⟨.polynomial 2,[9, 153, 158, 0, 82],⟨areaIndex (1,2,3),true,(26641/250000)⟩⟩,
   .regular ⟨.polynomial 25,[0, 148, 157, 1, 135],⟨areaIndex (2,3,7),true,(6009/62500)⟩⟩, .regular ⟨.polynomial 4,[1, 147, 3, 155, 108],⟨areaIndex (1,3,9),true,(77649/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(77649/500000)⟩, ⟨areaIndex (2,3,7),true,(6009/62500)⟩, ⟨areaIndex (1,2,3),true,(26641/250000)⟩,
   ⟨areaIndex (2,3,5),true,(351977/500000)⟩, ⟨areaIndex (1,3,5),true,(719359/1000000)⟩, ⟨areaIndex (2,5,7),true,(214639/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(124659/500000)⟩, ⟨areaIndex (3,8,9),false,(73199/125000)⟩, ⟨areaIndex (2,3,8),false,(641787/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(27103/200000)⟩, ⟨areaIndex (2,5,8),true,(149983/1000000)⟩, ⟨areaIndex (1,5,8),true,(79009/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 5,[159, 148, 0, 150, 137],⟨areaIndex (3,7,9),true,(5447/50000)⟩⟩, .regular ⟨.polynomial 7,[13, 149, 5, 19, 110],⟨areaIndex (1,5,9),true,(21531/125000)⟩⟩,
   .regular ⟨.polynomial 11,[163, 150, 0, 158, 138],⟨areaIndex (2,5,9),true,(57221/500000)⟩⟩, .regular ⟨.polynomial 26,[146, 159, 143, 6, 12, 4, 11],⟨areaIndex (5,7,9),true,(27157/200000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 144, 2, 151, 4, 147, 136],⟨areaIndex (1,7,8),true,(119593/1000000)⟩⟩, .regular ⟨.polynomial 15,[8, 145, 2, 152, 161, 148, 137],⟨areaIndex (2,7,8),true,(104113/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[138, 5, 2],⟨areaIndex (3,5,7),false,(284691/500000)⟩⟩, .regular ⟨.polynomial 20,[154, 6, 147],⟨areaIndex (3,8,9),true,(14747/50000)⟩⟩,
   .regular ⟨.polynomial 27,[10],⟨areaIndex (1,2,5),true,(26641/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 152, 156, 158, 13, 15],⟨areaIndex (1,5,8),true,(79109/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 153, 157, 159, 13, 15],⟨areaIndex (2,5,8),true,(75019/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[4, 154, 158, 160, 159, 7],⟨areaIndex (5,8,9),true,(33883/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(33883/250000)⟩, ⟨areaIndex (2,5,8),true,(75019/500000)⟩, ⟨areaIndex (1,5,8),true,(79109/500000)⟩,
   ⟨areaIndex (1,2,5),true,(26641/250000)⟩, ⟨areaIndex (3,8,9),true,(14747/50000)⟩, ⟨areaIndex (3,5,7),false,(284691/500000)⟩,
   ⟨areaIndex (2,7,8),true,(104113/1000000)⟩, ⟨areaIndex (1,7,8),true,(119593/1000000)⟩, ⟨areaIndex (5,7,9),true,(27157/200000)⟩,
   ⟨areaIndex (2,5,9),true,(57221/500000)⟩, ⟨areaIndex (1,5,9),true,(21531/125000)⟩, ⟨areaIndex (3,7,9),true,(5447/50000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[144, 0, 4, 161, 121, 168],⟨areaIndex (2,3,8),false,(80221/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[145, 1, 5, 162, 145],⟨areaIndex (3,8,9),false,(23423/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[0, 154, 13, 161, 18, 4, 12],⟨areaIndex (1,5,7),true,(49913/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 155, 14, 162, 18, 4, 12],⟨areaIndex (2,5,7),true,(214689/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 159],⟨areaIndex (1,3,5),true,(719443/1000000)⟩⟩, .regular ⟨.polynomial 24,[11, 160],⟨areaIndex (2,3,5),true,(703963/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 174, 179, 0, 103],⟨areaIndex (1,2,3),true,(106569/1000000)⟩⟩, .regular ⟨.polynomial 25,[0, 169, 178, 1, 156],⟨areaIndex (2,3,7),true,(48073/500000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 168, 3, 176, 129],⟨areaIndex (1,3,9),true,(155311/1000000)⟩⟩, .regular ⟨.polynomial 5,[180, 169, 0, 171, 158],⟨areaIndex (3,7,9),true,(6809/62500)⟩⟩,
   .regular ⟨.polynomial 7,[13, 170, 5, 19, 131],⟨areaIndex (1,5,9),true,(34463/200000)⟩⟩, .regular ⟨.polynomial 11,[184, 171, 0, 179, 159],⟨areaIndex (2,5,9),true,(114451/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(114451/1000000)⟩, ⟨areaIndex (1,5,9),true,(34463/200000)⟩, ⟨areaIndex (3,7,9),true,(6809/62500)⟩,
   ⟨areaIndex (1,3,9),true,(155311/1000000)⟩, ⟨areaIndex (2,3,7),true,(48073/500000)⟩, ⟨areaIndex (1,2,3),true,(106569/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(703963/1000000)⟩, ⟨areaIndex (1,3,5),true,(719443/1000000)⟩, ⟨areaIndex (2,5,7),true,(214689/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(49913/200000)⟩, ⟨areaIndex (3,8,9),false,(23423/40000)⟩, ⟨areaIndex (2,3,8),false,(80221/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 26,[167, 180, 164, 6, 12, 4, 11],⟨areaIndex (5,7,9),true,(67897/500000)⟩⟩, .regular ⟨.polynomial 14,[8, 165, 2, 172, 4, 168, 157],⟨areaIndex (1,7,8),true,(29903/250000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 166, 2, 173, 182, 169, 158],⟨areaIndex (2,7,8),true,(20823/200000)⟩⟩, .regular ⟨.polynomial 28,[136, 7, 177],⟨areaIndex (2,5,7),false,(265927/500000)⟩⟩,
   .regular ⟨.polynomial 19,[160, 6, 3],⟨areaIndex (3,5,7),false,(569369/1000000)⟩⟩, .regular ⟨.polynomial 20,[176, 7, 169],⟨areaIndex (3,8,9),true,(9217/31250)⟩⟩,
   .regular ⟨.polynomial 27,[11],⟨areaIndex (1,2,5),true,(106569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 174, 178, 180, 14, 16],⟨areaIndex (1,5,8),true,(39569/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 175, 179, 181, 14, 16],⟨areaIndex (2,5,8),true,(150051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[4, 176, 180, 182, 181, 8],⟨areaIndex (5,8,9),true,(135537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[166, 9, 12, 184, 15, 3, 195],⟨areaIndex (1,2,7),true,(97079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[167, 1, 5, 184, 144, 191],⟨areaIndex (2,3,8),false,(641763/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(641763/1000000)⟩, ⟨areaIndex (1,2,7),true,(97079/1000000)⟩, ⟨areaIndex (5,8,9),true,(135537/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(150051/1000000)⟩, ⟨areaIndex (1,5,8),true,(39569/250000)⟩, ⟨areaIndex (1,2,5),true,(106569/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(9217/31250)⟩, ⟨areaIndex (3,5,7),false,(569369/1000000)⟩, ⟨areaIndex (2,5,7),false,(265927/500000)⟩,
   ⟨areaIndex (2,7,8),true,(20823/200000)⟩, ⟨areaIndex (1,7,8),true,(29903/250000)⟩, ⟨areaIndex (5,7,9),true,(67897/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[168, 2, 6, 185, 168],⟨areaIndex (3,8,9),false,(58557/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[0, 177, 15, 184, 20, 5, 14],⟨areaIndex (1,5,7),true,(249629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 178, 16, 185, 20, 5, 14],⟨areaIndex (2,5,7),true,(2147/10000)⟩⟩, .regular ⟨.polynomial 23,[13, 182],⟨areaIndex (1,3,5),true,(359731/500000)⟩⟩,
   .regular ⟨.polynomial 24,[13, 183],⟨areaIndex (2,3,5),true,(140793/200000)⟩⟩, .regular ⟨.polynomial 2,[10, 197, 202, 0, 126],⟨areaIndex (1,2,3),true,(10657/100000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 190, 2, 198, 151],⟨areaIndex (1,3,9),true,(155313/1000000)⟩⟩, .regular ⟨.polynomial 5,[202, 191, 0, 193, 180],⟨areaIndex (3,7,9),true,(21789/200000)⟩⟩,
   .regular ⟨.polynomial 7,[13, 192, 4, 20, 153],⟨areaIndex (1,5,9),true,(21541/125000)⟩⟩, .regular ⟨.polynomial 8,[5, 188, 7, 194, 16],⟨areaIndex (1,5,8),true,(15829/100000)⟩⟩,
   .regular ⟨.polynomial 29,[26, 191, 200, 196, 18],⟨areaIndex (3,4,7),true,(49611/500000)⟩⟩, .regular ⟨.polynomial 11,[208, 195, 2, 203, 183],⟨areaIndex (2,5,9),true,(114453/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(114453/1000000)⟩, ⟨areaIndex (3,4,7),true,(49611/500000)⟩, ⟨areaIndex (1,5,8),true,(15829/100000)⟩,
   ⟨areaIndex (1,5,9),true,(21541/125000)⟩, ⟨areaIndex (3,7,9),true,(21789/200000)⟩, ⟨areaIndex (1,3,9),true,(155313/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(10657/100000)⟩, ⟨areaIndex (2,3,5),true,(140793/200000)⟩, ⟨areaIndex (1,3,5),true,(359731/500000)⟩,
   ⟨areaIndex (2,5,7),true,(2147/10000)⟩, ⟨areaIndex (1,5,7),true,(249629/1000000)⟩, ⟨areaIndex (3,8,9),false,(58557/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 26,[191, 204, 188, 7, 14, 28, 12],⟨areaIndex (5,7,9),true,(33949/250000)⟩⟩, .regular ⟨.polynomial 14,[9, 189, 4, 196, 6, 192, 181],⟨areaIndex (1,7,8),true,(1869/15625)⟩⟩,
   .regular ⟨.polynomial 15,[9, 190, 2, 197, 206, 193, 182],⟨areaIndex (2,7,8),true,(26029/250000)⟩⟩, .regular ⟨.polynomial 30,[31, 205, 4],⟨areaIndex (2,3,4),true,(18023/62500)⟩⟩,
   .regular ⟨.polynomial 19,[184, 8, 3],⟨areaIndex (3,5,7),false,(284683/500000)⟩⟩, .regular ⟨.polynomial 20,[200, 9, 193],⟨areaIndex (3,8,9),true,(58989/200000)⟩⟩,
   .regular ⟨.polynomial 27,[12],⟨areaIndex (1,2,5),true,(10657/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 198, 202, 204, 14, 16],⟨areaIndex (2,5,8),true,(75027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[3, 199, 203, 205, 204, 7],⟨areaIndex (5,8,9),true,(67769/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[189, 0, 3, 206, 166, 213],⟨areaIndex (2,3,8),false,(641761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[190, 1, 4, 207, 190],⟨areaIndex (3,8,9),false,(585569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[0, 199, 15, 206, 19, 13, 14],⟨areaIndex (1,5,7),true,(62411/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(62411/250000)⟩, ⟨areaIndex (3,8,9),false,(585569/1000000)⟩, ⟨areaIndex (2,3,8),false,(641761/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(67769/500000)⟩, ⟨areaIndex (2,5,8),true,(75027/500000)⟩, ⟨areaIndex (1,2,5),true,(10657/100000)⟩,
   ⟨areaIndex (3,8,9),true,(58989/200000)⟩, ⟨areaIndex (3,5,7),false,(284683/500000)⟩, ⟨areaIndex (2,3,4),true,(18023/62500)⟩,
   ⟨areaIndex (2,7,8),true,(26029/250000)⟩, ⟨areaIndex (1,7,8),true,(1869/15625)⟩, ⟨areaIndex (5,7,9),true,(33949/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 200, 16, 207, 19, 4, 12],⟨areaIndex (2,5,7),true,(107351/500000)⟩⟩, .regular ⟨.polynomial 23,[11, 204],⟨areaIndex (1,3,5),true,(359733/500000)⟩⟩,
   .regular ⟨.polynomial 24,[11, 205],⟨areaIndex (2,3,5),true,(351983/500000)⟩⟩, .regular ⟨.polynomial 4,[21, 211, 1, 219, 172],⟨areaIndex (1,3,9),true,(77657/500000)⟩⟩,
   .regular ⟨.polynomial 7,[9, 212, 2, 16, 173],⟨areaIndex (1,5,9),true,(172331/1000000)⟩⟩, .regular ⟨.polynomial 8,[3, 208, 5, 214, 12],⟨areaIndex (1,5,8),true,(79147/500000)⟩⟩,
   .regular ⟨.polynomial 26,[209, 222, 206, 3, 9, 46, 8],⟨areaIndex (5,7,9),true,(135797/1000000)⟩⟩, .regular ⟨.polynomial 14,[5, 207, 2, 214, 3, 210, 199],⟨areaIndex (1,7,8),true,(119617/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[200, 24, 1],⟨areaIndex (3,5,7),false,(113873/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[0, 212, 216, 218, 6, 8],⟨areaIndex (2,5,8),true,(30011/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[11, 210, 26, 217, 8, 4, 5],⟨areaIndex (1,5,7),true,(15603/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[12, 211, 27, 218, 8, 1, 23],⟨areaIndex (2,5,7),true,(214703/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(214703/1000000)⟩, ⟨areaIndex (1,5,7),true,(15603/62500)⟩, ⟨areaIndex (2,5,8),true,(30011/200000)⟩,
   ⟨areaIndex (3,5,7),false,(113873/200000)⟩, ⟨areaIndex (1,7,8),true,(119617/1000000)⟩, ⟨areaIndex (5,7,9),true,(135797/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(79147/500000)⟩, ⟨areaIndex (1,5,9),true,(172331/1000000)⟩, ⟨areaIndex (1,3,9),true,(77657/500000)⟩,
   ⟨areaIndex (2,3,5),true,(351983/500000)⟩, ⟨areaIndex (1,3,5),true,(359733/500000)⟩, ⟨areaIndex (2,5,7),true,(107351/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 23,[4, 215],⟨areaIndex (1,3,5),true,(719467/1000000)⟩⟩, .regular ⟨.polynomial 31,[226, 3, 217],⟨areaIndex (2,4,5),true,(67211/200000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 217, 3, 223, 5],⟨areaIndex (1,5,8),true,(31659/200000)⟩⟩, .regular ⟨.polynomial 32,[223, 40, 27, 234, 231, 4, 184],⟨areaIndex (1,7,9),true,(55807/500000)⟩⟩,
   .regular ⟨.polynomial 33,[2],⟨areaIndex (2,3,4),false,(132789/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(132789/200000)⟩, ⟨areaIndex (1,7,9),true,(55807/500000)⟩, ⟨areaIndex (1,5,8),true,(31659/200000)⟩,
   ⟨areaIndex (2,4,5),true,(67211/200000)⟩, ⟨areaIndex (1,3,5),true,(719467/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(97079/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(719467/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(31659/200000)⟩, ⟨areaIndex (1,7,9),true,(55807/500000)⟩,
   ⟨areaIndex (2,3,4),true,(18023/62500)⟩, ⟨areaIndex (2,3,4),false,(132789/200000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(214703/1000000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,7),false,(113873/200000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,7,9),true,(21789/200000)⟩,
   ⟨areaIndex (3,8,9),true,(58989/200000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (5,8,9),true,(67769/500000)⟩]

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
  have hsub : exported.all (state17.contains) = true := by decide +kernel
  intro e he
  exact hb18 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmpmppStage0
