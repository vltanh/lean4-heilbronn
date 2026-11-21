module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21133/200000),(907/1000)), ((119863/1000000),(448587/500000)), ((21133/200000),(645551/1000000)), ((277727/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(595037/1000000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false,
   Bracket.fact (1,3,7) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩,
   ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(20131564659/200000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179868435341/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (4177914831/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (20131564659/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,3,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (3,5,9) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,7,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,5,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨9,0,1,3,5⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,0,3,5,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,0,3,7,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨9,3,5,7,8⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 1 3 5 8 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 2 1 3 5 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 3 5 7 8 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 3 5 7 8 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 8 0 2 3 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 5 7 0 3 8 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 5 8 0 1 3 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 5 8 0 2 3 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 7 8 0 1 3 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 7 8 0 2 3 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 7 8 0 3 5 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 8 9 0 1 3 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 8 9 2 3 5 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,3,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,3,8,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,3,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (2,3,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (3,5,7,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (3,7,8,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def terms36 : SignedPoly := [((-1),[(0,1,3),(0,3,9)]), ((-105741/100000),[(0,1,3)]), ((105741/100000),[(0,1,9)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 0 1 2 9 3 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms37 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((-1),[(0,7,8)]), ((-1),[(1,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,3,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .fan (3,8,9) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨8,3,5,7,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 0 3 1 2 5 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 0 3 2 5 7 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 5 7 0 1 3 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (0,2,3,9)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (3,5,7) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨0,1,3,5,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 0 7 1 2 3 9

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 1 3 0 7 8 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 5 7 1 2 3 9

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 8 9 0 2 3 7

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (0,3,7,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (2,5,7,9)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (3,5,7,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def terms62 : SignedPoly := [((-1),[(0,1,7),(0,7,9)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,9)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms63 : SignedPoly := [((1),[(1,3,8),(3,8,9)]), ((-1023/1000),[(1,3,8)]), ((-1023/1000),[(1,8,9)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation64 : Relation := .fan (0,2,3) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (1,3,5) 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (2,3,5) 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨0,1,5,7,8⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨9,0,2,7,8⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 0 3 1 5 7 8

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 1 5 0 2 3 9

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 1 5 3 7 8 9

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 3 7 0 1 2 9

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 5 7 0 1 3 9

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (0,2,3,7)

def clause75 : Clause := [(relation75.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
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
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   clause62_holds S hs,
   clause63_holds S hs,
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 40, 33],⟨areaIndex (1,3,8),false,(694479/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 27, 13],⟨areaIndex (0,3,7),false,(601137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 35, 27],⟨areaIndex (3,8,9),false,(601137/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 15, 12],⟨areaIndex (3,5,7),false,(628107/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[47, 36, 46, 41, 9],⟨areaIndex (0,1,9),true,(143531/1000000)⟩⟩, .regular ⟨.polynomial 5,[48, 23, 44, 28, 9],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 6,[45, 27, 40, 0, 13],⟨areaIndex (2,3,7),true,(106721/1000000)⟩⟩, .regular ⟨.polynomial 7,[49, 25, 39, 1, 12],⟨areaIndex (1,3,9),true,(38287/250000)⟩⟩,
   .regular ⟨.polynomial 8,[42, 0, 40, 29, 15],⟨areaIndex (3,7,9),true,(121831/1000000)⟩⟩, .regular ⟨.polynomial 9,[44, 20, 42, 23, 12],⟨areaIndex (3,5,8),true,(114959/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 19, 24, 20, 6],⟨areaIndex (5,8,9),true,(119777/1000000)⟩⟩, .regular ⟨.polynomial 11,[6, 29, 43, 34, 13],⟨areaIndex (0,2,9),true,(110649/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(110649/1000000)⟩, ⟨areaIndex (5,8,9),true,(119777/1000000)⟩, ⟨areaIndex (3,5,8),true,(114959/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(121831/1000000)⟩, ⟨areaIndex (1,3,9),true,(38287/250000)⟩, ⟨areaIndex (2,3,7),true,(106721/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(52731/500000)⟩, ⟨areaIndex (0,1,9),true,(143531/1000000)⟩, ⟨areaIndex (3,5,7),false,(628107/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(601137/1000000)⟩, ⟨areaIndex (0,3,7),false,(601137/1000000)⟩, ⟨areaIndex (1,3,8),false,(694479/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[7, 26, 40, 4, 15],⟨areaIndex (1,5,9),true,(72321/500000)⟩⟩, .regular ⟨.polynomial 13,[45, 2, 41, 24, 13],⟨areaIndex (0,8,9),true,(133977/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[46, 22, 0, 5, 11],⟨areaIndex (0,7,9),true,(134519/1000000)⟩⟩, .regular ⟨.polynomial 15,[38, 29, 2, 33, 17],⟨areaIndex (2,5,9),true,(22159/200000)⟩⟩,
   .regular ⟨.polynomial 16,[30, 24, 7, 5, 13],⟨areaIndex (5,7,9),true,(131641/1000000)⟩⟩, .regular ⟨.polynomial 17,[7, 12, 6, 59, 28, 58, 17],⟨areaIndex (0,1,8),true,(30849/200000)⟩⟩,
   .regular ⟨.polynomial 18,[40, 6, 32, 61, 10, 56, 23],⟨areaIndex (1,5,9),true,(172987/1000000)⟩⟩, .regular ⟨.polynomial 19,[29, 51, 27, 54, 2, 52, 17],⟨areaIndex (5,8,9),true,(3553/25000)⟩⟩,
   .regular ⟨.polynomial 20,[30, 12, 28, 42, 0, 41, 19],⟨areaIndex (5,7,9),true,(33119/250000)⟩⟩, .regular ⟨.polynomial 21,[39, 3, 53, 45, 9, 41, 26],⟨areaIndex (1,8,9),true,(61021/500000)⟩⟩,
   .regular ⟨.polynomial 22,[55, 1, 33, 52, 54, 32, 18],⟨areaIndex (0,8,9),true,(163681/1000000)⟩⟩, .regular ⟨.polynomial 23,[65, 3, 15, 52, 18, 13, 26],⟨areaIndex (1,5,8),true,(4109/25000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(4109/25000)⟩, ⟨areaIndex (0,8,9),true,(163681/1000000)⟩, ⟨areaIndex (1,8,9),true,(61021/500000)⟩,
   ⟨areaIndex (5,7,9),true,(33119/250000)⟩, ⟨areaIndex (5,8,9),true,(3553/25000)⟩, ⟨areaIndex (1,5,9),true,(172987/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(30849/200000)⟩, ⟨areaIndex (5,7,9),true,(131641/1000000)⟩, ⟨areaIndex (2,5,9),true,(22159/200000)⟩,
   ⟨areaIndex (0,7,9),true,(134519/1000000)⟩, ⟨areaIndex (0,8,9),true,(133977/1000000)⟩, ⟨areaIndex (1,5,9),true,(72321/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[63, 4, 42, 53, 12, 14, 27],⟨areaIndex (2,5,8),true,(152451/1000000)⟩⟩, .regular ⟨.polynomial 25,[67, 33, 17, 52, 20, 38, 28],⟨areaIndex (1,7,8),true,(14631/125000)⟩⟩,
   .regular ⟨.polynomial 26,[65, 34, 44, 53, 14, 39, 29],⟨areaIndex (2,7,8),true,(13257/125000)⟩⟩, .regular ⟨.polynomial 27,[62, 35, 55, 40, 59, 37, 27],⟨areaIndex (0,7,8),true,(100527/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[70, 36, 49, 5, 62, 6, 25],⟨areaIndex (0,1,7),true,(189331/1000000)⟩⟩, .regular ⟨.polynomial 29,[48, 37, 44, 46, 22, 9, 26],⟨areaIndex (2,5,7),true,(2197/12500)⟩⟩,
   .regular ⟨.polynomial 30,[63, 2, 43],⟨areaIndex (0,3,7),true,(286527/1000000)⟩⟩, .regular ⟨.polynomial 31,[64, 34, 8],⟨areaIndex (3,8,9),false,(66307/125000)⟩⟩,
   .regular ⟨.polynomial 32,[53, 6, 45],⟨areaIndex (1,3,8),true,(37881/125000)⟩⟩, .regular ⟨.polynomial 33,[26, 6, 46],⟨areaIndex (2,3,8),true,(305777/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[34, 25, 13],⟨areaIndex (3,5,7),false,(2799/5000)⟩⟩, .regular ⟨.polynomial 35,[48, 26, 43],⟨areaIndex (3,8,9),true,(307831/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(307831/1000000)⟩, ⟨areaIndex (3,5,7),false,(2799/5000)⟩, ⟨areaIndex (2,3,8),true,(305777/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(37881/125000)⟩, ⟨areaIndex (3,8,9),false,(66307/125000)⟩, ⟨areaIndex (0,3,7),true,(286527/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(2197/12500)⟩, ⟨areaIndex (0,1,7),true,(189331/1000000)⟩, ⟨areaIndex (0,7,8),true,(100527/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(13257/125000)⟩, ⟨areaIndex (1,7,8),true,(14631/125000)⟩, ⟨areaIndex (2,5,8),true,(152451/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.support 36 ⟨areaIndex (0,1,3), areaIndex (0,3,9), areaIndex (0,1,9), (105741/100000)⟩ [78, 39] ⟨areaIndex (0,1,9),true,(35477/200000)⟩, .regular ⟨.polynomial 37,[31],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 38,[54],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[46, 60, 8, 10, 78, 33],⟨areaIndex (2,3,7),true,(107623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,9, true⟩,[47, 61, 9, 11, 72, 32],⟨areaIndex (3,7,9),true,(123141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[44, 5, 18, 74, 46, 59],⟨areaIndex (2,3,8),false,(148771/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,5, false⟩,[45, 6, 19, 75, 77, 56],⟨areaIndex (3,5,8),true,(59183/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,5,9, true⟩,[46, 7, 20, 76, 71, 43],⟨areaIndex (5,8,9),false,(363173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[5, 1, 19, 10, 87, 86, 85],⟨areaIndex (0,1,8),true,(194017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[3, 58, 18, 5, 88, 87, 0],⟨areaIndex (0,1,7),true,(218379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[11, 56, 59, 3, 88, 87, 0],⟨areaIndex (0,1,8),true,(43871/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,9, false⟩,[12, 57, 60, 4, 79, 75, 32],⟨areaIndex (0,8,9),true,(201623/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(201623/1000000)⟩, ⟨areaIndex (0,1,8),true,(43871/200000)⟩, ⟨areaIndex (0,1,7),true,(218379/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(194017/1000000)⟩, ⟨areaIndex (5,8,9),false,(363173/1000000)⟩, ⟨areaIndex (3,5,8),true,(59183/500000)⟩,
   ⟨areaIndex (2,3,8),false,(148771/250000)⟩, ⟨areaIndex (3,7,9),true,(123141/1000000)⟩, ⟨areaIndex (2,3,7),true,(107623/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(52731/500000)⟩, ⟨areaIndex (0,1,9),true,(35477/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[13, 58, 61, 5, 67, 18],⟨areaIndex (2,5,8),true,(76229/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[14, 59, 62, 6, 63, 28],⟨areaIndex (5,8,9),true,(28661/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,1, false⟩,[18, 58, 9, 63, 92, 3, 13],⟨areaIndex (0,1,7),true,(277701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[19, 59, 10, 64, 83, 3],⟨areaIndex (0,7,9),true,(168477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[20, 60, 11, 65, 74, 28, 33],⟨areaIndex (1,5,7),true,(258729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[21, 61, 12, 66, 72, 4, 37],⟨areaIndex (2,5,7),true,(111357/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[22, 62, 13, 67, 68, 4],⟨areaIndex (5,7,9),true,(154939/1000000)⟩⟩, .regular ⟨.polynomial 39,[27, 29],⟨areaIndex (0,1,3),true,(28977/40000)⟩⟩,
   .regular ⟨.polynomial 40,[28, 29],⟨areaIndex (0,2,3),true,(713433/1000000)⟩⟩, .regular ⟨.polynomial 41,[29, 65],⟨areaIndex (0,3,9),true,(700377/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[32, 68],⟨areaIndex (1,3,5),true,(358449/500000)⟩⟩, .regular ⟨.polynomial 43,[32, 69],⟨areaIndex (2,3,5),true,(352953/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(352953/500000)⟩, ⟨areaIndex (1,3,5),true,(358449/500000)⟩, ⟨areaIndex (0,3,9),true,(700377/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(713433/1000000)⟩, ⟨areaIndex (0,1,3),true,(28977/40000)⟩, ⟨areaIndex (5,7,9),true,(154939/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(111357/500000)⟩, ⟨areaIndex (1,5,7),true,(258729/1000000)⟩, ⟨areaIndex (0,7,9),true,(168477/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(277701/1000000)⟩, ⟨areaIndex (5,8,9),true,(28661/200000)⟩, ⟨areaIndex (2,5,8),true,(76229/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 0,[67, 13, 93],⟨areaIndex (1,3,8),false,(142031/250000)⟩⟩, .regular ⟨.polynomial 1,[64, 9, 20],⟨areaIndex (0,3,7),false,(495519/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[65, 95, 14],⟨areaIndex (3,8,9),false,(246257/500000)⟩⟩, .regular ⟨.polynomial 3,[63, 22, 8],⟨areaIndex (3,5,7),false,(536027/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[77, 23, 72],⟨areaIndex (3,8,9),true,(309141/1000000)⟩⟩, .regular ⟨.polynomial 5,[108, 83, 8, 88, 69],⟨areaIndex (1,2,3),true,(54033/500000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 84, 8, 0, 71],⟨areaIndex (1,3,9),true,(15907/100000)⟩⟩, .regular ⟨.polynomial 8,[36, 0, 9, 88, 74],⟨areaIndex (3,7,9),true,(125741/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[103, 3, 101, 82, 71],⟨areaIndex (3,5,8),true,(2963/25000)⟩⟩, .regular ⟨.polynomial 10,[0, 14, 83, 79, 5],⟨areaIndex (5,8,9),true,(77333/500000)⟩⟩,
   .regular ⟨.polynomial 45,[1, 78, 5, 80, 26],⟨areaIndex (3,7,8),true,(109513/1000000)⟩⟩, .regular ⟨.polynomial 11,[34, 89, 13, 94, 73],⟨areaIndex (0,2,9),true,(28991/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(28991/250000)⟩, ⟨areaIndex (3,7,8),true,(109513/1000000)⟩, ⟨areaIndex (5,8,9),true,(77333/500000)⟩,
   ⟨areaIndex (3,5,8),true,(2963/25000)⟩, ⟨areaIndex (3,7,9),true,(125741/1000000)⟩, ⟨areaIndex (1,3,9),true,(15907/100000)⟩,
   ⟨areaIndex (1,2,3),true,(54033/500000)⟩, ⟨areaIndex (3,8,9),true,(309141/1000000)⟩, ⟨areaIndex (3,5,7),false,(536027/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(246257/500000)⟩, ⟨areaIndex (0,3,7),false,(495519/1000000)⟩, ⟨areaIndex (1,3,8),false,(142031/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 12,[35, 86, 100, 5, 75],⟨areaIndex (1,5,9),true,(17519/100000)⟩⟩, .regular ⟨.polynomial 14,[15, 81, 25, 5, 10],⟨areaIndex (0,7,9),true,(7349/40000)⟩⟩,
   .regular ⟨.polynomial 15,[97, 88, 1, 92, 76],⟨areaIndex (2,5,9),true,(114831/1000000)⟩⟩, .regular ⟨.polynomial 16,[89, 83, 7, 5, 12],⟨areaIndex (5,7,9),true,(42633/250000)⟩⟩,
   .regular ⟨.polynomial 46,[38, 18, 1, 20, 99, 111, 81],⟨areaIndex (1,5,9),true,(46061/250000)⟩⟩, .regular ⟨.polynomial 47,[23, 110, 87, 20, 50, 112, 15],⟨areaIndex (2,5,8),true,(97801/500000)⟩⟩,
   .regular ⟨.polynomial 19,[88, 20, 86, 113, 2, 111, 16],⟨areaIndex (5,8,9),true,(45227/250000)⟩⟩, .regular ⟨.polynomial 20,[89, 12, 87, 20, 0, 100, 18],⟨areaIndex (5,7,9),true,(173007/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[24, 90, 47, 110, 113, 27, 16],⟨areaIndex (0,1,8),true,(111577/500000)⟩⟩, .regular ⟨.polynomial 22,[114, 1, 16, 111, 23, 91, 17],⟨areaIndex (0,8,9),true,(102583/500000)⟩⟩,
   .regular ⟨.polynomial 23,[26, 3, 15, 111, 45, 13, 85],⟨areaIndex (1,5,8),true,(211997/1000000)⟩⟩, .regular ⟨.polynomial 25,[27, 91, 16, 55, 46, 12, 86],⟨areaIndex (1,7,8),true,(26117/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(26117/200000)⟩, ⟨areaIndex (1,5,8),true,(211997/1000000)⟩, ⟨areaIndex (0,8,9),true,(102583/500000)⟩,
   ⟨areaIndex (0,1,8),true,(111577/500000)⟩, ⟨areaIndex (5,7,9),true,(173007/1000000)⟩, ⟨areaIndex (5,8,9),true,(45227/250000)⟩,
   ⟨areaIndex (2,5,8),true,(97801/500000)⟩, ⟨areaIndex (1,5,9),true,(46061/250000)⟩, ⟨areaIndex (5,7,9),true,(42633/250000)⟩,
   ⟨areaIndex (2,5,9),true,(114831/1000000)⟩, ⟨areaIndex (0,7,9),true,(7349/40000)⟩, ⟨areaIndex (1,5,9),true,(17519/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 26,[27, 92, 102, 56, 12, 13, 87],⟨areaIndex (2,7,8),true,(56151/500000)⟩⟩, .regular ⟨.polynomial 27,[120, 93, 113, 14, 27, 95, 85],⟨areaIndex (0,7,8),true,(51571/500000)⟩⟩,
   .regular ⟨.polynomial 49,[91, 28, 87],⟨areaIndex (0,2,9),false,(86661/125000)⟩⟩, .regular ⟨.polynomial 30,[120, 1, 16],⟨areaIndex (0,3,7),true,(61131/200000)⟩⟩,
   .regular ⟨.polynomial 31,[121, 91, 6],⟨areaIndex (3,8,9),false,(488971/1000000)⟩⟩, .regular ⟨.polynomial 32,[110, 5, 18],⟨areaIndex (1,3,8),true,(166549/500000)⟩⟩,
   .regular ⟨.polynomial 34,[90, 22, 10],⟨areaIndex (3,5,7),false,(515359/1000000)⟩⟩, .regular ⟨.polynomial 35,[20, 23, 99],⟨areaIndex (3,8,9),true,(164127/500000)⟩⟩,
   .support 36 ⟨areaIndex (0,1,3), areaIndex (0,3,9), areaIndex (0,1,9), (105741/100000)⟩ [36, 95] ⟨areaIndex (0,1,9),true,(92581/500000)⟩, .regular ⟨.polynomial 37,[27],⟨areaIndex (1,2,5),true,(54033/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[101, 115, 6, 43, 137, 99],⟨areaIndex (0,2,7),false,(229931/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[102, 116, 7, 44, 133, 1, 56],⟨areaIndex (2,5,7),false,(448999/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(448999/1000000)⟩, ⟨areaIndex (0,2,7),false,(229931/500000)⟩, ⟨areaIndex (1,2,5),true,(54033/500000)⟩,
   ⟨areaIndex (0,1,9),true,(92581/500000)⟩, ⟨areaIndex (3,8,9),true,(164127/500000)⟩, ⟨areaIndex (3,5,7),false,(515359/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(166549/500000)⟩, ⟨areaIndex (3,8,9),false,(488971/1000000)⟩, ⟨areaIndex (0,3,7),true,(61131/200000)⟩,
   ⟨areaIndex (0,2,9),false,(86661/125000)⟩, ⟨areaIndex (0,7,8),true,(51571/500000)⟩, ⟨areaIndex (2,7,8),true,(56151/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,9, true⟩,[103, 117, 8, 45, 38, 29],⟨areaIndex (3,7,9),true,(129197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[104, 7, 130, 16, 25, 120, 115],⟨areaIndex (2,8,9),true,(101687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[101, 6, 16, 131, 101],⟨areaIndex (0,8,9),false,(365883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,3, true⟩,[102, 7, 17, 132, 106, 32],⟨areaIndex (1,3,8),false,(528161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,5, false⟩,[103, 8, 18, 133, 135, 114],⟨areaIndex (3,5,8),true,(120779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,5,9, true⟩,[104, 9, 19, 134, 129, 101],⟨areaIndex (5,8,9),false,(339637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[11, 112, 31, 1, 46, 143, 51],⟨areaIndex (0,1,8),true,(250231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,9, false⟩,[12, 113, 32, 2, 45, 131, 29],⟨areaIndex (0,8,9),true,(223867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,1, false⟩,[15, 112, 7, 33, 48, 1, 11],⟨areaIndex (0,1,7),true,(304919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[16, 113, 8, 34, 47, 1],⟨areaIndex (0,7,9),true,(192359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[17, 114, 9, 35, 47, 23, 29],⟨areaIndex (1,5,7),true,(58577/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[18, 115, 10, 36, 47, 29, 32],⟨areaIndex (2,5,7),true,(15537/62500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(15537/62500)⟩, ⟨areaIndex (1,5,7),true,(58577/200000)⟩, ⟨areaIndex (0,7,9),true,(192359/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(304919/1000000)⟩, ⟨areaIndex (0,8,9),true,(223867/1000000)⟩, ⟨areaIndex (0,1,8),true,(250231/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(339637/1000000)⟩, ⟨areaIndex (3,5,8),true,(120779/1000000)⟩, ⟨areaIndex (1,3,8),false,(528161/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(365883/1000000)⟩, ⟨areaIndex (2,8,9),true,(101687/1000000)⟩, ⟨areaIndex (3,7,9),true,(129197/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[19, 116, 11, 37, 122, 29],⟨areaIndex (5,7,9),true,(35959/200000)⟩⟩, .regular ⟨.polynomial 39,[23, 25],⟨areaIndex (0,1,3),true,(740577/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[24, 25],⟨areaIndex (0,2,3),true,(361147/500000)⟩⟩, .regular ⟨.polynomial 41,[25, 119],⟨areaIndex (0,3,9),true,(43937/62500)⟩⟩,
   .regular ⟨.polynomial 42,[28, 122],⟨areaIndex (1,3,5),true,(146087/200000)⟩⟩, .regular ⟨.polynomial 43,[28, 123],⟨areaIndex (2,3,5),true,(89019/125000)⟩⟩,
   .regular ⟨.polynomial 1,[117, 8, 17],⟨areaIndex (0,3,7),false,(465581/1000000)⟩⟩, .regular ⟨.polynomial 2,[118, 148, 11],⟨areaIndex (3,8,9),false,(47027/100000)⟩⟩,
   .regular ⟨.polynomial 50,[15, 45, 126],⟨areaIndex (3,5,7),true,(80823/250000)⟩⟩, .regular ⟨.polynomial 3,[117, 20, 8],⟨areaIndex (3,5,7),false,(101023/200000)⟩⟩,
   .regular ⟨.polynomial 44,[47, 21, 126],⟨areaIndex (3,8,9),true,(33171/100000)⟩⟩, .regular ⟨.polynomial 44,[3, 48, 127],⟨areaIndex (3,7,9),false,(267757/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(267757/1000000)⟩, ⟨areaIndex (3,8,9),true,(33171/100000)⟩, ⟨areaIndex (3,5,7),false,(101023/200000)⟩,
   ⟨areaIndex (3,5,7),true,(80823/250000)⟩, ⟨areaIndex (3,8,9),false,(47027/100000)⟩, ⟨areaIndex (0,3,7),false,(465581/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(89019/125000)⟩, ⟨areaIndex (1,3,5),true,(146087/200000)⟩, ⟨areaIndex (0,3,9),true,(43937/62500)⟩,
   ⟨areaIndex (0,2,3),true,(361147/500000)⟩, ⟨areaIndex (0,1,3),true,(740577/1000000)⟩, ⟨areaIndex (5,7,9),true,(35959/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 51,[10, 151, 161, 156, 126],⟨areaIndex (0,3,5),true,(93629/1000000)⟩⟩, .regular ⟨.polynomial 52,[162, 9, 28, 0, 128],⟨areaIndex (0,5,9),true,(93943/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[165, 140, 11, 145, 35],⟨areaIndex (1,2,3),true,(54683/500000)⟩⟩, .regular ⟨.polynomial 6,[12, 144, 35, 0, 130],⟨areaIndex (2,3,7),true,(114257/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[14, 142, 12, 1, 129],⟨areaIndex (1,3,9),true,(16207/100000)⟩⟩, .regular ⟨.polynomial 8,[37, 0, 13, 146, 132],⟨areaIndex (3,7,9),true,(26103/200000)⟩⟩,
   .regular ⟨.polynomial 8,[133, 6, 14, 147, 38],⟨areaIndex (1,3,9),false,(557413/1000000)⟩⟩, .regular ⟨.polynomial 53,[31, 7, 3, 18, 10],⟨areaIndex (2,7,9),false,(38541/125000)⟩⟩,
   .regular ⟨.polynomial 54,[161, 49, 157, 9, 29],⟨areaIndex (3,5,8),true,(130297/1000000)⟩⟩, .regular ⟨.polynomial 45,[0, 137, 10, 139, 27],⟨areaIndex (3,7,8),true,(126507/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[37, 148, 18, 153, 3],⟨areaIndex (0,2,9),true,(148181/1000000)⟩⟩, .regular ⟨.polynomial 14,[19, 139, 27, 5, 15],⟨areaIndex (0,7,9),true,(201153/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(201153/1000000)⟩, ⟨areaIndex (0,2,9),true,(148181/1000000)⟩, ⟨areaIndex (3,7,8),true,(126507/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(130297/1000000)⟩, ⟨areaIndex (2,7,9),false,(38541/125000)⟩, ⟨areaIndex (1,3,9),false,(557413/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(26103/200000)⟩, ⟨areaIndex (1,3,9),true,(16207/100000)⟩, ⟨areaIndex (2,3,7),true,(114257/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(54683/500000)⟩, ⟨areaIndex (0,5,9),true,(93943/1000000)⟩, ⟨areaIndex (0,3,5),true,(93629/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 15,[155, 146, 55, 150, 5],⟨areaIndex (2,5,9),true,(4579/31250)⟩⟩, .regular ⟨.polynomial 16,[147, 141, 7, 54, 17],⟨areaIndex (5,7,9),true,(46863/250000)⟩⟩,
   .regular ⟨.polynomial 46,[40, 22, 1, 24, 157, 13, 139],⟨areaIndex (1,5,9),true,(42963/200000)⟩⟩, .regular ⟨.polynomial 47,[27, 168, 145, 24, 50, 14, 20],⟨areaIndex (2,5,8),true,(108259/500000)⟩⟩,
   .regular ⟨.polynomial 19,[146, 24, 144, 15, 2, 169, 21],⟨areaIndex (5,8,9),true,(24571/125000)⟩⟩, .regular ⟨.polynomial 55,[14, 5, 155, 32, 160, 49, 42],⟨areaIndex (1,3,9),true,(85659/500000)⟩⟩,
   .regular ⟨.polynomial 56,[52, 0, 146, 28, 34, 159, 38],⟨areaIndex (0,7,9),true,(203277/1000000)⟩⟩, .regular ⟨.polynomial 20,[149, 1, 147, 26, 2, 160, 39],⟨areaIndex (5,7,9),true,(38679/200000)⟩⟩,
   .regular ⟨.polynomial 48,[30, 150, 50, 170, 173, 33, 22],⟨areaIndex (0,1,8),true,(125803/500000)⟩⟩, .regular ⟨.polynomial 22,[174, 1, 22, 171, 29, 151, 23],⟨areaIndex (0,8,9),true,(3533/15625)⟩⟩,
   .regular ⟨.polynomial 57,[19, 2, 160, 35, 165, 25, 46],⟨areaIndex (1,3,9),true,(174733/1000000)⟩⟩, .regular ⟨.polynomial 23,[33, 6, 0, 172, 50, 14, 146],⟨areaIndex (1,5,8),true,(47247/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(47247/200000)⟩, ⟨areaIndex (1,3,9),true,(174733/1000000)⟩, ⟨areaIndex (0,8,9),true,(3533/15625)⟩,
   ⟨areaIndex (0,1,8),true,(125803/500000)⟩, ⟨areaIndex (5,7,9),true,(38679/200000)⟩, ⟨areaIndex (0,7,9),true,(203277/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(85659/500000)⟩, ⟨areaIndex (5,8,9),true,(24571/125000)⟩, ⟨areaIndex (2,5,8),true,(108259/500000)⟩,
   ⟨areaIndex (1,5,9),true,(42963/200000)⟩, ⟨areaIndex (5,7,9),true,(46863/250000)⟩, ⟨areaIndex (2,5,9),true,(4579/31250)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 25,[34, 152, 1, 58, 51, 14, 147],⟨areaIndex (1,7,8),true,(140153/1000000)⟩⟩, .regular ⟨.polynomial 27,[24, 153, 23, 15, 33, 155, 145],⟨areaIndex (0,7,8),true,(66/625)⟩⟩,
   .regular ⟨.polynomial 58,[35, 154, 22, 4, 58, 48, 30],⟨areaIndex (0,2,7),true,(65967/250000)⟩⟩, .regular ⟨.polynomial 30,[180, 1, 17],⟨areaIndex (0,3,7),true,(325107/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[0, 151, 22],⟨areaIndex (0,7,9),false,(66303/200000)⟩⟩, .regular ⟨.polynomial 31,[182, 152, 7],⟨areaIndex (3,8,9),false,(18721/40000)⟩⟩,
   .regular ⟨.polynomial 32,[171, 5, 20],⟨areaIndex (1,3,8),true,(17983/50000)⟩⟩, .regular ⟨.polynomial 60,[55, 23, 11],⟨areaIndex (2,5,9),false,(140983/250000)⟩⟩,
   .regular ⟨.polynomial 61,[23, 22, 162],⟨areaIndex (3,5,7),true,(87451/250000)⟩⟩, .regular ⟨.polynomial 34,[153, 27, 13],⟨areaIndex (3,5,7),false,(490197/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[24, 28, 162],⟨areaIndex (3,8,9),true,(175011/500000)⟩⟩, .support 62 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [50, 6] ⟨areaIndex (0,1,9),true,(103053/500000)⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(103053/500000)⟩, ⟨areaIndex (3,8,9),true,(175011/500000)⟩, ⟨areaIndex (3,5,7),false,(490197/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(87451/250000)⟩, ⟨areaIndex (2,5,9),false,(140983/250000)⟩, ⟨areaIndex (1,3,8),true,(17983/50000)⟩,
   ⟨areaIndex (3,8,9),false,(18721/40000)⟩, ⟨areaIndex (0,7,9),false,(66303/200000)⟩, ⟨areaIndex (0,3,7),true,(325107/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(65967/250000)⟩, ⟨areaIndex (0,7,8),true,(66/625)⟩, ⟨areaIndex (1,7,8),true,(140153/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.support 63 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [5, 6] ⟨areaIndex (1,8,9),true,(97557/500000)⟩, .regular ⟨.polynomial 37,[34],⟨areaIndex (1,2,5),true,(54683/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[165, 179, 10, 53, 201, 163],⟨areaIndex (0,2,7),false,(437939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[166, 180, 11, 54, 48, 36],⟨areaIndex (2,3,7),true,(58337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[167, 181, 12, 55, 198, 2, 121],⟨areaIndex (2,5,7),false,(213047/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[168, 182, 13, 56, 30, 184, 179],⟨areaIndex (2,7,9),true,(24707/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,9, true⟩,[169, 183, 14, 57, 50, 19],⟨areaIndex (3,7,9),true,(138771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[170, 12, 196, 22, 170],⟨areaIndex (0,1,8),false,(427819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,9, true⟩,[167, 1, 25, 16, 167],⟨areaIndex (0,7,9),false,(323259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[168, 10, 23, 198, 168],⟨areaIndex (0,8,9),false,(68823/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,3, true⟩,[169, 11, 24, 199, 173, 23],⟨areaIndex (1,3,8),false,(502881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[170, 12, 25, 200, 172, 185],⟨areaIndex (2,3,8),false,(261877/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(261877/500000)⟩, ⟨areaIndex (1,3,8),false,(502881/1000000)⟩, ⟨areaIndex (0,8,9),false,(68823/200000)⟩,
   ⟨areaIndex (0,7,9),false,(323259/1000000)⟩, ⟨areaIndex (0,1,8),false,(427819/1000000)⟩, ⟨areaIndex (3,7,9),true,(138771/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(24707/250000)⟩, ⟨areaIndex (2,5,7),false,(213047/500000)⟩, ⟨areaIndex (2,3,7),true,(58337/500000)⟩,
   ⟨areaIndex (0,2,7),false,(437939/1000000)⟩, ⟨areaIndex (1,2,5),true,(54683/500000)⟩, ⟨areaIndex (1,8,9),true,(97557/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,5,9, true⟩,[171, 13, 26, 201, 46, 168],⟨areaIndex (5,8,9),false,(78533/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[15, 179, 39, 40, 59, 210, 64],⟨areaIndex (0,1,8),true,(272187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[16, 180, 40, 41, 59, 208, 23],⟨areaIndex (0,2,8),true,(257807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,9, false⟩,[17, 181, 41, 42, 59, 49, 32],⟨areaIndex (0,8,9),true,(238553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,1, false⟩,[22, 180, 9, 42, 62, 2, 16],⟨areaIndex (0,1,7),true,(165951/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[23, 181, 10, 43, 62, 2, 42],⟨areaIndex (0,2,7),true,(58953/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[24, 182, 11, 44, 62, 2],⟨areaIndex (0,7,9),true,(210421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[25, 183, 12, 45, 62, 31, 40],⟨areaIndex (1,5,7),true,(323623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,3, true⟩,[26, 184, 13, 46, 8, 194],⟨areaIndex (2,3,7),false,(63243/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[27, 185, 14, 47, 63, 41, 44],⟨areaIndex (2,5,7),true,(279673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[28, 186, 15, 48, 192, 41],⟨areaIndex (5,7,9),true,(39237/200000)⟩⟩, .regular ⟨.polynomial 39,[33, 34],⟨areaIndex (0,1,3),true,(752603/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(752603/1000000)⟩, ⟨areaIndex (5,7,9),true,(39237/200000)⟩, ⟨areaIndex (2,5,7),true,(279673/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(63243/250000)⟩, ⟨areaIndex (1,5,7),true,(323623/1000000)⟩, ⟨areaIndex (0,7,9),true,(210421/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(58953/200000)⟩, ⟨areaIndex (0,1,7),true,(165951/500000)⟩, ⟨areaIndex (0,8,9),true,(238553/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(257807/1000000)⟩, ⟨areaIndex (0,1,8),true,(272187/1000000)⟩, ⟨areaIndex (5,8,9),false,(78533/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 41,[34, 188],⟨areaIndex (0,3,9),true,(14109/20000)⟩⟩, .regular ⟨.polynomial 64,[7, 33, 21],⟨areaIndex (0,2,3),true,(368273/500000)⟩⟩,
   .regular ⟨.polynomial 1,[185, 7, 19],⟨areaIndex (0,3,7),false,(87589/200000)⟩⟩, .regular ⟨.polynomial 2,[186, 216, 11],⟨areaIndex (3,8,9),false,(14237/31250)⟩⟩,
   .regular ⟨.polynomial 65,[205, 8, 31],⟨areaIndex (1,3,5),true,(766427/1000000)⟩⟩, .regular ⟨.polynomial 66,[25, 7, 32],⟨areaIndex (2,3,5),true,(746151/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[186, 23, 7],⟨areaIndex (3,5,7),false,(479151/1000000)⟩⟩, .regular ⟨.polynomial 44,[57, 24, 195],⟨areaIndex (3,8,9),true,(179139/500000)⟩⟩,
   .regular ⟨.polynomial 44,[4, 25, 196],⟨areaIndex (3,7,8),false,(223813/1000000)⟩⟩, .regular ⟨.polynomial 44,[5, 59, 197],⟨areaIndex (3,7,9),false,(236077/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[10, 221, 231, 226, 196],⟨areaIndex (0,3,5),true,(94967/1000000)⟩⟩, .regular ⟨.polynomial 52,[232, 10, 35, 0, 198],⟨areaIndex (0,5,9),true,(96743/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(96743/1000000)⟩, ⟨areaIndex (0,3,5),true,(94967/1000000)⟩, ⟨areaIndex (3,7,9),false,(236077/1000000)⟩,
   ⟨areaIndex (3,7,8),false,(223813/1000000)⟩, ⟨areaIndex (3,8,9),true,(179139/500000)⟩, ⟨areaIndex (3,5,7),false,(479151/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(746151/1000000)⟩, ⟨areaIndex (1,3,5),true,(766427/1000000)⟩, ⟨areaIndex (3,8,9),false,(14237/31250)⟩,
   ⟨areaIndex (0,3,7),false,(87589/200000)⟩, ⟨areaIndex (0,2,3),true,(368273/500000)⟩, ⟨areaIndex (0,3,9),true,(14109/20000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 67,[233, 46, 19, 221, 28],⟨areaIndex (0,5,7),true,(1486/15625)⟩⟩, .regular ⟨.polynomial 68,[35, 211, 216, 7, 41],⟨areaIndex (1,2,3),true,(70543/500000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 215, 46, 0, 201],⟨areaIndex (2,3,7),true,(129891/1000000)⟩⟩, .regular ⟨.polynomial 7,[15, 213, 14, 1, 200],⟨areaIndex (1,3,9),true,(94247/500000)⟩⟩,
   .regular ⟨.polynomial 8,[48, 0, 15, 217, 203],⟨areaIndex (3,7,9),true,(9007/62500)⟩⟩, .regular ⟨.polynomial 8,[204, 7, 16, 218, 49],⟨areaIndex (1,3,9),false,(10939/25000)⟩⟩,
   .regular ⟨.polynomial 54,[231, 61, 227, 10, 32],⟨areaIndex (3,5,8),true,(149951/1000000)⟩⟩, .regular ⟨.polynomial 45,[0, 207, 11, 209, 30],⟨areaIndex (3,7,8),true,(150463/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[1, 208, 12, 210, 11],⟨areaIndex (5,8,9),true,(105591/500000)⟩⟩, .regular ⟨.polynomial 11,[45, 219, 20, 224, 3],⟨areaIndex (0,2,9),true,(12109/62500)⟩⟩,
   .regular ⟨.polynomial 69,[0, 210, 30, 40, 37],⟨areaIndex (2,8,9),true,(12867/100000)⟩⟩, .regular ⟨.polynomial 14,[22, 211, 31, 6, 19],⟨areaIndex (0,7,9),true,(109733/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(109733/500000)⟩, ⟨areaIndex (2,8,9),true,(12867/100000)⟩, ⟨areaIndex (0,2,9),true,(12109/62500)⟩,
   ⟨areaIndex (5,8,9),true,(105591/500000)⟩, ⟨areaIndex (3,7,8),true,(150463/1000000)⟩, ⟨areaIndex (3,5,8),true,(149951/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(10939/25000)⟩, ⟨areaIndex (3,7,9),true,(9007/62500)⟩, ⟨areaIndex (1,3,9),true,(94247/500000)⟩,
   ⟨areaIndex (2,3,7),true,(129891/1000000)⟩, ⟨areaIndex (1,2,3),true,(70543/500000)⟩, ⟨areaIndex (0,5,7),true,(1486/15625)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 16,[218, 212, 7, 3, 20],⟨areaIndex (5,7,9),true,(20847/100000)⟩⟩, .regular ⟨.polynomial 70,[29, 238, 215, 25, 60, 14, 22],⟨areaIndex (1,5,8),true,(129467/500000)⟩⟩,
   .regular ⟨.polynomial 19,[216, 25, 214, 15, 1, 239, 23],⟨areaIndex (5,8,9),true,(107121/500000)⟩⟩, .regular ⟨.polynomial 55,[13, 3, 225, 34, 230, 59, 48],⟨areaIndex (1,3,9),true,(13139/62500)⟩⟩,
   .regular ⟨.polynomial 20,[218, 0, 216, 23, 1, 229, 41],⟨areaIndex (5,7,9),true,(220237/1000000)⟩⟩, .regular ⟨.polynomial 71,[227, 250, 28, 51, 7, 24, 214],⟨areaIndex (1,5,9),true,(130257/500000)⟩⟩,
   .regular ⟨.polynomial 72,[10, 0, 218, 25, 13, 4, 26],⟨areaIndex (1,5,7),true,(162199/500000)⟩⟩, .regular ⟨.polynomial 73,[254, 14, 234, 63, 9, 232, 34],⟨areaIndex (0,1,9),true,(60931/250000)⟩⟩,
   .regular ⟨.polynomial 48,[32, 222, 61, 19, 245, 1, 25],⟨areaIndex (0,1,8),true,(11217/40000)⟩⟩, .regular ⟨.polynomial 74,[33, 4, 5, 20, 1, 60, 216],⟨areaIndex (1,5,7),true,(68857/200000)⟩⟩,
   .regular ⟨.polynomial 22,[247, 5, 26, 21, 33, 224, 27],⟨areaIndex (0,8,9),true,(125391/500000)⟩⟩, .regular ⟨.polynomial 57,[21, 6, 233, 1, 238, 62, 54],⟨areaIndex (1,3,9),true,(7013/31250)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(7013/31250)⟩, ⟨areaIndex (0,8,9),true,(125391/500000)⟩, ⟨areaIndex (1,5,7),true,(68857/200000)⟩,
   ⟨areaIndex (0,1,8),true,(11217/40000)⟩, ⟨areaIndex (0,1,9),true,(60931/250000)⟩, ⟨areaIndex (1,5,7),true,(162199/500000)⟩,
   ⟨areaIndex (1,5,9),true,(130257/500000)⟩, ⟨areaIndex (5,7,9),true,(220237/1000000)⟩, ⟨areaIndex (1,3,9),true,(13139/62500)⟩,
   ⟨areaIndex (5,8,9),true,(107121/500000)⟩, ⟨areaIndex (1,5,8),true,(129467/500000)⟩, ⟨areaIndex (5,7,9),true,(20847/100000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 25,[36, 224, 0, 70, 4, 16, 219],⟨areaIndex (1,7,8),true,(33123/200000)⟩⟩, .regular ⟨.polynomial 27,[26, 225, 25, 17, 36, 227, 217],⟨areaIndex (0,7,8),true,(27329/250000)⟩⟩,
   .regular ⟨.polynomial 28,[38, 226, 239, 3, 70, 61, 34],⟨areaIndex (0,1,7),true,(172029/500000)⟩⟩, .regular ⟨.polynomial 58,[37, 227, 24, 4, 71, 16, 35],⟨areaIndex (0,2,7),true,(313673/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[34, 228, 67, 17, 25, 13, 36],⟨areaIndex (2,5,7),true,(312191/1000000)⟩⟩, .regular ⟨.polynomial 75,[1, 73, 26],⟨areaIndex (0,2,3),true,(768671/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[255, 4, 22],⟨areaIndex (0,3,7),true,(352779/1000000)⟩⟩, .regular ⟨.polynomial 31,[256, 226, 8],⟨areaIndex (3,8,9),false,(88671/200000)⟩⟩,
   .regular ⟨.polynomial 32,[245, 7, 24],⟨areaIndex (1,3,8),true,(204539/500000)⟩⟩, .regular ⟨.polynomial 61,[26, 25, 235],⟨areaIndex (3,5,7),true,(196707/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[233, 247, 3, 7, 4, 32],⟨areaIndex (2,3,7),true,(137719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[234, 2, 260, 14, 25, 250, 245],⟨areaIndex (2,8,9),true,(69903/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(69903/500000)⟩, ⟨areaIndex (2,3,7),true,(137719/1000000)⟩, ⟨areaIndex (3,5,7),true,(196707/500000)⟩,
   ⟨areaIndex (1,3,8),true,(204539/500000)⟩, ⟨areaIndex (3,8,9),false,(88671/200000)⟩, ⟨areaIndex (0,3,7),true,(352779/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(768671/1000000)⟩, ⟨areaIndex (2,5,7),true,(312191/1000000)⟩, ⟨areaIndex (0,2,7),true,(313673/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(172029/500000)⟩, ⟨areaIndex (0,7,8),true,(27329/250000)⟩, ⟨areaIndex (1,7,8),true,(33123/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,8,9, true⟩,[189, 2, 7, 1, 0, 4, 21],⟨areaIndex (7,8,9),false,(45279/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(45279/500000)⟩] ++ state18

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
  exact false_of_endpoints (l := 237) (u := 0)
    (index := areaIndex (7,8,9)) (low := (93/1000))
    (high := (45279/500000)) hb20
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmmpStage0
