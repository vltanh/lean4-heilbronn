module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmmmmpStage0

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,8) true, Bracket.fact (3,5,8) true,
   Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,9),false,(230839248817/500000000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(20131564659/200000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (230839248817/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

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

def relation6 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,5,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨7,0,2,3,4⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,0,1,3,5⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,0,3,5,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨9,0,3,7,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,3,5,7,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 3 5 7 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 5 7 0 3 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 5 8 0 2 3 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 8 0 2 3 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 8 0 3 5 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 8 9 0 2 3 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 8 9 2 3 5 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,3,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,3,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,8,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,3,4,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,3,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (2,4,5,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (3,5,7,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (3,5,7,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (3,7,8,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def terms31 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,3,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,1,3) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,2,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (3,5,7) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (3,8,9) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (4,5,7) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨3,2,5,7,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨8,3,5,7,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 0 3 2 5 7 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def terms48 : SignedPoly := [((1),[(1,2,5),(1,2,9)]), ((-3171961/1000000),[(1,2,5)]), ((-3171961/1000000),[(1,5,9)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 5) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((833/1000) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := box_seed hbox hs (1,3,5) true true
          [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((161/250) : ℝ)^2 ≤ sarea (W 3) (W 5) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (833/1000))
        (w := (161/250)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation49 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨5,0,1,3,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 0 3 1 2 5 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (2,4,5) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 4 8 2 3 5 9

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,3,5,8)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (0,5,8,9)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (4,5,8,9)

def clause58 : Clause := [(relation58.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   clause48_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 43, 26],⟨areaIndex (0,2,7),false,(527343/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 35, 15],⟨areaIndex (0,3,7),false,(601137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 44, 35],⟨areaIndex (3,8,9),false,(601137/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 17, 11],⟨areaIndex (3,5,7),false,(628107/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[55, 45, 54, 50, 10],⟨areaIndex (0,1,9),true,(12577/125000)⟩⟩, .regular ⟨.polynomial 5,[56, 30, 53, 36, 9],⟨areaIndex (0,2,9),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 31, 47, 32, 12],⟨areaIndex (3,7,9),true,(12577/125000)⟩⟩, .regular ⟨.polynomial 7,[51, 20, 49, 23, 12],⟨areaIndex (3,5,8),true,(114959/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 16, 24, 17, 4],⟨areaIndex (5,8,9),true,(119777/1000000)⟩⟩, .regular ⟨.polynomial 9,[52, 33, 48, 35, 8],⟨areaIndex (3,4,7),true,(49203/500000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 26, 46, 38, 15],⟨areaIndex (1,5,9),true,(60837/500000)⟩⟩, .regular ⟨.polynomial 11,[52, 2, 47, 24, 11],⟨areaIndex (0,8,9),true,(133977/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(133977/1000000)⟩, ⟨areaIndex (1,5,9),true,(60837/500000)⟩, ⟨areaIndex (3,4,7),true,(49203/500000)⟩,
   ⟨areaIndex (5,8,9),true,(119777/1000000)⟩, ⟨areaIndex (3,5,8),true,(114959/1000000)⟩, ⟨areaIndex (3,7,9),true,(12577/125000)⟩,
   ⟨areaIndex (0,2,9),true,(52731/500000)⟩, ⟨areaIndex (0,1,9),true,(12577/125000)⟩, ⟨areaIndex (3,5,7),false,(628107/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(601137/1000000)⟩, ⟨areaIndex (0,3,7),false,(601137/1000000)⟩, ⟨areaIndex (0,2,7),false,(527343/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[53, 19, 0, 5, 9],⟨areaIndex (0,7,9),true,(129791/1000000)⟩⟩, .regular ⟨.polynomial 13,[44, 29, 2, 38, 14],⟨areaIndex (2,5,9),true,(107761/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[30, 21, 7, 5, 11],⟨areaIndex (5,7,9),true,(63707/500000)⟩⟩, .regular ⟨.polynomial 15,[24, 56, 22, 59, 0, 57, 13],⟨areaIndex (5,8,9),true,(70733/500000)⟩⟩,
   .regular ⟨.polynomial 16,[58, 1, 29, 54, 57, 25, 12],⟨areaIndex (0,8,9),true,(162931/1000000)⟩⟩, .regular ⟨.polynomial 17,[65, 1, 42, 54, 11, 9, 22],⟨areaIndex (2,5,8),true,(151117/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[66, 25, 43, 53, 12, 33, 23],⟨areaIndex (2,7,8),true,(26361/250000)⟩⟩, .regular ⟨.polynomial 19,[63, 26, 55, 34, 60, 28, 19],⟨areaIndex (0,7,8),true,(100527/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[68, 27, 46, 3, 63, 40, 17],⟨areaIndex (0,2,7),true,(21967/125000)⟩⟩, .regular ⟨.polynomial 21,[48, 28, 38, 41, 47, 5, 18],⟨areaIndex (2,5,7),true,(34483/200000)⟩⟩,
   .regular ⟨.polynomial 22,[64, 2, 37],⟨areaIndex (0,3,7),true,(286527/1000000)⟩⟩, .regular ⟨.polynomial 23,[28, 10, 16],⟨areaIndex (0,3,7),false,(55673/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(55673/100000)⟩, ⟨areaIndex (0,3,7),true,(286527/1000000)⟩, ⟨areaIndex (2,5,7),true,(34483/200000)⟩,
   ⟨areaIndex (0,2,7),true,(21967/125000)⟩, ⟨areaIndex (0,7,8),true,(100527/1000000)⟩, ⟨areaIndex (2,7,8),true,(26361/250000)⟩,
   ⟨areaIndex (2,5,8),true,(151117/1000000)⟩, ⟨areaIndex (0,8,9),true,(162931/1000000)⟩, ⟨areaIndex (5,8,9),true,(70733/500000)⟩,
   ⟨areaIndex (5,7,9),true,(63707/500000)⟩, ⟨areaIndex (2,5,9),true,(107761/1000000)⟩, ⟨areaIndex (0,7,9),true,(129791/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[66, 29, 7],⟨areaIndex (3,8,9),false,(265603/500000)⟩⟩, .regular ⟨.polynomial 25,[51, 49, 15],⟨areaIndex (2,3,4),true,(142203/500000)⟩⟩,
   .regular ⟨.polynomial 26,[52, 7, 41],⟨areaIndex (2,3,8),true,(72861/250000)⟩⟩, .regular ⟨.polynomial 27,[50, 9, 38],⟨areaIndex (2,4,5),true,(337117/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[20, 43, 37],⟨areaIndex (3,5,7),true,(300959/1000000)⟩⟩, .regular ⟨.polynomial 29,[29, 22, 14],⟨areaIndex (3,5,7),false,(586077/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[45, 23, 37],⟨areaIndex (3,8,9),true,(35827/125000)⟩⟩, .regular ⟨.polynomial 31,[63],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 32,[51],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 32,[60],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 33,[8],⟨areaIndex (2,4,5),false,(357797/500000)⟩⟩, .regular ⟨.polynomial 33,[7],⟨areaIndex (2,3,4),false,(662883/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(662883/1000000)⟩, ⟨areaIndex (2,4,5),false,(357797/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(35827/125000)⟩,
   ⟨areaIndex (3,5,7),false,(586077/1000000)⟩, ⟨areaIndex (3,5,7),true,(300959/1000000)⟩, ⟨areaIndex (2,4,5),true,(337117/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(72861/250000)⟩, ⟨areaIndex (2,3,4),true,(142203/500000)⟩, ⟨areaIndex (3,8,9),false,(265603/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[42, 62, 13, 15, 81, 10],⟨areaIndex (3,4,7),true,(101019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[13, 52, 17, 79, 77, 56, 49],⟨areaIndex (4,5,8),true,(12407/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[43, 7, 21, 80, 44, 63],⟨areaIndex (2,3,8),false,(595941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,5, false⟩,[44, 8, 22, 81, 83, 55],⟨areaIndex (3,5,8),true,(115859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,5,9, true⟩,[45, 9, 23, 82, 76, 40],⟨areaIndex (5,8,9),false,(387621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[5, 4, 65, 67, 6, 7],⟨areaIndex (4,5,7),false,(111547/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[9, 13, 20, 68, 9],⟨areaIndex (2,5,7),false,(513041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[10, 14, 21, 69, 68, 59],⟨areaIndex (3,7,9),true,(51009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[11, 4, 26, 17, 95, 94, 93],⟨areaIndex (0,1,8),true,(123989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[6, 60, 26, 71, 96, 95, 0],⟨areaIndex (0,1,7),true,(65373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[16, 55, 61, 6, 96, 95, 0],⟨areaIndex (0,1,8),true,(16247/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[17, 56, 62, 7, 95, 94, 26],⟨areaIndex (0,2,8),true,(204723/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(204723/1000000)⟩, ⟨areaIndex (0,1,8),true,(16247/125000)⟩, ⟨areaIndex (0,1,7),true,(65373/500000)⟩,
   ⟨areaIndex (0,1,8),true,(123989/1000000)⟩, ⟨areaIndex (3,7,9),true,(51009/500000)⟩, ⟨areaIndex (2,5,7),false,(513041/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(111547/200000)⟩, ⟨areaIndex (5,8,9),false,(387621/1000000)⟩, ⟨areaIndex (3,5,8),true,(115859/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(595941/1000000)⟩, ⟨areaIndex (4,5,8),true,(12407/100000)⟩, ⟨areaIndex (3,4,7),true,(101019/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,9, false⟩,[18, 57, 63, 8, 89, 84, 35],⟨areaIndex (0,8,9),true,(195641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[49, 34, 5, 20, 81, 17, 80],⟨areaIndex (1,2,7),true,(72709/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[25, 57, 6, 65, 98, 2, 44],⟨areaIndex (0,2,7),true,(113781/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[26, 58, 7, 66, 92, 2],⟨areaIndex (0,7,9),true,(159073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[27, 59, 8, 67, 79, 34, 38],⟨areaIndex (2,5,7),true,(109361/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[28, 60, 9, 68, 69, 37],⟨areaIndex (5,7,9),true,(148669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[12, 63, 64, 16, 76, 40, 75],⟨areaIndex (2,8,9),true,(95461/1000000)⟩⟩, .regular ⟨.polynomial 34,[35, 36],⟨areaIndex (0,2,3),true,(712821/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[36, 63],⟨areaIndex (0,3,9),true,(700377/1000000)⟩⟩, .regular ⟨.polynomial 36,[38, 66],⟨areaIndex (2,3,5),true,(352647/500000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 100, 87],⟨areaIndex (0,1,3),true,(39497/125000)⟩⟩, .regular ⟨.polynomial 1,[64, 7, 15],⟨areaIndex (0,3,7),false,(263023/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(263023/500000)⟩, ⟨areaIndex (0,1,3),true,(39497/125000)⟩, ⟨areaIndex (2,3,5),true,(352647/500000)⟩,
   ⟨areaIndex (0,3,9),true,(700377/1000000)⟩, ⟨areaIndex (0,2,3),true,(712821/1000000)⟩, ⟨areaIndex (2,8,9),true,(95461/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(148669/1000000)⟩, ⟨areaIndex (2,5,7),true,(109361/500000)⟩, ⟨areaIndex (0,7,9),true,(159073/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(113781/500000)⟩, ⟨areaIndex (1,2,7),true,(72709/500000)⟩, ⟨areaIndex (0,8,9),true,(195641/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 2,[65, 102, 11],⟨areaIndex (3,8,9),false,(7789/15625)⟩⟩, .regular ⟨.polynomial 38,[11, 91, 87],⟨areaIndex (1,2,3),true,(165709/500000)⟩⟩,
   .regular ⟨.polynomial 39,[22, 77, 71],⟨areaIndex (3,5,7),true,(301859/1000000)⟩⟩, .regular ⟨.polynomial 3,[63, 19, 9],⟨areaIndex (3,5,7),false,(28171/50000)⟩⟩,
   .regular ⟨.polynomial 40,[79, 20, 71],⟨areaIndex (3,8,9),true,(144009/500000)⟩⟩, .regular ⟨.polynomial 41,[27, 75, 74],⟨areaIndex (4,5,7),true,(31007/100000)⟩⟩,
   .regular ⟨.polynomial 5,[117, 91, 10, 97, 70],⟨areaIndex (0,2,9),true,(6749/62500)⟩⟩, .regular ⟨.polynomial 42,[35, 92, 98, 9, 71],⟨areaIndex (2,5,9),true,(131901/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[112, 3, 110, 84, 73],⟨areaIndex (3,5,8),true,(4641/40000)⟩⟩, .regular ⟨.polynomial 43,[95, 85, 94, 6, 36],⟨areaIndex (3,7,9),true,(102111/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[117, 89, 110, 12, 35],⟨areaIndex (0,3,5),true,(103747/1000000)⟩⟩, .regular ⟨.polynomial 8,[2, 17, 87, 80, 7],⟨areaIndex (5,8,9),true,(145169/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(145169/1000000)⟩, ⟨areaIndex (0,3,5),true,(103747/1000000)⟩, ⟨areaIndex (3,7,9),true,(102111/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(4641/40000)⟩, ⟨areaIndex (2,5,9),true,(131901/1000000)⟩, ⟨areaIndex (0,2,9),true,(6749/62500)⟩,
   ⟨areaIndex (4,5,7),true,(31007/100000)⟩, ⟨areaIndex (3,8,9),true,(144009/500000)⟩, ⟨areaIndex (3,5,7),false,(28171/50000)⟩,
   ⟨areaIndex (3,5,7),true,(301859/1000000)⟩, ⟨areaIndex (1,2,3),true,(165709/500000)⟩, ⟨areaIndex (3,8,9),false,(7789/15625)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[98, 6, 96, 9, 29],⟨areaIndex (3,4,7),true,(4437/40000)⟩⟩, .regular ⟨.polynomial 46,[4, 80, 8, 82, 32],⟨areaIndex (3,7,8),true,(4847/50000)⟩⟩,
   .regular ⟨.polynomial 12,[17, 81, 25, 4, 13],⟨areaIndex (0,7,9),true,(170737/1000000)⟩⟩, .regular ⟨.polynomial 14,[91, 82, 5, 3, 14],⟨areaIndex (5,7,9),true,(159209/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[23, 118, 85, 20, 57, 5, 16],⟨areaIndex (2,5,8),true,(185483/1000000)⟩⟩, .regular ⟨.polynomial 15,[86, 20, 84, 6, 1, 119, 17],⟨areaIndex (5,8,9),true,(42577/250000)⟩⟩,
   .regular ⟨.polynomial 18,[22, 85, 103, 58, 11, 4, 83],⟨areaIndex (2,7,8),true,(21879/200000)⟩⟩, .regular ⟨.polynomial 19,[8, 86, 115, 5, 22, 88, 79],⟨areaIndex (0,7,8),true,(102933/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[22, 87, 17, 25, 106, 2, 19],⟨areaIndex (2,5,7),true,(110579/500000)⟩⟩, .regular ⟨.polynomial 22,[123, 1, 7],⟨areaIndex (0,3,7),true,(292873/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[87, 7, 12],⟨areaIndex (0,3,7),false,(514289/1000000)⟩⟩, .regular ⟨.polynomial 25,[109, 107, 10],⟨areaIndex (2,3,4),true,(11877/40000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(11877/40000)⟩, ⟨areaIndex (0,3,7),false,(514289/1000000)⟩, ⟨areaIndex (0,3,7),true,(292873/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(110579/500000)⟩, ⟨areaIndex (0,7,8),true,(102933/1000000)⟩, ⟨areaIndex (2,7,8),true,(21879/200000)⟩,
   ⟨areaIndex (5,8,9),true,(42577/250000)⟩, ⟨areaIndex (2,5,8),true,(185483/1000000)⟩, ⟨areaIndex (5,7,9),true,(159209/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(170737/1000000)⟩, ⟨areaIndex (3,7,8),true,(4847/50000)⟩, ⟨areaIndex (3,4,7),true,(4437/40000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 28,[15, 10, 93],⟨areaIndex (3,5,7),true,(61193/200000)⟩⟩, .regular ⟨.polynomial 29,[85, 15, 9],⟨areaIndex (3,5,7),false,(552787/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 16, 93],⟨areaIndex (3,8,9),true,(292051/1000000)⟩⟩, .regular ⟨.polynomial 31,[25],⟨areaIndex (1,2,5),true,(165709/500000)⟩⟩,
   .regular ⟨.polynomial 33,[4],⟨areaIndex (2,4,5),false,(28123/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[95, 115, 7, 38, 32, 114],⟨areaIndex (3,7,9),true,(10271/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[7, 16, 10, 132, 130, 109, 24],⟨areaIndex (4,5,8),true,(132253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,5, false⟩,[96, 4, 42, 133, 20, 107],⟨areaIndex (3,5,8),true,(120489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,5,9, true⟩,[97, 5, 43, 134, 128, 92],⟨areaIndex (5,8,9),false,(190679/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[60, 8, 12, 119, 144, 34, 142],⟨areaIndex (0,1,7),true,(147369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[61, 9, 13, 120, 61],⟨areaIndex (2,5,7),false,(101607/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[9, 104, 21, 3, 36, 144, 1],⟨areaIndex (0,1,8),true,(142363/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(142363/1000000)⟩, ⟨areaIndex (2,5,7),false,(101607/200000)⟩, ⟨areaIndex (0,1,7),true,(147369/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(190679/500000)⟩, ⟨areaIndex (3,5,8),true,(120489/1000000)⟩, ⟨areaIndex (4,5,8),true,(132253/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(10271/100000)⟩, ⟨areaIndex (2,4,5),false,(28123/40000)⟩, ⟨areaIndex (1,2,5),true,(165709/500000)⟩,
   ⟨areaIndex (3,8,9),true,(292051/1000000)⟩, ⟨areaIndex (3,5,7),false,(552787/1000000)⟩, ⟨areaIndex (3,5,7),true,(61193/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[10, 105, 22, 4, 40, 143, 45],⟨areaIndex (0,2,8),true,(226607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,9, false⟩,[11, 106, 23, 5, 40, 133, 22],⟨areaIndex (0,8,9),true,(6629/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[98, 22, 8, 13, 36, 10, 129],⟨areaIndex (1,2,7),true,(33941/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[38, 106, 9, 25, 43, 2, 32],⟨areaIndex (0,2,7),true,(15329/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[39, 107, 10, 26, 43, 2],⟨areaIndex (0,7,9),true,(174369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[40, 108, 11, 27, 43, 24, 33],⟨areaIndex (2,5,7),true,(249913/1000000)⟩⟩,
   .support 48 ⟨areaIndex (1,2,5), areaIndex (1,2,9), areaIndex (1,5,9), (3171961/1000000)⟩ [14, 105] ⟨areaIndex (1,5,9),true,(14159/50000)⟩, .regular ⟨.polynomial 34,[23, 24],⟨areaIndex (0,2,3),true,(359589/500000)⟩⟩,
   .regular ⟨.polynomial 35,[24, 111],⟨areaIndex (0,3,9),true,(702783/1000000)⟩⟩, .regular ⟨.polynomial 36,[26, 114],⟨areaIndex (2,3,5),true,(141849/200000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 148, 135],⟨areaIndex (0,1,3),true,(328363/1000000)⟩⟩, .regular ⟨.polynomial 1,[112, 6, 17],⟨areaIndex (0,3,7),false,(255029/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(255029/500000)⟩, ⟨areaIndex (0,1,3),true,(328363/1000000)⟩, ⟨areaIndex (2,3,5),true,(141849/200000)⟩,
   ⟨areaIndex (0,3,9),true,(702783/1000000)⟩, ⟨areaIndex (0,2,3),true,(359589/500000)⟩, ⟨areaIndex (1,5,9),true,(14159/50000)⟩,
   ⟨areaIndex (2,5,7),true,(249913/1000000)⟩, ⟨areaIndex (0,7,9),true,(174369/1000000)⟩, ⟨areaIndex (0,2,7),true,(15329/62500)⟩,
   ⟨areaIndex (1,2,7),true,(33941/200000)⟩, ⟨areaIndex (0,8,9),true,(6629/31250)⟩, ⟨areaIndex (0,2,8),true,(226607/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 2,[113, 150, 10],⟨areaIndex (3,8,9),false,(482009/1000000)⟩⟩, .regular ⟨.polynomial 38,[10, 139, 135],⟨areaIndex (1,2,3),true,(71141/200000)⟩⟩,
   .regular ⟨.polynomial 39,[18, 36, 119],⟨areaIndex (3,5,7),true,(310429/1000000)⟩⟩, .regular ⟨.polynomial 40,[37, 21, 118],⟨areaIndex (3,8,9),true,(5853/20000)⟩⟩,
   .regular ⟨.polynomial 41,[21, 122, 121],⟨areaIndex (4,5,7),true,(318253/1000000)⟩⟩, .regular ⟨.polynomial 5,[164, 138, 9, 144, 117],⟨areaIndex (0,2,9),true,(27209/250000)⟩⟩,
   .regular ⟨.polynomial 42,[26, 139, 145, 8, 118],⟨areaIndex (2,5,9),true,(69727/500000)⟩⟩, .regular ⟨.polynomial 7,[44, 3, 157, 131, 120],⟨areaIndex (3,5,8),true,(15071/125000)⟩⟩,
   .regular ⟨.polynomial 43,[142, 132, 141, 5, 83],⟨areaIndex (3,7,9),true,(102989/1000000)⟩⟩, .regular ⟨.polynomial 49,[166, 11, 46, 29, 119],⟨areaIndex (0,2,5),true,(101339/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[167, 134, 47, 15, 120],⟨areaIndex (0,5,9),true,(94853/1000000)⟩⟩, .regular ⟨.polynomial 44,[1, 138, 159, 13, 30],⟨areaIndex (0,3,5),true,(5361/50000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(5361/50000)⟩, ⟨areaIndex (0,5,9),true,(94853/1000000)⟩, ⟨areaIndex (0,2,5),true,(101339/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(102989/1000000)⟩, ⟨areaIndex (3,5,8),true,(15071/125000)⟩, ⟨areaIndex (2,5,9),true,(69727/500000)⟩,
   ⟨areaIndex (0,2,9),true,(27209/250000)⟩, ⟨areaIndex (4,5,7),true,(318253/1000000)⟩, ⟨areaIndex (3,8,9),true,(5853/20000)⟩,
   ⟨areaIndex (3,5,7),true,(310429/1000000)⟩, ⟨areaIndex (1,2,3),true,(71141/200000)⟩, ⟨areaIndex (3,8,9),false,(482009/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 45,[146, 7, 144, 9, 25],⟨areaIndex (3,4,7),true,(23017/200000)⟩⟩, .regular ⟨.polynomial 46,[5, 128, 9, 130, 28],⟨areaIndex (3,7,8),true,(100769/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[17, 129, 24, 5, 13],⟨areaIndex (0,7,9),true,(180921/1000000)⟩⟩, .regular ⟨.polynomial 14,[139, 130, 6, 45, 14],⟨areaIndex (5,7,9),true,(170291/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[36, 19, 9, 17, 155, 4, 130],⟨areaIndex (1,5,9),true,(320987/1000000)⟩⟩, .regular ⟨.polynomial 47,[23, 167, 134, 21, 46, 5, 17],⟨areaIndex (2,5,8),true,(49923/250000)⟩⟩,
   .regular ⟨.polynomial 15,[135, 21, 133, 6, 2, 168, 18],⟨areaIndex (5,8,9),true,(178739/1000000)⟩⟩, .regular ⟨.polynomial 18,[23, 134, 152, 47, 13, 5, 132],⟨areaIndex (2,7,8),true,(22213/200000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 135, 9, 6, 23, 137, 128],⟨areaIndex (0,7,8),true,(104271/1000000)⟩⟩, .regular ⟨.polynomial 22,[171, 0, 7],⟨areaIndex (0,3,7),true,(7451/25000)⟩⟩,
   .regular ⟨.polynomial 23,[135, 7, 13],⟨areaIndex (0,3,7),false,(503227/1000000)⟩⟩, .regular ⟨.polynomial 25,[157, 155, 10],⟨areaIndex (2,3,4),true,(60217/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(60217/200000)⟩, ⟨areaIndex (0,3,7),false,(503227/1000000)⟩, ⟨areaIndex (0,3,7),true,(7451/25000)⟩,
   ⟨areaIndex (0,7,8),true,(104271/1000000)⟩, ⟨areaIndex (2,7,8),true,(22213/200000)⟩, ⟨areaIndex (5,8,9),true,(178739/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(49923/250000)⟩, ⟨areaIndex (1,5,9),true,(320987/1000000)⟩, ⟨areaIndex (5,7,9),true,(170291/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(180921/1000000)⟩, ⟨areaIndex (3,7,8),true,(100769/1000000)⟩, ⟨areaIndex (3,4,7),true,(23017/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 28,[16, 10, 141],⟨areaIndex (3,5,7),true,(314337/1000000)⟩⟩, .regular ⟨.polynomial 29,[133, 16, 9],⟨areaIndex (3,5,7),false,(540827/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 17, 141],⟨areaIndex (3,8,9),true,(148379/500000)⟩⟩, .regular ⟨.polynomial 31,[25],⟨areaIndex (1,2,5),true,(71141/200000)⟩⟩,
   .regular ⟨.polynomial 33,[4],⟨areaIndex (2,4,5),false,(139783/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[143, 163, 7, 37, 32, 162],⟨areaIndex (3,7,9),true,(51747/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[7, 16, 9, 180, 178, 157, 25],⟨areaIndex (4,5,8),true,(33657/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,5, false⟩,[144, 4, 41, 181, 19, 155],⟨areaIndex (3,5,8),true,(61209/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,5,9, true⟩,[145, 5, 42, 182, 21, 140],⟨areaIndex (5,8,9),false,(75047/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[108, 8, 39, 167, 192, 34, 190],⟨areaIndex (0,1,7),true,(157851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[109, 9, 40, 168, 109],⟨areaIndex (2,5,7),false,(499663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[9, 152, 21, 3, 36, 192, 1],⟨areaIndex (0,1,8),true,(148151/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(148151/1000000)⟩, ⟨areaIndex (2,5,7),false,(499663/1000000)⟩, ⟨areaIndex (0,1,7),true,(157851/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(75047/200000)⟩, ⟨areaIndex (3,5,8),true,(61209/500000)⟩, ⟨areaIndex (4,5,8),true,(33657/250000)⟩,
   ⟨areaIndex (3,7,9),true,(51747/500000)⟩, ⟨areaIndex (2,4,5),false,(139783/200000)⟩, ⟨areaIndex (1,2,5),true,(71141/200000)⟩,
   ⟨areaIndex (3,8,9),true,(148379/500000)⟩, ⟨areaIndex (3,5,7),false,(540827/1000000)⟩, ⟨areaIndex (3,5,7),true,(314337/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[10, 153, 22, 4, 40, 26, 44],⟨areaIndex (0,2,8),true,(240159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,9, false⟩,[11, 154, 23, 5, 40, 26, 22],⟨areaIndex (0,8,9),true,(218873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[146, 22, 8, 13, 36, 10, 177],⟨areaIndex (1,2,7),true,(181347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[38, 154, 9, 25, 43, 2, 33],⟨areaIndex (0,2,7),true,(254793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[39, 155, 10, 26, 43, 2],⟨areaIndex (0,7,9),true,(182591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[40, 156, 11, 27, 43, 23, 34],⟨areaIndex (2,5,7),true,(65581/250000)⟩⟩,
   .regular ⟨.polynomial 34,[21, 22],⟨areaIndex (0,2,3),true,(361093/500000)⟩⟩, .regular ⟨.polynomial 35,[22, 158],⟨areaIndex (0,3,9),true,(704121/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[24, 161],⟨areaIndex (2,3,5),true,(142183/200000)⟩⟩, .regular ⟨.polynomial 37,[9, 195, 182],⟨areaIndex (0,1,3),true,(334151/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[159, 5, 16],⟨areaIndex (0,3,7),false,(125263/250000)⟩⟩, .regular ⟨.polynomial 2,[160, 197, 9],⟨areaIndex (3,8,9),false,(7426/15625)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(7426/15625)⟩, ⟨areaIndex (0,3,7),false,(125263/250000)⟩, ⟨areaIndex (0,1,3),true,(334151/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(142183/200000)⟩, ⟨areaIndex (0,3,9),true,(704121/1000000)⟩, ⟨areaIndex (0,2,3),true,(361093/500000)⟩,
   ⟨areaIndex (2,5,7),true,(65581/250000)⟩, ⟨areaIndex (0,7,9),true,(182591/1000000)⟩, ⟨areaIndex (0,2,7),true,(254793/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(181347/1000000)⟩, ⟨areaIndex (0,8,9),true,(218873/1000000)⟩, ⟨areaIndex (0,2,8),true,(240159/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 38,[9, 186, 182],⟨areaIndex (1,2,3),true,(367347/1000000)⟩⟩, .regular ⟨.polynomial 39,[17, 35, 166],⟨areaIndex (3,5,7),true,(316187/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[36, 20, 165],⟨areaIndex (3,8,9),true,(297263/1000000)⟩⟩, .regular ⟨.polynomial 41,[20, 169, 168],⟨areaIndex (4,5,7),true,(80157/250000)⟩⟩,
   .regular ⟨.polynomial 5,[211, 185, 9, 191, 164],⟨areaIndex (0,2,9),true,(109239/1000000)⟩⟩, .regular ⟨.polynomial 42,[25, 186, 192, 8, 165],⟨areaIndex (2,5,9),true,(142933/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[32, 187, 10, 188, 168],⟨areaIndex (3,7,9),true,(6477/62500)⟩⟩, .regular ⟨.polynomial 7,[43, 4, 205, 179, 168],⟨areaIndex (3,5,8),true,(122487/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[213, 11, 44, 28, 166],⟨areaIndex (0,2,5),true,(13161/125000)⟩⟩, .regular ⟨.polynomial 50,[214, 181, 45, 40, 167],⟨areaIndex (0,5,9),true,(4997/50000)⟩⟩,
   .regular ⟨.polynomial 44,[1, 185, 206, 13, 29],⟨areaIndex (0,3,5),true,(54303/500000)⟩⟩, .regular ⟨.polynomial 45,[193, 7, 191, 9, 24],⟨areaIndex (3,4,7),true,(118527/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(118527/1000000)⟩, ⟨areaIndex (0,3,5),true,(54303/500000)⟩, ⟨areaIndex (0,5,9),true,(4997/50000)⟩,
   ⟨areaIndex (0,2,5),true,(13161/125000)⟩, ⟨areaIndex (3,5,8),true,(122487/1000000)⟩, ⟨areaIndex (3,7,9),true,(6477/62500)⟩,
   ⟨areaIndex (2,5,9),true,(142933/1000000)⟩, ⟨areaIndex (0,2,9),true,(109239/1000000)⟩, ⟨areaIndex (4,5,7),true,(80157/250000)⟩,
   ⟨areaIndex (3,8,9),true,(297263/1000000)⟩, ⟨areaIndex (3,5,7),true,(316187/1000000)⟩, ⟨areaIndex (1,2,3),true,(367347/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 46,[4, 175, 9, 177, 27],⟨areaIndex (3,7,8),true,(3251/31250)⟩⟩, .regular ⟨.polynomial 12,[17, 176, 23, 6, 13],⟨areaIndex (0,7,9),true,(46377/250000)⟩⟩,
   .regular ⟨.polynomial 14,[186, 177, 7, 43, 14],⟨areaIndex (5,7,9),true,(21847/125000)⟩⟩, .regular ⟨.polynomial 51,[35, 19, 9, 17, 202, 4, 177],⟨areaIndex (1,5,9),true,(342829/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[22, 214, 181, 21, 44, 5, 17],⟨areaIndex (2,5,8),true,(25851/125000)⟩⟩, .regular ⟨.polynomial 15,[182, 21, 180, 6, 2, 215, 18],⟨areaIndex (5,8,9),true,(183289/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[23, 181, 199, 45, 13, 5, 179],⟨areaIndex (2,7,8),true,(112083/1000000)⟩⟩, .regular ⟨.polynomial 19,[8, 182, 9, 6, 23, 184, 175],⟨areaIndex (0,7,8),true,(105613/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[218, 0, 7],⟨areaIndex (0,3,7),true,(60529/200000)⟩⟩, .regular ⟨.polynomial 23,[182, 7, 14],⟨areaIndex (0,3,7),false,(497997/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[204, 202, 10],⟨areaIndex (2,3,4),true,(304527/1000000)⟩⟩, .regular ⟨.polynomial 28,[15, 10, 188],⟨areaIndex (3,5,7),true,(319519/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(319519/1000000)⟩, ⟨areaIndex (2,3,4),true,(304527/1000000)⟩, ⟨areaIndex (0,3,7),false,(497997/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(60529/200000)⟩, ⟨areaIndex (0,7,8),true,(105613/1000000)⟩, ⟨areaIndex (2,7,8),true,(112083/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(183289/1000000)⟩, ⟨areaIndex (2,5,8),true,(25851/125000)⟩, ⟨areaIndex (1,5,9),true,(342829/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(21847/125000)⟩, ⟨areaIndex (0,7,9),true,(46377/250000)⟩, ⟨areaIndex (3,7,8),true,(3251/31250)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 29,[180, 17, 9],⟨areaIndex (3,5,7),false,(535699/1000000)⟩⟩, .regular ⟨.polynomial 30,[12, 18, 188],⟨areaIndex (3,8,9),true,(37583/125000)⟩⟩,
   .regular ⟨.polynomial 31,[25],⟨areaIndex (1,2,5),true,(367347/1000000)⟩⟩, .regular ⟨.polynomial 33,[4],⟨areaIndex (2,4,5),false,(695473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[190, 210, 7, 36, 32, 209],⟨areaIndex (3,7,9),true,(26027/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[7, 16, 9, 227, 225, 204, 25],⟨areaIndex (4,5,8),true,(135509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,5, false⟩,[191, 4, 40, 228, 19, 202],⟨areaIndex (3,5,8),true,(3087/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,5,9, true⟩,[192, 5, 41, 229, 21, 187],⟨areaIndex (5,8,9),false,(368781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[155, 8, 38, 214, 239, 34, 237],⟨areaIndex (0,1,7),true,(81373/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[156, 9, 39, 215, 156],⟨areaIndex (2,5,7),false,(494481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[9, 199, 21, 3, 36, 239, 1],⟨areaIndex (0,1,8),true,(150941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[10, 200, 22, 4, 40, 26, 43],⟨areaIndex (0,2,8),true,(49369/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(49369/200000)⟩, ⟨areaIndex (0,1,8),true,(150941/1000000)⟩, ⟨areaIndex (2,5,7),false,(494481/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(81373/500000)⟩, ⟨areaIndex (5,8,9),false,(368781/1000000)⟩, ⟨areaIndex (3,5,8),true,(3087/25000)⟩,
   ⟨areaIndex (4,5,8),true,(135509/1000000)⟩, ⟨areaIndex (3,7,9),true,(26027/250000)⟩, ⟨areaIndex (2,4,5),false,(695473/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(367347/1000000)⟩, ⟨areaIndex (3,8,9),true,(37583/125000)⟩, ⟨areaIndex (3,5,7),false,(535699/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,9, false⟩,[11, 201, 23, 5, 40, 26, 22],⟨areaIndex (0,8,9),true,(28069/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[193, 22, 8, 13, 36, 10, 224],⟨areaIndex (1,2,7),true,(186981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[38, 201, 9, 25, 43, 2, 33],⟨areaIndex (0,2,7),true,(259323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[39, 202, 10, 26, 43, 2],⟨areaIndex (0,7,9),true,(186971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[40, 203, 11, 27, 43, 23, 34],⟨areaIndex (2,5,7),true,(67017/250000)⟩⟩, .regular ⟨.polynomial 34,[21, 22],⟨areaIndex (0,2,3),true,(362273/500000)⟩⟩,
   .regular ⟨.polynomial 35,[22, 205],⟨areaIndex (0,3,9),true,(705463/1000000)⟩⟩, .regular ⟨.polynomial 36,[24, 208],⟨areaIndex (2,3,5),true,(711933/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 242, 229],⟨areaIndex (0,1,3),true,(336941/1000000)⟩⟩, .regular ⟨.polynomial 1,[206, 5, 16],⟨areaIndex (0,3,7),false,(248029/500000)⟩⟩,
   .regular ⟨.polynomial 2,[207, 244, 9],⟨areaIndex (3,8,9),false,(93917/200000)⟩⟩, .regular ⟨.polynomial 38,[9, 233, 229],⟨areaIndex (1,2,3),true,(372981/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(372981/1000000)⟩, ⟨areaIndex (3,8,9),false,(93917/200000)⟩, ⟨areaIndex (0,3,7),false,(248029/500000)⟩,
   ⟨areaIndex (0,1,3),true,(336941/1000000)⟩, ⟨areaIndex (2,3,5),true,(711933/1000000)⟩, ⟨areaIndex (0,3,9),true,(705463/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(362273/500000)⟩, ⟨areaIndex (2,5,7),true,(67017/250000)⟩, ⟨areaIndex (0,7,9),true,(186971/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(259323/1000000)⟩, ⟨areaIndex (1,2,7),true,(186981/1000000)⟩, ⟨areaIndex (0,8,9),true,(28069/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 39,[17, 35, 213],⟨areaIndex (3,5,7),true,(5008/15625)⟩⟩, .regular ⟨.polynomial 40,[36, 20, 212],⟨areaIndex (3,8,9),true,(15057/50000)⟩⟩,
   .regular ⟨.polynomial 41,[20, 216, 215],⟨areaIndex (4,5,7),true,(321509/1000000)⟩⟩, .regular ⟨.polynomial 4,[258, 8, 6, 46, 213],⟨areaIndex (0,1,9),true,(113877/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[259, 233, 10, 239, 212],⟨areaIndex (0,2,9),true,(21911/200000)⟩⟩, .regular ⟨.polynomial 42,[26, 234, 240, 9, 213],⟨areaIndex (2,5,9),true,(144629/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[33, 235, 11, 236, 216],⟨areaIndex (3,7,9),true,(104247/1000000)⟩⟩, .regular ⟨.polynomial 7,[44, 5, 253, 227, 216],⟨areaIndex (3,5,8),true,(24709/200000)⟩⟩,
   .regular ⟨.polynomial 49,[261, 12, 45, 29, 214],⟨areaIndex (0,2,5),true,(107159/1000000)⟩⟩, .regular ⟨.polynomial 50,[262, 229, 46, 41, 215],⟨areaIndex (0,5,9),true,(20557/200000)⟩⟩,
   .regular ⟨.polynomial 44,[1, 233, 254, 14, 30],⟨areaIndex (0,3,5),true,(10953/100000)⟩⟩, .regular ⟨.polynomial 45,[241, 8, 239, 10, 25],⟨areaIndex (3,4,7),true,(30187/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(30187/250000)⟩, ⟨areaIndex (0,3,5),true,(10953/100000)⟩, ⟨areaIndex (0,5,9),true,(20557/200000)⟩,
   ⟨areaIndex (0,2,5),true,(107159/1000000)⟩, ⟨areaIndex (3,5,8),true,(24709/200000)⟩, ⟨areaIndex (3,7,9),true,(104247/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(144629/1000000)⟩, ⟨areaIndex (0,2,9),true,(21911/200000)⟩, ⟨areaIndex (0,1,9),true,(113877/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(321509/1000000)⟩, ⟨areaIndex (3,8,9),true,(15057/50000)⟩, ⟨areaIndex (3,5,7),true,(5008/15625)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 46,[4, 223, 10, 225, 28],⟨areaIndex (3,7,8),true,(107097/1000000)⟩⟩, .regular ⟨.polynomial 12,[18, 224, 24, 6, 14],⟨areaIndex (0,7,9),true,(37913/200000)⟩⟩,
   .regular ⟨.polynomial 14,[234, 225, 7, 44, 15],⟨areaIndex (5,7,9),true,(89067/500000)⟩⟩, .regular ⟨.polynomial 51,[36, 20, 9, 18, 250, 4, 225],⟨areaIndex (1,5,9),true,(176833/500000)⟩⟩,
   .regular ⟨.polynomial 47,[23, 262, 229, 22, 45, 5, 18],⟨areaIndex (2,5,8),true,(210841/1000000)⟩⟩, .regular ⟨.polynomial 15,[230, 22, 228, 6, 2, 263, 19],⟨areaIndex (5,8,9),true,(186189/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[24, 229, 247, 46, 13, 5, 227],⟨areaIndex (2,7,8),true,(28247/250000)⟩⟩, .regular ⟨.polynomial 19,[8, 230, 9, 6, 24, 232, 223],⟨areaIndex (0,7,8),true,(53311/500000)⟩⟩,
   .regular ⟨.polynomial 22,[266, 0, 7],⟨areaIndex (0,3,7),true,(306719/1000000)⟩⟩, .regular ⟨.polynomial 23,[230, 7, 14],⟨areaIndex (0,3,7),false,(19733/40000)⟩⟩,
   .regular ⟨.polynomial 25,[252, 250, 10],⟨areaIndex (2,3,4),true,(76687/250000)⟩⟩, .regular ⟨.polynomial 28,[15, 10, 236],⟨areaIndex (3,5,7),true,(161821/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(161821/500000)⟩, ⟨areaIndex (2,3,4),true,(76687/250000)⟩, ⟨areaIndex (0,3,7),false,(19733/40000)⟩,
   ⟨areaIndex (0,3,7),true,(306719/1000000)⟩, ⟨areaIndex (0,7,8),true,(53311/500000)⟩, ⟨areaIndex (2,7,8),true,(28247/250000)⟩,
   ⟨areaIndex (5,8,9),true,(186189/1000000)⟩, ⟨areaIndex (2,5,8),true,(210841/1000000)⟩, ⟨areaIndex (1,5,9),true,(176833/500000)⟩,
   ⟨areaIndex (5,7,9),true,(89067/500000)⟩, ⟨areaIndex (0,7,9),true,(37913/200000)⟩, ⟨areaIndex (3,7,8),true,(107097/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 29,[228, 17, 9],⟨areaIndex (3,5,7),false,(265863/500000)⟩⟩, .regular ⟨.polynomial 30,[12, 18, 236],⟨areaIndex (3,8,9),true,(38043/125000)⟩⟩,
   .regular ⟨.polynomial 31,[26],⟨areaIndex (1,2,5),true,(372981/1000000)⟩⟩, .regular ⟨.polynomial 33,[4],⟨areaIndex (2,4,5),false,(173313/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[238, 258, 7, 37, 33, 257],⟨areaIndex (3,7,9),true,(26167/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[7, 16, 9, 275, 273, 252, 26],⟨areaIndex (4,5,8),true,(136077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,5, false⟩,[239, 4, 41, 276, 19, 250],⟨areaIndex (3,5,8),true,(24869/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,5,9, true⟩,[240, 5, 42, 277, 21, 235],⟨areaIndex (5,8,9),false,(22713/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[203, 8, 39, 262, 287, 35, 285],⟨areaIndex (0,1,7),true,(165097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[204, 9, 40, 263, 204],⟨areaIndex (2,5,7),false,(245179/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[9, 247, 21, 3, 37, 287, 1],⟨areaIndex (0,1,8),true,(6101/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[10, 248, 22, 4, 41, 26, 44],⟨areaIndex (0,2,8),true,(10029/40000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(10029/40000)⟩, ⟨areaIndex (0,1,8),true,(6101/40000)⟩, ⟨areaIndex (2,5,7),false,(245179/500000)⟩,
   ⟨areaIndex (0,1,7),true,(165097/1000000)⟩, ⟨areaIndex (5,8,9),false,(22713/62500)⟩, ⟨areaIndex (3,5,8),true,(24869/200000)⟩,
   ⟨areaIndex (4,5,8),true,(136077/1000000)⟩, ⟨areaIndex (3,7,9),true,(26167/250000)⟩, ⟨areaIndex (2,4,5),false,(173313/250000)⟩,
   ⟨areaIndex (1,2,5),true,(372981/1000000)⟩, ⟨areaIndex (3,8,9),true,(38043/125000)⟩, ⟨areaIndex (3,5,7),false,(265863/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,9, false⟩,[11, 249, 23, 5, 41, 26, 22],⟨areaIndex (0,8,9),true,(28561/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[241, 22, 8, 13, 37, 10, 272],⟨areaIndex (1,2,7),true,(95129/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,1, false⟩,[39, 249, 9, 25, 41, 3, 34],⟨areaIndex (0,1,7),true,(41667/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[40, 250, 10, 26, 45, 3, 34],⟨areaIndex (0,2,7),true,(131409/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[41, 251, 11, 27, 45, 3],⟨areaIndex (0,7,9),true,(190643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[42, 252, 12, 28, 45, 24, 35],⟨areaIndex (2,5,7),true,(13587/50000)⟩⟩,
   .regular ⟨.polynomial 34,[22, 23],⟨areaIndex (0,2,3),true,(36323/50000)⟩⟩, .regular ⟨.polynomial 35,[23, 254],⟨areaIndex (0,3,9),true,(88309/125000)⟩⟩,
   .regular ⟨.polynomial 36,[25, 257],⟨areaIndex (2,3,5),true,(356419/500000)⟩⟩, .regular ⟨.polynomial 37,[10, 291, 278],⟨areaIndex (0,1,3),true,(13541/40000)⟩⟩,
   .regular ⟨.polynomial 1,[255, 5, 17],⟨areaIndex (0,3,7),false,(245913/500000)⟩⟩, .regular ⟨.polynomial 2,[256, 293, 10],⟨areaIndex (3,8,9),false,(465649/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(465649/1000000)⟩, ⟨areaIndex (0,3,7),false,(245913/500000)⟩, ⟨areaIndex (0,1,3),true,(13541/40000)⟩,
   ⟨areaIndex (2,3,5),true,(356419/500000)⟩, ⟨areaIndex (0,3,9),true,(88309/125000)⟩, ⟨areaIndex (0,2,3),true,(36323/50000)⟩,
   ⟨areaIndex (2,5,7),true,(13587/50000)⟩, ⟨areaIndex (0,7,9),true,(190643/1000000)⟩, ⟨areaIndex (0,2,7),true,(131409/500000)⟩,
   ⟨areaIndex (0,1,7),true,(41667/250000)⟩, ⟨areaIndex (1,2,7),true,(95129/500000)⟩, ⟨areaIndex (0,8,9),true,(28561/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 38,[10, 282, 278],⟨areaIndex (1,2,3),true,(188129/500000)⟩⟩, .regular ⟨.polynomial 39,[18, 36, 262],⟨areaIndex (3,5,7),true,(162221/500000)⟩⟩,
   .regular ⟨.polynomial 40,[37, 21, 261],⟨areaIndex (3,8,9),true,(60953/200000)⟩⟩, .regular ⟨.polynomial 41,[21, 265, 264],⟨areaIndex (4,5,7),true,(322077/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[307, 8, 6, 47, 262],⟨areaIndex (0,1,9),true,(114293/1000000)⟩⟩, .regular ⟨.polynomial 5,[308, 282, 10, 288, 261],⟨areaIndex (0,2,9),true,(27453/250000)⟩⟩,
   .regular ⟨.polynomial 42,[27, 283, 289, 9, 262],⟨areaIndex (2,5,9),true,(72753/500000)⟩⟩, .regular ⟨.polynomial 6,[34, 284, 11, 285, 265],⟨areaIndex (3,7,9),true,(26193/250000)⟩⟩,
   .regular ⟨.polynomial 7,[45, 5, 302, 276, 265],⟨areaIndex (3,5,8),true,(124403/1000000)⟩⟩, .regular ⟨.polynomial 49,[310, 12, 46, 30, 263],⟨areaIndex (0,2,5),true,(10821/100000)⟩⟩,
   .regular ⟨.polynomial 50,[311, 278, 47, 42, 264],⟨areaIndex (0,5,9),true,(6519/62500)⟩⟩, .regular ⟨.polynomial 44,[1, 282, 303, 14, 31],⟨areaIndex (0,3,5),true,(110143/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(110143/1000000)⟩, ⟨areaIndex (0,5,9),true,(6519/62500)⟩, ⟨areaIndex (0,2,5),true,(10821/100000)⟩,
   ⟨areaIndex (3,5,8),true,(124403/1000000)⟩, ⟨areaIndex (3,7,9),true,(26193/250000)⟩, ⟨areaIndex (2,5,9),true,(72753/500000)⟩,
   ⟨areaIndex (0,2,9),true,(27453/250000)⟩, ⟨areaIndex (0,1,9),true,(114293/1000000)⟩, ⟨areaIndex (4,5,7),true,(322077/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(60953/200000)⟩, ⟨areaIndex (3,5,7),true,(162221/500000)⟩, ⟨areaIndex (1,2,3),true,(188129/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 45,[290, 8, 288, 10, 26],⟨areaIndex (3,4,7),true,(122617/1000000)⟩⟩, .regular ⟨.polynomial 46,[4, 272, 10, 274, 29],⟨areaIndex (3,7,8),true,(27457/250000)⟩⟩,
   .regular ⟨.polynomial 12,[18, 273, 25, 6, 14],⟨areaIndex (0,7,9),true,(192507/1000000)⟩⟩, .regular ⟨.polynomial 14,[283, 274, 7, 45, 15],⟨areaIndex (5,7,9),true,(180499/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[37, 20, 9, 18, 299, 4, 274],⟨areaIndex (1,5,9),true,(22447/62500)⟩⟩, .regular ⟨.polynomial 47,[23, 311, 278, 22, 46, 5, 18],⟨areaIndex (2,5,8),true,(107027/500000)⟩⟩,
   .regular ⟨.polynomial 15,[279, 22, 277, 6, 2, 312, 19],⟨areaIndex (5,8,9),true,(37709/200000)⟩⟩, .regular ⟨.polynomial 18,[24, 278, 296, 47, 13, 5, 276],⟨areaIndex (2,7,8),true,(91/800)⟩⟩,
   .regular ⟨.polynomial 19,[8, 279, 9, 6, 24, 281, 272],⟨areaIndex (0,7,8),true,(107357/1000000)⟩⟩, .regular ⟨.polynomial 22,[315, 0, 7],⟨areaIndex (0,3,7),true,(62037/200000)⟩⟩,
   .regular ⟨.polynomial 23,[279, 7, 14],⟨areaIndex (0,3,7),false,(244929/500000)⟩⟩, .regular ⟨.polynomial 25,[301, 299, 10],⟨areaIndex (2,3,4),true,(308617/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(308617/1000000)⟩, ⟨areaIndex (0,3,7),false,(244929/500000)⟩, ⟨areaIndex (0,3,7),true,(62037/200000)⟩,
   ⟨areaIndex (0,7,8),true,(107357/1000000)⟩, ⟨areaIndex (2,7,8),true,(91/800)⟩, ⟨areaIndex (5,8,9),true,(37709/200000)⟩,
   ⟨areaIndex (2,5,8),true,(107027/500000)⟩, ⟨areaIndex (1,5,9),true,(22447/62500)⟩, ⟨areaIndex (5,7,9),true,(180499/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(192507/1000000)⟩, ⟨areaIndex (3,7,8),true,(27457/250000)⟩, ⟨areaIndex (3,4,7),true,(122617/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 28,[15, 10, 285],⟨areaIndex (3,5,7),true,(327231/1000000)⟩⟩, .regular ⟨.polynomial 29,[277, 17, 9],⟨areaIndex (3,5,7),false,(132209/250000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 18, 285],⟨areaIndex (3,8,9),true,(769/2500)⟩⟩, .regular ⟨.polynomial 31,[26],⟨areaIndex (1,2,5),true,(188129/500000)⟩⟩,
   .regular ⟨.polynomial 33,[4],⟨areaIndex (2,4,5),false,(691383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[287, 307, 7, 37, 33, 306],⟨areaIndex (3,7,9),true,(105131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[7, 16, 9, 324, 322, 301, 26],⟨areaIndex (4,5,8),true,(13649/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,5, false⟩,[288, 4, 42, 325, 19, 299],⟨areaIndex (3,5,8),true,(125037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,5,9, true⟩,[289, 5, 43, 326, 21, 284],⟨areaIndex (5,8,9),false,(359021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[252, 8, 39, 311, 252],⟨areaIndex (2,5,7),false,(486769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[8, 295, 20, 2, 36, 335, 43],⟨areaIndex (0,1,8),true,(30719/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[9, 296, 21, 3, 40, 25, 43],⟨areaIndex (0,2,8),true,(253489/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(253489/1000000)⟩, ⟨areaIndex (0,1,8),true,(30719/200000)⟩, ⟨areaIndex (2,5,7),false,(486769/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(359021/1000000)⟩, ⟨areaIndex (3,5,8),true,(125037/1000000)⟩, ⟨areaIndex (4,5,8),true,(13649/100000)⟩,
   ⟨areaIndex (3,7,9),true,(105131/1000000)⟩, ⟨areaIndex (2,4,5),false,(691383/1000000)⟩, ⟨areaIndex (1,2,5),true,(188129/500000)⟩,
   ⟨areaIndex (3,8,9),true,(769/2500)⟩, ⟨areaIndex (3,5,7),false,(132209/250000)⟩, ⟨areaIndex (3,5,7),true,(327231/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,9, false⟩,[10, 297, 22, 4, 40, 25, 21],⟨areaIndex (0,8,9),true,(115527/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[289, 21, 7, 12, 36, 9, 320],⟨areaIndex (1,2,7),true,(192381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,1, false⟩,[38, 297, 8, 24, 40, 3, 33],⟨areaIndex (0,1,7),true,(3359/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[39, 298, 9, 25, 44, 3, 33],⟨areaIndex (0,2,7),true,(4147/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[40, 299, 10, 26, 44, 3],⟨areaIndex (0,7,9),true,(193263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[41, 300, 11, 27, 44, 23, 34],⟨areaIndex (2,5,7),true,(27429/100000)⟩⟩,
   .regular ⟨.polynomial 34,[21, 22],⟨areaIndex (0,2,3),true,(727957/1000000)⟩⟩, .regular ⟨.polynomial 35,[22, 302],⟨areaIndex (0,3,9),true,(707207/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[24, 305],⟨areaIndex (2,3,5),true,(446/625)⟩⟩, .regular ⟨.polynomial 37,[10, 339, 326],⟨areaIndex (0,1,3),true,(67919/200000)⟩⟩,
   .regular ⟨.polynomial 1,[303, 5, 16],⟨areaIndex (0,3,7),false,(488743/1000000)⟩⟩, .regular ⟨.polynomial 2,[304, 341, 10],⟨areaIndex (3,8,9),false,(463083/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(463083/1000000)⟩, ⟨areaIndex (0,3,7),false,(488743/1000000)⟩, ⟨areaIndex (0,1,3),true,(67919/200000)⟩,
   ⟨areaIndex (2,3,5),true,(446/625)⟩, ⟨areaIndex (0,3,9),true,(707207/1000000)⟩, ⟨areaIndex (0,2,3),true,(727957/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(27429/100000)⟩, ⟨areaIndex (0,7,9),true,(193263/1000000)⟩, ⟨areaIndex (0,2,7),true,(4147/15625)⟩,
   ⟨areaIndex (0,1,7),true,(3359/20000)⟩, ⟨areaIndex (1,2,7),true,(192381/1000000)⟩, ⟨areaIndex (0,8,9),true,(115527/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 38,[10, 330, 326],⟨areaIndex (1,2,3),true,(378381/1000000)⟩⟩, .regular ⟨.polynomial 39,[17, 35, 310],⟨areaIndex (3,5,7),true,(65573/200000)⟩⟩,
   .regular ⟨.polynomial 40,[36, 20, 309],⟨areaIndex (3,8,9),true,(307959/1000000)⟩⟩, .regular ⟨.polynomial 41,[20, 313, 312],⟨areaIndex (4,5,7),true,(32249/100000)⟩⟩,
   .regular ⟨.polynomial 4,[355, 8, 6, 46, 310],⟨areaIndex (0,1,9),true,(28649/250000)⟩⟩, .regular ⟨.polynomial 5,[356, 330, 10, 336, 309],⟨areaIndex (0,2,9),true,(27503/250000)⟩⟩,
   .regular ⟨.polynomial 42,[26, 331, 337, 9, 310],⟨areaIndex (2,5,9),true,(146047/1000000)⟩⟩, .regular ⟨.polynomial 6,[33, 332, 11, 333, 313],⟨areaIndex (3,7,9),true,(105207/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[44, 5, 350, 324, 313],⟨areaIndex (3,5,8),true,(3909/31250)⟩⟩, .regular ⟨.polynomial 49,[358, 12, 45, 29, 311],⟨areaIndex (0,2,5),true,(108877/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[359, 326, 46, 41, 312],⟨areaIndex (0,5,9),true,(105133/1000000)⟩⟩, .regular ⟨.polynomial 44,[1, 330, 351, 14, 30],⟨areaIndex (0,3,5),true,(110633/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(110633/1000000)⟩, ⟨areaIndex (0,5,9),true,(105133/1000000)⟩, ⟨areaIndex (0,2,5),true,(108877/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(3909/31250)⟩, ⟨areaIndex (3,7,9),true,(105207/1000000)⟩, ⟨areaIndex (2,5,9),true,(146047/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(27503/250000)⟩, ⟨areaIndex (0,1,9),true,(28649/250000)⟩, ⟨areaIndex (4,5,7),true,(32249/100000)⟩,
   ⟨areaIndex (3,8,9),true,(307959/1000000)⟩, ⟨areaIndex (3,5,7),true,(65573/200000)⟩, ⟨areaIndex (1,2,3),true,(378381/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 45,[338, 8, 336, 10, 26],⟨areaIndex (3,4,7),true,(62127/500000)⟩⟩, .regular ⟨.polynomial 46,[4, 320, 10, 322, 28],⟨areaIndex (3,7,8),true,(4487/40000)⟩⟩,
   .regular ⟨.polynomial 12,[18, 321, 25, 6, 14],⟨areaIndex (0,7,9),true,(194519/1000000)⟩⟩, .regular ⟨.polynomial 14,[331, 322, 7, 44, 15],⟨areaIndex (5,7,9),true,(182209/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[36, 20, 9, 18, 347, 4, 322],⟨areaIndex (1,5,9),true,(181231/500000)⟩⟩, .regular ⟨.polynomial 47,[23, 359, 326, 22, 45, 5, 18],⟨areaIndex (2,5,8),true,(10823/50000)⟩⟩,
   .regular ⟨.polynomial 15,[327, 22, 325, 6, 2, 360, 19],⟨areaIndex (5,8,9),true,(190293/1000000)⟩⟩, .regular ⟨.polynomial 18,[24, 326, 344, 46, 13, 5, 324],⟨areaIndex (2,7,8),true,(114369/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 327, 9, 6, 24, 329, 320],⟨areaIndex (0,7,8),true,(13489/125000)⟩⟩, .regular ⟨.polynomial 22,[363, 0, 7],⟨areaIndex (0,3,7),true,(313087/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[327, 7, 14],⟨areaIndex (0,3,7),false,(487411/1000000)⟩⟩, .regular ⟨.polynomial 25,[349, 347, 10],⟨areaIndex (2,3,4),true,(155127/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(155127/500000)⟩, ⟨areaIndex (0,3,7),false,(487411/1000000)⟩, ⟨areaIndex (0,3,7),true,(313087/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(13489/125000)⟩, ⟨areaIndex (2,7,8),true,(114369/1000000)⟩, ⟨areaIndex (5,8,9),true,(190293/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(10823/50000)⟩, ⟨areaIndex (1,5,9),true,(181231/500000)⟩, ⟨areaIndex (5,7,9),true,(182209/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(194519/1000000)⟩, ⟨areaIndex (3,7,8),true,(4487/40000)⟩, ⟨areaIndex (3,4,7),true,(62127/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 28,[15, 10, 333],⟨areaIndex (3,5,7),true,(330263/1000000)⟩⟩, .regular ⟨.polynomial 29,[325, 17, 9],⟨areaIndex (3,5,7),false,(526691/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 18, 333],⟨areaIndex (3,8,9),true,(155191/500000)⟩⟩, .regular ⟨.polynomial 31,[26],⟨areaIndex (1,2,5),true,(378381/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[4],⟨areaIndex (2,4,5),false,(344873/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[335, 355, 7, 37, 33, 354],⟨areaIndex (3,7,9),true,(105507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[7, 16, 9, 372, 370, 349, 26],⟨areaIndex (4,5,8),true,(136787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,5, false⟩,[336, 4, 42, 373, 19, 347],⟨areaIndex (3,5,8),true,(6281/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,5,9, true⟩,[337, 5, 43, 374, 21, 332],⟨areaIndex (5,8,9),false,(44431/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[300, 8, 39, 359, 300],⟨areaIndex (2,5,7),false,(483737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[8, 343, 20, 2, 36, 383, 43],⟨areaIndex (0,1,8),true,(77209/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[9, 344, 21, 3, 40, 25, 43],⟨areaIndex (0,2,8),true,(63881/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(63881/250000)⟩, ⟨areaIndex (0,1,8),true,(77209/500000)⟩, ⟨areaIndex (2,5,7),false,(483737/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(44431/125000)⟩, ⟨areaIndex (3,5,8),true,(6281/50000)⟩, ⟨areaIndex (4,5,8),true,(136787/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(105507/1000000)⟩, ⟨areaIndex (2,4,5),false,(344873/500000)⟩, ⟨areaIndex (1,2,5),true,(378381/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(155191/500000)⟩, ⟨areaIndex (3,5,7),false,(526691/1000000)⟩, ⟨areaIndex (3,5,7),true,(330263/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,9, false⟩,[10, 345, 22, 4, 40, 25, 21],⟨areaIndex (0,8,9),true,(116381/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[337, 21, 7, 12, 36, 9, 368],⟨areaIndex (1,2,7),true,(193857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,1, false⟩,[38, 345, 8, 24, 40, 3, 33],⟨areaIndex (0,1,7),true,(84427/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[39, 346, 9, 25, 44, 3, 33],⟨areaIndex (0,2,7),true,(53453/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[40, 347, 10, 26, 44, 3],⟨areaIndex (0,7,9),true,(97529/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[41, 348, 11, 27, 44, 23, 34],⟨areaIndex (2,5,7),true,(27607/100000)⟩⟩,
   .regular ⟨.polynomial 34,[21, 22],⟨areaIndex (0,2,3),true,(729131/1000000)⟩⟩, .regular ⟨.polynomial 35,[22, 350],⟨areaIndex (0,3,9),true,(353881/500000)⟩⟩,
   .regular ⟨.polynomial 36,[24, 353],⟨areaIndex (2,3,5),true,(714219/1000000)⟩⟩, .regular ⟨.polynomial 37,[10, 387, 374],⟨areaIndex (0,1,3),true,(170209/500000)⟩⟩,
   .regular ⟨.polynomial 1,[351, 5, 16],⟨areaIndex (0,3,7),false,(121643/250000)⟩⟩, .regular ⟨.polynomial 2,[352, 389, 10],⟨areaIndex (3,8,9),false,(3691/8000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(3691/8000)⟩, ⟨areaIndex (0,3,7),false,(121643/250000)⟩, ⟨areaIndex (0,1,3),true,(170209/500000)⟩,
   ⟨areaIndex (2,3,5),true,(714219/1000000)⟩, ⟨areaIndex (0,3,9),true,(353881/500000)⟩, ⟨areaIndex (0,2,3),true,(729131/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(27607/100000)⟩, ⟨areaIndex (0,7,9),true,(97529/500000)⟩, ⟨areaIndex (0,2,7),true,(53453/200000)⟩,
   ⟨areaIndex (0,1,7),true,(84427/500000)⟩, ⟨areaIndex (1,2,7),true,(193857/1000000)⟩, ⟨areaIndex (0,8,9),true,(116381/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 38,[10, 378, 374],⟨areaIndex (1,2,3),true,(379857/1000000)⟩⟩, .regular ⟨.polynomial 39,[17, 35, 358],⟨areaIndex (3,5,7),true,(66159/200000)⟩⟩,
   .regular ⟨.polynomial 40,[36, 20, 357],⟨areaIndex (3,8,9),true,(155341/500000)⟩⟩, .regular ⟨.polynomial 41,[20, 361, 360],⟨areaIndex (4,5,7),true,(322787/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[403, 377, 9, 383, 356],⟨areaIndex (0,2,9),true,(11017/100000)⟩⟩, .regular ⟨.polynomial 42,[25, 378, 384, 8, 357],⟨areaIndex (2,5,9),true,(73207/500000)⟩⟩,
   .regular ⟨.polynomial 6,[32, 379, 10, 380, 360],⟨areaIndex (3,7,9),true,(26391/250000)⟩⟩, .regular ⟨.polynomial 7,[43, 4, 397, 371, 360],⟨areaIndex (3,5,8),true,(62831/500000)⟩⟩,
   .regular ⟨.polynomial 49,[405, 11, 44, 28, 358],⟨areaIndex (0,2,5),true,(54679/500000)⟩⟩, .regular ⟨.polynomial 50,[406, 373, 45, 40, 359],⟨areaIndex (0,5,9),true,(105681/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[1, 377, 398, 13, 29],⟨areaIndex (0,3,5),true,(27761/250000)⟩⟩, .regular ⟨.polynomial 45,[385, 7, 383, 9, 25],⟨areaIndex (3,4,7),true,(125653/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(125653/1000000)⟩, ⟨areaIndex (0,3,5),true,(27761/250000)⟩, ⟨areaIndex (0,5,9),true,(105681/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(54679/500000)⟩, ⟨areaIndex (3,5,8),true,(62831/500000)⟩, ⟨areaIndex (3,7,9),true,(26391/250000)⟩,
   ⟨areaIndex (2,5,9),true,(73207/500000)⟩, ⟨areaIndex (0,2,9),true,(11017/100000)⟩, ⟨areaIndex (4,5,7),true,(322787/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(155341/500000)⟩, ⟨areaIndex (3,5,7),true,(66159/200000)⟩, ⟨areaIndex (1,2,3),true,(379857/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 46,[4, 367, 9, 369, 27],⟨areaIndex (3,7,8),true,(22833/200000)⟩⟩, .regular ⟨.polynomial 12,[17, 368, 24, 6, 13],⟨areaIndex (0,7,9),true,(195921/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[378, 369, 7, 43, 14],⟨areaIndex (5,7,9),true,(18343/100000)⟩⟩, .regular ⟨.polynomial 51,[35, 19, 9, 17, 394, 4, 369],⟨areaIndex (1,5,9),true,(9117/25000)⟩⟩,
   .regular ⟨.polynomial 47,[22, 406, 373, 21, 44, 5, 17],⟨areaIndex (2,5,8),true,(54557/250000)⟩⟩, .regular ⟨.polynomial 15,[374, 21, 372, 6, 2, 407, 18],⟨areaIndex (5,8,9),true,(4789/25000)⟩⟩,
   .regular ⟨.polynomial 18,[23, 373, 391, 45, 13, 5, 371],⟨areaIndex (2,7,8),true,(919/8000)⟩⟩, .regular ⟨.polynomial 19,[8, 374, 9, 6, 23, 376, 367],⟨areaIndex (0,7,8),true,(27089/250000)⟩⟩,
   .regular ⟨.polynomial 22,[410, 0, 7],⟨areaIndex (0,3,7),true,(315521/1000000)⟩⟩, .regular ⟨.polynomial 23,[374, 7, 14],⟨areaIndex (0,3,7),false,(121413/250000)⟩⟩,
   .regular ⟨.polynomial 25,[396, 394, 10],⟨areaIndex (2,3,4),true,(311653/1000000)⟩⟩, .regular ⟨.polynomial 28,[15, 10, 380],⟨areaIndex (3,5,7),true,(332827/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(332827/1000000)⟩, ⟨areaIndex (2,3,4),true,(311653/1000000)⟩, ⟨areaIndex (0,3,7),false,(121413/250000)⟩,
   ⟨areaIndex (0,3,7),true,(315521/1000000)⟩, ⟨areaIndex (0,7,8),true,(27089/250000)⟩, ⟨areaIndex (2,7,8),true,(919/8000)⟩,
   ⟨areaIndex (5,8,9),true,(4789/25000)⟩, ⟨areaIndex (2,5,8),true,(54557/250000)⟩, ⟨areaIndex (1,5,9),true,(9117/25000)⟩,
   ⟨areaIndex (5,7,9),true,(18343/100000)⟩, ⟨areaIndex (0,7,9),true,(195921/1000000)⟩, ⟨areaIndex (3,7,8),true,(22833/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 29,[372, 17, 9],⟨areaIndex (3,5,7),false,(525113/1000000)⟩⟩, .regular ⟨.polynomial 30,[12, 18, 380],⟨areaIndex (3,8,9),true,(312729/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[25],⟨areaIndex (1,2,5),true,(379857/1000000)⟩⟩, .regular ⟨.polynomial 33,[4],⟨areaIndex (2,4,5),false,(688347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[382, 402, 7, 36, 32, 401],⟨areaIndex (3,7,9),true,(13227/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[7, 16, 9, 419, 417, 396, 25],⟨areaIndex (4,5,8),true,(137003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,5, false⟩,[383, 4, 41, 420, 19, 394],⟨areaIndex (3,5,8),true,(126113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,5,9, true⟩,[384, 5, 42, 421, 21, 379],⟨areaIndex (5,8,9),false,(35249/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[347, 8, 38, 406, 347],⟨areaIndex (2,5,7),false,(481173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[8, 390, 20, 2, 35, 430, 42],⟨areaIndex (0,1,8),true,(38759/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[9, 391, 21, 3, 39, 25, 42],⟨areaIndex (0,2,8),true,(128523/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,9, false⟩,[10, 392, 22, 4, 39, 25, 21],⟨areaIndex (0,8,9),true,(3656/15625)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(3656/15625)⟩, ⟨areaIndex (0,2,8),true,(128523/500000)⟩, ⟨areaIndex (0,1,8),true,(38759/250000)⟩,
   ⟨areaIndex (2,5,7),false,(481173/1000000)⟩, ⟨areaIndex (5,8,9),false,(35249/100000)⟩, ⟨areaIndex (3,5,8),true,(126113/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(137003/1000000)⟩, ⟨areaIndex (3,7,9),true,(13227/125000)⟩, ⟨areaIndex (2,4,5),false,(688347/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(379857/1000000)⟩, ⟨areaIndex (3,8,9),true,(312729/1000000)⟩, ⟨areaIndex (3,5,7),false,(525113/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[384, 21, 7, 12, 35, 9, 415],⟨areaIndex (1,2,7),true,(97459/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[37, 392, 8, 24, 42, 2, 32],⟨areaIndex (0,2,7),true,(13431/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[38, 393, 9, 25, 42, 2],⟨areaIndex (0,7,9),true,(24541/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[39, 394, 10, 26, 42, 22, 33],⟨areaIndex (2,5,7),true,(277337/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[20, 21],⟨areaIndex (0,2,3),true,(730081/1000000)⟩⟩, .regular ⟨.polynomial 35,[21, 396],⟨areaIndex (0,3,9),true,(354103/500000)⟩⟩,
   .regular ⟨.polynomial 36,[23, 399],⟨areaIndex (2,3,5),true,(28589/40000)⟩⟩, .regular ⟨.polynomial 37,[9, 433, 420],⟨areaIndex (0,1,3),true,(85259/250000)⟩⟩,
   .regular ⟨.polynomial 1,[397, 5, 15],⟨areaIndex (0,3,7),false,(484993/1000000)⟩⟩, .regular ⟨.polynomial 2,[398, 435, 9],⟨areaIndex (3,8,9),false,(460153/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 424, 420],⟨areaIndex (1,2,3),true,(190459/500000)⟩⟩, .regular ⟨.polynomial 52,[418, 30, 17],⟨areaIndex (2,4,5),true,(448231/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(448231/1000000)⟩, ⟨areaIndex (1,2,3),true,(190459/500000)⟩, ⟨areaIndex (3,8,9),false,(460153/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(484993/1000000)⟩, ⟨areaIndex (0,1,3),true,(85259/250000)⟩, ⟨areaIndex (2,3,5),true,(28589/40000)⟩,
   ⟨areaIndex (0,3,9),true,(354103/500000)⟩, ⟨areaIndex (0,2,3),true,(730081/1000000)⟩, ⟨areaIndex (2,5,7),true,(277337/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(24541/125000)⟩, ⟨areaIndex (0,2,7),true,(13431/50000)⟩, ⟨areaIndex (1,2,7),true,(97459/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 39,[17, 35, 405],⟨areaIndex (3,5,7),true,(166639/500000)⟩⟩, .regular ⟨.polynomial 40,[36, 20, 404],⟨areaIndex (3,8,9),true,(312981/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[20, 408, 407],⟨areaIndex (4,5,7),true,(323003/1000000)⟩⟩, .regular ⟨.polynomial 5,[450, 424, 10, 430, 403],⟨areaIndex (0,2,9),true,(110297/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[25, 425, 431, 9, 404],⟨areaIndex (2,5,9),true,(3667/25000)⟩⟩, .regular ⟨.polynomial 53,[5, 422, 425, 0, 20],⟨areaIndex (2,4,9),true,(114983/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[33, 427, 12, 428, 408],⟨areaIndex (3,7,9),true,(52931/500000)⟩⟩, .regular ⟨.polynomial 7,[44, 5, 445, 419, 408],⟨areaIndex (3,5,8),true,(126149/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[453, 13, 45, 29, 406],⟨areaIndex (0,2,5),true,(3429/31250)⟩⟩, .regular ⟨.polynomial 50,[454, 421, 46, 41, 407],⟨areaIndex (0,5,9),true,(663/6250)⟩⟩,
   .regular ⟨.polynomial 44,[1, 425, 446, 15, 30],⟨areaIndex (0,3,5),true,(27847/250000)⟩⟩, .regular ⟨.polynomial 45,[433, 8, 431, 10, 26],⟨areaIndex (3,4,7),true,(31711/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(31711/250000)⟩, ⟨areaIndex (0,3,5),true,(27847/250000)⟩, ⟨areaIndex (0,5,9),true,(663/6250)⟩,
   ⟨areaIndex (0,2,5),true,(3429/31250)⟩, ⟨areaIndex (3,5,8),true,(126149/1000000)⟩, ⟨areaIndex (3,7,9),true,(52931/500000)⟩,
   ⟨areaIndex (2,4,9),true,(114983/1000000)⟩, ⟨areaIndex (2,5,9),true,(3667/25000)⟩, ⟨areaIndex (0,2,9),true,(110297/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(323003/1000000)⟩, ⟨areaIndex (3,8,9),true,(312981/1000000)⟩, ⟨areaIndex (3,5,7),true,(166639/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 46,[4, 415, 10, 417, 28],⟨areaIndex (3,7,8),true,(57929/500000)⟩⟩, .regular ⟨.polynomial 12,[19, 416, 25, 6, 15],⟨areaIndex (0,7,9),true,(196963/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[426, 417, 7, 44, 16],⟨areaIndex (5,7,9),true,(46083/250000)⟩⟩, .regular ⟨.polynomial 51,[36, 21, 10, 19, 442, 4, 417],⟨areaIndex (1,5,9),true,(183133/500000)⟩⟩,
   .regular ⟨.polynomial 47,[24, 454, 421, 23, 45, 5, 19],⟨areaIndex (2,5,8),true,(219561/1000000)⟩⟩, .regular ⟨.polynomial 15,[422, 23, 420, 6, 2, 455, 20],⟨areaIndex (5,8,9),true,(48127/250000)⟩⟩,
   .regular ⟨.polynomial 18,[25, 421, 439, 46, 14, 5, 419],⟨areaIndex (2,7,8),true,(23059/200000)⟩⟩, .regular ⟨.polynomial 19,[8, 422, 9, 6, 25, 424, 415],⟨areaIndex (0,7,8),true,(108723/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[458, 0, 7],⟨areaIndex (0,3,7),true,(317581/1000000)⟩⟩, .regular ⟨.polynomial 23,[422, 7, 14],⟨areaIndex (0,3,7),false,(60539/125000)⟩⟩,
   .regular ⟨.polynomial 25,[444, 442, 10],⟨areaIndex (2,3,4),true,(78211/250000)⟩⟩, .regular ⟨.polynomial 28,[15, 10, 428],⟨areaIndex (3,5,7),true,(335007/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(335007/1000000)⟩, ⟨areaIndex (2,3,4),true,(78211/250000)⟩, ⟨areaIndex (0,3,7),false,(60539/125000)⟩,
   ⟨areaIndex (0,3,7),true,(317581/1000000)⟩, ⟨areaIndex (0,7,8),true,(108723/1000000)⟩, ⟨areaIndex (2,7,8),true,(23059/200000)⟩,
   ⟨areaIndex (5,8,9),true,(48127/250000)⟩, ⟨areaIndex (2,5,8),true,(219561/1000000)⟩, ⟨areaIndex (1,5,9),true,(183133/500000)⟩,
   ⟨areaIndex (5,7,9),true,(46083/250000)⟩, ⟨areaIndex (0,7,9),true,(196963/1000000)⟩, ⟨areaIndex (3,7,8),true,(57929/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 29,[420, 17, 9],⟨areaIndex (3,5,7),false,(523913/1000000)⟩⟩, .regular ⟨.polynomial 30,[12, 18, 428],⟨areaIndex (3,8,9),true,(1967/6250)⟩⟩,
   .regular ⟨.polynomial 31,[27],⟨areaIndex (1,2,5),true,(190459/500000)⟩⟩, .regular ⟨.polynomial 32,[32],⟨areaIndex (3,4,5),false,(11411/40000)⟩⟩,
   .regular ⟨.polynomial 33,[5],⟨areaIndex (2,4,5),false,(171789/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[431, 451, 8, 39, 35, 450],⟨areaIndex (3,7,9),true,(4243/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[8, 17, 10, 468, 466, 445, 27],⟨areaIndex (4,5,8),true,(68583/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[432, 5, 43, 469, 432],⟨areaIndex (0,8,9),false,(379417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,5, false⟩,[433, 6, 44, 470, 21, 444],⟨areaIndex (3,5,8),true,(31633/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,5,9, true⟩,[434, 7, 45, 471, 23, 429],⟨areaIndex (5,8,9),false,(87501/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[397, 10, 42, 456, 397],⟨areaIndex (2,5,7),false,(478993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[398, 11, 43, 457, 6, 7],⟨areaIndex (4,5,7),false,(246907/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(246907/500000)⟩, ⟨areaIndex (2,5,7),false,(478993/1000000)⟩, ⟨areaIndex (5,8,9),false,(87501/250000)⟩,
   ⟨areaIndex (3,5,8),true,(31633/250000)⟩, ⟨areaIndex (0,8,9),false,(379417/1000000)⟩, ⟨areaIndex (4,5,8),true,(68583/500000)⟩,
   ⟨areaIndex (3,7,9),true,(4243/40000)⟩, ⟨areaIndex (2,4,5),false,(171789/250000)⟩, ⟨areaIndex (3,4,5),false,(11411/40000)⟩,
   ⟨areaIndex (1,2,5),true,(190459/500000)⟩, ⟨areaIndex (3,8,9),true,(1967/6250)⟩, ⟨areaIndex (3,5,7),false,(523913/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,9, false⟩,[11, 441, 23, 3, 42, 26, 22],⟨areaIndex (0,8,9),true,(234913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[433, 22, 7, 13, 38, 10, 464],⟨areaIndex (1,2,7),true,(39141/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,5, true⟩,[434, 20, 12, 5, 434],⟨areaIndex (3,5,8),false,(306879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[41, 442, 9, 26, 45, 2],⟨areaIndex (0,7,9),true,(39457/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[42, 443, 10, 27, 45, 23, 35],⟨areaIndex (2,5,7),true,(139143/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[5, 446, 447, 10, 35, 36, 458],⟨areaIndex (2,8,9),true,(107249/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[22, 23],⟨areaIndex (0,2,3),true,(182717/250000)⟩⟩, .regular ⟨.polynomial 35,[23, 446],⟨areaIndex (0,3,9),true,(708573/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[25, 449],⟨areaIndex (2,3,5),true,(143029/200000)⟩⟩, .regular ⟨.polynomial 1,[446, 5, 15],⟨areaIndex (0,3,7),false,(483777/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[447, 484, 9],⟨areaIndex (3,8,9),false,(57403/125000)⟩⟩, .regular ⟨.polynomial 38,[9, 473, 469],⟨areaIndex (1,2,3),true,(76341/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(76341/200000)⟩, ⟨areaIndex (3,8,9),false,(57403/125000)⟩, ⟨areaIndex (0,3,7),false,(483777/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(143029/200000)⟩, ⟨areaIndex (0,3,9),true,(708573/1000000)⟩, ⟨areaIndex (0,2,3),true,(182717/250000)⟩,
   ⟨areaIndex (2,8,9),true,(107249/1000000)⟩, ⟨areaIndex (2,5,7),true,(139143/500000)⟩, ⟨areaIndex (0,7,9),true,(39457/200000)⟩,
   ⟨areaIndex (3,5,8),false,(306879/1000000)⟩, ⟨areaIndex (1,2,7),true,(39141/200000)⟩, ⟨areaIndex (0,8,9),true,(234913/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 39,[15, 35, 453],⟨areaIndex (3,5,7),true,(33539/100000)⟩⟩, .regular ⟨.polynomial 40,[36, 19, 452],⟨areaIndex (3,8,9),true,(314933/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[19, 456, 455],⟨areaIndex (4,5,7),true,(161583/500000)⟩⟩, .regular ⟨.polynomial 42,[24, 472, 478, 6, 451],⟨areaIndex (2,5,9),true,(73439/500000)⟩⟩,
   .regular ⟨.polynomial 6,[31, 473, 8, 474, 454],⟨areaIndex (3,7,9),true,(106113/1000000)⟩⟩, .regular ⟨.polynomial 7,[42, 3, 491, 465, 454],⟨areaIndex (3,5,8),true,(63281/500000)⟩⟩,
   .regular ⟨.polynomial 49,[499, 9, 43, 27, 452],⟨areaIndex (0,2,5),true,(110019/1000000)⟩⟩, .regular ⟨.polynomial 50,[500, 467, 44, 39, 453],⟨areaIndex (0,5,9),true,(21277/200000)⟩⟩,
   .regular ⟨.polynomial 44,[1, 471, 492, 11, 27],⟨areaIndex (0,3,5),true,(55839/500000)⟩⟩, .regular ⟨.polynomial 45,[479, 6, 477, 8, 22],⟨areaIndex (3,4,7),true,(127863/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[26, 19, 496, 40, 8],⟨areaIndex (0,5,8),false,(312867/1000000)⟩⟩, .regular ⟨.polynomial 46,[5, 462, 9, 464, 25],⟨areaIndex (3,7,8),true,(11731/100000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(11731/100000)⟩, ⟨areaIndex (0,5,8),false,(312867/1000000)⟩, ⟨areaIndex (3,4,7),true,(127863/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(55839/500000)⟩, ⟨areaIndex (0,5,9),true,(21277/200000)⟩, ⟨areaIndex (0,2,5),true,(110019/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(63281/500000)⟩, ⟨areaIndex (3,7,9),true,(106113/1000000)⟩, ⟨areaIndex (2,5,9),true,(73439/500000)⟩,
   ⟨areaIndex (4,5,7),true,(161583/500000)⟩, ⟨areaIndex (3,8,9),true,(314933/1000000)⟩, ⟨areaIndex (3,5,7),true,(33539/100000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 12,[16, 463, 23, 7, 13],⟨areaIndex (0,7,9),true,(98889/500000)⟩⟩, .regular ⟨.polynomial 14,[473, 464, 8, 43, 14],⟨areaIndex (5,7,9),true,(46257/250000)⟩⟩,
   .regular ⟨.polynomial 47,[21, 500, 467, 19, 43, 5, 16],⟨areaIndex (2,5,8),true,(55153/250000)⟩⟩, .regular ⟨.polynomial 15,[468, 19, 466, 6, 1, 501, 17],⟨areaIndex (5,8,9),true,(48313/250000)⟩⟩,
   .regular ⟨.polynomial 55,[476, 483, 12, 478, 485, 33, 427],⟨areaIndex (4,8,9),true,(25071/250000)⟩⟩, .regular ⟨.polynomial 19,[8, 468, 9, 5, 21, 470, 461],⟨areaIndex (0,7,8),true,(109031/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[23, 469, 488, 29, 45, 24, 19],⟨areaIndex (0,2,7),true,(134877/500000)⟩⟩, .regular ⟨.polynomial 56,[505, 8, 28],⟨areaIndex (0,3,5),false,(263373/500000)⟩⟩,
   .regular ⟨.polynomial 22,[506, 2, 8],⟨areaIndex (0,3,7),true,(319341/1000000)⟩⟩, .regular ⟨.polynomial 24,[507, 470, 19],⟨areaIndex (0,8,9),false,(94801/250000)⟩⟩,
   .regular ⟨.polynomial 57,[11, 0, 6],⟨areaIndex (0,5,9),false,(498819/1000000)⟩⟩, .regular ⟨.polynomial 25,[493, 491, 13],⟨areaIndex (2,3,4),true,(313863/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(313863/1000000)⟩, ⟨areaIndex (0,5,9),false,(498819/1000000)⟩, ⟨areaIndex (0,8,9),false,(94801/250000)⟩,
   ⟨areaIndex (0,3,7),true,(319341/1000000)⟩, ⟨areaIndex (0,3,5),false,(263373/500000)⟩, ⟨areaIndex (0,2,7),true,(134877/500000)⟩,
   ⟨areaIndex (0,7,8),true,(109031/1000000)⟩, ⟨areaIndex (4,8,9),true,(25071/250000)⟩, ⟨areaIndex (5,8,9),true,(48313/250000)⟩,
   ⟨areaIndex (2,5,8),true,(55153/250000)⟩, ⟨areaIndex (5,7,9),true,(46257/250000)⟩, ⟨areaIndex (0,7,9),true,(98889/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 27,[491, 9, 41],⟨areaIndex (2,4,5),true,(225389/500000)⟩⟩, .regular ⟨.polynomial 28,[19, 13, 478],⟨areaIndex (3,5,7),true,(42109/125000)⟩⟩,
   .regular ⟨.polynomial 29,[470, 21, 12],⟨areaIndex (3,5,7),false,(261483/500000)⟩⟩, .regular ⟨.polynomial 30,[15, 22, 478],⟨areaIndex (3,8,9),true,(316423/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[16, 29, 479],⟨areaIndex (3,7,9),false,(124457/500000)⟩⟩, .regular ⟨.polynomial 58,[46, 12, 13],⟨areaIndex (4,5,9),true,(215351/500000)⟩⟩,
   .regular ⟨.polynomial 31,[30],⟨areaIndex (1,2,5),true,(76341/200000)⟩⟩, .regular ⟨.polynomial 33,[6],⟨areaIndex (2,3,4),false,(274611/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[482, 502, 11, 13, 36, 501],⟨areaIndex (3,7,9),true,(21259/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[482, 5, 44, 519, 483, 502],⟨areaIndex (2,3,8),false,(256849/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,5, false⟩,[483, 6, 45, 520, 25, 494],⟨areaIndex (3,5,8),true,(126889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,9, false⟩,[8, 488, 23, 0, 39, 27, 22],⟨areaIndex (0,8,9),true,(3682/15625)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(3682/15625)⟩, ⟨areaIndex (3,5,8),true,(126889/1000000)⟩, ⟨areaIndex (2,3,8),false,(256849/500000)⟩,
   ⟨areaIndex (3,7,9),true,(21259/200000)⟩, ⟨areaIndex (2,3,4),false,(274611/500000)⟩, ⟨areaIndex (1,2,5),true,(76341/200000)⟩,
   ⟨areaIndex (4,5,9),true,(215351/500000)⟩, ⟨areaIndex (3,7,9),false,(124457/500000)⟩, ⟨areaIndex (3,8,9),true,(316423/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(261483/500000)⟩, ⟨areaIndex (3,5,7),true,(42109/125000)⟩, ⟨areaIndex (2,4,5),true,(225389/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[480, 22, 3, 10, 36, 5, 511],⟨areaIndex (1,2,7),true,(196311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[481, 23, 4, 11, 481],⟨areaIndex (3,5,7),false,(16337/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[482, 22, 10, 3, 38, 7, 513],⟨areaIndex (1,2,8),true,(17109/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,5, true⟩,[483, 23, 11, 4, 483],⟨areaIndex (3,5,8),false,(19027/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[41, 491, 7, 28, 44, 4],⟨areaIndex (0,7,9),true,(198041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,3, true⟩,[42, 492, 8, 29, 7, 510],⟨areaIndex (2,3,7),false,(63671/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(63671/250000)⟩, ⟨areaIndex (0,7,9),true,(198041/1000000)⟩, ⟨areaIndex (3,5,8),false,(19027/62500)⟩,
   ⟨areaIndex (1,2,8),true,(17109/62500)⟩, ⟨areaIndex (3,5,7),false,(16337/31250)⟩, ⟨areaIndex (1,2,7),true,(196311/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(182717/250000)⟩, ⟨areaIndex (0,3,5),false,(263373/500000)⟩,
   ⟨areaIndex (0,3,7),true,(319341/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(708573/1000000)⟩,
   ⟨areaIndex (0,5,9),false,(498819/1000000)⟩, ⟨areaIndex (0,7,9),true,(198041/1000000)⟩, ⟨areaIndex (1,2,5),true,(76341/200000)⟩,
   ⟨areaIndex (1,2,7),true,(196311/1000000)⟩, ⟨areaIndex (1,2,8),true,(17109/62500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(313863/1000000)⟩, ⟨areaIndex (2,3,4),false,(274611/500000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,7),false,(63671/250000)⟩, ⟨areaIndex (2,3,8),false,(256849/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(55153/250000)⟩,
   ⟨areaIndex (3,4,7),true,(127863/1000000)⟩, ⟨areaIndex (3,5,7),false,(16337/31250)⟩, ⟨areaIndex (3,5,8),false,(19027/62500)⟩,
   ⟨areaIndex (3,7,8),true,(11731/100000)⟩, ⟨areaIndex (3,7,9),true,(21259/200000)⟩, ⟨areaIndex (3,7,9),false,(124457/500000)⟩,
   ⟨areaIndex (3,8,9),true,(316423/1000000)⟩, ⟨areaIndex (4,5,9),true,(215351/500000)⟩, ⟨areaIndex (5,8,9),true,(48313/250000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hsub : exported.all (state40.contains) = true := by decide +kernel
  intro e he
  exact hb41 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmmmmpStage0
