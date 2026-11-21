module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmpmppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmppmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(692393/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(135963/200000)), ((42747/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((352771/1000000),(907/1000)), ((154287/1000000),(397021/500000)), ((21133/200000),(574993/1000000)), ((4883/20000),(868573/1000000)), ((71/100),(1)), ((119863/1000000),(562083/1000000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (1,4,5),false,(135963/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,3),false,(881585595239/1000000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(122059557801/1000000000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (135963/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (122059557801/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,5,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,5,7,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,0,1,3,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 2 1 3 5 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 7 2 3 5 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 5 9 0 1 3 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 5 9 0 2 3 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,1,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,2,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,3,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,5,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (3,5,7,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (3,5,8,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def terms22 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-105741/100000),[(1,3,5)]), ((-105741/100000),[(1,5,9)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 5 1 2 9 3 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms27 : SignedPoly := [((1),[(0,5,7),(5,7,9)]), ((1023/1000),[(0,5,7)]), ((-1023/1000),[(0,5,9)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 9) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms28 : SignedPoly := [((1),[(1,3,8),(3,8,9)]), ((-1023/1000),[(1,3,8)]), ((-1023/1000),[(1,8,9)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,1,3) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,2,3) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,3,4) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,3,5) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,3,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (3,8,9) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (5,7,9) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 4 8 1 3 5 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 7 9 1 2 3 5

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,3,5,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (4,5,8,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def terms42 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms43 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .fan (1,5,7) 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def terms45 : SignedPoly := [((-1),[(0,1,7),(0,7,9)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,9)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation46 : Relation := .fan (0,1,4) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 7 9 0 2 3 5

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,3,7,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def terms49 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   clause22_holds S hbox hs,
   clause23_holds S hbox hs,
   clause24_holds S hbox hs,
   clause25_holds S hbox hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   clause42_holds S hs,
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   clause45_holds S hs,
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   clause49_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 33, 20],⟨areaIndex (1,5,7),false,(804171/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 21, 17],⟨areaIndex (5,7,9),false,(628107/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 21, 11],⟨areaIndex (3,8,9),false,(628107/1000000)⟩⟩, .regular ⟨.polynomial 3,[40, 27, 38, 29, 9],⟨areaIndex (2,5,9),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 4,[42, 22, 38, 28, 6],⟨areaIndex (1,3,9),true,(133709/1000000)⟩⟩, .regular ⟨.polynomial 5,[24, 21, 23, 22, 2],⟨areaIndex (3,5,7),true,(58263/500000)⟩⟩,
   .regular ⟨.polynomial 6,[56, 24, 50, 34, 11],⟨areaIndex (0,5,9),true,(3983/40000)⟩⟩, .regular ⟨.polynomial 7,[44, 25, 41, 3, 9],⟨areaIndex (1,5,9),true,(35667/250000)⟩⟩,
   .regular ⟨.polynomial 8,[42, 19, 37, 2, 7],⟨areaIndex (3,5,8),true,(46867/500000)⟩⟩, .regular ⟨.polynomial 9,[43, 18, 1, 0, 9],⟨areaIndex (1,5,8),true,(19141/200000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 19, 28, 21, 8],⟨areaIndex (3,5,8),true,(120009/1000000)⟩⟩, .regular ⟨.polynomial 11,[46, 29, 3, 35, 15],⟨areaIndex (2,5,9),true,(22107/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(22107/200000)⟩, ⟨areaIndex (3,5,8),true,(120009/1000000)⟩, ⟨areaIndex (1,5,8),true,(19141/200000)⟩,
   ⟨areaIndex (3,5,8),true,(46867/500000)⟩, ⟨areaIndex (1,5,9),true,(35667/250000)⟩, ⟨areaIndex (0,5,9),true,(3983/40000)⟩,
   ⟨areaIndex (3,5,7),true,(58263/500000)⟩, ⟨areaIndex (1,3,9),true,(133709/1000000)⟩, ⟨areaIndex (2,5,9),true,(52731/500000)⟩,
   ⟨areaIndex (3,8,9),false,(628107/1000000)⟩, ⟨areaIndex (5,7,9),false,(628107/1000000)⟩, ⟨areaIndex (1,5,7),false,(804171/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[46, 58, 30, 64, 7, 59, 20],⟨areaIndex (1,5,9),true,(160527/1000000)⟩⟩, .regular ⟨.polynomial 13,[31, 49, 1, 46, 37, 43, 15],⟨areaIndex (1,7,9),true,(104379/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[65, 24, 47, 7, 57, 1, 14],⟨areaIndex (0,1,7),true,(7833/62500)⟩⟩, .regular ⟨.polynomial 15,[63, 25, 40, 8, 58, 3, 15],⟨areaIndex (0,2,7),true,(119617/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 59, 49],⟨areaIndex (0,1,3),true,(9729/31250)⟩⟩, .regular ⟨.polynomial 17,[1, 60, 42],⟨areaIndex (0,2,3),true,(305617/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[60, 57, 7],⟨areaIndex (0,3,5),true,(306009/1000000)⟩⟩, .regular ⟨.polynomial 19,[9, 46, 30],⟨areaIndex (1,5,7),true,(56341/200000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 20, 36],⟨areaIndex (5,7,9),false,(604581/1000000)⟩⟩, .regular ⟨.polynomial 21,[10, 21, 30],⟨areaIndex (3,8,9),false,(300549/500000)⟩⟩,
   .regular ⟨.polynomial 22,[67],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩, .regular ⟨.polynomial 23,[36],⟨areaIndex (2,5,9),false,(721/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (3,8,9),false,(300549/500000)⟩,
   ⟨areaIndex (5,7,9),false,(604581/1000000)⟩, ⟨areaIndex (1,5,7),true,(56341/200000)⟩, ⟨areaIndex (0,3,5),true,(306009/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(305617/1000000)⟩, ⟨areaIndex (0,1,3),true,(9729/31250)⟩, ⟨areaIndex (0,2,7),true,(119617/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(7833/62500)⟩, ⟨areaIndex (1,7,9),true,(104379/1000000)⟩, ⟨areaIndex (1,5,9),true,(160527/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[37],⟨areaIndex (3,4,9),false,(601137/1000000)⟩⟩, .regular ⟨.polynomial 25,[48],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[44],⟨areaIndex (3,4,5),false,(186137/1000000)⟩⟩, .support 26 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (105741/100000)⟩ [61, 1] ⟨areaIndex (1,5,9),true,(35477/200000)⟩,
   .support 27 ⟨areaIndex (0,5,7), areaIndex (5,7,9), areaIndex (0,5,9), (1023/1000)⟩ [68, 7] ⟨areaIndex (0,5,9),true,(57057/500000)⟩, .support 28 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [61, 7] ⟨areaIndex (1,8,9),true,(14383/125000)⟩,
   .regular ⟨.polynomial 29,[53],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[8, 64, 74, 16, 78, 68, 0],⟨areaIndex (2,5,7),false,(25961/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[9, 65, 75, 17, 13, 66],⟨areaIndex (3,5,7),true,(32247/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[10, 66, 76, 18, 4, 5, 7],⟨areaIndex (5,7,9),false,(136619/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[39, 1, 14, 67, 69, 58, 22],⟨areaIndex (2,7,9),true,(47323/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[38, 49, 25, 66, 21, 47, 45],⟨areaIndex (7,8,9),true,(120001/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(120001/1000000)⟩, ⟨areaIndex (2,7,9),true,(47323/500000)⟩, ⟨areaIndex (5,7,9),false,(136619/250000)⟩,
   ⟨areaIndex (3,5,7),true,(32247/250000)⟩, ⟨areaIndex (2,5,7),false,(25961/40000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,8,9),true,(14383/125000)⟩, ⟨areaIndex (0,5,9),true,(57057/500000)⟩, ⟨areaIndex (1,5,9),true,(35477/200000)⟩,
   ⟨areaIndex (3,4,5),false,(186137/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,4,9),false,(601137/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[11, 48, 52, 58, 68, 67, 6],⟨areaIndex (1,7,8),true,(31297/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[11, 47, 53, 4, 20, 87, 86],⟨areaIndex (0,1,7),true,(85193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[12, 48, 54, 5, 20, 85, 84],⟨areaIndex (0,2,7),true,(168361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[13, 48, 54, 28, 13],⟨areaIndex (3,8,9),false,(35883/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[0, 4, 56, 57, 29, 58],⟨areaIndex (3,5,7),true,(131857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[7, 5, 50, 52, 64, 63, 62],⟨areaIndex (3,4,8),true,(124653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[8, 6, 51, 53, 1, 60],⟨areaIndex (3,5,8),true,(28109/200000)⟩⟩, .regular ⟨.polynomial 30,[5, 86, 76],⟨areaIndex (0,1,3),true,(178193/500000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 87, 69],⟨areaIndex (0,2,3),true,(354361/1000000)⟩⟩, .regular ⟨.polynomial 32,[87, 86, 3],⟨areaIndex (0,3,4),true,(310653/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[88, 85, 3],⟨areaIndex (0,3,5),true,(65309/200000)⟩⟩, .regular ⟨.polynomial 34,[80, 10, 64],⟨areaIndex (1,3,8),true,(77797/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(77797/250000)⟩, ⟨areaIndex (0,3,5),true,(65309/200000)⟩, ⟨areaIndex (0,3,4),true,(310653/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(354361/1000000)⟩, ⟨areaIndex (0,1,3),true,(178193/500000)⟩, ⟨areaIndex (3,5,8),true,(28109/200000)⟩,
   ⟨areaIndex (3,4,8),true,(124653/1000000)⟩, ⟨areaIndex (3,5,7),true,(131857/1000000)⟩, ⟨areaIndex (3,8,9),false,(35883/62500)⟩,
   ⟨areaIndex (0,2,7),true,(168361/1000000)⟩, ⟨areaIndex (0,1,7),true,(85193/500000)⟩, ⟨areaIndex (1,7,8),true,(31297/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 2,[22, 5, 57],⟨areaIndex (3,8,9),false,(69199/125000)⟩⟩, .regular ⟨.polynomial 35,[66, 65, 13],⟨areaIndex (3,8,9),true,(306001/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[61, 59, 14],⟨areaIndex (5,7,9),true,(306001/1000000)⟩⟩, .regular ⟨.polynomial 37,[103, 85, 101, 89, 28],⟨areaIndex (1,2,5),true,(101513/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[0, 76, 87, 78, 28],⟨areaIndex (1,2,3),true,(102611/1000000)⟩⟩, .regular ⟨.polynomial 4,[0, 71, 87, 77, 22],⟨areaIndex (1,3,9),true,(149673/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 70, 72, 71, 5],⟨areaIndex (3,5,7),true,(70099/500000)⟩⟩, .regular ⟨.polynomial 6,[105, 73, 8, 27, 60],⟨areaIndex (0,5,9),true,(123681/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[90, 65, 28, 13, 30],⟨areaIndex (1,5,8),true,(28417/250000)⟩⟩, .regular ⟨.polynomial 10,[2, 66, 75, 68, 23],⟨areaIndex (3,5,8),true,(35491/250000)⟩⟩,
   .regular ⟨.polynomial 11,[93, 76, 30, 82, 62],⟨areaIndex (2,5,9),true,(115121/1000000)⟩⟩, .regular ⟨.polynomial 38,[77, 90, 31, 17, 5, 73, 64],⟨areaIndex (4,8,9),true,(101571/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(101571/1000000)⟩, ⟨areaIndex (2,5,9),true,(115121/1000000)⟩, ⟨areaIndex (3,5,8),true,(35491/250000)⟩,
   ⟨areaIndex (1,5,8),true,(28417/250000)⟩, ⟨areaIndex (0,5,9),true,(123681/1000000)⟩, ⟨areaIndex (3,5,7),true,(70099/500000)⟩,
   ⟨areaIndex (1,3,9),true,(149673/1000000)⟩, ⟨areaIndex (1,2,3),true,(102611/1000000)⟩, ⟨areaIndex (1,2,5),true,(101513/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(306001/1000000)⟩, ⟨areaIndex (3,8,9),true,(306001/1000000)⟩, ⟨areaIndex (3,8,9),false,(69199/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 14,[16, 9, 93, 4, 103, 32, 34],⟨areaIndex (0,1,7),true,(43529/250000)⟩⟩, .regular ⟨.polynomial 39,[8, 10, 95, 26, 9, 77, 30],⟨areaIndex (1,7,9),true,(58723/500000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 105, 95],⟨areaIndex (0,1,3),true,(90029/250000)⟩⟩, .regular ⟨.polynomial 19,[6, 26, 74],⟨areaIndex (1,5,7),true,(20741/62500)⟩⟩,
   .regular ⟨.polynomial 40,[33, 65, 82],⟨areaIndex (2,5,9),false,(707323/1000000)⟩⟩, .regular ⟨.polynomial 21,[7, 39, 74],⟨areaIndex (3,8,9),false,(552173/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[80, 6, 75],⟨areaIndex (4,5,9),true,(287571/1000000)⟩⟩, .regular ⟨.polynomial 22,[21],⟨areaIndex (0,1,3),false,(689347/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[1],⟨areaIndex (3,4,9),false,(296283/500000)⟩⟩, .support 42 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [109, 37] ⟨areaIndex (0,2,5),true,(101993/1000000)⟩,
   .support 27 ⟨areaIndex (0,5,7), areaIndex (5,7,9), areaIndex (0,5,9), (1023/1000)⟩ [110, 36] ⟨areaIndex (0,5,9),true,(129961/1000000)⟩, .support 28 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [23, 5] ⟨areaIndex (1,8,9),true,(143221/1000000)⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(143221/1000000)⟩, ⟨areaIndex (0,5,9),true,(129961/1000000)⟩, ⟨areaIndex (0,2,5),true,(101993/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(296283/500000)⟩, ⟨areaIndex (0,1,3),false,(689347/1000000)⟩, ⟨areaIndex (4,5,9),true,(287571/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(552173/1000000)⟩, ⟨areaIndex (2,5,9),false,(707323/1000000)⟩, ⟨areaIndex (1,5,7),true,(20741/62500)⟩,
   ⟨areaIndex (0,1,3),true,(90029/250000)⟩, ⟨areaIndex (1,7,9),true,(58723/500000)⟩, ⟨areaIndex (0,1,7),true,(43529/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 43,[19],⟨areaIndex (1,2,5),true,(102611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[5, 106, 116, 12, 3, 0, 42],⟨areaIndex (2,5,7),false,(63467/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[6, 107, 117, 13, 3, 46, 48],⟨areaIndex (5,7,9),false,(66661/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[80, 20, 11, 108, 110, 99, 16],⟨areaIndex (2,7,9),true,(95077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[79, 90, 19, 107, 14, 88, 25],⟨areaIndex (7,8,9),true,(125483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[8, 89, 93, 99, 29, 108, 5],⟨areaIndex (1,7,8),true,(1081/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[52, 27, 94, 23, 15, 128, 127],⟨areaIndex (0,1,7),true,(196841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[53, 28, 95, 24, 34, 9, 125],⟨areaIndex (0,2,7),true,(195667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[54, 29, 96, 25, 27, 7, 115],⟨areaIndex (1,2,7),true,(97871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[55, 90, 31, 23, 115, 53],⟨areaIndex (1,5,8),true,(28497/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[16, 5, 98, 99, 24, 100],⟨areaIndex (3,5,7),true,(140797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[8, 6, 92, 94, 106, 105, 104],⟨areaIndex (3,4,8),true,(31359/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(31359/250000)⟩, ⟨areaIndex (3,5,7),true,(140797/1000000)⟩, ⟨areaIndex (1,5,8),true,(28497/250000)⟩,
   ⟨areaIndex (1,2,7),true,(97871/1000000)⟩, ⟨areaIndex (0,2,7),true,(195667/1000000)⟩, ⟨areaIndex (0,1,7),true,(196841/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(1081/8000)⟩, ⟨areaIndex (7,8,9),true,(125483/1000000)⟩, ⟨areaIndex (2,7,9),true,(95077/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(66661/125000)⟩, ⟨areaIndex (2,5,7),false,(63467/100000)⟩, ⟨areaIndex (1,2,5),true,(102611/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[9, 7, 93, 95, 1, 102],⟨areaIndex (3,5,8),true,(7279/50000)⟩⟩, .regular ⟨.polynomial 30,[6, 128, 118],⟨areaIndex (0,1,3),true,(382841/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 129, 111],⟨areaIndex (0,2,3),true,(381667/1000000)⟩⟩, .regular ⟨.polynomial 32,[129, 128, 3],⟨areaIndex (0,3,4),true,(77859/250000)⟩⟩,
   .regular ⟨.polynomial 34,[121, 10, 105],⟨areaIndex (1,3,8),true,(2569/8000)⟩⟩, .regular ⟨.polynomial 44,[7, 11, 100],⟨areaIndex (1,5,7),true,(342113/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[64, 5, 99],⟨areaIndex (3,8,9),false,(548557/1000000)⟩⟩, .regular ⟨.polynomial 35,[108, 107, 14],⟨areaIndex (3,8,9),true,(311483/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[103, 101, 15],⟨areaIndex (5,7,9),true,(311483/1000000)⟩⟩, .regular ⟨.polynomial 37,[145, 127, 143, 40, 25],⟨areaIndex (1,2,5),true,(107471/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[0, 118, 129, 120, 29],⟨areaIndex (1,2,3),true,(52689/500000)⟩⟩, .regular ⟨.polynomial 4,[0, 113, 129, 119, 64],⟨areaIndex (1,3,9),true,(15179/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(15179/100000)⟩, ⟨areaIndex (1,2,3),true,(52689/500000)⟩, ⟨areaIndex (1,2,5),true,(107471/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(311483/1000000)⟩, ⟨areaIndex (3,8,9),true,(311483/1000000)⟩, ⟨areaIndex (3,8,9),false,(548557/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(342113/1000000)⟩, ⟨areaIndex (1,3,8),true,(2569/8000)⟩, ⟨areaIndex (0,3,4),true,(77859/250000)⟩,
   ⟨areaIndex (0,2,3),true,(381667/1000000)⟩, ⟨areaIndex (0,1,3),true,(382841/1000000)⟩, ⟨areaIndex (3,5,8),true,(7279/50000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 5,[11, 112, 114, 113, 5],⟨areaIndex (3,5,7),true,(71169/500000)⟩⟩, .regular ⟨.polynomial 9,[131, 106, 69, 12, 71],⟨areaIndex (1,5,8),true,(114803/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 107, 116, 109, 23],⟨areaIndex (3,5,8),true,(18231/125000)⟩⟩, .regular ⟨.polynomial 13,[117, 18, 40, 132, 123, 9, 68],⟨areaIndex (1,7,9),true,(121769/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[118, 131, 72, 16, 4, 114, 105],⟨areaIndex (4,8,9),true,(10191/100000)⟩⟩, .regular ⟨.polynomial 21,[2, 75, 110],⟨areaIndex (3,8,9),false,(548289/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[116, 1, 111],⟨areaIndex (4,5,9),true,(28791/100000)⟩⟩, .regular ⟨.polynomial 22,[15],⟨areaIndex (0,1,3),false,(172141/250000)⟩⟩,
   .regular ⟨.polynomial 24,[1],⟨areaIndex (3,4,9),false,(592227/1000000)⟩⟩, .support 42 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [145, 31] ⟨areaIndex (0,2,5),true,(26477/250000)⟩,
   .support 27 ⟨areaIndex (0,5,7), areaIndex (5,7,9), areaIndex (0,5,9), (1023/1000)⟩ [146, 31] ⟨areaIndex (0,5,9),true,(133557/1000000)⟩, .support 28 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [18, 5] ⟨areaIndex (1,8,9),true,(74507/500000)⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(74507/500000)⟩, ⟨areaIndex (0,5,9),true,(133557/1000000)⟩, ⟨areaIndex (0,2,5),true,(26477/250000)⟩,
   ⟨areaIndex (3,4,9),false,(592227/1000000)⟩, ⟨areaIndex (0,1,3),false,(172141/250000)⟩, ⟨areaIndex (4,5,9),true,(28791/100000)⟩,
   ⟨areaIndex (3,8,9),false,(548289/1000000)⟩, ⟨areaIndex (4,8,9),true,(10191/100000)⟩, ⟨areaIndex (1,7,9),true,(121769/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(18231/125000)⟩, ⟨areaIndex (1,5,8),true,(114803/1000000)⟩, ⟨areaIndex (3,5,7),true,(71169/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[4, 141, 151, 29, 157, 115],⟨areaIndex (0,7,9),false,(561949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[5, 142, 152, 30, 3, 15, 78],⟨areaIndex (2,5,7),false,(25327/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[6, 143, 153, 31, 3, 82, 84],⟨areaIndex (5,7,9),false,(532513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[114, 125, 13, 142, 11, 123, 18],⟨areaIndex (7,8,9),true,(15853/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[7, 124, 128, 134, 23, 143, 4],⟨areaIndex (1,7,8),true,(137619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[87, 20, 129, 16, 27, 163, 162],⟨areaIndex (0,1,7),true,(103847/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[88, 21, 130, 17, 27, 8, 160],⟨areaIndex (0,2,7),true,(41751/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[89, 22, 131, 18, 20, 21, 150],⟨areaIndex (1,2,7),true,(99607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[90, 125, 24, 17, 150, 88],⟨areaIndex (1,5,8),true,(114863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[15, 5, 133, 134, 18, 135],⟨areaIndex (3,5,7),true,(142453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[7, 6, 127, 129, 141, 140, 139],⟨areaIndex (3,4,8),true,(125483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[8, 7, 128, 130, 1, 137],⟨areaIndex (3,5,8),true,(146081/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(146081/1000000)⟩, ⟨areaIndex (3,4,8),true,(125483/1000000)⟩, ⟨areaIndex (3,5,7),true,(142453/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(114863/1000000)⟩, ⟨areaIndex (1,2,7),true,(99607/1000000)⟩, ⟨areaIndex (0,2,7),true,(41751/200000)⟩,
   ⟨areaIndex (0,1,7),true,(103847/500000)⟩, ⟨areaIndex (1,7,8),true,(137619/1000000)⟩, ⟨areaIndex (7,8,9),true,(15853/125000)⟩,
   ⟨areaIndex (5,7,9),false,(532513/1000000)⟩, ⟨areaIndex (2,5,7),false,(25327/40000)⟩, ⟨areaIndex (0,7,9),false,(561949/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 30,[6, 163, 153],⟨areaIndex (0,1,3),true,(196847/500000)⟩⟩, .regular ⟨.polynomial 31,[6, 164, 146],⟨areaIndex (0,2,3),true,(78951/200000)⟩⟩,
   .regular ⟨.polynomial 32,[164, 163, 3],⟨areaIndex (0,3,4),true,(311483/1000000)⟩⟩, .regular ⟨.polynomial 34,[156, 10, 140],⟨areaIndex (1,3,8),true,(323619/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[7, 11, 135],⟨areaIndex (1,5,7),true,(172741/500000)⟩⟩, .regular ⟨.polynomial 2,[99, 5, 134],⟨areaIndex (3,8,9),false,(68507/125000)⟩⟩,
   .regular ⟨.polynomial 35,[143, 142, 14],⟨areaIndex (3,8,9),true,(39103/125000)⟩⟩, .regular ⟨.polynomial 36,[138, 136, 15],⟨areaIndex (5,7,9),true,(39103/125000)⟩⟩,
   .regular ⟨.polynomial 37,[180, 162, 178, 33, 24],⟨areaIndex (1,2,5),true,(53983/500000)⟩⟩, .regular ⟨.polynomial 3,[0, 153, 164, 155, 64],⟨areaIndex (1,2,3),true,(105443/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 148, 164, 154, 99],⟨areaIndex (1,3,9),true,(949/6250)⟩⟩, .regular ⟨.polynomial 5,[11, 147, 149, 148, 5],⟨areaIndex (3,5,7),true,(142553/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(142553/1000000)⟩, ⟨areaIndex (1,3,9),true,(949/6250)⟩, ⟨areaIndex (1,2,3),true,(105443/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(53983/500000)⟩, ⟨areaIndex (5,7,9),true,(39103/125000)⟩, ⟨areaIndex (3,8,9),true,(39103/125000)⟩,
   ⟨areaIndex (3,8,9),false,(68507/125000)⟩, ⟨areaIndex (1,5,7),true,(172741/500000)⟩, ⟨areaIndex (1,3,8),true,(323619/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(311483/1000000)⟩, ⟨areaIndex (0,2,3),true,(78951/200000)⟩, ⟨areaIndex (0,1,3),true,(196847/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 9,[166, 141, 104, 12, 106],⟨areaIndex (1,5,8),true,(22983/200000)⟩⟩, .regular ⟨.polynomial 10,[1, 142, 151, 144, 22],⟨areaIndex (3,5,8),true,(73049/500000)⟩⟩,
   .regular ⟨.polynomial 13,[152, 18, 75, 167, 158, 9, 103],⟨areaIndex (1,7,9),true,(123443/1000000)⟩⟩, .regular ⟨.polynomial 38,[153, 166, 107, 16, 4, 149, 140],⟨areaIndex (4,8,9),true,(101923/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 110, 145],⟨areaIndex (3,8,9),false,(548039/1000000)⟩⟩, .regular ⟨.polynomial 41,[151, 1, 146],⟨areaIndex (4,5,9),true,(287923/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[15],⟨areaIndex (0,1,3),false,(688517/1000000)⟩⟩, .regular ⟨.polynomial 24,[1],⟨areaIndex (3,4,9),false,(296107/500000)⟩⟩,
   .support 42 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [180, 30] ⟨areaIndex (0,2,5),true,(21263/200000)⟩, .support 45 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [27, 32] ⟨areaIndex (0,1,9),true,(23401/250000)⟩,
   .support 27 ⟨areaIndex (0,5,7), areaIndex (5,7,9), areaIndex (0,5,9), (1023/1000)⟩ [182, 31] ⟨areaIndex (0,5,9),true,(133769/1000000)⟩, .support 28 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [19, 6] ⟨areaIndex (1,8,9),true,(601/4000)⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(601/4000)⟩, ⟨areaIndex (0,5,9),true,(133769/1000000)⟩, ⟨areaIndex (0,1,9),true,(23401/250000)⟩,
   ⟨areaIndex (0,2,5),true,(21263/200000)⟩, ⟨areaIndex (3,4,9),false,(296107/500000)⟩, ⟨areaIndex (0,1,3),false,(688517/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(287923/1000000)⟩, ⟨areaIndex (3,8,9),false,(548039/1000000)⟩, ⟨areaIndex (4,8,9),true,(101923/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(123443/1000000)⟩, ⟨areaIndex (3,5,8),true,(73049/500000)⟩, ⟨areaIndex (1,5,8),true,(22983/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[5, 177, 187, 30, 2, 151],⟨areaIndex (0,7,9),false,(140463/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[6, 178, 188, 31, 4, 16, 114],⟨areaIndex (2,5,7),false,(126607/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[7, 179, 189, 32, 3, 118, 120],⟨areaIndex (5,7,9),false,(532467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[150, 161, 14, 178, 12, 159, 19],⟨areaIndex (7,8,9),true,(127237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[8, 160, 164, 170, 24, 179, 4],⟨areaIndex (1,7,8),true,(69103/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[123, 21, 165, 17, 28, 199, 7],⟨areaIndex (0,1,7),true,(212611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[124, 22, 166, 18, 28, 9, 196],⟨areaIndex (0,2,7),true,(6703/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[125, 23, 167, 19, 21, 22, 186],⟨areaIndex (1,2,7),true,(99713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[126, 161, 25, 18, 186, 124],⟨areaIndex (1,5,8),true,(114919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[16, 5, 169, 170, 19, 171],⟨areaIndex (3,5,7),true,(142561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[7, 6, 163, 165, 177, 176, 175],⟨areaIndex (3,4,8),true,(62743/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[8, 7, 164, 166, 1, 173],⟨areaIndex (3,5,8),true,(2283/15625)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(2283/15625)⟩, ⟨areaIndex (3,4,8),true,(62743/500000)⟩, ⟨areaIndex (3,5,7),true,(142561/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(114919/1000000)⟩, ⟨areaIndex (1,2,7),true,(99713/1000000)⟩, ⟨areaIndex (0,2,7),true,(6703/31250)⟩,
   ⟨areaIndex (0,1,7),true,(212611/1000000)⟩, ⟨areaIndex (1,7,8),true,(69103/500000)⟩, ⟨areaIndex (7,8,9),true,(127237/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(532467/1000000)⟩, ⟨areaIndex (2,5,7),false,(126607/200000)⟩, ⟨areaIndex (0,7,9),false,(140463/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 30,[6, 199, 189],⟨areaIndex (0,1,3),true,(398611/1000000)⟩⟩, .regular ⟨.polynomial 31,[6, 200, 182],⟨areaIndex (0,2,3),true,(25031/62500)⟩⟩,
   .regular ⟨.polynomial 32,[200, 199, 3],⟨areaIndex (0,3,4),true,(155743/500000)⟩⟩, .regular ⟨.polynomial 34,[192, 10, 176],⟨areaIndex (1,3,8),true,(162103/500000)⟩⟩,
   .regular ⟨.polynomial 44,[7, 11, 171],⟨areaIndex (1,5,7),true,(2769/8000)⟩⟩, .regular ⟨.polynomial 2,[135, 5, 170],⟨areaIndex (3,8,9),false,(21921/40000)⟩⟩,
   .regular ⟨.polynomial 35,[179, 178, 14],⟨areaIndex (3,8,9),true,(313237/1000000)⟩⟩, .regular ⟨.polynomial 36,[174, 172, 15],⟨areaIndex (5,7,9),true,(313237/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[216, 198, 214, 34, 25],⟨areaIndex (1,2,5),true,(107983/1000000)⟩⟩, .regular ⟨.polynomial 3,[0, 189, 200, 191, 100],⟨areaIndex (1,2,3),true,(52723/500000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 184, 200, 190, 135],⟨areaIndex (1,3,9),true,(75921/500000)⟩⟩, .regular ⟨.polynomial 5,[11, 183, 185, 184, 5],⟨areaIndex (3,5,7),true,(142567/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(142567/1000000)⟩, ⟨areaIndex (1,3,9),true,(75921/500000)⟩, ⟨areaIndex (1,2,3),true,(52723/500000)⟩,
   ⟨areaIndex (1,2,5),true,(107983/1000000)⟩, ⟨areaIndex (5,7,9),true,(313237/1000000)⟩, ⟨areaIndex (3,8,9),true,(313237/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(21921/40000)⟩, ⟨areaIndex (1,5,7),true,(2769/8000)⟩, ⟨areaIndex (1,3,8),true,(162103/500000)⟩,
   ⟨areaIndex (0,3,4),true,(155743/500000)⟩, ⟨areaIndex (0,2,3),true,(25031/62500)⟩, ⟨areaIndex (0,1,3),true,(398611/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 9,[202, 177, 140, 12, 142],⟨areaIndex (1,5,8),true,(57461/500000)⟩⟩, .regular ⟨.polynomial 10,[1, 178, 187, 180, 22],⟨areaIndex (3,5,8),true,(146113/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[188, 18, 111, 203, 194, 9, 139],⟨areaIndex (1,7,9),true,(12359/100000)⟩⟩, .regular ⟨.polynomial 38,[189, 202, 143, 16, 4, 185, 176],⟨areaIndex (4,8,9),true,(25481/250000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 146, 181],⟨areaIndex (3,8,9),false,(68503/125000)⟩⟩, .regular ⟨.polynomial 41,[187, 1, 182],⟨areaIndex (4,5,9),true,(71981/250000)⟩⟩,
   .regular ⟨.polynomial 22,[15],⟨areaIndex (0,1,3),false,(344257/500000)⟩⟩, .regular ⟨.polynomial 24,[1],⟨areaIndex (3,4,9),false,(592213/1000000)⟩⟩,
   .support 42 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [216, 30] ⟨areaIndex (0,2,5),true,(53177/500000)⟩, .support 45 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [27, 32] ⟨areaIndex (0,1,9),true,(599/6250)⟩,
   .support 27 ⟨areaIndex (0,5,7), areaIndex (5,7,9), areaIndex (0,5,9), (1023/1000)⟩ [218, 31] ⟨areaIndex (0,5,9),true,(133781/1000000)⟩, .support 28 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [19, 6] ⟨areaIndex (1,8,9),true,(150527/1000000)⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(150527/1000000)⟩, ⟨areaIndex (0,5,9),true,(133781/1000000)⟩, ⟨areaIndex (0,1,9),true,(599/6250)⟩,
   ⟨areaIndex (0,2,5),true,(53177/500000)⟩, ⟨areaIndex (3,4,9),false,(592213/1000000)⟩, ⟨areaIndex (0,1,3),false,(344257/500000)⟩,
   ⟨areaIndex (4,5,9),true,(71981/250000)⟩, ⟨areaIndex (3,8,9),false,(68503/125000)⟩, ⟨areaIndex (4,8,9),true,(25481/250000)⟩,
   ⟨areaIndex (1,7,9),true,(12359/100000)⟩, ⟨areaIndex (3,5,8),true,(146113/1000000)⟩, ⟨areaIndex (1,5,8),true,(57461/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[5, 213, 223, 30, 2, 187],⟨areaIndex (0,7,9),false,(561549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[6, 214, 224, 31, 4, 16, 150],⟨areaIndex (2,5,7),false,(316513/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[7, 215, 225, 32, 3, 154, 156],⟨areaIndex (5,7,9),false,(106493/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[186, 197, 14, 214, 12, 195, 19],⟨areaIndex (7,8,9),true,(127313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[8, 196, 200, 206, 24, 215, 4],⟨areaIndex (1,7,8),true,(69171/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[159, 21, 201, 17, 28, 235, 7],⟨areaIndex (0,1,7),true,(21513/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[160, 22, 202, 18, 28, 9, 232],⟨areaIndex (0,2,7),true,(13559/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[161, 23, 203, 19, 21, 22, 222],⟨areaIndex (1,2,7),true,(99723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[162, 197, 25, 18, 222, 160],⟨areaIndex (1,5,8),true,(114923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[6, 5, 198, 200, 21, 207],⟨areaIndex (3,5,8),true,(73057/500000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 233, 223],⟨areaIndex (0,1,3),true,(40113/100000)⟩⟩, .regular ⟨.polynomial 31,[4, 234, 216],⟨areaIndex (0,2,3),true,(6296/15625)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(6296/15625)⟩, ⟨areaIndex (0,1,3),true,(40113/100000)⟩, ⟨areaIndex (3,5,8),true,(73057/500000)⟩,
   ⟨areaIndex (1,5,8),true,(114923/1000000)⟩, ⟨areaIndex (1,2,7),true,(99723/1000000)⟩, ⟨areaIndex (0,2,7),true,(13559/62500)⟩,
   ⟨areaIndex (0,1,7),true,(21513/100000)⟩, ⟨areaIndex (1,7,8),true,(69171/500000)⟩, ⟨areaIndex (7,8,9),true,(127313/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(106493/200000)⟩, ⟨areaIndex (2,5,7),false,(316513/500000)⟩, ⟨areaIndex (0,7,9),false,(561549/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 33,[234, 231, 2],⟨areaIndex (0,3,5),true,(166057/500000)⟩⟩, .regular ⟨.polynomial 34,[226, 8, 210],⟨areaIndex (1,3,8),true,(162171/500000)⟩⟩,
   .regular ⟨.polynomial 44,[5, 9, 205],⟨areaIndex (1,5,7),true,(69253/200000)⟩⟩, .regular ⟨.polynomial 2,[169, 5, 204],⟨areaIndex (3,8,9),false,(548023/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[207, 205, 12],⟨areaIndex (5,7,9),true,(313313/1000000)⟩⟩, .regular ⟨.polynomial 5,[7, 213, 215, 214, 1],⟨areaIndex (3,5,7),true,(17821/125000)⟩⟩,
   .regular ⟨.polynomial 13,[216, 10, 139, 231, 222, 3, 167],⟨areaIndex (1,7,9),true,(30903/250000)⟩⟩, .support 42 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [239, 17] ⟨areaIndex (0,2,5),true,(26589/250000)⟩,
   .support 45 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [14, 19] ⟨areaIndex (0,1,9),true,(1213/12500)⟩, .support 28 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [7, 5] ⟨areaIndex (1,8,9),true,(150591/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[27, 235, 245, 16, 1, 209],⟨areaIndex (0,7,9),false,(561387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[206, 217, 14, 234, 4, 215, 6],⟨areaIndex (7,8,9),true,(127327/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(127327/1000000)⟩, ⟨areaIndex (0,7,9),false,(561387/1000000)⟩, ⟨areaIndex (1,8,9),true,(150591/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(1213/12500)⟩, ⟨areaIndex (0,2,5),true,(26589/250000)⟩, ⟨areaIndex (1,7,9),true,(30903/250000)⟩,
   ⟨areaIndex (3,5,7),true,(17821/125000)⟩, ⟨areaIndex (5,7,9),true,(313313/1000000)⟩, ⟨areaIndex (3,8,9),false,(548023/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(69253/200000)⟩, ⟨areaIndex (1,3,8),true,(162171/500000)⟩, ⟨areaIndex (0,3,5),true,(166057/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[28, 216, 220, 226, 10, 235, 2],⟨areaIndex (1,7,8),true,(138373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[179, 8, 221, 7, 14, 255, 4],⟨areaIndex (0,1,7),true,(10819/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[180, 9, 222, 8, 14, 6, 252],⟨areaIndex (0,2,7),true,(54487/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[181, 10, 223, 9, 41, 42, 242],⟨areaIndex (1,2,7),true,(24931/250000)⟩⟩,
   .regular ⟨.polynomial 30,[2, 251, 241],⟨areaIndex (0,1,3),true,(20119/50000)⟩⟩, .regular ⟨.polynomial 31,[2, 252, 234],⟨areaIndex (0,2,3),true,(100987/250000)⟩⟩,
   .regular ⟨.polynomial 34,[243, 5, 227],⟨areaIndex (1,3,8),true,(324373/1000000)⟩⟩, .regular ⟨.polynomial 44,[22, 6, 222],⟨areaIndex (1,5,7),true,(43287/125000)⟩⟩,
   .regular ⟨.polynomial 36,[223, 221, 8],⟨areaIndex (5,7,9),true,(313327/1000000)⟩⟩, .regular ⟨.polynomial 13,[231, 5, 154, 246, 237, 1, 182],⟨areaIndex (1,7,9),true,(3863/31250)⟩⟩,
   .support 45 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [8, 11] ⟨areaIndex (0,1,9),true,(48819/500000)⟩, .support 28 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [4, 19] ⟨areaIndex (1,8,9),true,(30121/200000)⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(30121/200000)⟩, ⟨areaIndex (0,1,9),true,(48819/500000)⟩, ⟨areaIndex (1,7,9),true,(3863/31250)⟩,
   ⟨areaIndex (5,7,9),true,(313327/1000000)⟩, ⟨areaIndex (1,5,7),true,(43287/125000)⟩, ⟨areaIndex (1,3,8),true,(324373/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(100987/250000)⟩, ⟨areaIndex (0,1,3),true,(20119/50000)⟩, ⟨areaIndex (1,2,7),true,(24931/250000)⟩,
   ⟨areaIndex (0,2,7),true,(54487/250000)⟩, ⟨areaIndex (0,1,7),true,(10819/50000)⟩, ⟨areaIndex (1,7,8),true,(138373/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[41, 249, 259, 10, 1, 223],⟨areaIndex (0,7,9),false,(280653/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[220, 231, 28, 248, 3, 229, 4],⟨areaIndex (7,8,9),true,(127329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[42, 230, 234, 240, 7, 249, 2],⟨areaIndex (1,7,8),true,(6919/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[193, 6, 235, 21, 10, 269, 4],⟨areaIndex (0,1,7),true,(216991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[194, 7, 236, 22, 10, 20, 266],⟨areaIndex (0,2,7),true,(218353/1000000)⟩⟩, .regular ⟨.polynomial 30,[1, 264, 254],⟨areaIndex (0,1,3),true,(402991/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 265, 247],⟨areaIndex (0,2,3),true,(404353/1000000)⟩⟩, .regular ⟨.polynomial 34,[256, 4, 240],⟨areaIndex (1,3,8),true,(16219/50000)⟩⟩,
   .regular ⟨.polynomial 35,[241, 240, 6],⟨areaIndex (3,8,9),true,(313329/1000000)⟩⟩, .regular ⟨.polynomial 36,[236, 234, 7],⟨areaIndex (5,7,9),true,(313329/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[200, 242, 0],⟨areaIndex (3,5,7),false,(47601/125000)⟩⟩, .regular ⟨.polynomial 21,[201, 2, 236],⟨areaIndex (3,5,8),false,(47601/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(47601/125000)⟩, ⟨areaIndex (3,5,7),false,(47601/125000)⟩, ⟨areaIndex (5,7,9),true,(313329/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(313329/1000000)⟩, ⟨areaIndex (1,3,8),true,(16219/50000)⟩, ⟨areaIndex (0,2,3),true,(404353/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(402991/1000000)⟩, ⟨areaIndex (0,2,7),true,(218353/1000000)⟩, ⟨areaIndex (0,1,7),true,(216991/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(6919/50000)⟩, ⟨areaIndex (7,8,9),true,(127329/1000000)⟩, ⟨areaIndex (0,7,9),false,(280653/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.support 45 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [8, 11] ⟨areaIndex (0,1,9),true,(97931/1000000)⟩, .support 28 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [5, 33] ⟨areaIndex (1,8,9),true,(150609/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[55, 263, 273, 10, 1, 237],⟨areaIndex (0,7,9),false,(561267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[55, 243, 247, 253, 7, 262, 1],⟨areaIndex (1,7,8),true,(69191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[206, 6, 248, 34, 10, 282, 3],⟨areaIndex (0,1,7),true,(27161/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[207, 7, 249, 35, 10, 33, 279],⟨areaIndex (0,2,7),true,(43703/200000)⟩⟩,
   .regular ⟨.polynomial 30,[1, 277, 267],⟨areaIndex (0,1,3),true,(50411/125000)⟩⟩, .regular ⟨.polynomial 31,[1, 278, 260],⟨areaIndex (0,2,3),true,(80903/200000)⟩⟩,
   .regular ⟨.polynomial 44,[47, 4, 247],⟨areaIndex (1,5,7),true,(69261/200000)⟩⟩, .support 45 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [4, 6] ⟨areaIndex (0,1,9),true,(98073/1000000)⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[212, 12, 254, 40, 2, 38, 284],⟨areaIndex (0,2,7),true,(10929/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[213, 248, 14, 49, 4, 289, 1],⟨areaIndex (0,1,8),true,(65301/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(65301/500000)⟩, ⟨areaIndex (0,2,7),true,(10929/50000)⟩, ⟨areaIndex (0,1,9),true,(98073/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(69261/200000)⟩, ⟨areaIndex (0,2,3),true,(80903/200000)⟩, ⟨areaIndex (0,1,3),true,(50411/125000)⟩,
   ⟨areaIndex (0,2,7),true,(43703/200000)⟩, ⟨areaIndex (0,1,7),true,(27161/125000)⟩, ⟨areaIndex (1,7,8),true,(69191/500000)⟩,
   ⟨areaIndex (0,7,9),false,(561267/1000000)⟩, ⟨areaIndex (1,8,9),true,(150609/1000000)⟩, ⟨areaIndex (0,1,9),true,(97931/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 46,[0, 281, 271],⟨areaIndex (0,1,4),true,(158301/500000)⟩⟩, .regular ⟨.polynomial 31,[2, 284, 266],⟨areaIndex (0,2,3),true,(20229/50000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 16, 49, 166, 42, 258, 211],⟨areaIndex (0,7,9),true,(46371/250000)⟩⟩, .regular ⟨.polynomial 48,[286, 0, 259],⟨areaIndex (0,3,9),true,(92871/250000)⟩⟩,
   .regular ⟨.polynomial 49,[3],⟨areaIndex (1,3,4),false,(341699/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(341699/500000)⟩, ⟨areaIndex (0,3,9),true,(92871/250000)⟩, ⟨areaIndex (0,7,9),true,(46371/250000)⟩,
   ⟨areaIndex (0,2,3),true,(20229/50000)⟩, ⟨areaIndex (0,1,4),true,(158301/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(166057/500000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(92871/250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),false,(341699/500000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(69261/200000)⟩, ⟨areaIndex (3,4,5),false,(186137/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(47601/125000)⟩, ⟨areaIndex (3,5,8),true,(73057/500000)⟩, ⟨areaIndex (3,5,8),false,(47601/125000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(313329/1000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state20.contains) = true := by decide +kernel
  intro e he
  exact hb21 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmppmmStage0
