module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmppStage0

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (4,8,9) true, Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 8 2 4 5 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 4 0 3 5 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 5 8 0 2 4 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 7 8 0 2 4 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (0,2,4,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,4,5,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,4,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (2,5,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def terms17 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation21 : Relation := .fan (0,3,4) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (3,8,9) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (4,8,9) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 2 4 3 5 7 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,2,4,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,5,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 7 9 0 3 4 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,3,5,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,3,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   clause17_holds S hbox hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 31, 20],⟨areaIndex (0,2,7),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 31, 11],⟨areaIndex (0,8,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 22, 20],⟨areaIndex (4,5,7),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 3,[41, 22, 40, 28, 4],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 22, 40, 24, 4],⟨areaIndex (0,2,7),true,(114723/500000)⟩⟩, .regular ⟨.polynomial 5,[37, 25, 36, 26, 12],⟨areaIndex (4,5,7),true,(114723/500000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 16, 36, 18, 4],⟨areaIndex (3,4,8),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 7,[3, 21, 36, 29, 11],⟨areaIndex (2,4,9),true,(93141/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[29, 34, 26, 38, 28, 35, 5],⟨areaIndex (0,2,8),true,(194549/1000000)⟩⟩, .regular ⟨.polynomial 9,[44, 29, 37, 33, 43, 30, 16],⟨areaIndex (3,5,7),true,(70061/500000)⟩⟩,
   .regular ⟨.polynomial 10,[47, 19, 30, 37, 41, 27, 9],⟨areaIndex (4,5,8),true,(194549/1000000)⟩⟩, .regular ⟨.polynomial 11,[48, 19, 3, 37, 7, 22, 13],⟨areaIndex (2,7,8),true,(93141/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(93141/1000000)⟩, ⟨areaIndex (4,5,8),true,(194549/1000000)⟩, ⟨areaIndex (3,5,7),true,(70061/500000)⟩,
   ⟨areaIndex (0,2,8),true,(194549/1000000)⟩, ⟨areaIndex (2,4,9),true,(93141/1000000)⟩, ⟨areaIndex (3,4,8),true,(51063/500000)⟩,
   ⟨areaIndex (4,5,7),true,(114723/500000)⟩, ⟨areaIndex (0,2,7),true,(114723/500000)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩,
   ⟨areaIndex (4,5,7),false,(509577/1000000)⟩, ⟨areaIndex (0,8,9),false,(508137/1000000)⟩, ⟨areaIndex (0,2,7),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[19, 3, 42],⟨areaIndex (2,4,8),false,(148507/250000)⟩⟩, .regular ⟨.polynomial 13,[46, 43, 6],⟨areaIndex (0,3,4),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 14,[14, 34, 8],⟨areaIndex (2,5,7),false,(559131/1000000)⟩⟩, .regular ⟨.polynomial 15,[35, 3, 26],⟨areaIndex (2,4,8),true,(279141/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[33, 4, 25],⟨areaIndex (2,5,7),true,(279141/1000000)⟩⟩, .regular ⟨.polynomial 17,[38],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .support 18 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [46, 3] ⟨areaIndex (0,2,5),true,(126509/1000000)⟩, .regular ⟨.polynomial 19,[42],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 20,[41],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,5, false⟩,[28, 41, 52, 16, 27, 24],⟨areaIndex (0,5,7),false,(86757/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[29, 42, 53, 17, 3, 22],⟨areaIndex (2,5,7),false,(62029/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[30, 43, 54, 18, 52, 15],⟨areaIndex (4,7,9),true,(102689/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(102689/1000000)⟩, ⟨areaIndex (2,5,7),false,(62029/125000)⟩, ⟨areaIndex (0,5,7),false,(86757/125000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (0,2,5),true,(126509/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,5,7),true,(279141/1000000)⟩, ⟨areaIndex (2,4,8),true,(279141/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(559131/1000000)⟩, ⟨areaIndex (0,3,4),true,(144063/500000)⟩, ⟨areaIndex (2,4,8),false,(148507/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[2, 33, 50, 51, 10, 40, 39],⟨areaIndex (3,4,8),true,(23829/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[25, 19, 8, 45, 62, 6],⟨areaIndex (0,2,7),true,(58273/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[26, 15, 43, 10, 5, 6],⟨areaIndex (3,4,8),false,(6843/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[14, 38, 15, 47, 49, 41, 39],⟨areaIndex (3,7,9),true,(122119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 37, 16, 45, 51, 18],⟨areaIndex (3,5,8),true,(39081/250000)⟩⟩, .regular ⟨.polynomial 21,[62, 59, 4],⟨areaIndex (0,3,4),true,(61029/200000)⟩⟩,
   .regular ⟨.polynomial 22,[43, 2, 38],⟨areaIndex (3,8,9),true,(308119/1000000)⟩⟩, .regular ⟨.polynomial 23,[42, 7, 39],⟨areaIndex (4,8,9),true,(288689/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[70, 24, 69, 57, 33],⟨areaIndex (0,2,9),true,(94349/1000000)⟩⟩, .regular ⟨.polynomial 24,[66, 22, 63, 4, 6],⟨areaIndex (0,5,8),true,(119213/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[67, 2, 64, 3, 7],⟨areaIndex (0,8,9),true,(202773/1000000)⟩⟩, .regular ⟨.polynomial 7,[2, 49, 64, 57, 39],⟨areaIndex (2,4,9),true,(93143/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(93143/1000000)⟩, ⟨areaIndex (0,8,9),true,(202773/1000000)⟩, ⟨areaIndex (0,5,8),true,(119213/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(94349/1000000)⟩, ⟨areaIndex (4,8,9),true,(288689/1000000)⟩, ⟨areaIndex (3,8,9),true,(308119/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(61029/200000)⟩, ⟨areaIndex (3,5,8),true,(39081/250000)⟩, ⟨areaIndex (3,7,9),true,(122119/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(6843/25000)⟩, ⟨areaIndex (0,2,7),true,(58273/250000)⟩, ⟨areaIndex (3,4,8),true,(23829/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 25,[45, 60, 49, 57, 7, 56, 23],⟨areaIndex (3,5,7),true,(30333/200000)⟩⟩, .regular ⟨.polynomial 10,[74, 46, 57, 3, 68, 54, 36],⟨areaIndex (4,5,8),true,(199333/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[75, 46, 2, 64, 5, 49, 40],⟨areaIndex (2,7,8),true,(93143/1000000)⟩⟩, .regular ⟨.polynomial 26,[46, 68, 21],⟨areaIndex (0,2,9),false,(493577/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 66, 49],⟨areaIndex (0,5,7),true,(305213/1000000)⟩⟩, .regular ⟨.polynomial 16,[58, 2, 50],⟨areaIndex (2,5,7),true,(279143/1000000)⟩⟩,
   .support 18 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [1, 19] ⟨areaIndex (0,2,5),true,(157161/1000000)⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[50, 63, 74, 17, 0, 43],⟨areaIndex (2,5,7),false,(246499/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[46, 12, 9, 74, 51, 8],⟨areaIndex (2,4,8),false,(575479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[23, 54, 71, 11, 15, 61, 60],⟨areaIndex (3,4,8),true,(60713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[46, 40, 4, 66, 83, 3],⟨areaIndex (0,2,7),true,(236327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[2, 58, 8, 67, 69, 61, 16],⟨areaIndex (3,7,9),true,(31941/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(31941/250000)⟩, ⟨areaIndex (0,2,7),true,(236327/1000000)⟩, ⟨areaIndex (3,4,8),true,(60713/500000)⟩,
   ⟨areaIndex (2,4,8),false,(575479/1000000)⟩, ⟨areaIndex (2,5,7),false,(246499/500000)⟩, ⟨areaIndex (0,2,5),true,(157161/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(279143/1000000)⟩, ⟨areaIndex (0,5,7),true,(305213/1000000)⟩, ⟨areaIndex (0,2,9),false,(493577/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(93143/1000000)⟩, ⟨areaIndex (4,5,8),true,(199333/1000000)⟩, ⟨areaIndex (3,5,7),true,(30333/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 57, 9, 65, 71, 11],⟨areaIndex (3,5,8),true,(159527/1000000)⟩⟩, .regular ⟨.polynomial 21,[82, 79, 3],⟨areaIndex (0,3,4),true,(153713/500000)⟩⟩,
   .regular ⟨.polynomial 22,[63, 2, 58],⟨areaIndex (3,8,9),true,(78441/250000)⟩⟩, .regular ⟨.polynomial 3,[89, 15, 88, 76, 11],⟨areaIndex (1,2,4),true,(148313/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[85, 14, 82, 3, 25],⟨areaIndex (0,5,8),true,(121927/1000000)⟩⟩, .regular ⟨.polynomial 6,[86, 21, 83, 2, 26],⟨areaIndex (0,8,9),true,(204691/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[63, 78, 67, 75, 5, 74, 9],⟨areaIndex (3,5,7),true,(157071/1000000)⟩⟩, .regular ⟨.polynomial 10,[92, 64, 75, 2, 86, 72, 54],⟨areaIndex (4,5,8),true,(49957/250000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 82, 65],⟨areaIndex (0,5,7),true,(307927/1000000)⟩⟩, .support 18 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [0, 13] ⟨areaIndex (0,2,5),true,(39883/250000)⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[65, 78, 89, 11, 0, 58],⟨areaIndex (2,5,7),false,(123187/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[61, 27, 5, 89, 66, 23],⟨areaIndex (2,4,8),false,(573557/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(573557/1000000)⟩, ⟨areaIndex (2,5,7),false,(123187/250000)⟩, ⟨areaIndex (0,2,5),true,(39883/250000)⟩,
   ⟨areaIndex (0,5,7),true,(307927/1000000)⟩, ⟨areaIndex (4,5,8),true,(49957/250000)⟩, ⟨areaIndex (3,5,7),true,(157071/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(204691/1000000)⟩, ⟨areaIndex (0,5,8),true,(121927/1000000)⟩, ⟨areaIndex (1,2,4),true,(148313/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(78441/250000)⟩, ⟨areaIndex (0,3,4),true,(153713/500000)⟩, ⟨areaIndex (3,5,8),true,(159527/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[38, 69, 86, 7, 10, 76, 75],⟨areaIndex (3,4,8),true,(30433/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[61, 55, 19, 81, 98, 3],⟨areaIndex (0,2,7),true,(236577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[2, 73, 23, 82, 84, 76, 11],⟨areaIndex (3,7,9),true,(32199/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 72, 24, 80, 86, 8],⟨areaIndex (3,5,8),true,(40157/250000)⟩⟩,
   .regular ⟨.polynomial 21,[97, 94, 3],⟨areaIndex (0,3,4),true,(76933/250000)⟩⟩, .regular ⟨.polynomial 22,[78, 2, 73],⟨areaIndex (3,8,9),true,(78699/250000)⟩⟩,
   .regular ⟨.polynomial 24,[99, 10, 96, 2, 39],⟨areaIndex (0,5,8),true,(122469/1000000)⟩⟩, .regular ⟨.polynomial 6,[100, 35, 97, 1, 40],⟨areaIndex (0,8,9),true,(102521/500000)⟩⟩,
   .regular ⟨.polynomial 25,[77, 92, 81, 89, 4, 88, 8],⟨areaIndex (3,5,7),true,(9861/62500)⟩⟩, .regular ⟨.polynomial 10,[106, 78, 89, 2, 100, 86, 68],⟨areaIndex (4,5,8),true,(199927/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 96, 79],⟨areaIndex (0,5,7),true,(308469/1000000)⟩⟩, .support 18 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [0, 12] ⟨areaIndex (0,2,5),true,(9993/62500)⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(9993/62500)⟩, ⟨areaIndex (0,5,7),true,(308469/1000000)⟩, ⟨areaIndex (4,5,8),true,(199927/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(9861/62500)⟩, ⟨areaIndex (0,8,9),true,(102521/500000)⟩, ⟨areaIndex (0,5,8),true,(122469/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(78699/250000)⟩, ⟨areaIndex (0,3,4),true,(76933/250000)⟩, ⟨areaIndex (3,5,8),true,(40157/250000)⟩,
   ⟨areaIndex (3,7,9),true,(32199/250000)⟩, ⟨areaIndex (0,2,7),true,(236577/1000000)⟩, ⟨areaIndex (3,4,8),true,(30433/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[79, 92, 103, 10, 0, 72],⟨areaIndex (2,5,7),false,(49271/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[75, 41, 5, 103, 80, 37],⟨areaIndex (2,4,8),false,(286603/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[52, 83, 100, 7, 9, 90, 89],⟨areaIndex (3,4,8),true,(121773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[75, 69, 33, 95, 112, 3],⟨areaIndex (0,2,7),true,(47323/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[2, 87, 37, 96, 98, 90, 10],⟨areaIndex (3,7,9),true,(25797/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 86, 38, 94, 100, 8],⟨areaIndex (3,5,8),true,(80387/500000)⟩⟩,
   .regular ⟨.polynomial 21,[111, 108, 3],⟨areaIndex (0,3,4),true,(307773/1000000)⟩⟩, .regular ⟨.polynomial 22,[92, 2, 87],⟨areaIndex (3,8,9),true,(62997/200000)⟩⟩,
   .regular ⟨.polynomial 24,[113, 10, 110, 2, 53],⟨areaIndex (0,5,8),true,(15319/125000)⟩⟩, .regular ⟨.polynomial 6,[114, 49, 111, 1, 54],⟨areaIndex (0,8,9),true,(102553/500000)⟩⟩,
   .regular ⟨.polynomial 25,[91, 106, 95, 103, 4, 102, 8],⟨areaIndex (3,5,7),true,(19737/125000)⟩⟩, .regular ⟨.polynomial 10,[120, 92, 103, 2, 114, 100, 82],⟨areaIndex (4,5,8),true,(99971/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(99971/500000)⟩, ⟨areaIndex (3,5,7),true,(19737/125000)⟩, ⟨areaIndex (0,8,9),true,(102553/500000)⟩,
   ⟨areaIndex (0,5,8),true,(15319/125000)⟩, ⟨areaIndex (3,8,9),true,(62997/200000)⟩, ⟨areaIndex (0,3,4),true,(307773/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(80387/500000)⟩, ⟨areaIndex (3,7,9),true,(25797/200000)⟩, ⟨areaIndex (0,2,7),true,(47323/200000)⟩,
   ⟨areaIndex (3,4,8),true,(121773/1000000)⟩, ⟨areaIndex (2,4,8),false,(286603/500000)⟩, ⟨areaIndex (2,5,7),false,(49271/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 27,[3, 110, 93],⟨areaIndex (0,5,7),true,(38569/125000)⟩⟩, .support 18 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [0, 12] ⟨areaIndex (0,2,5),true,(159943/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[93, 106, 117, 10, 0, 86],⟨areaIndex (2,5,7),false,(98541/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[89, 55, 5, 117, 94, 51],⟨areaIndex (2,4,8),false,(286571/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[66, 97, 114, 7, 9, 104, 103],⟨areaIndex (3,4,8),true,(60889/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[89, 83, 47, 109, 126, 3],⟨areaIndex (0,2,7),true,(236621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[2, 101, 51, 110, 112, 104, 10],⟨areaIndex (3,7,9),true,(6451/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 100, 52, 108, 114, 8],⟨areaIndex (3,5,8),true,(80399/500000)⟩⟩,
   .regular ⟨.polynomial 21,[125, 122, 3],⟨areaIndex (0,3,4),true,(153889/500000)⟩⟩, .regular ⟨.polynomial 22,[106, 2, 101],⟨areaIndex (3,8,9),true,(15751/50000)⟩⟩,
   .regular ⟨.polynomial 24,[127, 10, 124, 2, 67],⟨areaIndex (0,5,8),true,(61283/500000)⟩⟩, .regular ⟨.polynomial 6,[128, 63, 125, 1, 68],⟨areaIndex (0,8,9),true,(102559/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(102559/500000)⟩, ⟨areaIndex (0,5,8),true,(61283/500000)⟩, ⟨areaIndex (3,8,9),true,(15751/50000)⟩,
   ⟨areaIndex (0,3,4),true,(153889/500000)⟩, ⟨areaIndex (3,5,8),true,(80399/500000)⟩, ⟨areaIndex (3,7,9),true,(6451/50000)⟩,
   ⟨areaIndex (0,2,7),true,(236621/1000000)⟩, ⟨areaIndex (3,4,8),true,(60889/500000)⟩, ⟨areaIndex (2,4,8),false,(286571/500000)⟩,
   ⟨areaIndex (2,5,7),false,(98541/200000)⟩, ⟨areaIndex (0,2,5),true,(159943/1000000)⟩, ⟨areaIndex (0,5,7),true,(38569/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 25,[105, 120, 109, 117, 4, 116, 8],⟨areaIndex (3,5,7),true,(78959/500000)⟩⟩, .regular ⟨.polynomial 10,[134, 106, 117, 2, 128, 114, 96],⟨areaIndex (4,5,8),true,(39989/200000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 106, 128, 7, 131, 74, 71],⟨areaIndex (0,7,9),true,(183297/1000000)⟩⟩, .regular ⟨.polynomial 27,[4, 125, 108],⟨areaIndex (0,5,7),true,(154283/500000)⟩⟩,
   .support 18 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [0, 13] ⟨areaIndex (0,2,5),true,(9997/62500)⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[108, 121, 132, 11, 0, 101],⟨areaIndex (2,5,7),false,(15397/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[104, 78, 3, 133, 140, 50, 127],⟨areaIndex (1,2,7),true,(104519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[105, 71, 7, 133, 110, 67],⟨areaIndex (2,4,8),false,(57313/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[82, 113, 130, 9, 11, 120, 119],⟨areaIndex (3,4,8),true,(121779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[1, 116, 66, 125, 127, 119, 11],⟨areaIndex (3,7,9),true,(64513/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 115, 67, 123, 129, 9],⟨areaIndex (3,5,8),true,(160803/1000000)⟩⟩, .regular ⟨.polynomial 21,[140, 137, 2],⟨areaIndex (0,3,4),true,(307779/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(307779/1000000)⟩, ⟨areaIndex (3,5,8),true,(160803/1000000)⟩, ⟨areaIndex (3,7,9),true,(64513/500000)⟩,
   ⟨areaIndex (3,4,8),true,(121779/1000000)⟩, ⟨areaIndex (2,4,8),false,(57313/100000)⟩, ⟨areaIndex (1,2,7),true,(104519/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(15397/31250)⟩, ⟨areaIndex (0,2,5),true,(9997/62500)⟩, ⟨areaIndex (0,5,7),true,(154283/500000)⟩,
   ⟨areaIndex (0,7,9),true,(183297/1000000)⟩, ⟨areaIndex (4,5,8),true,(39989/200000)⟩, ⟨areaIndex (3,5,7),true,(78959/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 22,[121, 2, 116],⟨areaIndex (3,8,9),true,(157513/500000)⟩⟩, .regular ⟨.polynomial 24,[142, 11, 139, 2, 82],⟨areaIndex (0,5,8),true,(15321/125000)⟩⟩,
   .regular ⟨.polynomial 6,[143, 78, 140, 1, 83],⟨areaIndex (0,8,9),true,(641/3125)⟩⟩, .regular ⟨.polynomial 28,[3, 119, 141, 5, 144, 87, 84],⟨areaIndex (0,7,9),true,(1833/10000)⟩⟩,
   .regular ⟨.polynomial 29,[145, 2, 5],⟨areaIndex (0,3,5),true,(376371/1000000)⟩⟩, .regular ⟨.polynomial 27,[3, 139, 122],⟨areaIndex (0,5,7),true,(38571/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[116, 82, 3, 144, 121, 78],⟨areaIndex (2,4,8),false,(71641/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[0, 126, 76, 135, 137, 129, 6],⟨areaIndex (3,7,9),true,(129027/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[150, 4, 0],⟨areaIndex (0,3,9),true,(405327/1000000)⟩⟩, .regular ⟨.polynomial 22,[130, 1, 125],⟨areaIndex (3,8,9),true,(315027/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(315027/1000000)⟩, ⟨areaIndex (0,3,9),true,(405327/1000000)⟩, ⟨areaIndex (3,7,9),true,(129027/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(71641/125000)⟩, ⟨areaIndex (0,5,7),true,(38571/125000)⟩, ⟨areaIndex (0,3,5),true,(376371/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(1833/10000)⟩, ⟨areaIndex (0,8,9),true,(641/3125)⟩, ⟨areaIndex (0,5,8),true,(15321/125000)⟩,
   ⟨areaIndex (3,8,9),true,(157513/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(376371/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(405327/1000000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,5,7),true,(38571/125000)⟩,
   ⟨areaIndex (0,5,8),true,(15321/125000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(1833/10000)⟩,
   ⟨areaIndex (0,8,9),true,(641/3125)⟩, ⟨areaIndex (1,2,7),true,(104519/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(315027/1000000)⟩, ⟨areaIndex (4,5,8),true,(39989/200000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state9.contains) = true := by decide +kernel
  intro e he
  exact hb10 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmppStage0
