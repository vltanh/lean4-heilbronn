module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmpmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(692393/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((42747/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((79249/250000),(907/1000)), ((60083/500000),(397021/500000)), ((21133/200000),(645551/1000000)), ((4883/20000),(434453/500000)), ((71/100),(1)), ((119863/1000000),(595037/1000000))]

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
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(818980441199/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (519154970409/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (2,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 1 2 3 5 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (0,1,3,7)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,3,4,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,3,5,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,3,7,9)

def clause11 : Clause := [(relation11.index facts true).getD []]

def terms12 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation14 : Relation := .fan (0,1,3) 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (0,3,4) 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (0,3,5) 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (0,3,9) 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .fan (2,5,7) 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def terms20 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   clause12_holds S hbox hs,
   clause13_holds S hs,
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   clause20_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 39, 9],⟨areaIndex (0,8,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 0,[3, 40, 35],⟨areaIndex (4,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[2, 24, 17],⟨areaIndex (2,5,7),false,(194851/250000)⟩⟩, .regular ⟨.polynomial 2,[44, 41, 43, 42, 7],⟨areaIndex (0,8,9),true,(106603/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[47, 31, 46, 32, 10],⟨areaIndex (3,5,7),true,(110489/1000000)⟩⟩, .regular ⟨.polynomial 4,[28, 13, 24, 0, 2],⟨areaIndex (3,5,8),true,(95993/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[47, 15, 45, 19, 5],⟨areaIndex (3,4,8),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 6,[45, 14, 3, 17, 5],⟨areaIndex (0,7,9),true,(1676/15625)⟩⟩,
   .regular ⟨.polynomial 7,[3, 55, 28, 54, 30, 53, 8],⟨areaIndex (0,1,7),true,(100233/1000000)⟩⟩, .regular ⟨.polynomial 8,[0, 51, 36],⟨areaIndex (0,1,3),true,(286233/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[51, 49, 3],⟨areaIndex (0,3,4),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 10,[52, 47, 5],⟨areaIndex (0,3,5),true,(281993/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(281993/1000000)⟩, ⟨areaIndex (0,3,4),true,(144063/500000)⟩, ⟨areaIndex (0,1,3),true,(286233/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(100233/1000000)⟩, ⟨areaIndex (0,7,9),true,(1676/15625)⟩, ⟨areaIndex (3,4,8),true,(51063/500000)⟩,
   ⟨areaIndex (3,5,8),true,(95993/1000000)⟩, ⟨areaIndex (3,5,7),true,(110489/1000000)⟩, ⟨areaIndex (0,8,9),true,(106603/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(194851/250000)⟩, ⟨areaIndex (4,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,8,9),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[54, 4, 26],⟨areaIndex (0,3,9),true,(18329/62500)⟩⟩, .regular ⟨.polynomial 12,[2],⟨areaIndex (0,1,3),false,(355937/500000)⟩⟩,
   .regular ⟨.polynomial 12,[4],⟨areaIndex (0,3,4),false,(713767/1000000)⟩⟩, .regular ⟨.polynomial 13,[33],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[2, 43, 58, 7, 60, 47, 0],⟨areaIndex (2,5,7),false,(322859/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[3, 44, 59, 8, 5, 45],⟨areaIndex (3,5,7),true,(7969/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[3, 11, 57, 59, 5, 56],⟨areaIndex (0,8,9),true,(25727/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[4, 12, 58, 60, 21, 35],⟨areaIndex (4,8,9),false,(319333/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[21, 32, 45, 46, 50, 41, 40],⟨areaIndex (2,7,8),true,(112621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[5, 3, 41, 43, 68, 11, 66],⟨areaIndex (0,1,7),true,(152439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 30, 1, 41, 46, 40, 39],⟨areaIndex (3,4,8),true,(29947/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[6, 31, 2, 42, 46, 5],⟨areaIndex (3,5,8),true,(118317/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(118317/1000000)⟩, ⟨areaIndex (3,4,8),true,(29947/250000)⟩, ⟨areaIndex (0,1,7),true,(152439/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(112621/1000000)⟩, ⟨areaIndex (4,8,9),false,(319333/500000)⟩, ⟨areaIndex (0,8,9),true,(25727/200000)⟩,
   ⟨areaIndex (3,5,7),true,(7969/62500)⟩, ⟨areaIndex (2,5,7),false,(322859/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,3,4),false,(713767/1000000)⟩, ⟨areaIndex (0,1,3),false,(355937/500000)⟩, ⟨areaIndex (0,3,9),true,(18329/62500)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[4, 31, 34, 35, 62, 5],⟨areaIndex (0,7,9),true,(29947/250000)⟩⟩, .regular ⟨.polynomial 14,[3, 67, 52],⟨areaIndex (0,1,3),true,(338439/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[67, 65, 3],⟨areaIndex (0,3,4),true,(76447/250000)⟩⟩, .regular ⟨.polynomial 16,[68, 63, 3],⟨areaIndex (0,3,5),true,(304317/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[70, 3, 42],⟨areaIndex (0,3,9),true,(76447/250000)⟩⟩, .regular ⟨.polynomial 18,[48, 8, 37],⟨areaIndex (2,5,7),true,(298621/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[71, 68, 1, 69, 15],⟨areaIndex (0,8,9),true,(65133/500000)⟩⟩, .regular ⟨.polynomial 19,[78, 59, 76, 64, 17],⟨areaIndex (1,2,5),true,(51407/500000)⟩⟩,
   .regular ⟨.polynomial 3,[4, 59, 74, 60, 18],⟨areaIndex (3,5,7),true,(130421/1000000)⟩⟩, .regular ⟨.polynomial 4,[56, 41, 52, 0, 16],⟨areaIndex (3,5,8),true,(118737/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[72, 41, 3, 44, 14],⟨areaIndex (0,7,9),true,(60013/500000)⟩⟩, .regular ⟨.polynomial 10,[76, 71, 1],⟨areaIndex (0,3,5),true,(304737/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(304737/1000000)⟩, ⟨areaIndex (0,7,9),true,(60013/500000)⟩, ⟨areaIndex (3,5,8),true,(118737/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(130421/1000000)⟩, ⟨areaIndex (1,2,5),true,(51407/500000)⟩, ⟨areaIndex (0,8,9),true,(65133/500000)⟩,
   ⟨areaIndex (2,5,7),true,(298621/1000000)⟩, ⟨areaIndex (0,3,9),true,(76447/250000)⟩, ⟨areaIndex (0,3,5),true,(304317/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(76447/250000)⟩, ⟨areaIndex (0,1,3),true,(338439/1000000)⟩, ⟨areaIndex (0,7,9),true,(29947/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 11,[78, 1, 50],⟨areaIndex (0,3,9),true,(153013/500000)⟩⟩, .regular ⟨.polynomial 12,[10],⟨areaIndex (0,1,3),false,(173553/250000)⟩⟩,
   .regular ⟨.polynomial 12,[12],⟨areaIndex (0,3,4),false,(661561/1000000)⟩⟩, .support 20 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [76, 22] ⟨areaIndex (0,2,5),true,(20579/200000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[2, 67, 82, 18, 45, 43],⟨areaIndex (0,5,7),false,(713871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[3, 68, 83, 19, 1, 9, 25],⟨areaIndex (2,5,7),false,(636431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[4, 69, 84, 20, 6, 70],⟨areaIndex (3,5,7),true,(26759/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[4, 20, 82, 84, 6, 81],⟨areaIndex (0,8,9),true,(7029/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[5, 21, 83, 85, 46, 60],⟨areaIndex (4,8,9),false,(619611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[4, 53, 80, 81, 92, 13, 75],⟨areaIndex (1,2,8),true,(47139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[5, 54, 81, 82, 19, 64, 63],⟨areaIndex (3,4,8),true,(120721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[48, 59, 72, 73, 77, 68, 17],⟨areaIndex (2,7,8),true,(114691/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(114691/1000000)⟩, ⟨areaIndex (3,4,8),true,(120721/1000000)⟩, ⟨areaIndex (1,2,8),true,(47139/500000)⟩,
   ⟨areaIndex (4,8,9),false,(619611/1000000)⟩, ⟨areaIndex (0,8,9),true,(7029/50000)⟩, ⟨areaIndex (3,5,7),true,(26759/200000)⟩,
   ⟨areaIndex (2,5,7),false,(636431/1000000)⟩, ⟨areaIndex (0,5,7),false,(713871/1000000)⟩, ⟨areaIndex (0,2,5),true,(20579/200000)⟩,
   ⟨areaIndex (0,3,4),false,(661561/1000000)⟩, ⟨areaIndex (0,1,3),false,(173553/250000)⟩, ⟨areaIndex (0,3,9),true,(153013/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[32, 5, 18, 70, 95, 22, 93],⟨areaIndex (0,1,7),true,(10863/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[7, 57, 1, 68, 72, 6],⟨areaIndex (3,5,8),true,(120963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[5, 57, 60, 61, 88, 6],⟨areaIndex (0,7,9),true,(25053/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[6, 58, 61, 62, 83, 5, 80],⟨areaIndex (1,2,7),true,(93191/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 94, 79],⟨areaIndex (0,1,3),true,(5622/15625)⟩⟩, .regular ⟨.polynomial 15,[94, 92, 6],⟨areaIndex (0,3,4),true,(306721/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[95, 90, 4],⟨areaIndex (0,3,5),true,(306963/1000000)⟩⟩, .regular ⟨.polynomial 17,[97, 4, 69],⟨areaIndex (0,3,9),true,(62253/200000)⟩⟩,
   .regular ⟨.polynomial 18,[75, 8, 64],⟨areaIndex (2,5,7),true,(300691/1000000)⟩⟩, .regular ⟨.polynomial 2,[98, 95, 1, 96, 18],⟨areaIndex (0,8,9),true,(35329/250000)⟩⟩,
   .regular ⟨.polynomial 19,[105, 86, 103, 91, 20],⟨areaIndex (1,2,5),true,(10543/100000)⟩⟩, .regular ⟨.polynomial 3,[4, 86, 101, 87, 21],⟨areaIndex (3,5,7),true,(134093/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(134093/1000000)⟩, ⟨areaIndex (1,2,5),true,(10543/100000)⟩, ⟨areaIndex (0,8,9),true,(35329/250000)⟩,
   ⟨areaIndex (2,5,7),true,(300691/1000000)⟩, ⟨areaIndex (0,3,9),true,(62253/200000)⟩, ⟨areaIndex (0,3,5),true,(306963/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(306721/1000000)⟩, ⟨areaIndex (0,1,3),true,(5622/15625)⟩, ⟨areaIndex (1,2,7),true,(93191/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(25053/200000)⟩, ⟨areaIndex (3,5,8),true,(120963/1000000)⟩, ⟨areaIndex (0,1,7),true,(10863/62500)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 4,[83, 68, 79, 0, 18],⟨areaIndex (3,5,8),true,(121007/1000000)⟩⟩, .regular ⟨.polynomial 6,[99, 68, 3, 71, 16],⟨areaIndex (0,7,9),true,(1959/15625)⟩⟩,
   .regular ⟨.polynomial 10,[103, 98, 1],⟨areaIndex (0,3,5),true,(307007/1000000)⟩⟩, .regular ⟨.polynomial 11,[105, 1, 77],⟨areaIndex (0,3,9),true,(19461/62500)⟩⟩,
   .regular ⟨.polynomial 12,[10],⟨areaIndex (0,1,3),false,(693279/1000000)⟩⟩, .regular ⟨.polynomial 12,[12],⟨areaIndex (0,3,4),false,(10003/15625)⟩⟩,
   .support 20 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [103, 24] ⟨areaIndex (0,2,5),true,(105427/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[2, 94, 109, 18, 72, 70],⟨areaIndex (0,5,7),false,(713647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[3, 95, 110, 19, 1, 9, 52],⟨areaIndex (2,5,7),false,(39711/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[4, 96, 111, 20, 6, 97],⟨areaIndex (3,5,7),true,(3357/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[4, 23, 109, 111, 6, 108],⟨areaIndex (0,8,9),true,(146049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[5, 24, 110, 112, 73, 87],⟨areaIndex (4,8,9),false,(305457/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(305457/500000)⟩, ⟨areaIndex (0,8,9),true,(146049/1000000)⟩, ⟨areaIndex (3,5,7),true,(3357/25000)⟩,
   ⟨areaIndex (2,5,7),false,(39711/62500)⟩, ⟨areaIndex (0,5,7),false,(713647/1000000)⟩, ⟨areaIndex (0,2,5),true,(105427/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(10003/15625)⟩, ⟨areaIndex (0,1,3),false,(693279/1000000)⟩, ⟨areaIndex (0,3,9),true,(19461/62500)⟩,
   ⟨areaIndex (0,3,5),true,(307007/1000000)⟩, ⟨areaIndex (0,7,9),true,(1959/15625)⟩, ⟨areaIndex (3,5,8),true,(121007/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[4, 80, 107, 108, 119, 13, 20],⟨areaIndex (1,2,8),true,(23661/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[5, 81, 108, 109, 19, 91, 90],⟨areaIndex (3,4,8),true,(120851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[75, 86, 99, 100, 22, 95, 17],⟨areaIndex (2,7,8),true,(11493/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[59, 5, 18, 97, 122, 22, 120],⟨areaIndex (0,1,7),true,(45363/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[7, 84, 1, 95, 99, 6],⟨areaIndex (3,5,8),true,(24247/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[5, 84, 87, 88, 115, 6],⟨areaIndex (0,7,9),true,(127881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[6, 85, 88, 89, 110, 5, 107],⟨areaIndex (1,2,7),true,(373/4000)⟩⟩, .regular ⟨.polynomial 14,[3, 121, 106],⟨areaIndex (0,1,3),true,(91863/250000)⟩⟩,
   .regular ⟨.polynomial 15,[121, 119, 6],⟨areaIndex (0,3,4),true,(306851/1000000)⟩⟩, .regular ⟨.polynomial 16,[122, 117, 4],⟨areaIndex (0,3,5),true,(61447/200000)⟩⟩,
   .regular ⟨.polynomial 17,[124, 4, 96],⟨areaIndex (0,3,9),true,(313881/1000000)⟩⟩, .regular ⟨.polynomial 18,[102, 8, 91],⟨areaIndex (2,5,7),true,(30093/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(30093/100000)⟩, ⟨areaIndex (0,3,9),true,(313881/1000000)⟩, ⟨areaIndex (0,3,5),true,(61447/200000)⟩,
   ⟨areaIndex (0,3,4),true,(306851/1000000)⟩, ⟨areaIndex (0,1,3),true,(91863/250000)⟩, ⟨areaIndex (1,2,7),true,(373/4000)⟩,
   ⟨areaIndex (0,7,9),true,(127881/1000000)⟩, ⟨areaIndex (3,5,8),true,(24247/200000)⟩, ⟨areaIndex (0,1,7),true,(45363/250000)⟩,
   ⟨areaIndex (2,7,8),true,(11493/100000)⟩, ⟨areaIndex (3,4,8),true,(120851/1000000)⟩, ⟨areaIndex (1,2,8),true,(23661/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 2,[125, 122, 1, 123, 18],⟨areaIndex (0,8,9),true,(146413/1000000)⟩⟩, .regular ⟨.polynomial 19,[132, 113, 130, 118, 20],⟨areaIndex (1,2,5),true,(26393/250000)⟩⟩,
   .regular ⟨.polynomial 3,[4, 113, 128, 114, 21],⟨areaIndex (3,5,7),true,(13431/100000)⟩⟩, .regular ⟨.polynomial 4,[110, 95, 106, 0, 18],⟨areaIndex (3,5,8),true,(121239/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[126, 95, 3, 98, 16],⟨areaIndex (0,7,9),true,(1999/15625)⟩⟩, .regular ⟨.polynomial 10,[130, 125, 1],⟨areaIndex (0,3,5),true,(307239/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[132, 1, 104],⟨areaIndex (0,3,9),true,(19621/62500)⟩⟩, .regular ⟨.polynomial 12,[10],⟨areaIndex (0,1,3),false,(693149/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[12],⟨areaIndex (0,3,4),false,(158137/250000)⟩⟩, .support 20 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [130, 24] ⟨areaIndex (0,2,5),true,(21143/200000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[2, 121, 136, 18, 99, 97],⟨areaIndex (0,5,7),false,(44601/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[3, 122, 137, 19, 1, 9, 79],⟨areaIndex (2,5,7),false,(635267/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(635267/1000000)⟩, ⟨areaIndex (0,5,7),false,(44601/62500)⟩, ⟨areaIndex (0,2,5),true,(21143/200000)⟩,
   ⟨areaIndex (0,3,4),false,(158137/250000)⟩, ⟨areaIndex (0,1,3),false,(693149/1000000)⟩, ⟨areaIndex (0,3,9),true,(19621/62500)⟩,
   ⟨areaIndex (0,3,5),true,(307239/1000000)⟩, ⟨areaIndex (0,7,9),true,(1999/15625)⟩, ⟨areaIndex (3,5,8),true,(121239/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(13431/100000)⟩, ⟨areaIndex (1,2,5),true,(26393/250000)⟩, ⟨areaIndex (0,8,9),true,(146413/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[4, 123, 138, 20, 6, 124],⟨areaIndex (3,5,7),true,(2099/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[4, 23, 136, 138, 6, 135],⟨areaIndex (0,8,9),true,(148191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[5, 24, 137, 139, 100, 114],⟨areaIndex (4,8,9),false,(607661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[4, 107, 134, 135, 146, 13, 20],⟨areaIndex (1,2,8),true,(9467/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[5, 108, 135, 136, 19, 118, 117],⟨areaIndex (3,4,8),true,(120869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[102, 113, 126, 127, 22, 122, 17],⟨areaIndex (2,7,8),true,(114961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[86, 5, 18, 124, 149, 22, 147],⟨areaIndex (0,1,7),true,(184059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[7, 111, 1, 122, 126, 6],⟨areaIndex (3,5,8),true,(7579/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[5, 111, 114, 115, 142, 6],⟨areaIndex (0,7,9),true,(128893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[6, 112, 115, 116, 137, 5, 134],⟨areaIndex (1,2,7),true,(18651/200000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 148, 133],⟨areaIndex (0,1,3),true,(370059/1000000)⟩⟩, .regular ⟨.polynomial 15,[148, 146, 6],⟨areaIndex (0,3,4),true,(306869/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(306869/1000000)⟩, ⟨areaIndex (0,1,3),true,(370059/1000000)⟩, ⟨areaIndex (1,2,7),true,(18651/200000)⟩,
   ⟨areaIndex (0,7,9),true,(128893/1000000)⟩, ⟨areaIndex (3,5,8),true,(7579/62500)⟩, ⟨areaIndex (0,1,7),true,(184059/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(114961/1000000)⟩, ⟨areaIndex (3,4,8),true,(120869/1000000)⟩, ⟨areaIndex (1,2,8),true,(9467/100000)⟩,
   ⟨areaIndex (4,8,9),false,(607661/1000000)⟩, ⟨areaIndex (0,8,9),true,(148191/1000000)⟩, ⟨areaIndex (3,5,7),true,(2099/15625)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 16,[149, 144, 4],⟨areaIndex (0,3,5),true,(4801/15625)⟩⟩, .regular ⟨.polynomial 17,[151, 4, 123],⟨areaIndex (0,3,9),true,(314893/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[129, 8, 118],⟨areaIndex (2,5,7),true,(300961/1000000)⟩⟩, .regular ⟨.polynomial 2,[152, 149, 1, 150, 18],⟨areaIndex (0,8,9),true,(148331/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[159, 140, 157, 145, 20],⟨areaIndex (1,2,5),true,(13199/125000)⟩⟩, .regular ⟨.polynomial 6,[151, 120, 1, 123, 14],⟨areaIndex (0,7,9),true,(25783/200000)⟩⟩,
   .regular ⟨.polynomial 11,[156, 0, 128],⟨areaIndex (0,3,9),true,(62983/200000)⟩⟩, .regular ⟨.polynomial 12,[7],⟨areaIndex (0,1,3),false,(693131/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[9],⟨areaIndex (0,3,4),false,(629941/1000000)⟩⟩, .support 20 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [154, 21] ⟨areaIndex (0,2,5),true,(21149/200000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[2, 145, 160, 15, 123, 121],⟨areaIndex (0,5,7),false,(178403/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[3, 146, 161, 16, 1, 6, 103],⟨areaIndex (2,5,7),false,(635253/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(635253/1000000)⟩, ⟨areaIndex (0,5,7),false,(178403/250000)⟩, ⟨areaIndex (0,2,5),true,(21149/200000)⟩,
   ⟨areaIndex (0,3,4),false,(629941/1000000)⟩, ⟨areaIndex (0,1,3),false,(693131/1000000)⟩, ⟨areaIndex (0,3,9),true,(62983/200000)⟩,
   ⟨areaIndex (0,7,9),true,(25783/200000)⟩, ⟨areaIndex (1,2,5),true,(13199/125000)⟩, ⟨areaIndex (0,8,9),true,(148331/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(300961/1000000)⟩, ⟨areaIndex (0,3,9),true,(314893/1000000)⟩, ⟨areaIndex (0,3,5),true,(4801/15625)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[4, 147, 162, 17, 11, 148],⟨areaIndex (3,5,7),true,(134343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[4, 20, 160, 162, 6, 159],⟨areaIndex (0,8,9),true,(148949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[5, 21, 161, 163, 124, 138],⟨areaIndex (4,8,9),false,(606533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[4, 131, 158, 159, 170, 10, 17],⟨areaIndex (1,2,8),true,(47337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[5, 132, 159, 160, 16, 142, 141],⟨areaIndex (3,4,8),true,(15109/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[126, 137, 150, 151, 19, 146, 14],⟨areaIndex (2,7,8),true,(22993/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[110, 5, 15, 148, 173, 19, 171],⟨areaIndex (0,1,7),true,(184933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[7, 135, 1, 146, 150, 6],⟨areaIndex (3,5,8),true,(30317/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[5, 135, 138, 139, 166, 6],⟨areaIndex (0,7,9),true,(129249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[6, 136, 139, 140, 161, 5, 158],⟨areaIndex (1,2,7),true,(11657/125000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 172, 157],⟨areaIndex (0,1,3),true,(370933/1000000)⟩⟩, .regular ⟨.polynomial 15,[172, 170, 6],⟨areaIndex (0,3,4),true,(38359/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(38359/125000)⟩, ⟨areaIndex (0,1,3),true,(370933/1000000)⟩, ⟨areaIndex (1,2,7),true,(11657/125000)⟩,
   ⟨areaIndex (0,7,9),true,(129249/1000000)⟩, ⟨areaIndex (3,5,8),true,(30317/250000)⟩, ⟨areaIndex (0,1,7),true,(184933/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(22993/200000)⟩, ⟨areaIndex (3,4,8),true,(15109/125000)⟩, ⟨areaIndex (1,2,8),true,(47337/500000)⟩,
   ⟨areaIndex (4,8,9),false,(606533/1000000)⟩, ⟨areaIndex (0,8,9),true,(148949/1000000)⟩, ⟨areaIndex (3,5,7),true,(134343/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 16,[173, 168, 4],⟨areaIndex (0,3,5),true,(76817/250000)⟩⟩, .regular ⟨.polynomial 17,[175, 4, 147],⟨areaIndex (0,3,9),true,(315249/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[153, 8, 142],⟨areaIndex (2,5,7),true,(60193/200000)⟩⟩, .regular ⟨.polynomial 2,[176, 173, 1, 174, 18],⟨areaIndex (0,8,9),true,(74499/500000)⟩⟩,
   .regular ⟨.polynomial 6,[174, 143, 0, 146, 13],⟨areaIndex (0,7,9),true,(129257/1000000)⟩⟩, .regular ⟨.polynomial 11,[179, 0, 151],⟨areaIndex (0,3,9),true,(315257/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[6],⟨areaIndex (0,1,3),false,(86641/125000)⟩⟩, .regular ⟨.polynomial 12,[8],⟨areaIndex (0,3,4),false,(629067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[1, 167, 182, 13, 7, 168],⟨areaIndex (3,5,7),true,(16793/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[1, 16, 180, 182, 3, 179],⟨areaIndex (0,8,9),true,(74603/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[2, 17, 181, 183, 144, 158],⟨areaIndex (4,8,9),false,(606153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[127, 2, 8, 165, 190, 12, 188],⟨areaIndex (0,1,7),true,(7409/40000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(7409/40000)⟩, ⟨areaIndex (4,8,9),false,(606153/1000000)⟩, ⟨areaIndex (0,8,9),true,(74603/500000)⟩,
   ⟨areaIndex (3,5,7),true,(16793/125000)⟩, ⟨areaIndex (0,3,4),false,(629067/1000000)⟩, ⟨areaIndex (0,1,3),false,(86641/125000)⟩,
   ⟨areaIndex (0,3,9),true,(315257/1000000)⟩, ⟨areaIndex (0,7,9),true,(129257/1000000)⟩, ⟨areaIndex (0,8,9),true,(74499/500000)⟩,
   ⟨areaIndex (2,5,7),true,(60193/200000)⟩, ⟨areaIndex (0,3,9),true,(315249/1000000)⟩, ⟨areaIndex (0,3,5),true,(76817/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[1, 151, 154, 155, 182, 2],⟨areaIndex (0,7,9),true,(12937/100000)⟩⟩, .regular ⟨.polynomial 14,[1, 187, 172],⟨areaIndex (0,1,3),true,(14849/40000)⟩⟩,
   .regular ⟨.polynomial 17,[188, 1, 160],⟨areaIndex (0,3,9),true,(31537/100000)⟩⟩, .regular ⟨.polynomial 2,[188, 185, 0, 186, 7],⟨areaIndex (0,8,9),true,(149223/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[186, 155, 0, 158, 5],⟨areaIndex (0,7,9),true,(32343/250000)⟩⟩, .regular ⟨.polynomial 11,[191, 0, 163],⟨areaIndex (0,3,9),true,(78843/250000)⟩⟩,
   .regular ⟨.polynomial 12,[4],⟨areaIndex (0,3,4),false,(25151/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[0, 26, 190, 192, 1, 189],⟨areaIndex (0,8,9),true,(37323/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[1, 27, 191, 193, 154, 168],⟨areaIndex (4,8,9),false,(303013/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[137, 12, 18, 175, 200, 7, 198],⟨areaIndex (0,1,7),true,(185321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[1, 161, 164, 165, 192, 2],⟨areaIndex (0,7,9),true,(12941/100000)⟩⟩, .regular ⟨.polynomial 14,[1, 197, 182],⟨areaIndex (0,1,3),true,(371321/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(371321/1000000)⟩, ⟨areaIndex (0,7,9),true,(12941/100000)⟩, ⟨areaIndex (0,1,7),true,(185321/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(303013/500000)⟩, ⟨areaIndex (0,8,9),true,(37323/250000)⟩, ⟨areaIndex (0,3,4),false,(25151/40000)⟩,
   ⟨areaIndex (0,3,9),true,(78843/250000)⟩, ⟨areaIndex (0,7,9),true,(32343/250000)⟩, ⟨areaIndex (0,8,9),true,(149223/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(31537/100000)⟩, ⟨areaIndex (0,1,3),true,(14849/40000)⟩, ⟨areaIndex (0,7,9),true,(12937/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 17,[198, 1, 170],⟨areaIndex (0,3,9),true,(31541/100000)⟩⟩, .regular ⟨.polynomial 2,[198, 195, 0, 196, 6],⟨areaIndex (0,8,9),true,(74649/500000)⟩⟩,
   .regular ⟨.polynomial 6,[196, 165, 0, 168, 5],⟨areaIndex (0,7,9),true,(129411/1000000)⟩⟩, .regular ⟨.polynomial 11,[201, 0, 173],⟨areaIndex (0,3,9),true,(315411/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[4],⟨areaIndex (0,3,4),false,(628679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[0, 36, 200, 202, 1, 199],⟨areaIndex (0,8,9),true,(149321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[1, 37, 201, 203, 164, 178],⟨areaIndex (4,8,9),false,(18937/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[147, 22, 28, 185, 210, 7, 208],⟨areaIndex (0,1,7),true,(185353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[1, 171, 174, 175, 202, 2],⟨areaIndex (0,7,9),true,(129423/1000000)⟩⟩, .regular ⟨.polynomial 14,[1, 207, 192],⟨areaIndex (0,1,3),true,(371353/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[208, 1, 180],⟨areaIndex (0,3,9),true,(315423/1000000)⟩⟩, .regular ⟨.polynomial 2,[208, 205, 0, 206, 6],⟨areaIndex (0,8,9),true,(149323/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(149323/1000000)⟩, ⟨areaIndex (0,3,9),true,(315423/1000000)⟩, ⟨areaIndex (0,1,3),true,(371353/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(129423/1000000)⟩, ⟨areaIndex (0,1,7),true,(185353/1000000)⟩, ⟨areaIndex (4,8,9),false,(18937/31250)⟩,
   ⟨areaIndex (0,8,9),true,(149321/1000000)⟩, ⟨areaIndex (0,3,4),false,(628679/1000000)⟩, ⟨areaIndex (0,3,9),true,(315411/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(129411/1000000)⟩, ⟨areaIndex (0,8,9),true,(74649/500000)⟩, ⟨areaIndex (0,3,9),true,(31541/100000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 6,[206, 175, 0, 178, 5],⟨areaIndex (0,7,9),true,(8089/62500)⟩⟩, .regular ⟨.polynomial 11,[211, 0, 183],⟨areaIndex (0,3,9),true,(9857/31250)⟩⟩,
   .regular ⟨.polynomial 12,[4],⟨areaIndex (0,3,4),false,(628647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[0, 46, 210, 212, 1, 209],⟨areaIndex (0,8,9),true,(14933/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[1, 47, 211, 213, 174, 188],⟨areaIndex (4,8,9),false,(60597/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[157, 32, 38, 195, 220, 7, 218],⟨areaIndex (0,1,7),true,(46341/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[1, 181, 184, 185, 212, 2],⟨areaIndex (0,7,9),true,(32357/250000)⟩⟩, .regular ⟨.polynomial 14,[1, 217, 202],⟨areaIndex (0,1,3),true,(92841/250000)⟩⟩,
   .regular ⟨.polynomial 17,[218, 1, 190],⟨areaIndex (0,3,9),true,(78857/250000)⟩⟩, .regular ⟨.polynomial 12,[1],⟨areaIndex (0,3,4),false,(157159/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[0, 53, 217, 219, 1, 216],⟨areaIndex (0,8,9),true,(74667/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[1, 54, 218, 220, 181, 195],⟨areaIndex (4,8,9),false,(121193/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(121193/200000)⟩, ⟨areaIndex (0,8,9),true,(74667/500000)⟩, ⟨areaIndex (0,3,4),false,(157159/250000)⟩,
   ⟨areaIndex (0,3,9),true,(78857/250000)⟩, ⟨areaIndex (0,1,3),true,(92841/250000)⟩, ⟨areaIndex (0,7,9),true,(32357/250000)⟩,
   ⟨areaIndex (0,1,7),true,(46341/250000)⟩, ⟨areaIndex (4,8,9),false,(60597/100000)⟩, ⟨areaIndex (0,8,9),true,(14933/100000)⟩,
   ⟨areaIndex (0,3,4),false,(628647/1000000)⟩, ⟨areaIndex (0,3,9),true,(9857/31250)⟩, ⟨areaIndex (0,7,9),true,(8089/62500)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[0, 187, 190, 191, 218, 1],⟨areaIndex (0,7,9),true,(12943/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(12943/100000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(78857/250000)⟩, ⟨areaIndex (0,7,9),true,(12943/100000)⟩, ⟨areaIndex (0,8,9),true,(74667/500000)⟩,
   ⟨areaIndex (1,2,7),true,(11657/125000)⟩]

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
  have hsub : exported.all (state15.contains) = true := by decide +kernel
  intro e he
  exact hb16 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpppStage0
