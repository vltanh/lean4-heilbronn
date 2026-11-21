module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmStage0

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(818980441199/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .six 0 1 2 3 5 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .affine (0,1,3,7)

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .affine (0,3,5,8)

def clause5 : Clause := [(relation5.index facts true).getD []]

def terms6 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause6 : Clause := [(terms6.index facts).getD []]

theorem clause6_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause6).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms6 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms6,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms7 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause7 : Clause := [(terms7.index facts).getD []]

theorem clause7_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause7).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms7 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms7,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation8 : Relation := .fan (0,1,3) 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .fan (0,3,4) 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .fan (0,3,5) 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def terms12 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   clause6_holds S hbox hs,
   clause7_holds S hs,
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   clause12_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 16, 10],⟨areaIndex (2,5,7),false,(194851/250000)⟩⟩, .regular ⟨.polynomial 1,[32, 20, 31, 21, 6],⟨areaIndex (3,5,7),true,(110489/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[19, 9, 16, 0, 1],⟨areaIndex (3,5,8),true,(95993/1000000)⟩⟩, .regular ⟨.polynomial 3,[1, 39, 18, 38, 19, 37, 4],⟨areaIndex (0,1,7),true,(100233/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 34, 23],⟨areaIndex (0,1,3),true,(286233/1000000)⟩⟩, .regular ⟨.polynomial 5,[34, 31, 2],⟨areaIndex (0,3,5),true,(281993/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[38],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩, .regular ⟨.polynomial 7,[19],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[1, 27, 38, 4, 41, 31, 0],⟨areaIndex (2,5,7),false,(25961/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[2, 28, 39, 5, 3, 29],⟨areaIndex (3,5,7),true,(12589/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[2, 0, 25, 26, 46, 5, 44],⟨areaIndex (0,1,7),true,(152439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 18, 24, 25, 29, 23, 22],⟨areaIndex (3,4,8),true,(29913/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(29913/250000)⟩, ⟨areaIndex (0,1,7),true,(152439/1000000)⟩, ⟨areaIndex (3,5,7),true,(12589/100000)⟩,
   ⟨areaIndex (2,5,7),false,(25961/40000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩,
   ⟨areaIndex (0,3,5),true,(281993/1000000)⟩, ⟨areaIndex (0,1,3),true,(286233/1000000)⟩, ⟨areaIndex (0,1,7),true,(100233/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(95993/1000000)⟩, ⟨areaIndex (3,5,7),true,(110489/1000000)⟩, ⟨areaIndex (2,5,7),false,(194851/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 19, 25, 26, 29, 2],⟨areaIndex (3,5,8),true,(117483/1000000)⟩⟩, .regular ⟨.polynomial 8,[2, 43, 32],⟨areaIndex (0,1,3),true,(338439/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[43, 42, 2],⟨areaIndex (0,3,4),true,(76413/250000)⟩⟩, .regular ⟨.polynomial 10,[44, 41, 2],⟨areaIndex (0,3,5),true,(303483/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[52, 36, 50, 40, 9],⟨areaIndex (1,2,5),true,(101513/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 36, 47, 37, 10],⟨areaIndex (3,5,7),true,(64331/500000)⟩⟩,
   .regular ⟨.polynomial 2,[35, 25, 32, 0, 9],⟨areaIndex (3,5,8),true,(2947/25000)⟩⟩, .regular ⟨.polynomial 5,[48, 45, 0],⟨areaIndex (0,3,5),true,(7597/25000)⟩⟩,
   .regular ⟨.polynomial 6,[5],⟨areaIndex (0,1,3),false,(173587/250000)⟩⟩, .regular ⟨.polynomial 6,[7],⟨areaIndex (0,3,4),false,(661561/1000000)⟩⟩,
   .support 12 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [49, 13] ⟨areaIndex (0,2,5),true,(101993/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[2, 42, 53, 12, 27, 26],⟨areaIndex (0,5,7),false,(44619/62500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(44619/62500)⟩, ⟨areaIndex (0,2,5),true,(101993/1000000)⟩, ⟨areaIndex (0,3,4),false,(661561/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(173587/250000)⟩, ⟨areaIndex (0,3,5),true,(7597/25000)⟩, ⟨areaIndex (3,5,8),true,(2947/25000)⟩,
   ⟨areaIndex (3,5,7),true,(64331/500000)⟩, ⟨areaIndex (1,2,5),true,(101513/1000000)⟩, ⟨areaIndex (0,3,5),true,(303483/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(76413/250000)⟩, ⟨areaIndex (0,1,3),true,(338439/1000000)⟩, ⟨areaIndex (3,5,8),true,(117483/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[3, 43, 54, 13, 1, 7, 16],⟨areaIndex (2,5,7),false,(636779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[4, 44, 55, 14, 5, 45],⟨areaIndex (3,5,7),true,(66827/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, false⟩,[4, 14, 54, 55, 28, 26],⟨areaIndex (3,8,9),false,(20731/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[3, 34, 52, 53, 63, 10, 49],⟨areaIndex (1,2,8),true,(23527/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[4, 35, 53, 54, 13, 40, 39],⟨areaIndex (3,4,8),true,(60351/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[21, 3, 44, 45, 65, 15, 63],⟨areaIndex (0,1,7),true,(84249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 37, 43, 44, 47, 4],⟨areaIndex (3,5,8),true,(30219/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[4, 37, 39, 40, 55, 3, 52],⟨areaIndex (1,2,7),true,(18631/200000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 62, 51],⟨areaIndex (0,1,3),true,(177249/500000)⟩⟩, .regular ⟨.polynomial 9,[62, 61, 4],⟨areaIndex (0,3,4),true,(153351/500000)⟩⟩,
   .regular ⟨.polynomial 10,[63, 60, 3],⟨areaIndex (0,3,5),true,(76719/250000)⟩⟩, .regular ⟨.polynomial 11,[71, 55, 69, 59, 14],⟨areaIndex (1,2,5),true,(105409/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(105409/1000000)⟩, ⟨areaIndex (0,3,5),true,(76719/250000)⟩, ⟨areaIndex (0,3,4),true,(153351/500000)⟩,
   ⟨areaIndex (0,1,3),true,(177249/500000)⟩, ⟨areaIndex (1,2,7),true,(18631/200000)⟩, ⟨areaIndex (3,5,8),true,(30219/250000)⟩,
   ⟨areaIndex (0,1,7),true,(84249/500000)⟩, ⟨areaIndex (3,4,8),true,(60351/500000)⟩, ⟨areaIndex (1,2,8),true,(23527/250000)⟩,
   ⟨areaIndex (3,8,9),false,(20731/31250)⟩, ⟨areaIndex (3,5,7),true,(66827/500000)⟩, ⟨areaIndex (2,5,7),false,(636779/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 1,[1, 55, 66, 56, 15],⟨areaIndex (3,5,7),true,(26811/200000)⟩⟩, .regular ⟨.polynomial 2,[54, 44, 51, 0, 12],⟨areaIndex (3,5,8),true,(24187/200000)⟩⟩,
   .regular ⟨.polynomial 5,[67, 64, 0],⟨areaIndex (0,3,5),true,(61387/200000)⟩⟩, .regular ⟨.polynomial 6,[5],⟨areaIndex (0,1,3),false,(346649/500000)⟩⟩,
   .regular ⟨.polynomial 6,[7],⟨areaIndex (0,3,4),false,(322751/500000)⟩⟩, .support 12 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [68, 16] ⟨areaIndex (0,2,5),true,(105333/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[2, 61, 72, 12, 46, 45],⟨areaIndex (0,5,7),false,(178413/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[3, 62, 73, 13, 1, 7, 35],⟨areaIndex (2,5,7),false,(635399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[4, 63, 74, 14, 5, 64],⟨areaIndex (3,5,7),true,(67133/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, false⟩,[4, 16, 73, 74, 47, 45],⟨areaIndex (3,8,9),false,(660313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[3, 53, 71, 72, 82, 10, 14],⟨areaIndex (1,2,8),true,(94637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[4, 54, 72, 73, 13, 59, 58],⟨areaIndex (3,4,8),true,(7553/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(7553/62500)⟩, ⟨areaIndex (1,2,8),true,(94637/1000000)⟩, ⟨areaIndex (3,8,9),false,(660313/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(67133/500000)⟩, ⟨areaIndex (2,5,7),false,(635399/1000000)⟩, ⟨areaIndex (0,5,7),false,(178413/250000)⟩,
   ⟨areaIndex (0,2,5),true,(105333/1000000)⟩, ⟨areaIndex (0,3,4),false,(322751/500000)⟩, ⟨areaIndex (0,1,3),false,(346649/500000)⟩,
   ⟨areaIndex (0,3,5),true,(61387/200000)⟩, ⟨areaIndex (3,5,8),true,(24187/200000)⟩, ⟨areaIndex (3,5,7),true,(26811/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[40, 3, 63, 64, 84, 15, 82],⟨areaIndex (0,1,7),true,(86719/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 56, 62, 63, 66, 4],⟨areaIndex (3,5,8),true,(30307/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[4, 56, 58, 59, 74, 3, 71],⟨areaIndex (1,2,7),true,(9323/100000)⟩⟩, .regular ⟨.polynomial 8,[2, 81, 70],⟨areaIndex (0,1,3),true,(179719/500000)⟩⟩,
   .regular ⟨.polynomial 9,[81, 80, 4],⟨areaIndex (0,3,4),true,(9589/31250)⟩⟩, .regular ⟨.polynomial 10,[82, 79, 3],⟨areaIndex (0,3,5),true,(76807/250000)⟩⟩,
   .regular ⟨.polynomial 11,[90, 74, 88, 78, 14],⟨areaIndex (1,2,5),true,(105569/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 74, 85, 75, 15],⟨areaIndex (3,5,7),true,(67153/500000)⟩⟩,
   .regular ⟨.polynomial 2,[73, 63, 70, 0, 12],⟨areaIndex (3,5,8),true,(60617/500000)⟩⟩, .regular ⟨.polynomial 5,[86, 83, 0],⟨areaIndex (0,3,5),true,(153617/500000)⟩⟩,
   .regular ⟨.polynomial 6,[5],⟨areaIndex (0,1,3),false,(21661/31250)⟩⟩, .regular ⟨.polynomial 6,[7],⟨areaIndex (0,3,4),false,(320281/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(320281/500000)⟩, ⟨areaIndex (0,1,3),false,(21661/31250)⟩, ⟨areaIndex (0,3,5),true,(153617/500000)⟩,
   ⟨areaIndex (3,5,8),true,(60617/500000)⟩, ⟨areaIndex (3,5,7),true,(67153/500000)⟩, ⟨areaIndex (1,2,5),true,(105569/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(76807/250000)⟩, ⟨areaIndex (0,3,4),true,(9589/31250)⟩, ⟨areaIndex (0,1,3),true,(179719/500000)⟩,
   ⟨areaIndex (1,2,7),true,(9323/100000)⟩, ⟨areaIndex (3,5,8),true,(30307/250000)⟩, ⟨areaIndex (0,1,7),true,(86719/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.support 12 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [87, 16] ⟨areaIndex (0,2,5),true,(105709/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[2, 80, 91, 12, 65, 64],⟨areaIndex (0,5,7),false,(713617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[3, 81, 92, 13, 1, 7, 54],⟨areaIndex (2,5,7),false,(63527/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[4, 82, 93, 14, 5, 83],⟨areaIndex (3,5,7),true,(26867/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, false⟩,[4, 16, 92, 93, 66, 64],⟨areaIndex (3,8,9),false,(131867/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[3, 72, 90, 91, 101, 10, 14],⟨areaIndex (1,2,8),true,(94667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[4, 73, 91, 92, 13, 78, 77],⟨areaIndex (3,4,8),true,(120869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[59, 3, 82, 83, 103, 15, 101],⟨areaIndex (0,1,7),true,(87479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 75, 81, 82, 85, 4],⟨areaIndex (3,5,8),true,(121263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[4, 75, 77, 78, 93, 3, 90],⟨areaIndex (1,2,7),true,(18647/200000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 100, 89],⟨areaIndex (0,1,3),true,(180479/500000)⟩⟩, .regular ⟨.polynomial 9,[100, 99, 4],⟨areaIndex (0,3,4),true,(306869/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(306869/1000000)⟩, ⟨areaIndex (0,1,3),true,(180479/500000)⟩, ⟨areaIndex (1,2,7),true,(18647/200000)⟩,
   ⟨areaIndex (3,5,8),true,(121263/1000000)⟩, ⟨areaIndex (0,1,7),true,(87479/500000)⟩, ⟨areaIndex (3,4,8),true,(120869/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(94667/1000000)⟩, ⟨areaIndex (3,8,9),false,(131867/200000)⟩, ⟨areaIndex (3,5,7),true,(26867/200000)⟩,
   ⟨areaIndex (2,5,7),false,(63527/100000)⟩, ⟨areaIndex (0,5,7),false,(713617/1000000)⟩, ⟨areaIndex (0,2,5),true,(105709/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 10,[101, 98, 3],⟨areaIndex (0,3,5),true,(307263/1000000)⟩⟩, .regular ⟨.polynomial 11,[109, 93, 107, 97, 14],⟨areaIndex (1,2,5),true,(105591/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[1, 93, 104, 94, 15],⟨areaIndex (3,5,7),true,(134339/1000000)⟩⟩, .regular ⟨.polynomial 2,[92, 82, 89, 0, 12],⟨areaIndex (3,5,8),true,(7579/62500)⟩⟩,
   .regular ⟨.polynomial 5,[105, 102, 0],⟨areaIndex (0,3,5),true,(4801/15625)⟩⟩, .regular ⟨.polynomial 6,[5],⟨areaIndex (0,1,3),false,(693131/1000000)⟩⟩,
   .support 12 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [105, 15] ⟨areaIndex (0,2,5),true,(6609/62500)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[1, 98, 109, 11, 83, 82],⟨areaIndex (0,5,7),false,(178403/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[2, 99, 110, 12, 1, 6, 72],⟨areaIndex (2,5,7),false,(317627/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[3, 100, 111, 13, 4, 101],⟨areaIndex (3,5,7),true,(134343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[2, 89, 107, 108, 10, 94, 93],⟨areaIndex (3,4,8),true,(15109/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[75, 1, 98, 99, 119, 12, 117],⟨areaIndex (0,1,7),true,(7017/40000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(7017/40000)⟩, ⟨areaIndex (3,4,8),true,(15109/125000)⟩, ⟨areaIndex (3,5,7),true,(134343/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(317627/500000)⟩, ⟨areaIndex (0,5,7),false,(178403/250000)⟩, ⟨areaIndex (0,2,5),true,(6609/62500)⟩,
   ⟨areaIndex (0,1,3),false,(693131/1000000)⟩, ⟨areaIndex (0,3,5),true,(4801/15625)⟩, ⟨areaIndex (3,5,8),true,(7579/62500)⟩,
   ⟨areaIndex (3,5,7),true,(134339/1000000)⟩, ⟨areaIndex (1,2,5),true,(105591/1000000)⟩, ⟨areaIndex (0,3,5),true,(307263/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 91, 97, 98, 101, 2],⟨areaIndex (3,5,8),true,(121267/1000000)⟩⟩, .regular ⟨.polynomial 9,[114, 113, 2],⟨areaIndex (0,3,4),true,(38359/125000)⟩⟩,
   .regular ⟨.polynomial 10,[115, 112, 1],⟨areaIndex (0,3,5),true,(307267/1000000)⟩⟩, .regular ⟨.polynomial 11,[123, 107, 121, 111, 9],⟨areaIndex (1,2,5),true,(52797/500000)⟩⟩,
   .regular ⟨.polynomial 6,[2],⟨areaIndex (0,1,3),false,(86641/125000)⟩⟩, .support 12 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [116, 8] ⟨areaIndex (0,2,5),true,(26437/250000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[1, 109, 120, 6, 0, 2, 82],⟨areaIndex (2,5,7),false,(158813/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[2, 110, 121, 7, 4, 111],⟨areaIndex (3,5,7),true,(16793/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 99, 105, 106, 109, 0],⟨areaIndex (3,5,8),true,(30317/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(30317/250000)⟩, ⟨areaIndex (3,5,7),true,(16793/125000)⟩, ⟨areaIndex (2,5,7),false,(158813/250000)⟩,
   ⟨areaIndex (0,2,5),true,(26437/250000)⟩, ⟨areaIndex (0,1,3),false,(86641/125000)⟩, ⟨areaIndex (1,2,5),true,(52797/500000)⟩,
   ⟨areaIndex (0,3,5),true,(307267/1000000)⟩, ⟨areaIndex (0,3,4),true,(38359/125000)⟩, ⟨areaIndex (3,5,8),true,(121267/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(18647/200000)⟩,
   ⟨areaIndex (3,5,7),true,(16793/125000)⟩, ⟨areaIndex (3,5,8),true,(30317/250000)⟩]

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
  have hsub : exported.all (state7.contains) = true := by decide +kernel
  intro e he
  exact hb8 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmStage0
