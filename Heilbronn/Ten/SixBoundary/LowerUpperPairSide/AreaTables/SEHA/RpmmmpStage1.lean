module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(287923/1000000)), ((21139/200000),(279287/500000)), ((214349/500000),(881577/1000000)), ((83193/200000),(907/1000)), ((28237/200000),(5029/8000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((92297/250000),(907/1000)), ((32181/100000),(82911/100000)), ((78929/500000),(645551/1000000)), ((89121/200000),(168987/200000)), ((71/100),(1)), ((119863/1000000),(576193/1000000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) true, Bracket.fact (0,3,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(83833183913/100000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(61700333799/250000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (83833183913/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (61700333799/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,3,4,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 0 4 3 5 7 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 5 7 0 3 4 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (0,3,4,8)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,3,5,7)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (2,3,7,8)

def clause10 : Clause := [(relation10.index facts false).getD []]

def terms11 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation14 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨0,1,2,3,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,2,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 4 0 3 7 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,3,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   clause11_holds S hbox hs,
   clause12_holds S hs,
   clause13_holds S hs,
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 21, 9],⟨areaIndex (0,4,7),false,(163083/250000)⟩⟩, .regular ⟨.polynomial 1,[2, 19, 9],⟨areaIndex (0,3,8),false,(163083/250000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 23, 9],⟨areaIndex (0,5,7),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 3,[25, 21, 23, 22, 4],⟨areaIndex (0,5,8),true,(107939/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[28, 11, 25, 20, 4],⟨areaIndex (2,3,7),true,(9941/100000)⟩⟩, .regular ⟨.polynomial 5,[27, 10, 26, 11, 3],⟨areaIndex (3,5,7),true,(112199/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 24, 8, 29, 11, 25, 5],⟨areaIndex (3,5,8),true,(64097/500000)⟩⟩, .regular ⟨.polynomial 7,[30, 9, 25, 1, 27, 10, 4],⟨areaIndex (3,4,8),true,(72697/500000)⟩⟩,
   .regular ⟨.polynomial 8,[9, 26, 0],⟨areaIndex (0,3,8),false,(299969/500000)⟩⟩, .regular ⟨.polynomial 9,[9, 30, 3],⟨areaIndex (0,5,7),false,(337469/500000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 21, 15],⟨areaIndex (2,3,8),true,(28541/100000)⟩⟩, .regular ⟨.polynomial 11,[34],⟨areaIndex (0,1,3),false,(153/500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (2,3,8),true,(28541/100000)⟩, ⟨areaIndex (0,5,7),false,(337469/500000)⟩,
   ⟨areaIndex (0,3,8),false,(299969/500000)⟩, ⟨areaIndex (3,4,8),true,(72697/500000)⟩, ⟨areaIndex (3,5,8),true,(64097/500000)⟩,
   ⟨areaIndex (3,5,7),true,(112199/1000000)⟩, ⟨areaIndex (2,3,7),true,(9941/100000)⟩, ⟨areaIndex (0,5,8),true,(107939/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(694137/1000000)⟩, ⟨areaIndex (0,3,8),false,(163083/250000)⟩, ⟨areaIndex (0,4,7),false,(163083/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[22],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 13,[28],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[5, 19, 31, 35, 37, 6],⟨areaIndex (3,4,7),true,(130119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[6, 20, 32, 36, 37, 8],⟨areaIndex (3,5,7),true,(127453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[6, 18, 33, 12, 39, 26, 1],⟨areaIndex (3,4,8),true,(45437/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[4, 10, 29, 6, 44, 43, 42],⟨areaIndex (0,1,8),true,(98963/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[19, 39, 3],⟨areaIndex (0,4,7),false,(615213/1000000)⟩⟩, .regular ⟨.polynomial 1,[20, 37, 2],⟨areaIndex (0,3,8),false,(8806/15625)⟩⟩,
   .regular ⟨.polynomial 14,[47, 42, 45, 44, 8],⟨areaIndex (0,2,5),true,(285929/1000000)⟩⟩, .regular ⟨.polynomial 15,[48, 41, 3, 45, 9],⟨areaIndex (0,2,8),true,(164611/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[46, 6, 43, 38, 22],⟨areaIndex (2,3,7),true,(109071/1000000)⟩⟩, .regular ⟨.polynomial 16,[46, 28, 44, 6, 3],⟨areaIndex (3,4,7),true,(144511/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(144511/1000000)⟩, ⟨areaIndex (2,3,7),true,(109071/1000000)⟩, ⟨areaIndex (0,2,8),true,(164611/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(285929/1000000)⟩, ⟨areaIndex (0,3,8),false,(8806/15625)⟩, ⟨areaIndex (0,4,7),false,(615213/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(98963/1000000)⟩, ⟨areaIndex (3,4,8),true,(45437/250000)⟩, ⟨areaIndex (3,5,7),true,(127453/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(130119/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 5,[46, 29, 45, 17, 4],⟨areaIndex (3,5,7),true,(67837/500000)⟩⟩, .regular ⟨.polynomial 17,[4, 18, 47, 37, 12],⟨areaIndex (0,5,8),true,(27893/250000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 44, 28, 49, 31, 45, 7],⟨areaIndex (3,5,8),true,(69739/500000)⟩⟩, .regular ⟨.polynomial 18,[5, 45, 40],⟨areaIndex (0,2,4),true,(350611/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[29, 49, 4],⟨areaIndex (0,4,7),false,(600821/1000000)⟩⟩, .regular ⟨.polynomial 9,[29, 50, 4],⟨areaIndex (0,5,7),false,(651463/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 41, 35],⟨areaIndex (2,3,8),true,(295071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[11, 36, 48, 52, 53, 4],⟨areaIndex (3,5,7),true,(2149/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[2, 34, 49, 6, 55, 42, 8],⟨areaIndex (3,4,8),true,(93809/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[20, 6, 45, 2, 12, 55],⟨areaIndex (0,5,8),true,(115129/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[35, 52, 1],⟨areaIndex (0,3,8),false,(278857/500000)⟩⟩, .regular ⟨.polynomial 4,[59, 3, 56, 51, 35],⟨areaIndex (2,3,7),true,(55949/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(55949/500000)⟩, ⟨areaIndex (0,3,8),false,(278857/500000)⟩, ⟨areaIndex (0,5,8),true,(115129/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(93809/500000)⟩, ⟨areaIndex (3,5,7),true,(2149/15625)⟩, ⟨areaIndex (2,3,8),true,(295071/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(651463/1000000)⟩, ⟨areaIndex (0,4,7),false,(600821/1000000)⟩, ⟨areaIndex (0,2,4),true,(350611/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(69739/500000)⟩, ⟨areaIndex (0,5,8),true,(27893/250000)⟩, ⟨areaIndex (3,5,7),true,(67837/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 16,[59, 41, 57, 3, 1],⟨areaIndex (3,4,7),true,(147011/1000000)⟩⟩, .regular ⟨.polynomial 5,[59, 42, 58, 10, 2],⟨areaIndex (3,5,7),true,(17373/125000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 56, 40, 61, 43, 57, 9],⟨areaIndex (3,5,8),true,(143331/1000000)⟩⟩, .regular ⟨.polynomial 20,[60, 52, 44, 11, 59, 53, 25],⟨areaIndex (0,7,8),true,(93207/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[41, 61, 3],⟨areaIndex (0,4,7),false,(598321/1000000)⟩⟩, .regular ⟨.polynomial 9,[41, 62, 3],⟨areaIndex (0,5,7),false,(648153/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[63, 2, 47],⟨areaIndex (0,3,8),true,(279207/1000000)⟩⟩, .regular ⟨.polynomial 10,[7, 54, 48],⟨areaIndex (2,3,8),true,(148949/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[9, 49, 4, 65, 66, 5],⟨areaIndex (3,5,7),true,(69813/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[3, 47, 5, 11, 68, 55, 8],⟨areaIndex (3,4,8),true,(47207/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[33, 7, 58, 2, 25, 68],⟨areaIndex (0,5,8),true,(14543/125000)⟩⟩, .regular ⟨.polynomial 1,[48, 65, 1],⟨areaIndex (0,3,8),false,(69563/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(69563/125000)⟩, ⟨areaIndex (0,5,8),true,(14543/125000)⟩, ⟨areaIndex (3,4,8),true,(47207/250000)⟩,
   ⟨areaIndex (3,5,7),true,(69813/500000)⟩, ⟨areaIndex (2,3,8),true,(148949/500000)⟩, ⟨areaIndex (0,3,8),true,(279207/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(648153/1000000)⟩, ⟨areaIndex (0,4,7),false,(598321/1000000)⟩, ⟨areaIndex (0,7,8),true,(93207/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(143331/1000000)⟩, ⟨areaIndex (3,5,7),true,(17373/125000)⟩, ⟨areaIndex (3,4,7),true,(147011/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 15,[75, 5, 30, 72, 36],⟨areaIndex (0,2,8),true,(82337/500000)⟩⟩, .regular ⟨.polynomial 4,[73, 4, 70, 65, 49],⟨areaIndex (2,3,7),true,(28121/250000)⟩⟩,
   .regular ⟨.polynomial 16,[73, 55, 71, 4, 2],⟨areaIndex (3,4,7),true,(147533/1000000)⟩⟩, .regular ⟨.polynomial 5,[73, 56, 72, 12, 3],⟨areaIndex (3,5,7),true,(13993/100000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 70, 54, 75, 57, 71, 11],⟨areaIndex (3,5,8),true,(144077/1000000)⟩⟩, .regular ⟨.polynomial 20,[74, 66, 58, 25, 10, 67, 39],⟨areaIndex (0,7,8),true,(46617/500000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 72, 67],⟨areaIndex (0,2,4),true,(175337/500000)⟩⟩, .regular ⟨.polynomial 19,[56, 76, 4],⟨areaIndex (0,4,7),false,(597799/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[56, 77, 4],⟨areaIndex (0,5,7),false,(647207/1000000)⟩⟩, .regular ⟨.polynomial 21,[78, 3, 62],⟨areaIndex (0,3,8),true,(139617/500000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 69, 63],⟨areaIndex (2,3,8),true,(74621/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[11, 64, 5, 80, 81, 6],⟨areaIndex (3,5,7),true,(70027/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(70027/500000)⟩, ⟨areaIndex (2,3,8),true,(74621/250000)⟩, ⟨areaIndex (0,3,8),true,(139617/500000)⟩,
   ⟨areaIndex (0,5,7),false,(647207/1000000)⟩, ⟨areaIndex (0,4,7),false,(597799/1000000)⟩, ⟨areaIndex (0,2,4),true,(175337/500000)⟩,
   ⟨areaIndex (0,7,8),true,(46617/500000)⟩, ⟨areaIndex (3,5,8),true,(144077/1000000)⟩, ⟨areaIndex (3,5,7),true,(13993/100000)⟩,
   ⟨areaIndex (3,4,7),true,(147533/1000000)⟩, ⟨areaIndex (2,3,7),true,(28121/250000)⟩, ⟨areaIndex (0,2,8),true,(82337/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[3, 62, 6, 13, 83, 70, 9],⟨areaIndex (3,4,8),true,(189163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[48, 8, 73, 2, 40, 83],⟨areaIndex (0,5,8),true,(116579/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[63, 80, 1],⟨areaIndex (0,3,8),false,(556169/1000000)⟩⟩, .regular ⟨.polynomial 15,[90, 5, 45, 87, 51],⟨areaIndex (0,2,8),true,(82341/500000)⟩⟩,
   .regular ⟨.polynomial 4,[88, 4, 85, 80, 64],⟨areaIndex (2,3,7),true,(28151/250000)⟩⟩, .regular ⟨.polynomial 16,[88, 70, 86, 4, 2],⟨areaIndex (3,4,7),true,(73839/500000)⟩⟩,
   .regular ⟨.polynomial 5,[88, 71, 87, 13, 3],⟨areaIndex (3,5,7),true,(140139/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 85, 69, 90, 72, 86, 11],⟨areaIndex (3,5,8),true,(28847/200000)⟩⟩,
   .regular ⟨.polynomial 20,[89, 81, 73, 13, 10, 82, 54],⟨areaIndex (0,7,8),true,(46623/500000)⟩⟩, .regular ⟨.polynomial 18,[5, 87, 82],⟨areaIndex (0,2,4),true,(175341/500000)⟩⟩,
   .regular ⟨.polynomial 19,[71, 91, 4],⟨areaIndex (0,4,7),false,(298827/500000)⟩⟩, .regular ⟨.polynomial 9,[71, 92, 4],⟨areaIndex (0,5,7),false,(323499/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(323499/500000)⟩, ⟨areaIndex (0,4,7),false,(298827/500000)⟩, ⟨areaIndex (0,2,4),true,(175341/500000)⟩,
   ⟨areaIndex (0,7,8),true,(46623/500000)⟩, ⟨areaIndex (3,5,8),true,(28847/200000)⟩, ⟨areaIndex (3,5,7),true,(140139/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(73839/500000)⟩, ⟨areaIndex (2,3,7),true,(28151/250000)⟩, ⟨areaIndex (0,2,8),true,(82341/500000)⟩,
   ⟨areaIndex (0,3,8),false,(556169/1000000)⟩, ⟨areaIndex (0,5,8),true,(116579/1000000)⟩, ⟨areaIndex (3,4,8),true,(189163/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 21,[93, 3, 77],⟨areaIndex (0,3,8),true,(139623/500000)⟩⟩, .regular ⟨.polynomial 10,[8, 84, 78],⟨areaIndex (2,3,8),true,(74651/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[11, 79, 5, 95, 96, 6],⟨areaIndex (3,5,7),true,(28033/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[3, 77, 6, 13, 98, 85, 9],⟨areaIndex (3,4,8),true,(4731/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[63, 8, 88, 2, 55, 98],⟨areaIndex (0,5,8),true,(116629/1000000)⟩⟩, .regular ⟨.polynomial 1,[78, 95, 1],⟨areaIndex (0,3,8),false,(139023/250000)⟩⟩,
   .regular ⟨.polynomial 15,[105, 5, 60, 102, 66],⟨areaIndex (0,2,8),true,(82343/500000)⟩⟩, .regular ⟨.polynomial 4,[103, 4, 100, 95, 79],⟨areaIndex (2,3,7),true,(22527/200000)⟩⟩,
   .regular ⟨.polynomial 16,[103, 85, 101, 4, 2],⟨areaIndex (3,4,7),true,(147711/1000000)⟩⟩, .regular ⟨.polynomial 5,[103, 86, 102, 13, 3],⟨areaIndex (3,5,7),true,(28037/200000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 100, 84, 105, 87, 101, 11],⟨areaIndex (3,5,8),true,(144277/1000000)⟩⟩, .regular ⟨.polynomial 20,[104, 96, 88, 13, 10, 97, 69],⟨areaIndex (0,7,8),true,(1457/15625)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(1457/15625)⟩, ⟨areaIndex (3,5,8),true,(144277/1000000)⟩, ⟨areaIndex (3,5,7),true,(28037/200000)⟩,
   ⟨areaIndex (3,4,7),true,(147711/1000000)⟩, ⟨areaIndex (2,3,7),true,(22527/200000)⟩, ⟨areaIndex (0,2,8),true,(82343/500000)⟩,
   ⟨areaIndex (0,3,8),false,(139023/250000)⟩, ⟨areaIndex (0,5,8),true,(116629/1000000)⟩, ⟨areaIndex (3,4,8),true,(4731/25000)⟩,
   ⟨areaIndex (3,5,7),true,(28033/200000)⟩, ⟨areaIndex (2,3,8),true,(74651/250000)⟩, ⟨areaIndex (0,3,8),true,(139623/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 18,[5, 102, 97],⟨areaIndex (0,2,4),true,(175343/500000)⟩⟩, .regular ⟨.polynomial 19,[86, 106, 4],⟨areaIndex (0,4,7),false,(597621/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[86, 107, 4],⟨areaIndex (0,5,7),false,(80869/125000)⟩⟩, .regular ⟨.polynomial 21,[108, 3, 92],⟨areaIndex (0,3,8),true,(17453/62500)⟩⟩,
   .regular ⟨.polynomial 10,[8, 99, 93],⟨areaIndex (2,3,8),true,(59727/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[2, 91, 5, 12, 112, 99, 8],⟨areaIndex (3,4,8),true,(189257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[77, 7, 102, 1, 69, 112],⟨areaIndex (0,5,8),true,(58321/500000)⟩⟩, .regular ⟨.polynomial 1,[92, 109, 1],⟨areaIndex (0,3,8),false,(22243/40000)⟩⟩,
   .regular ⟨.polynomial 16,[115, 97, 113, 2, 0],⟨areaIndex (3,4,7),true,(147719/1000000)⟩⟩, .regular ⟨.polynomial 5,[115, 98, 114, 10, 1],⟨areaIndex (3,5,7),true,(35049/250000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 112, 96, 117, 99, 113, 8],⟨areaIndex (3,5,8),true,(144287/1000000)⟩⟩, .regular ⟨.polynomial 20,[116, 108, 100, 10, 7, 109, 81],⟨areaIndex (0,7,8),true,(93249/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(93249/1000000)⟩, ⟨areaIndex (3,5,8),true,(144287/1000000)⟩, ⟨areaIndex (3,5,7),true,(35049/250000)⟩,
   ⟨areaIndex (3,4,7),true,(147719/1000000)⟩, ⟨areaIndex (0,3,8),false,(22243/40000)⟩, ⟨areaIndex (0,5,8),true,(58321/500000)⟩,
   ⟨areaIndex (3,4,8),true,(189257/1000000)⟩, ⟨areaIndex (2,3,8),true,(59727/200000)⟩, ⟨areaIndex (0,3,8),true,(17453/62500)⟩,
   ⟨areaIndex (0,5,7),false,(80869/125000)⟩, ⟨areaIndex (0,4,7),false,(597621/1000000)⟩, ⟨areaIndex (0,2,4),true,(175343/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 9,[96, 117, 2],⟨areaIndex (0,5,7),false,(646941/1000000)⟩⟩, .regular ⟨.polynomial 21,[118, 1, 102],⟨areaIndex (0,3,8),true,(279249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[1, 100, 2, 7, 121, 108, 5],⟨areaIndex (3,4,8),true,(189261/1000000)⟩⟩, .regular ⟨.polynomial 1,[100, 117, 0],⟨areaIndex (0,3,8),false,(556071/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[123, 105, 121, 1, 0],⟨areaIndex (3,4,7),true,(3693/25000)⟩⟩, .regular ⟨.polynomial 5,[123, 106, 122, 6, 1],⟨areaIndex (3,5,7),true,(140199/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[103, 123, 1],⟨areaIndex (0,4,7),false,(149403/250000)⟩⟩, .regular ⟨.polynomial 6,[1, 121, 105, 126, 108, 122, 0],⟨areaIndex (3,5,8),true,(14429/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(14429/100000)⟩, ⟨areaIndex (0,4,7),false,(149403/250000)⟩, ⟨areaIndex (3,5,7),true,(140199/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(3693/25000)⟩, ⟨areaIndex (0,3,8),false,(556071/1000000)⟩, ⟨areaIndex (3,4,8),true,(189261/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(279249/1000000)⟩, ⟨areaIndex (0,5,7),false,(646941/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279249/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93249/1000000)⟩, ⟨areaIndex (3,5,7),true,(140199/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(14429/100000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state8.contains) = true := by decide +kernel
  intro e he
  exact hb9 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmmmpStage1
