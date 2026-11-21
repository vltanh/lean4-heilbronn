module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rpmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmpmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((15387/125000),(89169/200000)), ((53027/500000),(132489/250000)), ((191607/500000),(215299/250000)), ((104033/250000),(158283/200000)), ((191607/500000),(215299/250000)), ((677251/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((238107/500000),(907/1000)), ((88873/250000),(713089/1000000)), ((34221/200000),(616561/1000000)), ((76073/125000),(907/1000)), ((71/100),(1)), ((24623/200000),(344279/1000000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) true, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) false,
   Bracket.fact (4,7,9) false, Bracket.fact (1,3,7) true, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(24999022083/31250000000)⟩, ⟨areaIndex (3,5,9),false,(14575793/20000000)⟩, ⟨areaIndex (3,4,9),false,(2363438669/5000000000)⟩,
   ⟨areaIndex (3,4,5),false,(136905909581/250000000000)⟩, ⟨areaIndex (2,3,4),false,(308393/500000)⟩, ⟨areaIndex (0,4,5),false,(23599569287/31250000000)⟩,
   ⟨areaIndex (0,3,9),false,(6683/10000)⟩, ⟨areaIndex (0,3,4),false,(95576062787/125000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(191607/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(113094090419/250000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(27549694221/250000000000)⟩, ⟨areaIndex (0,4,9),true,(108029981283/250000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(29423937213/125000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (24999022083/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (14575793/20000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (2363438669/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (136905909581/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (308393/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (23599569287/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (6683/10000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (95576062787/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (191607/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (113094090419/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (27549694221/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (108029981283/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (29423937213/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨4,0,5,7,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .six 3 5 2 4 7 9

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 4 9 0 3 5 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 7 9 2 3 4 5

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .affine (0,3,5,7)

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (0,4,5,8)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (3,5,7,9)

def clause9 : Clause := [(relation9.index facts false).getD []]

def terms10 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms11 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation12 : Relation := .fan (0,4,5) 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 5 8 0 3 4 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (2,3,4,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (4,5,8,9)

def clause16 : Clause := [(relation16.index facts false).getD []]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation18 : Relation := .six 0 3 4 5 7 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 7 9 0 2 3 5

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (3,8,9) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   clause10_holds S hs,
   clause11_holds S hs,
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[31, 27, 16],⟨areaIndex (0,3,5),true,(148099/500000)⟩⟩, .regular ⟨.polynomial 1,[31, 10, 29, 13, 1],⟨areaIndex (0,4,7),true,(91571/500000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 13, 32, 17, 5],⟨areaIndex (0,5,8),true,(48841/500000)⟩⟩, .regular ⟨.polynomial 3,[35, 20, 31, 26, 9],⟨areaIndex (2,4,9),true,(49479/500000)⟩⟩,
   .regular ⟨.polynomial 4,[13, 29, 25, 24, 0, 20, 5],⟨areaIndex (2,4,7),true,(52979/500000)⟩⟩, .regular ⟨.polynomial 5,[4, 14, 21, 33, 36, 15, 7],⟨areaIndex (0,5,7),true,(198187/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[26, 27, 28, 19, 31, 15, 10],⟨areaIndex (5,7,9),true,(168059/1000000)⟩⟩, .regular ⟨.polynomial 7,[38, 1, 23],⟨areaIndex (0,3,5),true,(384187/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[37, 5, 19],⟨areaIndex (0,4,5),true,(141841/500000)⟩⟩, .regular ⟨.polynomial 9,[25, 22, 2],⟨areaIndex (3,5,9),true,(354059/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[1],⟨areaIndex (0,2,5),true,(141841/500000)⟩⟩, .regular ⟨.polynomial 11,[31],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(141841/500000)⟩, ⟨areaIndex (3,5,9),true,(354059/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(141841/500000)⟩, ⟨areaIndex (0,3,5),true,(384187/1000000)⟩, ⟨areaIndex (5,7,9),true,(168059/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(198187/1000000)⟩, ⟨areaIndex (2,4,7),true,(52979/500000)⟩, ⟨areaIndex (2,4,9),true,(49479/500000)⟩,
   ⟨areaIndex (0,5,8),true,(48841/500000)⟩, ⟨areaIndex (0,4,7),true,(91571/500000)⟩, ⟨areaIndex (0,3,5),true,(148099/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[19, 31, 10, 43, 44, 35, 8],⟨areaIndex (2,7,9),true,(23431/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[17, 32, 8, 37, 2, 5, 4],⟨areaIndex (0,5,7),true,(300947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[17, 25, 29, 32, 6, 5],⟨areaIndex (0,5,8),true,(5671/50000)⟩⟩, .regular ⟨.polynomial 0,[46, 1, 31],⟨areaIndex (0,3,5),true,(486947/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[45, 1, 27],⟨areaIndex (0,4,5),true,(14971/50000)⟩⟩, .regular ⟨.polynomial 13,[50, 7, 1, 40, 5],⟨areaIndex (0,3,9),true,(89201/500000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 29, 1, 33, 21],⟨areaIndex (0,5,8),true,(16693/125000)⟩⟩, .regular ⟨.polynomial 4,[28, 44, 6, 39, 15, 35, 20],⟨areaIndex (2,4,7),true,(21247/200000)⟩⟩,
   .regular ⟨.polynomial 14,[37, 1, 48, 35, 2, 31, 27],⟨areaIndex (5,8,9),true,(122987/1000000)⟩⟩, .regular ⟨.polynomial 6,[41, 8, 43, 34, 46, 30, 25],⟨areaIndex (5,7,9),true,(168387/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[51, 3, 33],⟨areaIndex (0,4,5),true,(39943/125000)⟩⟩, .regular ⟨.polynomial 15,[47, 3, 42],⟨areaIndex (2,3,4),true,(58447/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(58447/200000)⟩, ⟨areaIndex (0,4,5),true,(39943/125000)⟩, ⟨areaIndex (5,7,9),true,(168387/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(122987/1000000)⟩, ⟨areaIndex (2,4,7),true,(21247/200000)⟩, ⟨areaIndex (0,5,8),true,(16693/125000)⟩,
   ⟨areaIndex (0,3,9),true,(89201/500000)⟩, ⟨areaIndex (0,4,5),true,(14971/50000)⟩, ⟨areaIndex (0,3,5),true,(486947/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(5671/50000)⟩, ⟨areaIndex (0,5,7),true,(300947/1000000)⟩, ⟨areaIndex (2,7,9),true,(23431/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 9,[40, 37, 2],⟨areaIndex (3,5,9),true,(354387/1000000)⟩⟩, .regular ⟨.polynomial 16,[36, 33, 4],⟨areaIndex (4,5,9),true,(308987/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[3],⟨areaIndex (0,2,5),true,(39943/125000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (2,4,5),false,(141553/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[32, 47, 8, 52, 1, 12, 5],⟨areaIndex (0,5,7),true,(348377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[32, 40, 44, 47, 13, 6],⟨areaIndex (0,5,8),true,(68481/500000)⟩⟩,
   .regular ⟨.polynomial 0,[61, 1, 46],⟨areaIndex (0,3,5),true,(534377/1000000)⟩⟩, .regular ⟨.polynomial 12,[60, 1, 42],⟨areaIndex (0,4,5),true,(161481/500000)⟩⟩,
   .regular ⟨.polynomial 13,[65, 7, 1, 55, 20],⟨areaIndex (0,3,9),true,(184627/1000000)⟩⟩, .regular ⟨.polynomial 2,[2, 44, 1, 48, 36],⟨areaIndex (0,5,8),true,(145597/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[46, 1, 43, 3, 8, 65, 41],⟨areaIndex (5,7,9),true,(42487/250000)⟩⟩, .regular ⟨.polynomial 14,[52, 1, 63, 50, 2, 46, 42],⟨areaIndex (5,8,9),true,(64071/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(64071/500000)⟩, ⟨areaIndex (5,7,9),true,(42487/250000)⟩, ⟨areaIndex (0,5,8),true,(145597/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(184627/1000000)⟩, ⟨areaIndex (0,4,5),true,(161481/500000)⟩, ⟨areaIndex (0,3,5),true,(534377/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(68481/500000)⟩, ⟨areaIndex (0,5,7),true,(348377/1000000)⟩, ⟨areaIndex (2,4,5),false,(141553/200000)⟩,
   ⟨areaIndex (0,2,5),true,(39943/125000)⟩, ⟨areaIndex (4,5,9),true,(308987/1000000)⟩, ⟨areaIndex (3,5,9),true,(354387/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 8,[65, 2, 47],⟨areaIndex (0,4,5),true,(331597/1000000)⟩⟩, .regular ⟨.polynomial 9,[53, 50, 2],⟨areaIndex (3,5,9),true,(88987/250000)⟩⟩,
   .regular ⟨.polynomial 16,[49, 46, 2],⟨areaIndex (4,5,9),true,(157071/500000)⟩⟩, .regular ⟨.polynomial 10,[2],⟨areaIndex (0,2,5),true,(331597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[44, 59, 20, 64, 0, 9, 3],⟨areaIndex (0,5,7),true,(366523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[44, 52, 56, 59, 10, 4],⟨areaIndex (0,5,8),true,(147063/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[73, 1, 58],⟨areaIndex (0,3,5),true,(552523/1000000)⟩⟩, .regular ⟨.polynomial 12,[72, 1, 54],⟨areaIndex (0,4,5),true,(333063/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[77, 6, 1, 67, 32],⟨areaIndex (0,3,9),true,(93739/500000)⟩⟩, .regular ⟨.polynomial 2,[2, 56, 1, 60, 48],⟨areaIndex (0,5,8),true,(75197/500000)⟩⟩,
   .regular ⟨.polynomial 18,[58, 1, 55, 3, 7, 77, 53],⟨areaIndex (5,7,9),true,(86911/500000)⟩⟩, .regular ⟨.polynomial 14,[64, 1, 75, 62, 2, 58, 54],⟨areaIndex (5,8,9),true,(130239/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(130239/1000000)⟩, ⟨areaIndex (5,7,9),true,(86911/500000)⟩, ⟨areaIndex (0,5,8),true,(75197/500000)⟩,
   ⟨areaIndex (0,3,9),true,(93739/500000)⟩, ⟨areaIndex (0,4,5),true,(333063/1000000)⟩, ⟨areaIndex (0,3,5),true,(552523/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(147063/1000000)⟩, ⟨areaIndex (0,5,7),true,(366523/1000000)⟩, ⟨areaIndex (0,2,5),true,(331597/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(157071/500000)⟩, ⟨areaIndex (3,5,9),true,(88987/250000)⟩, ⟨areaIndex (0,4,5),true,(331597/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 8,[77, 2, 59],⟨areaIndex (0,4,5),true,(168197/500000)⟩⟩, .regular ⟨.polynomial 9,[65, 62, 2],⟨areaIndex (3,5,9),true,(179911/500000)⟩⟩,
   .regular ⟨.polynomial 16,[61, 58, 2],⟨areaIndex (4,5,9),true,(316239/1000000)⟩⟩, .regular ⟨.polynomial 10,[2],⟨areaIndex (0,2,5),true,(168197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[56, 71, 32, 76, 0, 9, 3],⟨areaIndex (0,5,7),true,(373619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[56, 64, 68, 71, 10, 4],⟨areaIndex (0,5,8),true,(1887/12500)⟩⟩,
   .regular ⟨.polynomial 0,[85, 1, 70],⟨areaIndex (0,3,5),true,(559619/1000000)⟩⟩, .regular ⟨.polynomial 12,[84, 1, 66],⟨areaIndex (0,4,5),true,(1053/3125)⟩⟩,
   .regular ⟨.polynomial 13,[89, 6, 1, 79, 44],⟨areaIndex (0,3,9),true,(94829/500000)⟩⟩, .regular ⟨.polynomial 2,[2, 68, 1, 72, 60],⟨areaIndex (0,5,8),true,(152261/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[70, 1, 67, 3, 7, 89, 65],⟨areaIndex (5,7,9),true,(21967/125000)⟩⟩, .regular ⟨.polynomial 14,[76, 1, 87, 74, 2, 70, 66],⟨areaIndex (5,8,9),true,(65593/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(65593/500000)⟩, ⟨areaIndex (5,7,9),true,(21967/125000)⟩, ⟨areaIndex (0,5,8),true,(152261/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(94829/500000)⟩, ⟨areaIndex (0,4,5),true,(1053/3125)⟩, ⟨areaIndex (0,3,5),true,(559619/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(1887/12500)⟩, ⟨areaIndex (0,5,7),true,(373619/1000000)⟩, ⟨areaIndex (0,2,5),true,(168197/500000)⟩,
   ⟨areaIndex (4,5,9),true,(316239/1000000)⟩, ⟨areaIndex (3,5,9),true,(179911/500000)⟩, ⟨areaIndex (0,4,5),true,(168197/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 8,[89, 2, 71],⟨areaIndex (0,4,5),true,(338261/1000000)⟩⟩, .regular ⟨.polynomial 9,[77, 74, 2],⟨areaIndex (3,5,9),true,(45217/125000)⟩⟩,
   .regular ⟨.polynomial 16,[73, 70, 2],⟨areaIndex (4,5,9),true,(158593/500000)⟩⟩, .regular ⟨.polynomial 10,[2],⟨areaIndex (0,2,5),true,(338261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[68, 83, 44, 88, 0, 9, 3],⟨areaIndex (0,5,7),true,(376387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[68, 76, 80, 83, 10, 4],⟨areaIndex (0,5,8),true,(76241/500000)⟩⟩,
   .regular ⟨.polynomial 0,[97, 1, 82],⟨areaIndex (0,3,5),true,(562387/1000000)⟩⟩, .regular ⟨.polynomial 12,[96, 1, 78],⟨areaIndex (0,4,5),true,(169241/500000)⟩⟩,
   .regular ⟨.polynomial 13,[101, 6, 1, 91, 56],⟨areaIndex (0,3,9),true,(2383/12500)⟩⟩, .regular ⟨.polynomial 2,[2, 80, 1, 84, 72],⟨areaIndex (0,5,8),true,(152989/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[82, 1, 79, 3, 7, 101, 77],⟨areaIndex (5,7,9),true,(88273/500000)⟩⟩, .regular ⟨.polynomial 14,[88, 1, 99, 86, 2, 82, 78],⟨areaIndex (5,8,9),true,(131571/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(131571/1000000)⟩, ⟨areaIndex (5,7,9),true,(88273/500000)⟩, ⟨areaIndex (0,5,8),true,(152989/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(2383/12500)⟩, ⟨areaIndex (0,4,5),true,(169241/500000)⟩, ⟨areaIndex (0,3,5),true,(562387/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(76241/500000)⟩, ⟨areaIndex (0,5,7),true,(376387/1000000)⟩, ⟨areaIndex (0,2,5),true,(338261/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(158593/500000)⟩, ⟨areaIndex (3,5,9),true,(45217/125000)⟩, ⟨areaIndex (0,4,5),true,(338261/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 8,[101, 2, 83],⟨areaIndex (0,4,5),true,(338989/1000000)⟩⟩, .regular ⟨.polynomial 9,[89, 86, 2],⟨areaIndex (3,5,9),true,(181273/500000)⟩⟩,
   .regular ⟨.polynomial 16,[85, 82, 2],⟨areaIndex (4,5,9),true,(317571/1000000)⟩⟩, .regular ⟨.polynomial 10,[2],⟨areaIndex (0,2,5),true,(338989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[80, 95, 56, 100, 0, 9, 3],⟨areaIndex (0,5,7),true,(188733/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[80, 88, 92, 95, 10, 4],⟨areaIndex (0,5,8),true,(6123/40000)⟩⟩,
   .regular ⟨.polynomial 0,[109, 1, 94],⟨areaIndex (0,3,5),true,(281733/500000)⟩⟩, .regular ⟨.polynomial 12,[108, 1, 90],⟨areaIndex (0,4,5),true,(13563/40000)⟩⟩,
   .regular ⟨.polynomial 13,[113, 6, 1, 103, 68],⟨areaIndex (0,3,9),true,(191043/1000000)⟩⟩, .regular ⟨.polynomial 2,[2, 92, 1, 96, 84],⟨areaIndex (0,5,8),true,(153273/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[94, 1, 91, 3, 7, 113, 89],⟨areaIndex (5,7,9),true,(176871/1000000)⟩⟩, .regular ⟨.polynomial 14,[100, 1, 111, 98, 2, 94, 90],⟨areaIndex (5,8,9),true,(32931/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(32931/250000)⟩, ⟨areaIndex (5,7,9),true,(176871/1000000)⟩, ⟨areaIndex (0,5,8),true,(153273/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(191043/1000000)⟩, ⟨areaIndex (0,4,5),true,(13563/40000)⟩, ⟨areaIndex (0,3,5),true,(281733/500000)⟩,
   ⟨areaIndex (0,5,8),true,(6123/40000)⟩, ⟨areaIndex (0,5,7),true,(188733/500000)⟩, ⟨areaIndex (0,2,5),true,(338989/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(317571/1000000)⟩, ⟨areaIndex (3,5,9),true,(181273/500000)⟩, ⟨areaIndex (0,4,5),true,(338989/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 8,[113, 2, 95],⟨areaIndex (0,4,5),true,(339273/1000000)⟩⟩, .regular ⟨.polynomial 9,[101, 98, 2],⟨areaIndex (3,5,9),true,(362871/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[97, 94, 2],⟨areaIndex (4,5,9),true,(79431/250000)⟩⟩, .regular ⟨.polynomial 10,[2],⟨areaIndex (0,2,5),true,(339273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[92, 107, 68, 112, 0, 9, 3],⟨areaIndex (0,5,7),true,(377887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[92, 100, 104, 107, 10, 4],⟨areaIndex (0,5,8),true,(153307/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[121, 1, 106],⟨areaIndex (0,3,5),true,(563887/1000000)⟩⟩, .regular ⟨.polynomial 12,[120, 1, 102],⟨areaIndex (0,4,5),true,(339307/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[125, 6, 1, 115, 80],⟨areaIndex (0,3,9),true,(47801/250000)⟩⟩, .regular ⟨.polynomial 2,[2, 104, 1, 108, 96],⟨areaIndex (0,5,8),true,(19173/125000)⟩⟩,
   .regular ⟨.polynomial 18,[106, 1, 103, 3, 7, 125, 101],⟨areaIndex (5,7,9),true,(177/1000)⟩⟩, .regular ⟨.polynomial 14,[112, 1, 123, 110, 2, 106, 102],⟨areaIndex (5,8,9),true,(16473/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(16473/125000)⟩, ⟨areaIndex (5,7,9),true,(177/1000)⟩, ⟨areaIndex (0,5,8),true,(19173/125000)⟩,
   ⟨areaIndex (0,3,9),true,(47801/250000)⟩, ⟨areaIndex (0,4,5),true,(339307/1000000)⟩, ⟨areaIndex (0,3,5),true,(563887/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(153307/1000000)⟩, ⟨areaIndex (0,5,7),true,(377887/1000000)⟩, ⟨areaIndex (0,2,5),true,(339273/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(79431/250000)⟩, ⟨areaIndex (3,5,9),true,(362871/1000000)⟩, ⟨areaIndex (0,4,5),true,(339273/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 8,[125, 2, 107],⟨areaIndex (0,4,5),true,(42423/125000)⟩⟩, .regular ⟨.polynomial 9,[113, 110, 2],⟨areaIndex (3,5,9),true,(363/1000)⟩⟩,
   .regular ⟨.polynomial 16,[109, 106, 2],⟨areaIndex (4,5,9),true,(39723/125000)⟩⟩, .regular ⟨.polynomial 10,[2],⟨areaIndex (0,2,5),true,(42423/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[104, 119, 80, 124, 0, 9, 3],⟨areaIndex (0,5,7),true,(94513/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[104, 112, 116, 119, 10, 4],⟨areaIndex (0,5,8),true,(153397/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[133, 1, 118],⟨areaIndex (0,3,5),true,(141013/250000)⟩⟩, .regular ⟨.polynomial 12,[132, 1, 114],⟨areaIndex (0,4,5),true,(339397/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[137, 6, 1, 127, 92],⟨areaIndex (0,3,9),true,(191267/1000000)⟩⟩, .regular ⟨.polynomial 2,[2, 116, 1, 120, 108],⟨areaIndex (0,5,8),true,(153427/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[118, 1, 115, 3, 7, 137, 113],⟨areaIndex (5,7,9),true,(3541/20000)⟩⟩, .regular ⟨.polynomial 19,[140, 0, 4, 94, 7, 120, 95],⟨areaIndex (0,7,9),true,(174901/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(174901/1000000)⟩, ⟨areaIndex (5,7,9),true,(3541/20000)⟩, ⟨areaIndex (0,5,8),true,(153427/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(191267/1000000)⟩, ⟨areaIndex (0,4,5),true,(339397/1000000)⟩, ⟨areaIndex (0,3,5),true,(141013/250000)⟩,
   ⟨areaIndex (0,5,8),true,(153397/1000000)⟩, ⟨areaIndex (0,5,7),true,(94513/250000)⟩, ⟨areaIndex (0,2,5),true,(42423/125000)⟩,
   ⟨areaIndex (4,5,9),true,(39723/125000)⟩, ⟨areaIndex (3,5,9),true,(363/1000)⟩, ⟨areaIndex (0,4,5),true,(42423/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 8,[137, 2, 119],⟨areaIndex (0,4,5),true,(339427/1000000)⟩⟩, .regular ⟨.polynomial 10,[0],⟨areaIndex (0,2,5),true,(339427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[115, 121, 4, 139, 2, 119, 3],⟨areaIndex (7,8,9),true,(28359/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[115, 130, 91, 135, 1, 8, 2],⟨areaIndex (0,5,7),true,(94529/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[115, 123, 127, 130, 9, 3],⟨areaIndex (0,5,8),true,(153433/1000000)⟩⟩, .regular ⟨.polynomial 0,[144, 1, 129],⟨areaIndex (0,3,5),true,(141029/250000)⟩⟩,
   .regular ⟨.polynomial 12,[143, 1, 125],⟨areaIndex (0,4,5),true,(339433/1000000)⟩⟩, .regular ⟨.polynomial 20,[129, 128, 4],⟨areaIndex (3,8,9),true,(74859/250000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 127, 1, 131, 119],⟨areaIndex (0,5,8),true,(38361/250000)⟩⟩, .regular ⟨.polynomial 8,[146, 0, 128],⟨areaIndex (0,4,5),true,(84861/250000)⟩⟩,
   .regular ⟨.polynomial 10,[0],⟨areaIndex (0,2,5),true,(84861/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[122, 130, 134, 137, 5, 1],⟨areaIndex (0,5,8),true,(76723/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(76723/500000)⟩, ⟨areaIndex (0,2,5),true,(84861/250000)⟩, ⟨areaIndex (0,4,5),true,(84861/250000)⟩,
   ⟨areaIndex (0,5,8),true,(38361/250000)⟩, ⟨areaIndex (3,8,9),true,(74859/250000)⟩, ⟨areaIndex (0,4,5),true,(339433/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(141029/250000)⟩, ⟨areaIndex (0,5,8),true,(153433/1000000)⟩, ⟨areaIndex (0,5,7),true,(94529/250000)⟩,
   ⟨areaIndex (7,8,9),true,(28359/250000)⟩, ⟨areaIndex (0,2,5),true,(339427/1000000)⟩, ⟨areaIndex (0,4,5),true,(339427/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(84861/250000)⟩,
   ⟨areaIndex (0,3,5),true,(141029/250000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(84861/250000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(76723/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(141553/200000)⟩,
   ⟨areaIndex (2,4,7),true,(21247/200000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(74859/250000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state9.contains) = true := by decide +kernel
  intro e he
  exact hb10 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmpmmmStage0
