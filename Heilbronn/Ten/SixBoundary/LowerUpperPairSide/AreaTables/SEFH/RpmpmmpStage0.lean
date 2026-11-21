module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rpmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmpmmpStage0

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
   Bracket.fact (4,7,9) true, Bracket.fact (1,3,7) true, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(24999022083/31250000000)⟩, ⟨areaIndex (3,4,5),false,(136905909581/250000000000)⟩, ⟨areaIndex (2,4,5),false,(215299/250000)⟩,
   ⟨areaIndex (2,3,4),false,(308393/500000)⟩, ⟨areaIndex (0,4,9),false,(438448359467/500000000000)⟩, ⟨areaIndex (0,3,4),false,(95576062787/125000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(27549694221/250000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(191607/500000)⟩, ⟨areaIndex (0,2,3),true,(29423937213/125000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (136905909581/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (215299/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (438448359467/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (27549694221/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (191607/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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

def relation1 : Relation := .fan (4,5,9) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨8,3,4,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨9,4,5,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 4 0 3 5 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,3,5,7)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,4,5,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (3,4,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (3,5,7,9)

def clause12 : Clause := [(relation12.index facts false).getD []]

def terms13 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation16 : Relation := .fan (0,4,5) 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (2,4,9) 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .fan (3,5,9) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 4 7 0 2 3 5

def clause19 : Clause := [(relation19.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[32, 29, 19],⟨areaIndex (0,3,5),true,(148099/500000)⟩⟩, .regular ⟨.polynomial 1,[1, 13, 8],⟨areaIndex (4,8,9),false,(613969/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[2, 14, 10],⟨areaIndex (5,8,9),false,(427969/1000000)⟩⟩, .regular ⟨.polynomial 2,[37, 16, 34, 26, 5],⟨areaIndex (0,4,7),true,(77139/500000)⟩⟩,
   .regular ⟨.polynomial 3,[38, 15, 35, 26, 8],⟨areaIndex (2,4,5),true,(196027/500000)⟩⟩, .regular ⟨.polynomial 4,[4, 17, 36, 23, 6],⟨areaIndex (0,5,8),true,(48841/500000)⟩⟩,
   .regular ⟨.polynomial 5,[24, 17, 23, 18, 7],⟨areaIndex (5,8,9),true,(165239/1000000)⟩⟩, .regular ⟨.polynomial 6,[25, 15, 21, 19, 4],⟨areaIndex (3,4,8),true,(15157/125000)⟩⟩,
   .regular ⟨.polynomial 7,[19, 14, 17, 1, 6],⟨areaIndex (5,7,9),true,(130151/1000000)⟩⟩, .regular ⟨.polynomial 8,[8, 32, 28, 43, 41, 4, 12],⟨areaIndex (0,5,7),true,(161557/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[42, 0, 29],⟨areaIndex (0,3,5),true,(347557/1000000)⟩⟩, .regular ⟨.polynomial 10,[41, 5, 23],⟨areaIndex (0,4,5),true,(141841/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(141841/500000)⟩, ⟨areaIndex (0,3,5),true,(347557/1000000)⟩, ⟨areaIndex (0,5,7),true,(161557/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(130151/1000000)⟩, ⟨areaIndex (3,4,8),true,(15157/125000)⟩, ⟨areaIndex (5,8,9),true,(165239/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(48841/500000)⟩, ⟨areaIndex (2,4,5),true,(196027/500000)⟩, ⟨areaIndex (0,4,7),true,(77139/500000)⟩,
   ⟨areaIndex (5,8,9),false,(427969/1000000)⟩, ⟨areaIndex (4,8,9),false,(613969/1000000)⟩, ⟨areaIndex (0,3,5),true,(148099/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[4, 30, 24],⟨areaIndex (3,4,5),true,(38407/125000)⟩⟩, .regular ⟨.polynomial 12,[32, 28, 4],⟨areaIndex (3,5,9),true,(316151/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[2],⟨areaIndex (0,2,5),true,(141841/500000)⟩⟩, .regular ⟨.polynomial 14,[2],⟨areaIndex (2,3,5),false,(86593/125000)⟩⟩,
   .regular ⟨.polynomial 15,[42],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 15,[12],⟨areaIndex (2,3,4),false,(303973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[23, 39, 14, 50, 51, 42, 40],⟨areaIndex (2,7,9),true,(115623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[1, 40, 42, 44, 4, 8, 7],⟨areaIndex (0,5,7),true,(293453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[21, 32, 38, 12, 9, 8],⟨areaIndex (0,5,8),true,(107199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[22, 33, 39, 13, 47, 4],⟨areaIndex (2,4,8),false,(107183/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[23, 34, 40, 14, 42, 22],⟨areaIndex (4,8,9),false,(512467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[24, 35, 41, 15, 9, 34],⟨areaIndex (5,8,9),true,(42887/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(42887/250000)⟩, ⟨areaIndex (4,8,9),false,(512467/1000000)⟩, ⟨areaIndex (2,4,8),false,(107183/250000)⟩,
   ⟨areaIndex (0,5,8),true,(107199/1000000)⟩, ⟨areaIndex (0,5,7),true,(293453/1000000)⟩, ⟨areaIndex (2,7,9),true,(115623/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(303973/500000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(86593/125000)⟩,
   ⟨areaIndex (0,2,5),true,(141841/500000)⟩, ⟨areaIndex (3,5,9),true,(316151/1000000)⟩, ⟨areaIndex (3,4,5),true,(38407/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[1, 30, 33, 34, 35, 0],⟨areaIndex (5,7,9),true,(6283/40000)⟩⟩, .regular ⟨.polynomial 0,[57, 5, 44],⟨areaIndex (0,3,5),true,(479453/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[56, 5, 38],⟨areaIndex (0,4,5),true,(293199/1000000)⟩⟩, .regular ⟨.polynomial 17,[50, 8, 36],⟨areaIndex (2,4,9),true,(301623/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[47, 43, 3],⟨areaIndex (3,5,9),true,(13723/40000)⟩⟩, .regular ⟨.polynomial 3,[63, 40, 2, 1, 33],⟨areaIndex (2,4,5),true,(50517/125000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 42, 3, 48, 31],⟨areaIndex (0,5,8),true,(26243/200000)⟩⟩, .regular ⟨.polynomial 5,[49, 42, 2, 43, 32],⟨areaIndex (5,8,9),true,(4403/25000)⟩⟩,
   .regular ⟨.polynomial 7,[43, 38, 41, 0, 9],⟨areaIndex (5,7,9),true,(31581/200000)⟩⟩, .regular ⟨.polynomial 19,[68, 46, 7, 56, 18, 54, 17],⟨areaIndex (0,4,7),true,(49313/250000)⟩⟩,
   .regular ⟨.polynomial 10,[64, 3, 46],⟨areaIndex (0,4,5),true,(63443/200000)⟩⟩, .regular ⟨.polynomial 12,[54, 50, 2],⟨areaIndex (3,5,9),true,(68781/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(68781/200000)⟩, ⟨areaIndex (0,4,5),true,(63443/200000)⟩, ⟨areaIndex (0,4,7),true,(49313/250000)⟩,
   ⟨areaIndex (5,7,9),true,(31581/200000)⟩, ⟨areaIndex (5,8,9),true,(4403/25000)⟩, ⟨areaIndex (0,5,8),true,(26243/200000)⟩,
   ⟨areaIndex (2,4,5),true,(50517/125000)⟩, ⟨areaIndex (3,5,9),true,(13723/40000)⟩, ⟨areaIndex (2,4,9),true,(301623/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(293199/1000000)⟩, ⟨areaIndex (0,3,5),true,(479453/1000000)⟩, ⟨areaIndex (5,7,9),true,(6283/40000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 13,[1],⟨areaIndex (0,2,5),true,(63443/200000)⟩⟩, .regular ⟨.polynomial 15,[7],⟨areaIndex (2,3,4),false,(74483/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[43, 59, 4, 70, 71, 62, 10],⟨areaIndex (2,7,9),true,(59187/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[1, 60, 62, 64, 2, 13, 4],⟨areaIndex (0,5,7),true,(42817/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[41, 52, 58, 32, 14, 5],⟨areaIndex (0,5,8),true,(135293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[42, 53, 59, 33, 5, 52],⟨areaIndex (5,8,9),true,(176261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[19, 48, 51, 52, 53, 0],⟨areaIndex (5,7,9),true,(15793/100000)⟩⟩, .regular ⟨.polynomial 0,[75, 3, 62],⟨areaIndex (0,3,5),true,(66067/125000)⟩⟩,
   .regular ⟨.polynomial 16,[74, 3, 56],⟨areaIndex (0,4,5),true,(321293/1000000)⟩⟩, .regular ⟨.polynomial 17,[68, 6, 54],⟨areaIndex (2,4,9),true,(152187/500000)⟩⟩,
   .regular ⟨.polynomial 18,[65, 61, 3],⟨areaIndex (3,5,9),true,(34393/100000)⟩⟩, .regular ⟨.polynomial 3,[81, 58, 2, 1, 51],⟨areaIndex (2,4,5),true,(414807/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(414807/1000000)⟩, ⟨areaIndex (3,5,9),true,(34393/100000)⟩, ⟨areaIndex (2,4,9),true,(152187/500000)⟩,
   ⟨areaIndex (0,4,5),true,(321293/1000000)⟩, ⟨areaIndex (0,3,5),true,(66067/125000)⟩, ⟨areaIndex (5,7,9),true,(15793/100000)⟩,
   ⟨areaIndex (5,8,9),true,(176261/1000000)⟩, ⟨areaIndex (0,5,8),true,(135293/1000000)⟩, ⟨areaIndex (0,5,7),true,(42817/125000)⟩,
   ⟨areaIndex (2,7,9),true,(59187/500000)⟩, ⟨areaIndex (2,3,4),false,(74483/125000)⟩, ⟨areaIndex (0,2,5),true,(63443/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 4,[4, 60, 3, 66, 49],⟨areaIndex (0,5,8),true,(144321/1000000)⟩⟩, .regular ⟨.polynomial 5,[67, 60, 2, 61, 50],⟨areaIndex (5,8,9),true,(88133/500000)⟩⟩,
   .regular ⟨.polynomial 7,[61, 56, 59, 0, 27],⟨areaIndex (5,7,9),true,(157931/1000000)⟩⟩, .regular ⟨.polynomial 19,[86, 64, 7, 74, 14, 72, 35],⟨areaIndex (0,4,7),true,(26043/125000)⟩⟩,
   .regular ⟨.polynomial 10,[82, 3, 64],⟨areaIndex (0,4,5),true,(330321/1000000)⟩⟩, .regular ⟨.polynomial 13,[0],⟨areaIndex (0,2,5),true,(330321/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[6],⟨areaIndex (2,3,4),false,(585193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[60, 76, 3, 87, 88, 79, 9],⟨areaIndex (2,7,9),true,(118709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[1, 77, 79, 81, 2, 12, 3],⟨areaIndex (0,5,7),true,(361821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[58, 69, 75, 49, 13, 4],⟨areaIndex (0,5,8),true,(29171/200000)⟩⟩,
   .regular ⟨.polynomial 0,[90, 1, 77],⟨areaIndex (0,3,5),true,(547821/1000000)⟩⟩, .regular ⟨.polynomial 16,[89, 1, 71],⟨areaIndex (0,4,5),true,(66371/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(66371/200000)⟩, ⟨areaIndex (0,3,5),true,(547821/1000000)⟩, ⟨areaIndex (0,5,8),true,(29171/200000)⟩,
   ⟨areaIndex (0,5,7),true,(361821/1000000)⟩, ⟨areaIndex (2,7,9),true,(118709/1000000)⟩, ⟨areaIndex (2,3,4),false,(585193/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(330321/1000000)⟩, ⟨areaIndex (0,4,5),true,(330321/1000000)⟩, ⟨areaIndex (0,4,7),true,(26043/125000)⟩,
   ⟨areaIndex (5,7,9),true,(157931/1000000)⟩, ⟨areaIndex (5,8,9),true,(88133/500000)⟩, ⟨areaIndex (0,5,8),true,(144321/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 17,[83, 4, 69],⟨areaIndex (2,4,9),true,(304709/1000000)⟩⟩, .regular ⟨.polynomial 3,[95, 72, 1, 0, 65],⟨areaIndex (2,4,5),true,(2093/5000)⟩⟩,
   .regular ⟨.polynomial 4,[3, 74, 2, 80, 63],⟨areaIndex (0,5,8),true,(14939/100000)⟩⟩, .regular ⟨.polynomial 19,[98, 76, 4, 86, 9, 84, 47],⟨areaIndex (0,4,7),true,(53173/250000)⟩⟩,
   .regular ⟨.polynomial 10,[94, 1, 76],⟨areaIndex (0,4,5),true,(33539/100000)⟩⟩, .regular ⟨.polynomial 13,[0],⟨areaIndex (0,2,5),true,(33539/100000)⟩⟩,
   .regular ⟨.polynomial 15,[4],⟨areaIndex (2,3,4),false,(2907/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[72, 88, 3, 99, 100, 91, 6],⟨areaIndex (2,7,9),true,(19/160)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[1, 89, 91, 93, 2, 9, 3],⟨areaIndex (0,5,7),true,(36937/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[70, 81, 87, 61, 10, 4],⟨areaIndex (0,5,8),true,(149991/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[102, 1, 89],⟨areaIndex (0,3,5),true,(55537/100000)⟩⟩, .regular ⟨.polynomial 16,[101, 1, 83],⟨areaIndex (0,4,5),true,(335991/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(335991/1000000)⟩, ⟨areaIndex (0,3,5),true,(55537/100000)⟩, ⟨areaIndex (0,5,8),true,(149991/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(36937/100000)⟩, ⟨areaIndex (2,7,9),true,(19/160)⟩, ⟨areaIndex (2,3,4),false,(2907/5000)⟩,
   ⟨areaIndex (0,2,5),true,(33539/100000)⟩, ⟨areaIndex (0,4,5),true,(33539/100000)⟩, ⟨areaIndex (0,4,7),true,(53173/250000)⟩,
   ⟨areaIndex (0,5,8),true,(14939/100000)⟩, ⟨areaIndex (2,4,5),true,(2093/5000)⟩, ⟨areaIndex (2,4,9),true,(304709/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 17,[95, 4, 81],⟨areaIndex (2,4,9),true,(1219/4000)⟩⟩, .regular ⟨.polynomial 3,[107, 84, 1, 0, 77],⟨areaIndex (2,4,5),true,(420053/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[3, 86, 2, 92, 75],⟨areaIndex (0,5,8),true,(1211/8000)⟩⟩, .regular ⟨.polynomial 19,[110, 88, 4, 98, 9, 96, 59],⟨areaIndex (0,4,7),true,(107193/500000)⟩⟩,
   .regular ⟨.polynomial 10,[106, 1, 88],⟨areaIndex (0,4,5),true,(2699/8000)⟩⟩, .regular ⟨.polynomial 13,[0],⟨areaIndex (0,2,5),true,(2699/8000)⟩⟩,
   .regular ⟨.polynomial 15,[4],⟨areaIndex (2,3,4),false,(579947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[84, 100, 3, 111, 112, 103, 6],⟨areaIndex (2,7,9),true,(23751/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[1, 101, 103, 105, 2, 9, 3],⟨areaIndex (0,5,7),true,(93083/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[82, 93, 99, 73, 10, 4],⟨areaIndex (0,5,8),true,(15161/100000)⟩⟩,
   .regular ⟨.polynomial 0,[114, 1, 101],⟨areaIndex (0,3,5),true,(139583/250000)⟩⟩, .regular ⟨.polynomial 16,[113, 1, 95],⟨areaIndex (0,4,5),true,(33761/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(33761/100000)⟩, ⟨areaIndex (0,3,5),true,(139583/250000)⟩, ⟨areaIndex (0,5,8),true,(15161/100000)⟩,
   ⟨areaIndex (0,5,7),true,(93083/250000)⟩, ⟨areaIndex (2,7,9),true,(23751/200000)⟩, ⟨areaIndex (2,3,4),false,(579947/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(2699/8000)⟩, ⟨areaIndex (0,4,5),true,(2699/8000)⟩, ⟨areaIndex (0,4,7),true,(107193/500000)⟩,
   ⟨areaIndex (0,5,8),true,(1211/8000)⟩, ⟨areaIndex (2,4,5),true,(420053/1000000)⟩, ⟨areaIndex (2,4,9),true,(1219/4000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 17,[107, 4, 93],⟨areaIndex (2,4,9),true,(60951/200000)⟩⟩, .regular ⟨.polynomial 3,[119, 96, 1, 0, 89],⟨areaIndex (2,4,5),true,(210309/500000)⟩⟩,
   .regular ⟨.polynomial 4,[3, 98, 2, 104, 87],⟨areaIndex (0,5,8),true,(152153/1000000)⟩⟩, .regular ⟨.polynomial 10,[117, 0, 99],⟨areaIndex (0,4,5),true,(338153/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[0],⟨areaIndex (0,2,5),true,(338153/1000000)⟩⟩, .regular ⟨.polynomial 15,[3],⟨areaIndex (2,3,4),false,(289691/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[0, 111, 113, 115, 1, 7, 2],⟨areaIndex (0,5,7),true,(74699/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[92, 103, 109, 83, 8, 3],⟨areaIndex (0,5,8),true,(30449/200000)⟩⟩,
   .regular ⟨.polynomial 0,[124, 1, 111],⟨areaIndex (0,3,5),true,(111899/200000)⟩⟩, .regular ⟨.polynomial 16,[123, 1, 105],⟨areaIndex (0,4,5),true,(67649/200000)⟩⟩,
   .regular ⟨.polynomial 3,[128, 105, 0, 9, 98],⟨areaIndex (2,4,5),true,(420839/1000000)⟩⟩, .regular ⟨.polynomial 4,[2, 107, 1, 113, 96],⟨areaIndex (0,5,8),true,(76229/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(76229/500000)⟩, ⟨areaIndex (2,4,5),true,(420839/1000000)⟩, ⟨areaIndex (0,4,5),true,(67649/200000)⟩,
   ⟨areaIndex (0,3,5),true,(111899/200000)⟩, ⟨areaIndex (0,5,8),true,(30449/200000)⟩, ⟨areaIndex (0,5,7),true,(74699/200000)⟩,
   ⟨areaIndex (2,3,4),false,(289691/500000)⟩, ⟨areaIndex (0,2,5),true,(338153/1000000)⟩, ⟨areaIndex (0,4,5),true,(338153/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(152153/1000000)⟩, ⟨areaIndex (2,4,5),true,(210309/500000)⟩, ⟨areaIndex (2,4,9),true,(60951/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 10,[126, 0, 108],⟨areaIndex (0,4,5),true,(169229/500000)⟩⟩, .regular ⟨.polynomial 13,[0],⟨areaIndex (0,2,5),true,(169229/500000)⟩⟩,
   .regular ⟨.polynomial 15,[3],⟨areaIndex (2,3,4),false,(579161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[0, 120, 122, 124, 1, 6, 2],⟨areaIndex (0,5,7),true,(373951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[101, 112, 118, 92, 7, 3],⟨areaIndex (0,5,8),true,(76247/500000)⟩⟩, .regular ⟨.polynomial 0,[133, 1, 120],⟨areaIndex (0,3,5),true,(559951/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[132, 1, 114],⟨areaIndex (0,4,5),true,(169247/500000)⟩⟩, .regular ⟨.polynomial 3,[137, 114, 0, 18, 107],⟨areaIndex (2,4,5),true,(16837/40000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 116, 1, 122, 105],⟨areaIndex (0,5,8),true,(76289/500000)⟩⟩, .regular ⟨.polynomial 10,[135, 0, 117],⟨areaIndex (0,4,5),true,(169289/500000)⟩⟩,
   .regular ⟨.polynomial 13,[0],⟨areaIndex (0,2,5),true,(169289/500000)⟩⟩, .regular ⟨.polynomial 15,[3],⟨areaIndex (2,3,4),false,(23163/40000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(23163/40000)⟩, ⟨areaIndex (0,2,5),true,(169289/500000)⟩, ⟨areaIndex (0,4,5),true,(169289/500000)⟩,
   ⟨areaIndex (0,5,8),true,(76289/500000)⟩, ⟨areaIndex (2,4,5),true,(16837/40000)⟩, ⟨areaIndex (0,4,5),true,(169247/500000)⟩,
   ⟨areaIndex (0,3,5),true,(559951/1000000)⟩, ⟨areaIndex (0,5,8),true,(76247/500000)⟩, ⟨areaIndex (0,5,7),true,(373951/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(579161/1000000)⟩, ⟨areaIndex (0,2,5),true,(169229/500000)⟩, ⟨areaIndex (0,4,5),true,(169229/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[0, 129, 131, 133, 1, 6, 2],⟨areaIndex (0,5,7),true,(37413/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[110, 121, 127, 101, 7, 3],⟨areaIndex (0,5,8),true,(9537/62500)⟩⟩,
   .regular ⟨.polynomial 0,[142, 1, 129],⟨areaIndex (0,3,5),true,(56013/100000)⟩⟩, .regular ⟨.polynomial 16,[141, 1, 123],⟨areaIndex (0,4,5),true,(10581/31250)⟩⟩,
   .regular ⟨.polynomial 3,[146, 123, 0, 27, 116],⟨areaIndex (2,4,5),true,(420959/1000000)⟩⟩, .regular ⟨.polynomial 4,[2, 125, 1, 131, 114],⟨areaIndex (0,5,8),true,(1221/8000)⟩⟩,
   .regular ⟨.polynomial 10,[144, 0, 126],⟨areaIndex (0,4,5),true,(2709/8000)⟩⟩, .regular ⟨.polynomial 13,[0],⟨areaIndex (0,2,5),true,(2709/8000)⟩⟩,
   .regular ⟨.polynomial 15,[3],⟨areaIndex (2,3,4),false,(579041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[0, 138, 140, 142, 1, 6, 2],⟨areaIndex (0,5,7),true,(374201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[119, 130, 136, 110, 7, 3],⟨areaIndex (0,5,8),true,(15263/100000)⟩⟩, .regular ⟨.polynomial 0,[151, 1, 138],⟨areaIndex (0,3,5),true,(560201/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(560201/1000000)⟩, ⟨areaIndex (0,5,8),true,(15263/100000)⟩, ⟨areaIndex (0,5,7),true,(374201/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(579041/1000000)⟩, ⟨areaIndex (0,2,5),true,(2709/8000)⟩, ⟨areaIndex (0,4,5),true,(2709/8000)⟩,
   ⟨areaIndex (0,5,8),true,(1221/8000)⟩, ⟨areaIndex (2,4,5),true,(420959/1000000)⟩, ⟨areaIndex (0,4,5),true,(10581/31250)⟩,
   ⟨areaIndex (0,3,5),true,(56013/100000)⟩, ⟨areaIndex (0,5,8),true,(9537/62500)⟩, ⟨areaIndex (0,5,7),true,(37413/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 16,[150, 1, 132],⟨areaIndex (0,4,5),true,(33863/100000)⟩⟩, .regular ⟨.polynomial 3,[155, 132, 0, 36, 125],⟨areaIndex (2,4,5),true,(105243/250000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 134, 1, 140, 123],⟨areaIndex (0,5,8),true,(152643/1000000)⟩⟩, .regular ⟨.polynomial 10,[153, 0, 135],⟨areaIndex (0,4,5),true,(338643/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[0],⟨areaIndex (0,2,5),true,(338643/1000000)⟩⟩, .regular ⟨.polynomial 15,[3],⟨areaIndex (2,3,4),false,(144757/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[0, 147, 149, 151, 1, 6, 2],⟨areaIndex (0,5,7),true,(93557/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[128, 139, 145, 119, 7, 3],⟨areaIndex (0,5,8),true,(30529/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(30529/200000)⟩, ⟨areaIndex (0,5,7),true,(93557/250000)⟩, ⟨areaIndex (2,3,4),false,(144757/250000)⟩,
   ⟨areaIndex (0,2,5),true,(338643/1000000)⟩, ⟨areaIndex (0,4,5),true,(338643/1000000)⟩, ⟨areaIndex (0,5,8),true,(152643/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(105243/250000)⟩, ⟨areaIndex (0,4,5),true,(33863/100000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(338643/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(560201/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(338643/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93557/250000)⟩, ⟨areaIndex (0,5,8),true,(30529/200000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),false,(86593/125000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),false,(107183/250000)⟩, ⟨areaIndex (2,4,9),true,(60951/200000)⟩, ⟨areaIndex (3,4,5),true,(38407/125000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(157931/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state10.contains) = true := by decide +kernel
  intro e he
  exact hb11 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmpmmpStage0
