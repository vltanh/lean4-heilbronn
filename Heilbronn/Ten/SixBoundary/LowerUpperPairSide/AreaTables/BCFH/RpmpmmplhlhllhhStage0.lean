module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rpmpmmpLHLHLLHH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhlhllhhStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((195487/800000),(140267/400000)), ((26973/250000),(133607/500000)), ((337227/500000),(781547/1000000)), ((84681/200000),(1127541/2000000)), ((337227/500000),(781547/1000000)), ((411051/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((469387/1000000),(276603/500000)), ((189561/400000),(284149/500000)), ((845329/2000000),(69141/125000)), ((195431/250000),(881007/1000000)), ((229783/250000),(1)), ((2761/20000),(55683/200000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true, Bracket.fact (3,5,8) false,
   Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(164467969133/400000000000)⟩, ⟨areaIndex (2,4,7),false,(1951/6250)⟩, ⟨areaIndex (1,2,4),false,(134731/200000)⟩,
   ⟨areaIndex (0,4,5),false,(472455321611/800000000000)⟩, ⟨areaIndex (0,3,5),false,(604513/800000)⟩, ⟨areaIndex (0,3,4),false,(253953116201/400000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(294216731193/1000000000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(218453/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(143415938331/250000000000)⟩, ⟨areaIndex (1,3,5),true,(357782289921/500000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(797034508901/4000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(482782489659/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(19817208361/80000000000)⟩,
   ⟨areaIndex (0,1,7),true,(111571803889/800000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(98534552847/400000000000)⟩,
   ⟨areaIndex (0,1,3),true,(52735281601/200000000000)⟩, ⟨areaIndex (0,1,2),true,(1990253147/20000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (164467969133/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,7) true false
      [((1),[4, 9]), ((-1),[2, 9]), ((-1),[8]), ((1),[2])] (1951/6250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (134731/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (472455321611/800000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (604513/800000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (253953116201/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,5) true true
      [((-1),[4, 5]), ((1),[3, 4]), ((1),[5]), ((-1),[])] (294216731193/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (218453/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (143415938331/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (357782289921/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (797034508901/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (482782489659/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (19817208361/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (111571803889/800000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (98534552847/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (52735281601/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true true
      [((1),[0, 1]), ((-1),[0, 2])] (1990253147/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨4,0,3,5,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .six 1 4 2 5 7 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 2 7 0 4 5 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 4 8 0 1 3 5

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .affine (0,4,5,8)

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .affine (2,5,7,8)

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (3,4,5,8)

def clause8 : Clause := [(relation8.index facts true).getD []]

def terms9 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause9 : Clause := [(terms9.index facts).getD []]

theorem clause9_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause9).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation10 : Relation := .fan (3,4,5) 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (4,5,7,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 5 7 2 3 4 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def terms13 : SignedPoly := [((1),[(0,4,5),(4,5,7)]), ((-1023/1000),[(0,4,5)]), ((-1023/1000),[(0,5,7)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation14 : Relation := .fan (0,3,5) 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 3 1 4 5 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15]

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
   clause9_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   clause13_holds S hs,
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[23, 22, 8],⟨areaIndex (0,4,5),true,(192629/500000)⟩⟩, .regular ⟨.polynomial 1,[30, 9, 24, 20, 4],⟨areaIndex (1,4,8),true,(129129/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[27, 10, 25, 13, 5],⟨areaIndex (3,4,8),true,(61179/500000)⟩⟩, .regular ⟨.polynomial 3,[17, 1, 15, 22, 16, 21, 5],⟨areaIndex (5,7,8),true,(135539/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[3, 16, 12, 30, 27, 18, 5],⟨areaIndex (0,5,8),true,(54071/250000)⟩⟩, .regular ⟨.polynomial 5,[35, 13, 25, 28, 33, 2, 9],⟨areaIndex (1,4,8),true,(67789/500000)⟩⟩,
   .regular ⟨.polynomial 6,[29, 1, 14],⟨areaIndex (0,4,5),true,(100571/250000)⟩⟩, .regular ⟨.polynomial 7,[21, 19, 3],⟨areaIndex (2,5,8),true,(321539/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 17, 16],⟨areaIndex (3,4,5),true,(154179/500000)⟩⟩, .regular ⟨.polynomial 9,[24],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[13, 18, 5, 33, 35, 1],⟨areaIndex (3,4,8),true,(24917/200000)⟩⟩, .regular ⟨.polynomial 10,[0, 20, 19],⟨areaIndex (3,4,5),true,(62117/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(62117/200000)⟩, ⟨areaIndex (3,4,8),true,(24917/200000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (3,4,5),true,(154179/500000)⟩, ⟨areaIndex (2,5,8),true,(321539/1000000)⟩, ⟨areaIndex (0,4,5),true,(100571/250000)⟩,
   ⟨areaIndex (1,4,8),true,(67789/500000)⟩, ⟨areaIndex (0,5,8),true,(54071/250000)⟩, ⟨areaIndex (5,7,8),true,(135539/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(61179/500000)⟩, ⟨areaIndex (1,4,8),true,(129129/1000000)⟩, ⟨areaIndex (0,4,5),true,(192629/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 2,[37, 20, 35, 0, 15],⟨areaIndex (3,4,8),true,(24987/200000)⟩⟩, .regular ⟨.polynomial 3,[27, 7, 25, 32, 5, 31, 15],⟨areaIndex (5,7,8),true,(71151/500000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 26, 22, 40, 37, 28, 15],⟨areaIndex (0,5,8),true,(221357/1000000)⟩⟩, .regular ⟨.polynomial 5,[45, 23, 35, 38, 43, 2, 19],⟨areaIndex (1,4,8),true,(27179/200000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 1, 24],⟨areaIndex (0,4,5),true,(407357/1000000)⟩⟩, .regular ⟨.polynomial 7,[31, 29, 3],⟨areaIndex (2,5,8),true,(164151/500000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 27, 26],⟨areaIndex (3,4,5),true,(62187/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[22, 27, 4, 42, 44, 0],⟨areaIndex (3,4,8),true,(12499/100000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 29, 28],⟨areaIndex (3,4,5),true,(31099/100000)⟩⟩, .regular ⟨.polynomial 2,[46, 29, 44, 0, 24],⟨areaIndex (3,4,8),true,(124999/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[36, 6, 34, 41, 4, 40, 24],⟨areaIndex (5,7,8),true,(143279/1000000)⟩⟩, .regular ⟨.polynomial 4,[6, 35, 31, 49, 46, 37, 24],⟨areaIndex (0,5,8),true,(55717/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(55717/250000)⟩, ⟨areaIndex (5,7,8),true,(143279/1000000)⟩, ⟨areaIndex (3,4,8),true,(124999/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(31099/100000)⟩, ⟨areaIndex (3,4,8),true,(12499/100000)⟩, ⟨areaIndex (3,4,5),true,(62187/200000)⟩,
   ⟨areaIndex (2,5,8),true,(164151/500000)⟩, ⟨areaIndex (0,4,5),true,(407357/1000000)⟩, ⟨areaIndex (1,4,8),true,(27179/200000)⟩,
   ⟨areaIndex (0,5,8),true,(221357/1000000)⟩, ⟨areaIndex (5,7,8),true,(71151/500000)⟩, ⟨areaIndex (3,4,8),true,(24987/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 5,[54, 32, 44, 47, 52, 2, 28],⟨areaIndex (1,4,8),true,(135903/1000000)⟩⟩, .regular ⟨.polynomial 6,[48, 1, 33],⟨areaIndex (0,4,5),true,(102217/250000)⟩⟩,
   .regular ⟨.polynomial 7,[40, 38, 3],⟨areaIndex (2,5,8),true,(329279/1000000)⟩⟩, .regular ⟨.polynomial 8,[5, 36, 35],⟨areaIndex (3,4,5),true,(310999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[31, 36, 4, 51, 53, 0],⟨areaIndex (3,4,8),true,(1/8)⟩⟩, .regular ⟨.polynomial 10,[0, 38, 37],⟨areaIndex (3,4,5),true,(311/1000)⟩⟩,
   .regular ⟨.polynomial 2,[55, 38, 53, 0, 33],⟨areaIndex (3,4,8),true,(125001/1000000)⟩⟩, .regular ⟨.polynomial 3,[45, 6, 43, 50, 4, 49, 33],⟨areaIndex (5,7,8),true,(28683/200000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 44, 40, 58, 55, 46, 33],⟨areaIndex (0,5,8),true,(111659/500000)⟩⟩, .regular ⟨.polynomial 6,[56, 0, 41],⟨areaIndex (0,4,5),true,(204659/500000)⟩⟩,
   .regular ⟨.polynomial 7,[48, 46, 2],⟨areaIndex (2,5,8),true,(65883/200000)⟩⟩, .regular ⟨.polynomial 8,[4, 44, 43],⟨areaIndex (3,4,5),true,(311001/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(311001/1000000)⟩, ⟨areaIndex (2,5,8),true,(65883/200000)⟩, ⟨areaIndex (0,4,5),true,(204659/500000)⟩,
   ⟨areaIndex (0,5,8),true,(111659/500000)⟩, ⟨areaIndex (5,7,8),true,(28683/200000)⟩, ⟨areaIndex (3,4,8),true,(125001/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(311/1000)⟩, ⟨areaIndex (3,4,8),true,(1/8)⟩, ⟨areaIndex (3,4,5),true,(310999/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(329279/1000000)⟩, ⟨areaIndex (0,4,5),true,(102217/250000)⟩, ⟨areaIndex (1,4,8),true,(135903/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 3,[50, 11, 48, 55, 1, 54, 38],⟨areaIndex (5,7,8),true,(71717/500000)⟩⟩, .regular ⟨.polynomial 4,[3, 49, 45, 63, 60, 51, 38],⟨areaIndex (0,5,8),true,(55863/250000)⟩⟩,
   .regular ⟨.polynomial 6,[61, 0, 46],⟨areaIndex (0,4,5),true,(102363/250000)⟩⟩, .regular ⟨.polynomial 7,[53, 51, 2],⟨areaIndex (2,5,8),true,(164717/500000)⟩⟩,
   .regular ⟨.polynomial 11,[48, 47, 3],⟨areaIndex (4,5,7),true,(164717/500000)⟩⟩, .regular ⟨.polynomial 3,[55, 16, 53, 60, 1, 59, 43],⟨areaIndex (5,7,8),true,(143437/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[3, 54, 50, 68, 65, 56, 43],⟨areaIndex (0,5,8),true,(55873/250000)⟩⟩, .regular ⟨.polynomial 12,[60, 49, 53, 57, 59, 2, 33],⟨areaIndex (3,5,7),true,(194779/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[67, 1, 52],⟨areaIndex (0,4,5),true,(102373/250000)⟩⟩, .regular ⟨.polynomial 11,[53, 52, 3],⟨areaIndex (4,5,7),true,(329437/1000000)⟩⟩,
   .support 13 ⟨areaIndex (0,4,5), areaIndex (4,5,7), areaIndex (0,5,7), (1023/1000)⟩ [1, 46] ⟨areaIndex (0,5,7),true,(122453/500000)⟩, .regular ⟨.polynomial 14,[71, 0, 3],⟨areaIndex (0,3,5),true,(106537/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(106537/200000)⟩, ⟨areaIndex (0,5,7),true,(122453/500000)⟩, ⟨areaIndex (4,5,7),true,(329437/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(102373/250000)⟩, ⟨areaIndex (3,5,7),true,(194779/1000000)⟩, ⟨areaIndex (0,5,8),true,(55873/250000)⟩,
   ⟨areaIndex (5,7,8),true,(143437/1000000)⟩, ⟨areaIndex (4,5,7),true,(164717/500000)⟩, ⟨areaIndex (2,5,8),true,(164717/500000)⟩,
   ⟨areaIndex (0,4,5),true,(102363/250000)⟩, ⟨areaIndex (0,5,8),true,(55863/250000)⟩, ⟨areaIndex (5,7,8),true,(71717/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 15,[67, 72, 2, 78, 66, 0, 53],⟨areaIndex (1,5,7),true,(149441/500000)⟩⟩, .regular ⟨.polynomial 4,[4, 61, 57, 75, 72, 63, 50],⟨areaIndex (0,5,8),true,(13969/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[53, 58, 0, 73, 77, 68, 1],⟨areaIndex (1,7,8),true,(66369/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(66369/500000)⟩, ⟨areaIndex (0,5,8),true,(13969/62500)⟩, ⟨areaIndex (1,5,7),true,(149441/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(1990253147/20000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),false,(134731/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(66369/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(311001/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state4.contains) = true := by decide +kernel
  intro e he
  exact hb5 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhlhllhhStage0
