module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rppmpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RppmpmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((31203/250000),(9471/40000)), ((13567/100000),(261199/1000000)), ((248683/500000),(216011/250000)), ((529079/1000000),(788853/1000000)), ((13567/100000),(261199/1000000)), ((529079/1000000),(788853/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((499599/1000000),(723169/1000000)), ((419783/1000000),(148291/250000)), ((186233/500000),(31857/50000)), ((622079/1000000),(851109/1000000)), ((399587/500000),(1)), ((126257/1000000),(469129/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (3,5,7) true,
   Bracket.fact (3,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,3,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(424656443047/1000000000000)⟩, ⟨areaIndex (2,3,8),false,(263162030403/500000000000)⟩, ⟨areaIndex (2,3,4),false,(24623717959/31250000000)⟩,
   ⟨areaIndex (0,3,4),false,(82034109611/100000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (0,4,7),true,(72054499091/250000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,8),true,(139913873207/500000000000)⟩,
   ⟨areaIndex (0,2,4),true,(514656787/1250000000)⟩, ⟨areaIndex (0,2,3),true,(162940330361/500000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,7) true false
      [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((1),[]), ((1),[3, 8])] (424656443047/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (263162030403/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (24623717959/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (82034109611/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (72054499091/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (139913873207/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (514656787/1250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (162940330361/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨4,0,2,3,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,3,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨8,0,2,4,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 8 0 3 4 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (2,3,7,8)

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .affine (3,4,7,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def terms11 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   clause11_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 4],⟨areaIndex (0,7,8),false,(55123/250000)⟩⟩, .regular ⟨.polynomial 1,[4, 13, 7],⟨areaIndex (0,4,7),false,(224171/500000)⟩⟩,
   .regular ⟨.polynomial 2,[18, 8, 14, 11, 5],⟨areaIndex (2,3,7),true,(189509/1000000)⟩⟩, .regular ⟨.polynomial 3,[18, 10, 14, 12, 6],⟨areaIndex (2,4,5),true,(43741/200000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 6, 19, 10, 17],⟨areaIndex (2,4,7),false,(171761/500000)⟩⟩, .regular ⟨.polynomial 5,[18, 9, 15, 10, 5],⟨areaIndex (0,4,8),true,(107553/500000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 10, 14, 12, 1],⟨areaIndex (3,7,8),true,(126837/1000000)⟩⟩, .regular ⟨.polynomial 7,[21, 11, 1, 15, 6],⟨areaIndex (2,4,8),true,(41751/200000)⟩⟩,
   .regular ⟨.polynomial 8,[21, 16, 14, 22, 20, 0, 9],⟨areaIndex (0,4,7),true,(38481/125000)⟩⟩, .regular ⟨.polynomial 9,[6, 17, 2],⟨areaIndex (2,3,8),true,(204673/500000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 3, 14],⟨areaIndex (3,4,7),true,(312837/1000000)⟩⟩, .regular ⟨.polynomial 11,[7],⟨areaIndex (2,3,4),false,(156259/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(156259/200000)⟩, ⟨areaIndex (3,4,7),true,(312837/1000000)⟩, ⟨areaIndex (2,3,8),true,(204673/500000)⟩,
   ⟨areaIndex (0,4,7),true,(38481/125000)⟩, ⟨areaIndex (2,4,8),true,(41751/200000)⟩, ⟨areaIndex (3,7,8),true,(126837/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(107553/500000)⟩, ⟨areaIndex (2,4,7),false,(171761/500000)⟩, ⟨areaIndex (2,4,5),true,(43741/200000)⟩,
   ⟨areaIndex (2,3,7),true,(189509/1000000)⟩, ⟨areaIndex (0,4,7),false,(224171/500000)⟩, ⟨areaIndex (0,7,8),false,(55123/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[15, 1, 3, 24, 28, 21],⟨areaIndex (2,3,7),true,(202951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,4, false⟩,[16, 2, 4, 25, 28, 1],⟨areaIndex (2,4,7),false,(59441/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,7, true⟩,[2, 19, 6, 4, 1, 0],⟨areaIndex (2,7,8),false,(22927/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(22927/250000)⟩, ⟨areaIndex (2,4,7),false,(59441/250000)⟩, ⟨areaIndex (2,3,7),true,(202951/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replay_sound hs hx hr hb0 steps0_checked
  have hb2 := replay_sound hs hx hr hb1 steps1_checked
  exact false_of_endpoints (l := 23) (u := 0)
    (index := areaIndex (2,7,8)) (low := (93/1000))
    (high := (22927/250000)) hb2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RppmpmStage1
