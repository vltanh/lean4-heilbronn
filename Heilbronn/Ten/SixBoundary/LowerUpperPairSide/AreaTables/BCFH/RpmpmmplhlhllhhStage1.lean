module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rpmpmmpLHLHLLHH-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhlhllhhStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((195487/800000),(140267/400000)), ((61537/500000),(243173/1000000)), ((676763/1000000),(155939/200000)), ((429193/1000000),(1127541/2000000)), ((676763/1000000),(155939/200000)), ((416797/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((119617/250000),(135413/250000)), ((189561/400000),(545629/1000000)), ((845329/2000000),(533547/1000000)), ((202249/250000),(880723/1000000)), ((922799/1000000),(1)), ((141629/1000000),(276207/1000000))]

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
  [⟨areaIndex (2,4,7),false,(301227/1000000)⟩, ⟨areaIndex (0,4,5),false,(94267152707/160000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(590447970217/2000000000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(816463550637/4000000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(96635431283/200000000000)⟩,
   ⟨areaIndex (0,2,7),true,(50236813139/200000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(8476120833/80000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,7) true false
      [((1),[4, 9]), ((-1),[2, 9]), ((-1),[8]), ((1),[2])] (301227/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (94267152707/160000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,5) true true
      [((-1),[4, 5]), ((1),[3, 4]), ((1),[5]), ((-1),[])] (590447970217/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (816463550637/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (96635431283/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (50236813139/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,2) true true
      [((1),[0, 1]), ((-1),[0, 2])] (8476120833/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨4,0,3,5,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .six 2 7 0 4 5 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .affine (0,4,5,8)

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .affine (3,4,5,8)

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (3,4,5) 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5]

theorem clauses_hold (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 11, 3],⟨areaIndex (0,4,5),true,(78023/200000)⟩⟩, .regular ⟨.polynomial 1,[15, 4, 13, 6, 2],⟨areaIndex (3,4,8),true,(12287/100000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 8, 5, 17, 14, 9, 2],⟨areaIndex (0,5,8),true,(45341/200000)⟩⟩, .regular ⟨.polynomial 3,[15, 0, 6],⟨areaIndex (0,4,5),true,(82541/200000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 8, 7],⟨areaIndex (3,4,5),true,(30887/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[6, 8, 2, 17, 19, 0],⟨areaIndex (3,4,8),true,(3907/31250)⟩⟩,
   .regular ⟨.polynomial 5,[0, 10, 9],⟨areaIndex (3,4,5),true,(19439/62500)⟩⟩, .regular ⟨.polynomial 1,[21, 10, 19, 0, 8],⟨areaIndex (3,4,8),true,(31341/250000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 14, 11, 23, 20, 15, 8],⟨areaIndex (0,5,8),true,(233679/1000000)⟩⟩, .regular ⟨.polynomial 3,[21, 0, 12],⟨areaIndex (0,4,5),true,(419679/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 14, 13],⟨areaIndex (3,4,5),true,(77841/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[12, 14, 2, 23, 25, 0],⟨areaIndex (3,4,8),true,(125417/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(125417/1000000)⟩, ⟨areaIndex (3,4,5),true,(77841/250000)⟩, ⟨areaIndex (0,4,5),true,(419679/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(233679/1000000)⟩, ⟨areaIndex (3,4,8),true,(31341/250000)⟩, ⟨areaIndex (3,4,5),true,(19439/62500)⟩,
   ⟨areaIndex (3,4,8),true,(3907/31250)⟩, ⟨areaIndex (3,4,5),true,(30887/100000)⟩, ⟨areaIndex (0,4,5),true,(82541/200000)⟩,
   ⟨areaIndex (0,5,8),true,(45341/200000)⟩, ⟨areaIndex (3,4,8),true,(12287/100000)⟩, ⟨areaIndex (0,4,5),true,(78023/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 5,[0, 16, 15],⟨areaIndex (3,4,5),true,(311417/1000000)⟩⟩, .regular ⟨.polynomial 1,[27, 16, 25, 0, 14],⟨areaIndex (3,4,8),true,(62713/500000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 20, 17, 29, 26, 21, 14],⟨areaIndex (0,5,8),true,(29479/125000)⟩⟩, .regular ⟨.polynomial 4,[1, 19, 18],⟨areaIndex (3,4,5),true,(155713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[17, 19, 1, 28, 30, 0],⟨areaIndex (3,4,8),true,(125427/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 21, 20],⟨areaIndex (3,4,5),true,(311427/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(311427/1000000)⟩, ⟨areaIndex (3,4,8),true,(125427/1000000)⟩, ⟨areaIndex (3,4,5),true,(155713/500000)⟩,
   ⟨areaIndex (0,5,8),true,(29479/125000)⟩, ⟨areaIndex (3,4,8),true,(62713/500000)⟩, ⟨areaIndex (3,4,5),true,(311417/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(8476120833/80000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(311427/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replay_sound hs hx hr hb0 steps0_checked
  have hb2 := replay_sound hs hx hr hb1 steps1_checked
  have hsub : exported.all (state1.contains) = true := by decide +kernel
  intro e he
  exact hb2 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhlhllhhStage1
