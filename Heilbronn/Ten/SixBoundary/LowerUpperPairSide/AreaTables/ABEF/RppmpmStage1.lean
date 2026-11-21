module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rppmpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(73253/250000)), ((105659/1000000),(282237/500000)), ((105763/250000),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(628737/1000000)), ((415943/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((30221/200000),(90459/125000)), ((128779/500000),(10681/12500)), ((14261/62500),(907/1000)), ((508943/1000000),(907/1000)), ((601801/1000000),(1)), ((119813/1000000),(745807/1000000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (0,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(329884921361/500000000000)⟩, ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,4),true,(82513010571/250000000000)⟩, ⟨areaIndex (0,2,3),true,(15318139679/62500000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,7) true false
      [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((1),[]), ((1),[3, 8])] (329884921361/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (212224997253/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (82513010571/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (15318139679/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,0,3,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .affine (0,3,4,8)

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .affine (2,3,4,8)

def clause5 : Clause := [(relation5.index facts true).getD []]

def terms6 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause6 : Clause := [(terms6.index facts).getD []]

theorem clause6_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause6).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms6 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms6,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation7 : Relation := .fan (2,3,4) 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .fan (2,4,5) 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   clause6_holds S hs,
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 13, 5],⟨areaIndex (0,3,8),false,(6629/10000)⟩⟩, .regular ⟨.polynomial 1,[18, 13, 17, 14, 0],⟨areaIndex (0,4,7),true,(11041/100000)⟩⟩,
   .regular ⟨.polynomial 2,[21, 7, 17, 13, 3],⟨areaIndex (2,3,8),true,(59273/500000)⟩⟩, .regular ⟨.polynomial 3,[20, 5, 1, 8, 3],⟨areaIndex (0,4,8),true,(28347/250000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 0, 9],⟨areaIndex (0,3,8),false,(40157/62500)⟩⟩, .regular ⟨.polynomial 5,[2, 13, 10],⟨areaIndex (2,3,4),true,(152273/500000)⟩⟩,
   .regular ⟨.polynomial 6,[16],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[8, 12, 3, 22, 26, 1],⟨areaIndex (2,3,8),true,(63471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[3, 12, 20, 24, 22, 14, 11],⟨areaIndex (4,5,7),true,(59961/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[2, 14, 17, 1, 28, 10],⟨areaIndex (0,3,8),false,(149573/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[3, 15, 18, 2, 28, 27],⟨areaIndex (0,4,8),true,(132089/1000000)⟩⟩, .regular ⟨.polynomial 7,[3, 19, 16],⟨areaIndex (2,3,4),true,(156471/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(156471/500000)⟩, ⟨areaIndex (0,4,8),true,(132089/1000000)⟩, ⟨areaIndex (0,3,8),false,(149573/250000)⟩,
   ⟨areaIndex (4,5,7),true,(59961/500000)⟩, ⟨areaIndex (2,3,8),true,(63471/500000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,3,4),true,(152273/500000)⟩, ⟨areaIndex (0,3,8),false,(40157/62500)⟩, ⟨areaIndex (0,4,8),true,(28347/250000)⟩,
   ⟨areaIndex (2,3,8),true,(59273/500000)⟩, ⟨areaIndex (0,4,7),true,(11041/100000)⟩, ⟨areaIndex (0,3,8),false,(6629/10000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 8,[21, 19, 3],⟨areaIndex (2,4,5),true,(152961/500000)⟩⟩, .regular ⟨.polynomial 2,[32, 18, 28, 1, 14],⟨areaIndex (2,3,8),true,(64851/500000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 22, 19],⟨areaIndex (2,3,4),true,(157851/500000)⟩⟩, .regular ⟨.polynomial 6,[2],⟨areaIndex (2,3,4),false,(347039/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[17, 21, 5, 31, 35, 1],⟨areaIndex (2,3,8),true,(130609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[7, 21, 29, 33, 31, 23, 20],⟨areaIndex (4,5,7),true,(15239/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[2, 23, 26, 1, 37, 19],⟨areaIndex (0,3,8),false,(588571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[3, 24, 27, 2, 37, 36],⟨areaIndex (0,4,8),true,(137213/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 28, 25],⟨areaIndex (2,3,4),true,(316609/1000000)⟩⟩, .regular ⟨.polynomial 8,[30, 28, 3],⟨areaIndex (2,4,5),true,(38489/125000)⟩⟩,
   .regular ⟨.polynomial 2,[41, 27, 37, 1, 23],⟨areaIndex (2,3,8),true,(130907/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 31, 28],⟨areaIndex (2,3,4),true,(316907/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(316907/1000000)⟩, ⟨areaIndex (2,3,8),true,(130907/1000000)⟩, ⟨areaIndex (2,4,5),true,(38489/125000)⟩,
   ⟨areaIndex (2,3,4),true,(316609/1000000)⟩, ⟨areaIndex (0,4,8),true,(137213/1000000)⟩, ⟨areaIndex (0,3,8),false,(588571/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(15239/125000)⟩, ⟨areaIndex (2,3,8),true,(130609/1000000)⟩, ⟨areaIndex (2,3,4),false,(347039/500000)⟩,
   ⟨areaIndex (2,3,4),true,(157851/500000)⟩, ⟨areaIndex (2,3,8),true,(64851/500000)⟩, ⟨areaIndex (2,4,5),true,(152961/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 6,[2],⟨areaIndex (2,3,4),false,(86511/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[26, 30, 5, 40, 44, 1],⟨areaIndex (2,3,8),true,(26201/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[7, 30, 38, 42, 40, 32, 29],⟨areaIndex (4,5,7),true,(122389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[2, 32, 35, 1, 45, 44],⟨areaIndex (0,4,8),true,(137607/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 36, 33],⟨areaIndex (2,3,4),true,(63401/200000)⟩⟩, .regular ⟨.polynomial 8,[38, 36, 2],⟨areaIndex (2,4,5),true,(308389/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[49, 35, 45, 1, 31],⟨areaIndex (2,3,8),true,(131037/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 39, 36],⟨areaIndex (2,3,4),true,(317037/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[2],⟨areaIndex (2,3,4),false,(691611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[34, 38, 5, 48, 52, 1],⟨areaIndex (2,3,8),true,(16381/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[1, 39, 42, 0, 53, 35],⟨areaIndex (0,3,8),false,(587643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[2, 40, 43, 1, 53, 52],⟨areaIndex (0,4,8),true,(68851/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(68851/500000)⟩, ⟨areaIndex (0,3,8),false,(587643/1000000)⟩, ⟨areaIndex (2,3,8),true,(16381/125000)⟩,
   ⟨areaIndex (2,3,4),false,(691611/1000000)⟩, ⟨areaIndex (2,3,4),true,(317037/1000000)⟩, ⟨areaIndex (2,3,8),true,(131037/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(308389/1000000)⟩, ⟨areaIndex (2,3,4),true,(63401/200000)⟩, ⟨areaIndex (0,4,8),true,(137607/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(122389/1000000)⟩, ⟨areaIndex (2,3,8),true,(26201/200000)⟩, ⟨areaIndex (2,3,4),false,(86511/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 7,[2, 44, 41],⟨areaIndex (2,3,4),true,(39631/125000)⟩⟩, .regular ⟨.polynomial 2,[56, 42, 52, 0, 38],⟨areaIndex (2,3,8),true,(131051/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 46, 43],⟨areaIndex (2,3,4),true,(317051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[40, 44, 3, 54, 58, 0],⟨areaIndex (2,3,8),true,(32763/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[5, 44, 52, 56, 54, 46, 43],⟨areaIndex (4,5,7),true,(30609/250000)⟩⟩, .regular ⟨.polynomial 7,[1, 49, 46],⟨areaIndex (2,3,4),true,(79263/250000)⟩⟩,
   .regular ⟨.polynomial 8,[51, 49, 1],⟨areaIndex (2,4,5),true,(77109/250000)⟩⟩, .regular ⟨.polynomial 2,[62, 48, 58, 1, 44],⟨areaIndex (2,3,8),true,(131053/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[1],⟨areaIndex (2,3,4),false,(172891/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[0, 50, 53, 1, 64, 46],⟨areaIndex (0,3,8),false,(4701/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[1, 51, 54, 2, 64, 63],⟨areaIndex (0,4,8),true,(8607/62500)⟩⟩, .regular ⟨.polynomial 1,[64, 59, 63, 0, 1],⟨areaIndex (0,4,7),true,(13163/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(13163/100000)⟩, ⟨areaIndex (0,4,8),true,(8607/62500)⟩, ⟨areaIndex (0,3,8),false,(4701/8000)⟩,
   ⟨areaIndex (2,3,4),false,(172891/250000)⟩, ⟨areaIndex (2,3,8),true,(131053/1000000)⟩, ⟨areaIndex (2,4,5),true,(77109/250000)⟩,
   ⟨areaIndex (2,3,4),true,(79263/250000)⟩, ⟨areaIndex (4,5,7),true,(30609/250000)⟩, ⟨areaIndex (2,3,8),true,(32763/250000)⟩,
   ⟨areaIndex (2,3,4),true,(317051/1000000)⟩, ⟨areaIndex (2,3,8),true,(131051/1000000)⟩, ⟨areaIndex (2,3,4),true,(39631/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(13163/100000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replay_sound hs hx hr hb0 steps0_checked
  have hb2 := replay_sound hs hx hr hb1 steps1_checked
  have hb3 := replay_sound hs hx hr hb2 steps2_checked
  have hb4 := replay_sound hs hx hr hb3 steps3_checked
  have hsub : exported.all (state3.contains) = true := by decide +kernel
  intro e he
  exact hb4 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmStage1
