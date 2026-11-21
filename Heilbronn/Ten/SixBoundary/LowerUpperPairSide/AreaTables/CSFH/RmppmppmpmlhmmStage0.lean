module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLHmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(379167/1000000)), ((21139/200000),(201211/500000)), ((576479/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((576479/1000000),(881577/1000000)), ((614811/1000000),(1)), ((21133/200000),(598571/1000000)), ((119863/1000000),(341761/500000)), ((12551/25000),(788577/1000000)), ((212863/1000000),(117717/200000)), ((679461/2000000),(143449/250000)), ((622619/1000000),(437703/500000)), ((745937/1000000),(1)), ((119863/1000000),(8623/15625))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,6) false, Bracket.fact (0,2,6) false, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (6,7,8) true, Bracket.fact (2,4,6) true, Bracket.fact (3,5,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (1,7,9) false, Bracket.fact (0,3,6) false,
   Bracket.fact (0,6,9) true, Bracket.fact (5,6,9) true, Bracket.fact (0,6,7) true,
   Bracket.fact (0,6,8) true, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (3,6,8) false,
   Bracket.fact (4,6,8) false, Bracket.fact (4,6,7) true, Bracket.fact (6,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (0,1,9),false,(44866729151/100000000000)⟩, ⟨areaIndex (0,1,7),false,(76655357151/200000000000)⟩, ⟨areaIndex (0,1,2),false,(147094425147/500000000000)⟩,
   ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(279/1000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(279/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (44866729151/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (76655357151/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (147094425147/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,2) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,1,7) 6

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,7,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,6,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,6,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,7,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,2,6,7,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,7,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,1,6,7,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨6,0,1,2,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨6,0,1,2,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨6,0,1,7,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨6,0,2,7,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨6,1,2,7,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,0,1,2,6⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,0,1,2,7⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15]

theorem clauses_hold (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 15, 13],⟨areaIndex (1,2,6),false,(108189/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 16, 8],⟨areaIndex (0,6,7),false,(197277/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[18, 13, 16, 14, 2],⟨areaIndex (0,2,7),true,(57831/500000)⟩⟩, .regular ⟨.polynomial 3,[19, 10, 18, 12, 2],⟨areaIndex (0,1,7),true,(319773/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 3, 20, 11, 19],⟨areaIndex (1,2,7),false,(267/1600)⟩⟩, .regular ⟨.polynomial 4,[5, 4, 20, 13, 21],⟨areaIndex (1,6,9),false,(71491/500000)⟩⟩,
   .regular ⟨.polynomial 5,[6, 1, 2, 14, 22],⟨areaIndex (1,7,9),false,(80883/500000)⟩⟩, .regular ⟨.polynomial 6,[17, 13, 15, 14, 2],⟨areaIndex (1,6,9),true,(51829/500000)⟩⟩,
   .regular ⟨.polynomial 7,[24, 12, 5, 16, 3],⟨areaIndex (0,2,9),true,(109973/500000)⟩⟩, .regular ⟨.polynomial 8,[19, 13, 17, 14, 4],⟨areaIndex (2,6,9),true,(51829/500000)⟩⟩,
   .regular ⟨.polynomial 9,[8, 9, 23, 17, 25],⟨areaIndex (2,6,7),false,(136497/1000000)⟩⟩, .regular ⟨.polynomial 10,[26, 1, 24, 3, 10],⟨areaIndex (0,6,9),true,(17821/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(17821/100000)⟩, ⟨areaIndex (2,6,7),false,(136497/1000000)⟩, ⟨areaIndex (2,6,9),true,(51829/500000)⟩,
   ⟨areaIndex (0,2,9),true,(109973/500000)⟩, ⟨areaIndex (1,6,9),true,(51829/500000)⟩, ⟨areaIndex (1,7,9),false,(80883/500000)⟩,
   ⟨areaIndex (1,6,9),false,(71491/500000)⟩, ⟨areaIndex (1,2,7),false,(267/1600)⟩, ⟨areaIndex (0,1,7),true,(319773/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(57831/500000)⟩, ⟨areaIndex (0,6,7),false,(197277/1000000)⟩, ⟨areaIndex (1,2,6),false,(108189/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[27, 15, 0, 19, 6],⟨areaIndex (0,6,7),true,(176403/1000000)⟩⟩, .regular ⟨.polynomial 11,[11, 7, 28, 16, 20],⟨areaIndex (0,6,9),false,(105151/500000)⟩⟩,
   .regular ⟨.polynomial 12,[27, 17, 1, 4, 3],⟨areaIndex (0,6,9),true,(197327/1000000)⟩⟩, .regular ⟨.polynomial 12,[1, 4, 28, 18, 2],⟨areaIndex (2,6,9),false,(56849/500000)⟩⟩,
   .regular ⟨.polynomial 13,[26, 19, 23, 6, 5],⟨areaIndex (1,6,9),true,(133989/1000000)⟩⟩, .regular ⟨.polynomial 14,[8, 0, 2, 25, 1],⟨areaIndex (0,1,9),true,(420603/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[18, 2, 3, 26, 1],⟨areaIndex (0,2,9),false,(243761/1000000)⟩⟩, .regular ⟨.polynomial 15,[1, 23, 30, 27, 12],⟨areaIndex (0,2,9),true,(36909/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(36909/125000)⟩, ⟨areaIndex (0,2,9),false,(243761/1000000)⟩, ⟨areaIndex (0,1,9),true,(420603/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(133989/1000000)⟩, ⟨areaIndex (2,6,9),false,(56849/500000)⟩, ⟨areaIndex (0,6,9),true,(197327/1000000)⟩,
   ⟨areaIndex (0,6,9),false,(105151/500000)⟩, ⟨areaIndex (0,6,7),true,(176403/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (0,2,9)) (low := (36909/125000))
    (high := (243761/1000000)) hb2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhmmStage0
