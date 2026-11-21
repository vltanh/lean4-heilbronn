module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_FH/rmpmpmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmpmppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(718209/1000000)), ((21139/200000),(494029/1000000)), ((493243/1000000),(881577/1000000)), ((147567/200000),(907/1000)), ((142221/1000000),(78923/100000)), ((147567/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((88703/250000),(820103/1000000)), ((16847/100000),(82413/125000)), ((26997/250000),(312647/500000)), ((48061/125000),(448479/500000)), ((71/100),(1)), ((119863/1000000),(23997/100000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,8) true, Bracket.fact (1,4,8) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,5),false,(52433/200000)⟩, ⟨areaIndex (2,5,9),false,(62512052271/100000000000)⟩,
   ⟨areaIndex (2,3,5),false,(954128401/1000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(86735483879/100000000000)⟩, ⟨areaIndex (0,1,3),false,(811477228939/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(147567/200000)⟩, ⟨areaIndex (1,5,9),true,(54641690203/250000000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(13264516121/100000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(147567/200000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (52433/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (62512052271/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (954128401/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (86735483879/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (811477228939/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (147567/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (54641690203/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (13264516121/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (147567/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,3,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨8,3,5,7,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 3 5 7 8 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 4 8 1 3 5 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 4 8 2 3 5 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 5 8 1 3 4 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 7 8 1 3 5 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (1,3,4,5)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (1,4,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (3,7,8,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (4,5,8,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def terms20 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (3,5,7) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨4,1,3,5,7⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨4,1,5,7,8⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨7,3,4,5,8⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨8,1,3,4,7⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 7 8 1 3 4 5

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (3,4,5,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   clause20_holds S hbox hs,
   clause21_holds S hbox hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 10],⟨areaIndex (3,7,8),false,(53501/200000)⟩⟩, .regular ⟨.polynomial 1,[7, 28, 26],⟨areaIndex (3,4,7),false,(99071/200000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 26, 20],⟨areaIndex (1,3,8),false,(136271/200000)⟩⟩, .regular ⟨.polynomial 3,[8, 30, 20],⟨areaIndex (1,5,7),false,(618171/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[37, 32, 36, 35, 11],⟨areaIndex (1,2,5),true,(47609/500000)⟩⟩, .regular ⟨.polynomial 5,[0, 26, 35, 27, 7],⟨areaIndex (1,2,3),true,(61967/500000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 21, 34, 27, 9],⟨areaIndex (1,3,9),true,(81031/500000)⟩⟩, .regular ⟨.polynomial 7,[36, 24, 34, 26, 12],⟨areaIndex (3,4,7),true,(204283/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[35, 23, 1, 25, 13],⟨areaIndex (3,7,9),true,(55423/500000)⟩⟩, .regular ⟨.polynomial 9,[25, 17, 22, 18, 8],⟨areaIndex (5,8,9),true,(8083/62500)⟩⟩,
   .regular ⟨.polynomial 10,[40, 25, 33, 31, 14],⟨areaIndex (2,5,9),true,(60281/500000)⟩⟩, .regular ⟨.polynomial 11,[20, 4, 19, 39, 1, 38, 8],⟨areaIndex (5,7,9),true,(140481/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(140481/1000000)⟩, ⟨areaIndex (2,5,9),true,(60281/500000)⟩, ⟨areaIndex (5,8,9),true,(8083/62500)⟩,
   ⟨areaIndex (3,7,9),true,(55423/500000)⟩, ⟨areaIndex (3,4,7),true,(204283/1000000)⟩, ⟨areaIndex (1,3,9),true,(81031/500000)⟩,
   ⟨areaIndex (1,2,3),true,(61967/500000)⟩, ⟨areaIndex (1,2,5),true,(47609/500000)⟩, ⟨areaIndex (1,5,7),false,(618171/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(136271/200000)⟩, ⟨areaIndex (3,4,7),false,(99071/200000)⟩, ⟨areaIndex (3,7,8),false,(53501/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[40, 22, 29, 36, 39, 23, 8],⟨areaIndex (3,4,8),true,(166967/1000000)⟩⟩, .regular ⟨.polynomial 13,[28, 33, 2, 0, 34, 24, 16],⟨areaIndex (4,8,9),true,(97807/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[43, 23, 39, 30, 41, 25, 12],⟨areaIndex (1,5,8),true,(40027/200000)⟩⟩, .regular ⟨.polynomial 15,[43, 23, 38, 29, 8, 24, 15],⟨areaIndex (1,7,8),true,(15971/125000)⟩⟩,
   .regular ⟨.polynomial 16,[45, 21, 17],⟨areaIndex (1,4,5),false,(8724/15625)⟩⟩, .regular ⟨.polynomial 17,[41, 1, 27],⟨areaIndex (1,4,7),true,(39221/125000)⟩⟩,
   .regular ⟨.polynomial 18,[32, 9, 26],⟨areaIndex (3,8,9),true,(148423/500000)⟩⟩, .regular ⟨.polynomial 19,[30, 5, 9],⟨areaIndex (4,5,9),true,(64027/200000)⟩⟩,
   .regular ⟨.polynomial 20,[0],⟨areaIndex (3,4,9),false,(280001/500000)⟩⟩, .regular ⟨.polynomial 21,[40],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[37],⟨areaIndex (3,4,5),false,(186137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,5, true⟩,[29, 15, 5, 50, 51, 49],⟨areaIndex (1,5,7),true,(17571/62500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(17571/62500)⟩, ⟨areaIndex (3,4,5),false,(186137/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(280001/500000)⟩, ⟨areaIndex (4,5,9),true,(64027/200000)⟩, ⟨areaIndex (3,8,9),true,(148423/500000)⟩,
   ⟨areaIndex (1,4,7),true,(39221/125000)⟩, ⟨areaIndex (1,4,5),false,(8724/15625)⟩, ⟨areaIndex (1,7,8),true,(15971/125000)⟩,
   ⟨areaIndex (1,5,8),true,(40027/200000)⟩, ⟨areaIndex (4,8,9),true,(97807/1000000)⟩, ⟨areaIndex (3,4,8),true,(166967/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,3,5, true⟩,[30, 16, 6, 51, 29, 43],⟨areaIndex (3,5,7),false,(257917/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,4,5, true⟩,[31, 17, 7, 52, 8, 2],⟨areaIndex (4,5,7),false,(181913/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[31, 43, 2, 53, 32, 52],⟨areaIndex (1,4,7),false,(264519/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[0, 37, 11, 51, 0],⟨areaIndex (1,7,8),false,(171519/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[3, 37, 42, 44, 43, 16],⟨areaIndex (5,8,9),true,(150449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[7, 17, 20, 46, 6, 8],⟨areaIndex (3,4,7),false,(40741/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[8, 1, 11, 46, 8],⟨areaIndex (3,8,9),false,(67961/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[0, 39, 22, 45, 59, 16, 54],⟨areaIndex (1,5,7),true,(295263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[6, 41, 42, 43, 61, 60, 59],⟨areaIndex (1,3,8),true,(6429/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[7, 42, 43, 44, 16, 29],⟨areaIndex (1,5,8),false,(222431/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[8, 43, 44, 45, 16, 2],⟨areaIndex (1,7,8),true,(77839/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[9, 44, 45, 46, 12, 5],⟨areaIndex (3,4,8),false,(246709/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(246709/1000000)⟩, ⟨areaIndex (1,7,8),true,(77839/500000)⟩, ⟨areaIndex (1,5,8),false,(222431/500000)⟩,
   ⟨areaIndex (1,3,8),true,(6429/15625)⟩, ⟨areaIndex (1,5,7),true,(295263/1000000)⟩, ⟨areaIndex (3,8,9),false,(67961/125000)⟩,
   ⟨areaIndex (3,4,7),false,(40741/100000)⟩, ⟨areaIndex (5,8,9),true,(150449/1000000)⟩, ⟨areaIndex (1,7,8),false,(171519/500000)⟩,
   ⟨areaIndex (1,4,7),false,(264519/500000)⟩, ⟨areaIndex (4,5,7),false,(181913/500000)⟩, ⟨areaIndex (3,5,7),false,(257917/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,7, true⟩,[10, 45, 46, 47, 28, 53],⟨areaIndex (3,7,8),true,(24707/200000)⟩⟩, .regular ⟨.polynomial 0,[0, 47],⟨areaIndex (1,3,4),true,(144677/200000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 47],⟨areaIndex (1,3,5),true,(94441/125000)⟩⟩, .regular ⟨.polynomial 23,[55, 2, 48],⟨areaIndex (3,5,7),true,(61907/200000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 0, 67, 59, 45],⟨areaIndex (3,4,7),true,(23487/100000)⟩⟩, .regular ⟨.polynomial 24,[3, 53, 14, 18, 11],⟨areaIndex (1,4,5),true,(253677/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 52, 66, 1, 6],⟨areaIndex (1,4,7),true,(180613/500000)⟩⟩, .regular ⟨.polynomial 26,[1, 53, 67, 55, 16],⟨areaIndex (4,5,8),true,(93639/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 53, 4, 54, 18],⟨areaIndex (3,7,8),true,(139159/1000000)⟩⟩, .regular ⟨.polynomial 28,[12, 55, 69, 0, 9],⟨areaIndex (1,7,8),true,(207561/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 56, 6, 70, 73, 2, 10],⟨areaIndex (1,5,7),true,(436787/1000000)⟩⟩, .regular ⟨.polynomial 14,[9, 56, 4, 63, 74, 3, 13],⟨areaIndex (3,4,7),true,(246317/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(246317/1000000)⟩, ⟨areaIndex (1,5,7),true,(436787/1000000)⟩, ⟨areaIndex (1,7,8),true,(207561/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(139159/1000000)⟩, ⟨areaIndex (4,5,8),true,(93639/1000000)⟩, ⟨areaIndex (1,4,7),true,(180613/500000)⟩,
   ⟨areaIndex (1,4,5),true,(253677/1000000)⟩, ⟨areaIndex (3,4,7),true,(23487/100000)⟩, ⟨areaIndex (3,5,7),true,(61907/200000)⟩,
   ⟨areaIndex (1,3,5),true,(94441/125000)⟩, ⟨areaIndex (1,3,4),true,(144677/200000)⟩, ⟨areaIndex (3,7,8),true,(24707/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[10, 57, 9, 58, 25, 20, 47],⟨areaIndex (1,4,5),true,(275459/1000000)⟩⟩, .regular ⟨.polynomial 16,[11, 54, 26],⟨areaIndex (1,4,5),false,(452923/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[74, 4, 60],⟨areaIndex (1,4,7),true,(393561/1000000)⟩⟩, .regular ⟨.polynomial 30,[28, 3, 63],⟨areaIndex (3,5,7),true,(16959/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,4,5, true⟩,[58, 4, 1, 79, 2, 29],⟨areaIndex (4,5,7),false,(141653/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[58, 1, 6, 80, 59, 4],⟨areaIndex (1,4,7),false,(462909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,5,7, true⟩,[0, 64, 8, 78, 7, 1],⟨areaIndex (5,7,8),false,(2043/25000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(2043/25000)⟩, ⟨areaIndex (1,4,7),false,(462909/1000000)⟩, ⟨areaIndex (4,5,7),false,(141653/500000)⟩,
   ⟨areaIndex (3,5,7),true,(16959/50000)⟩, ⟨areaIndex (1,4,7),true,(393561/1000000)⟩, ⟨areaIndex (1,4,5),false,(452923/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(275459/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replay_sound hs hx hr hb0 steps0_checked
  have hb2 := replay_sound hs hx hr hb1 steps1_checked
  have hb3 := replay_sound hs hx hr hb2 steps2_checked
  have hb4 := replay_sound hs hx hr hb3 steps3_checked
  have hb5 := replay_sound hs hx hr hb4 steps4_checked
  exact false_of_endpoints (l := 64) (u := 0)
    (index := areaIndex (5,7,8)) (low := (93/1000))
    (high := (2043/25000)) hb5
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmpmppmStage0
