module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_FH/rmpmmmppp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmmpppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(44413/62500)), ((21139/200000),(201211/500000)), ((20323/40000),(881577/1000000)), ((147567/200000),(907/1000)), ((381687/1000000),(773113/1000000)), ((147567/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((130293/250000),(172317/200000)), ((31527/125000),(316091/500000)), ((189949/1000000),(595499/1000000)), ((429203/1000000),(177867/200000)), ((71/100),(1)), ((119863/1000000),(23997/100000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,3,5),false,(38109961/40000000)⟩, ⟨areaIndex (2,3,4),false,(151639729/250000000)⟩,
   ⟨areaIndex (1,4,5),false,(773113/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(381687/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(147567/200000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,5,9),true,(34397165227/125000000000)⟩, ⟨areaIndex (1,5,7),true,(94557586701/500000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(147567/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩]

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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (38109961/40000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (151639729/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (773113/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (381687/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (147567/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (34397165227/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (94557586701/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (147567/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,5,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,5,9) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,2,5,7,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨9,3,5,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .affine (1,4,5,8)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (3,5,7,9)

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .affine (3,7,8,9)

def clause10 : Clause := [(relation10.index facts true).getD []]

def terms11 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation14 : Relation := .fan (1,2,3) 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (2,3,4) 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (3,5,7) 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 3 5 7 8 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 4 8 1 2 3 5

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (1,4,5) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 7 9 1 2 3 5

def clause26 : Clause := [(relation26.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   clause11_holds S hbox hs,
   clause12_holds S hs,
   clause13_holds S hs,
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 12, 9],⟨areaIndex (3,5,7),false,(628107/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 16, 9],⟨areaIndex (3,8,9),false,(628107/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[27, 23, 26, 24, 4],⟨areaIndex (2,5,7),true,(171649/1000000)⟩⟩, .regular ⟨.polynomial 3,[27, 17, 26, 19, 4],⟨areaIndex (3,7,9),true,(1484/15625)⟩⟩,
   .regular ⟨.polynomial 4,[35, 14, 32, 19, 3],⟨areaIndex (1,5,8),true,(137247/1000000)⟩⟩, .regular ⟨.polynomial 5,[20, 14, 19, 15, 4],⟨areaIndex (5,8,9),true,(58263/500000)⟩⟩,
   .regular ⟨.polynomial 6,[38, 20, 33, 29, 10],⟨areaIndex (2,5,9),true,(128041/1000000)⟩⟩, .regular ⟨.polynomial 7,[21, 14, 3, 1, 5],⟨areaIndex (5,7,9),true,(15047/125000)⟩⟩,
   .regular ⟨.polynomial 8,[37, 3, 19],⟨areaIndex (1,4,5),true,(323247/1000000)⟩⟩, .regular ⟨.polynomial 9,[9, 5, 1],⟨areaIndex (3,5,7),false,(119751/200000)⟩⟩,
   .regular ⟨.polynomial 10,[23, 6, 17],⟨areaIndex (3,8,9),true,(17561/62500)⟩⟩, .regular ⟨.polynomial 11,[30],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,8,9),true,(17561/62500)⟩, ⟨areaIndex (3,5,7),false,(119751/200000)⟩,
   ⟨areaIndex (1,4,5),true,(323247/1000000)⟩, ⟨areaIndex (5,7,9),true,(15047/125000)⟩, ⟨areaIndex (2,5,9),true,(128041/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(58263/500000)⟩, ⟨areaIndex (1,5,8),true,(137247/1000000)⟩, ⟨areaIndex (3,7,9),true,(1484/15625)⟩,
   ⟨areaIndex (2,5,7),true,(171649/1000000)⟩, ⟨areaIndex (3,8,9),false,(628107/1000000)⟩, ⟨areaIndex (3,5,7),false,(628107/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[26],⟨areaIndex (3,4,5),false,(186137/1000000)⟩⟩, .regular ⟨.polynomial 12,[46],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 13,[33],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[18, 26, 10, 44, 45, 33, 31],⟨areaIndex (3,7,8),true,(57687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[18, 34, 37, 40, 2, 47, 7],⟨areaIndex (1,5,7),true,(178067/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[2, 33, 14, 41, 43, 36],⟨areaIndex (3,4,7),true,(47679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[3, 34, 15, 42, 41, 32],⟨areaIndex (3,7,9),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[9, 29, 3, 34, 44, 16],⟨areaIndex (2,5,8),true,(141263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[10, 30, 4, 35, 34, 12],⟨areaIndex (5,8,9),true,(12649/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[9, 13, 2, 37, 54, 7, 53],⟨areaIndex (1,2,7),true,(145019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[10, 1, 11, 37, 7, 45],⟨areaIndex (2,3,8),false,(643099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[11, 2, 12, 38, 11],⟨areaIndex (3,8,9),false,(567647/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(567647/1000000)⟩, ⟨areaIndex (2,3,8),false,(643099/1000000)⟩, ⟨areaIndex (1,2,7),true,(145019/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(12649/100000)⟩, ⟨areaIndex (2,5,8),true,(141263/1000000)⟩, ⟨areaIndex (3,7,9),true,(99767/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(47679/500000)⟩, ⟨areaIndex (1,5,7),true,(178067/500000)⟩, ⟨areaIndex (3,7,8),true,(57687/500000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,4,5),false,(186137/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 31, 5, 8, 49, 4, 17],⟨areaIndex (2,5,7),true,(230269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[1, 32, 6, 9, 39, 4],⟨areaIndex (5,7,9),true,(33983/250000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 56, 50],⟨areaIndex (1,2,3),true,(331019/1000000)⟩⟩, .regular ⟨.polynomial 15,[51, 48, 9],⟨areaIndex (2,3,4),true,(140679/500000)⟩⟩,
   .regular ⟨.polynomial 16,[43, 12, 38],⟨areaIndex (3,5,7),true,(150687/500000)⟩⟩, .regular ⟨.polynomial 0,[17, 10, 3],⟨areaIndex (3,5,7),false,(275719/500000)⟩⟩,
   .regular ⟨.polynomial 17,[16, 53, 62, 55, 36],⟨areaIndex (2,5,9),true,(136261/1000000)⟩⟩, .regular ⟨.polynomial 18,[3, 2, 55, 50, 16],⟨areaIndex (3,4,7),true,(6439/62500)⟩⟩,
   .regular ⟨.polynomial 3,[56, 46, 55, 3, 17],⟨areaIndex (3,7,9),true,(102061/1000000)⟩⟩, .regular ⟨.polynomial 4,[64, 43, 16, 48, 3],⟨areaIndex (1,5,8),true,(184497/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[49, 8, 48, 44, 4],⟨areaIndex (5,8,9),true,(2187/15625)⟩⟩, .regular ⟨.polynomial 19,[45, 58, 42, 60, 0, 59, 12],⟨areaIndex (5,7,9),true,(14039/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(14039/100000)⟩, ⟨areaIndex (5,8,9),true,(2187/15625)⟩, ⟨areaIndex (1,5,8),true,(184497/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(102061/1000000)⟩, ⟨areaIndex (3,4,7),true,(6439/62500)⟩, ⟨areaIndex (2,5,9),true,(136261/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(275719/500000)⟩, ⟨areaIndex (3,5,7),true,(150687/500000)⟩, ⟨areaIndex (2,3,4),true,(140679/500000)⟩,
   ⟨areaIndex (1,2,3),true,(331019/1000000)⟩, ⟨areaIndex (5,7,9),true,(33983/250000)⟩, ⟨areaIndex (2,5,7),true,(230269/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 8,[65, 2, 47],⟨areaIndex (1,4,5),true,(370497/1000000)⟩⟩, .regular ⟨.polynomial 20,[61, 58, 5],⟨areaIndex (2,3,4),true,(4516/15625)⟩⟩,
   .regular ⟨.polynomial 9,[26, 5, 2],⟨areaIndex (3,5,7),false,(272343/500000)⟩⟩, .regular ⟨.polynomial 10,[23, 6, 46],⟨areaIndex (3,8,9),true,(62087/200000)⟩⟩,
   .regular ⟨.polynomial 12,[13],⟨areaIndex (1,2,5),true,(331019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[44, 52, 7, 70, 71, 9, 12],⟨areaIndex (3,7,8),true,(60229/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[44, 10, 63, 66, 1, 73, 5],⟨areaIndex (1,5,7),true,(199723/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[28, 14, 18, 67, 5, 62],⟨areaIndex (3,4,7),true,(105571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 54, 2, 59, 69, 19],⟨areaIndex (2,5,8),true,(82647/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[6, 55, 3, 60, 59, 9],⟨areaIndex (5,8,9),true,(2226/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[34, 10, 13, 17, 19, 5, 78],⟨areaIndex (1,2,7),true,(166313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[35, 1, 7, 62, 32, 70],⟨areaIndex (2,3,8),false,(624693/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(624693/1000000)⟩, ⟨areaIndex (1,2,7),true,(166313/1000000)⟩, ⟨areaIndex (5,8,9),true,(2226/15625)⟩,
   ⟨areaIndex (2,5,8),true,(82647/500000)⟩, ⟨areaIndex (3,4,7),true,(105571/1000000)⟩, ⟨areaIndex (1,5,7),true,(199723/500000)⟩,
   ⟨areaIndex (3,7,8),true,(60229/500000)⟩, ⟨areaIndex (1,2,5),true,(331019/1000000)⟩, ⟨areaIndex (3,8,9),true,(62087/200000)⟩,
   ⟨areaIndex (3,5,7),false,(272343/500000)⟩, ⟨areaIndex (2,3,4),true,(4516/15625)⟩, ⟨areaIndex (1,4,5),true,(370497/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[36, 2, 8, 63, 36],⟨areaIndex (3,8,9),false,(551673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 56, 16, 7, 74, 4, 18],⟨areaIndex (2,5,7),true,(60761/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[1, 57, 17, 8, 64, 4],⟨areaIndex (5,7,9),true,(143349/1000000)⟩⟩, .regular ⟨.polynomial 14,[4, 81, 75],⟨areaIndex (1,2,3),true,(352313/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[76, 73, 8],⟨areaIndex (2,3,4),true,(291571/1000000)⟩⟩, .regular ⟨.polynomial 16,[68, 11, 63],⟨areaIndex (3,5,7),true,(153229/500000)⟩⟩,
   .regular ⟨.polynomial 0,[42, 21, 3],⟨areaIndex (3,5,7),false,(541727/1000000)⟩⟩, .regular ⟨.polynomial 17,[14, 78, 87, 80, 61],⟨areaIndex (2,5,9),true,(2238/15625)⟩⟩,
   .regular ⟨.polynomial 18,[3, 2, 80, 75, 41],⟨areaIndex (3,4,7),true,(27013/250000)⟩⟩, .regular ⟨.polynomial 3,[81, 71, 80, 3, 42],⟨areaIndex (3,7,9),true,(51291/500000)⟩⟩,
   .regular ⟨.polynomial 4,[89, 68, 15, 73, 3],⟨areaIndex (1,5,8),true,(4881/25000)⟩⟩, .regular ⟨.polynomial 21,[84, 69, 9, 74, 4],⟨areaIndex (2,5,8),true,(16839/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(16839/100000)⟩, ⟨areaIndex (1,5,8),true,(4881/25000)⟩, ⟨areaIndex (3,7,9),true,(51291/500000)⟩,
   ⟨areaIndex (3,4,7),true,(27013/250000)⟩, ⟨areaIndex (2,5,9),true,(2238/15625)⟩, ⟨areaIndex (3,5,7),false,(541727/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(153229/500000)⟩, ⟨areaIndex (2,3,4),true,(291571/1000000)⟩, ⟨areaIndex (1,2,3),true,(352313/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(143349/1000000)⟩, ⟨areaIndex (2,5,7),true,(60761/250000)⟩, ⟨areaIndex (3,8,9),false,(551673/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 5,[75, 9, 74, 70, 5],⟨areaIndex (5,8,9),true,(23/160)⟩⟩, .regular ⟨.polynomial 19,[71, 84, 68, 86, 0, 85, 13],⟨areaIndex (5,7,9),true,(145089/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 73, 87, 91, 21, 79, 67],⟨areaIndex (2,4,8),true,(3337/25000)⟩⟩, .regular ⟨.polynomial 8,[92, 4, 74],⟨areaIndex (1,4,5),true,(9531/25000)⟩⟩,
   .regular ⟨.polynomial 20,[88, 85, 7],⟨areaIndex (2,3,4),true,(73513/250000)⟩⟩, .regular ⟨.polynomial 23,[2, 5, 76],⟨areaIndex (2,4,5),true,(39487/100000)⟩⟩,
   .regular ⟨.polynomial 9,[54, 8, 4],⟨areaIndex (3,5,7),false,(269733/500000)⟩⟩, .regular ⟨.polynomial 10,[25, 9, 74],⟨areaIndex (3,8,9),true,(7901/25000)⟩⟩,
   .regular ⟨.polynomial 12,[16],⟨areaIndex (1,2,5),true,(352313/1000000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,4),false,(60513/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[73, 81, 11, 99, 100, 13, 16],⟨areaIndex (3,7,8),true,(61239/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[1, 14, 92, 95, 2, 102, 7],⟨areaIndex (1,5,7),true,(52001/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(52001/125000)⟩, ⟨areaIndex (3,7,8),true,(61239/500000)⟩, ⟨areaIndex (2,3,4),false,(60513/100000)⟩,
   ⟨areaIndex (1,2,5),true,(352313/1000000)⟩, ⟨areaIndex (3,8,9),true,(7901/25000)⟩, ⟨areaIndex (3,5,7),false,(269733/500000)⟩,
   ⟨areaIndex (2,4,5),true,(39487/100000)⟩, ⟨areaIndex (2,3,4),true,(73513/250000)⟩, ⟨areaIndex (1,4,5),true,(9531/25000)⟩,
   ⟨areaIndex (2,4,8),true,(3337/25000)⟩, ⟨areaIndex (5,7,9),true,(145089/1000000)⟩, ⟨areaIndex (5,8,9),true,(23/160)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[57, 18, 22, 96, 7, 91],⟨areaIndex (3,4,7),true,(10889/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 83, 2, 88, 104, 1],⟨areaIndex (1,5,8),true,(99457/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[7, 84, 3, 89, 99, 24],⟨areaIndex (2,5,8),true,(21137/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[8, 85, 4, 90, 89, 13],⟨areaIndex (5,8,9),true,(36163/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[64, 14, 18, 22, 24, 7, 108],⟨areaIndex (1,2,7),true,(2728/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[65, 1, 9, 92, 62, 100],⟨areaIndex (2,3,8),false,(155543/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[66, 2, 10, 93, 66],⟨areaIndex (3,8,9),false,(109897/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 86, 21, 8, 104, 4, 23],⟨areaIndex (2,5,7),true,(31087/125000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 110, 104],⟨areaIndex (1,2,3),true,(22537/62500)⟩⟩, .regular ⟨.polynomial 25,[110, 7, 92],⟨areaIndex (1,4,5),true,(192457/500000)⟩⟩,
   .regular ⟨.polynomial 15,[106, 103, 9],⟨areaIndex (2,3,4),true,(29489/100000)⟩⟩, .regular ⟨.polynomial 16,[98, 12, 93],⟨areaIndex (3,5,7),true,(154239/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(154239/500000)⟩, ⟨areaIndex (2,3,4),true,(29489/100000)⟩, ⟨areaIndex (1,4,5),true,(192457/500000)⟩,
   ⟨areaIndex (1,2,3),true,(22537/62500)⟩, ⟨areaIndex (2,5,7),true,(31087/125000)⟩, ⟨areaIndex (3,8,9),false,(109897/200000)⟩,
   ⟨areaIndex (2,3,8),false,(155543/250000)⟩, ⟨areaIndex (1,2,7),true,(2728/15625)⟩, ⟨areaIndex (5,8,9),true,(36163/250000)⟩,
   ⟨areaIndex (2,5,8),true,(21137/125000)⟩, ⟨areaIndex (1,5,8),true,(99457/500000)⟩, ⟨areaIndex (3,4,7),true,(10889/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 17,[15, 107, 116, 109, 90],⟨areaIndex (2,5,9),true,(73043/500000)⟩⟩, .regular ⟨.polynomial 18,[2, 1, 109, 104, 70],⟨areaIndex (3,4,7),true,(10983/100000)⟩⟩,
   .regular ⟨.polynomial 3,[110, 100, 109, 2, 71],⟨areaIndex (3,7,9),true,(102789/1000000)⟩⟩, .regular ⟨.polynomial 21,[112, 97, 7, 102, 20],⟨areaIndex (2,5,8),true,(17007/100000)⟩⟩,
   .regular ⟨.polynomial 19,[98, 111, 95, 113, 12, 112, 10],⟨areaIndex (5,7,9),true,(36453/250000)⟩⟩, .regular ⟨.polynomial 22,[8, 100, 114, 118, 20, 106, 94],⟨areaIndex (2,4,8),true,(68129/500000)⟩⟩,
   .regular ⟨.polynomial 20,[114, 111, 4],⟨areaIndex (2,3,4),true,(29583/100000)⟩⟩, .regular ⟨.polynomial 23,[1, 3, 102],⟨areaIndex (2,4,5),true,(12479/31250)⟩⟩,
   .regular ⟨.polynomial 9,[80, 5, 3],⟨areaIndex (3,5,7),false,(67317/125000)⟩⟩, .regular ⟨.polynomial 10,[22, 6, 100],⟨areaIndex (3,8,9),true,(318267/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[13],⟨areaIndex (1,2,5),true,(22537/62500)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,4),false,(18771/31250)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(18771/31250)⟩, ⟨areaIndex (1,2,5),true,(22537/62500)⟩, ⟨areaIndex (3,8,9),true,(318267/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(67317/125000)⟩, ⟨areaIndex (2,4,5),true,(12479/31250)⟩, ⟨areaIndex (2,3,4),true,(29583/100000)⟩,
   ⟨areaIndex (2,4,8),true,(68129/500000)⟩, ⟨areaIndex (5,7,9),true,(36453/250000)⟩, ⟨areaIndex (2,5,8),true,(17007/100000)⟩,
   ⟨areaIndex (3,7,9),true,(102789/1000000)⟩, ⟨areaIndex (3,4,7),true,(10983/100000)⟩, ⟨areaIndex (2,5,9),true,(73043/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[99, 107, 22, 125, 126, 10, 12],⟨areaIndex (3,7,8),true,(493/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[1, 11, 118, 121, 2, 128, 15],⟨areaIndex (1,5,7),true,(105691/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[83, 14, 18, 122, 7, 117],⟨areaIndex (3,4,7),true,(110149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 109, 2, 114, 130, 1],⟨areaIndex (1,5,8),true,(25053/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[7, 110, 3, 115, 125, 20],⟨areaIndex (2,5,8),true,(42591/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[8, 111, 4, 116, 115, 12],⟨areaIndex (5,8,9),true,(145027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[90, 13, 15, 18, 21, 7, 134],⟨areaIndex (1,2,7),true,(177513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[91, 1, 9, 118, 88, 126],⟨areaIndex (2,3,8),false,(621739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[92, 2, 10, 119, 92],⟨areaIndex (3,8,9),false,(54911/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 112, 18, 8, 130, 4, 20],⟨areaIndex (2,5,7),true,(62713/250000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 136, 130],⟨areaIndex (1,2,3),true,(363513/1000000)⟩⟩, .regular ⟨.polynomial 25,[136, 7, 118],⟨areaIndex (1,4,5),true,(48303/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(48303/125000)⟩, ⟨areaIndex (1,2,3),true,(363513/1000000)⟩, ⟨areaIndex (2,5,7),true,(62713/250000)⟩,
   ⟨areaIndex (3,8,9),false,(54911/100000)⟩, ⟨areaIndex (2,3,8),false,(621739/1000000)⟩, ⟨areaIndex (1,2,7),true,(177513/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(145027/1000000)⟩, ⟨areaIndex (2,5,8),true,(42591/250000)⟩, ⟨areaIndex (1,5,8),true,(25053/125000)⟩,
   ⟨areaIndex (3,4,7),true,(110149/1000000)⟩, ⟨areaIndex (1,5,7),true,(105691/250000)⟩, ⟨areaIndex (3,7,8),true,(493/4000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 15,[132, 129, 9],⟨areaIndex (2,3,4),true,(296149/1000000)⟩⟩, .regular ⟨.polynomial 16,[124, 12, 119],⟨areaIndex (3,5,7),true,(1237/4000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 133, 142, 135, 116],⟨areaIndex (2,5,9),true,(29439/200000)⟩⟩, .regular ⟨.polynomial 18,[2, 1, 135, 130, 96],⟨areaIndex (3,4,7),true,(11051/100000)⟩⟩,
   .regular ⟨.polynomial 3,[136, 126, 135, 2, 97],⟨areaIndex (3,7,9),true,(102869/1000000)⟩⟩, .regular ⟨.polynomial 21,[138, 123, 7, 128, 20],⟨areaIndex (2,5,8),true,(10671/62500)⟩⟩,
   .regular ⟨.polynomial 19,[124, 137, 121, 139, 12, 138, 10],⟨areaIndex (5,7,9),true,(145969/1000000)⟩⟩, .regular ⟨.polynomial 22,[8, 126, 140, 144, 20, 132, 120],⟨areaIndex (2,4,8),true,(13731/100000)⟩⟩,
   .regular ⟨.polynomial 20,[140, 137, 4],⟨areaIndex (2,3,4),true,(29651/100000)⟩⟩, .regular ⟨.polynomial 23,[1, 3, 128],⟨areaIndex (2,4,5),true,(200523/500000)⟩⟩,
   .regular ⟨.polynomial 9,[106, 5, 3],⟨areaIndex (3,5,7),false,(538299/1000000)⟩⟩, .regular ⟨.polynomial 10,[22, 6, 126],⟨areaIndex (3,8,9),true,(319119/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(319119/1000000)⟩, ⟨areaIndex (3,5,7),false,(538299/1000000)⟩, ⟨areaIndex (2,4,5),true,(200523/500000)⟩,
   ⟨areaIndex (2,3,4),true,(29651/100000)⟩, ⟨areaIndex (2,4,8),true,(13731/100000)⟩, ⟨areaIndex (5,7,9),true,(145969/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(10671/62500)⟩, ⟨areaIndex (3,7,9),true,(102869/1000000)⟩, ⟨areaIndex (3,4,7),true,(11051/100000)⟩,
   ⟨areaIndex (2,5,9),true,(29439/200000)⟩, ⟨areaIndex (3,5,7),true,(1237/4000)⟩, ⟨areaIndex (2,3,4),true,(296149/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 12,[13],⟨areaIndex (1,2,5),true,(363513/1000000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,4),false,(299477/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[125, 133, 22, 151, 152, 10, 12],⟨areaIndex (3,7,8),true,(3861/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[1, 11, 144, 147, 2, 154, 15],⟨areaIndex (1,5,7),true,(425191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[109, 14, 18, 148, 7, 143],⟨areaIndex (3,4,7),true,(110633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 135, 2, 140, 156, 1],⟨areaIndex (1,5,8),true,(200931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[7, 136, 3, 141, 151, 20],⟨areaIndex (2,5,8),true,(170811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[8, 137, 4, 142, 141, 12],⟨areaIndex (5,8,9),true,(72559/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[116, 13, 15, 18, 21, 7, 160],⟨areaIndex (1,2,7),true,(178517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[117, 1, 9, 144, 114, 152],⟨areaIndex (2,3,8),false,(124327/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[118, 2, 10, 145, 118],⟨areaIndex (3,8,9),false,(549019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 138, 18, 8, 156, 4, 20],⟨areaIndex (2,5,7),true,(25167/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(25167/100000)⟩, ⟨areaIndex (3,8,9),false,(549019/1000000)⟩, ⟨areaIndex (2,3,8),false,(124327/200000)⟩,
   ⟨areaIndex (1,2,7),true,(178517/1000000)⟩, ⟨areaIndex (5,8,9),true,(72559/500000)⟩, ⟨areaIndex (2,5,8),true,(170811/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(200931/1000000)⟩, ⟨areaIndex (3,4,7),true,(110633/1000000)⟩, ⟨areaIndex (1,5,7),true,(425191/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(3861/31250)⟩, ⟨areaIndex (2,3,4),false,(299477/500000)⟩, ⟨areaIndex (1,2,5),true,(363513/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 14,[3, 162, 156],⟨areaIndex (1,2,3),true,(364517/1000000)⟩⟩, .regular ⟨.polynomial 25,[162, 7, 144],⟨areaIndex (1,4,5),true,(386931/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[158, 155, 9],⟨areaIndex (2,3,4),true,(296633/1000000)⟩⟩, .regular ⟨.polynomial 16,[150, 12, 145],⟨areaIndex (3,5,7),true,(19347/62500)⟩⟩,
   .regular ⟨.polynomial 17,[15, 159, 168, 161, 142],⟨areaIndex (2,5,9),true,(73793/500000)⟩⟩, .regular ⟨.polynomial 18,[2, 1, 161, 156, 122],⟨areaIndex (3,4,7),true,(55387/500000)⟩⟩,
   .regular ⟨.polynomial 3,[162, 152, 161, 2, 123],⟨areaIndex (3,7,9),true,(1029/10000)⟩⟩, .regular ⟨.polynomial 21,[164, 149, 7, 154, 20],⟨areaIndex (2,5,8),true,(170953/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[150, 163, 147, 165, 12, 164, 10],⟨areaIndex (5,7,9),true,(146007/1000000)⟩⟩, .regular ⟨.polynomial 22,[8, 152, 166, 170, 20, 158, 146],⟨areaIndex (2,4,8),true,(68839/500000)⟩⟩,
   .regular ⟨.polynomial 20,[166, 163, 4],⟨areaIndex (2,3,4),true,(148387/500000)⟩⟩, .regular ⟨.polynomial 23,[1, 3, 154],⟨areaIndex (2,4,5),true,(401631/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(401631/1000000)⟩, ⟨areaIndex (2,3,4),true,(148387/500000)⟩, ⟨areaIndex (2,4,8),true,(68839/500000)⟩,
   ⟨areaIndex (5,7,9),true,(146007/1000000)⟩, ⟨areaIndex (2,5,8),true,(170953/1000000)⟩, ⟨areaIndex (3,7,9),true,(1029/10000)⟩,
   ⟨areaIndex (3,4,7),true,(55387/500000)⟩, ⟨areaIndex (2,5,9),true,(73793/500000)⟩, ⟨areaIndex (3,5,7),true,(19347/62500)⟩,
   ⟨areaIndex (2,3,4),true,(296633/1000000)⟩, ⟨areaIndex (1,4,5),true,(386931/1000000)⟩, ⟨areaIndex (1,2,3),true,(364517/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 9,[132, 5, 3],⟨areaIndex (3,5,7),false,(53823/100000)⟩⟩, .regular ⟨.polynomial 10,[22, 6, 152],⟨areaIndex (3,8,9),true,(79863/250000)⟩⟩,
   .regular ⟨.polynomial 12,[13],⟨areaIndex (1,2,5),true,(364517/1000000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,4),false,(598369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[151, 159, 22, 177, 178, 10, 12],⟨areaIndex (3,7,8),true,(123669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[1, 11, 170, 173, 2, 180, 15],⟨areaIndex (1,5,7),true,(213011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[135, 14, 18, 174, 7, 169],⟨areaIndex (3,4,7),true,(55411/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 161, 2, 166, 182, 1],⟨areaIndex (1,5,8),true,(201101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[7, 162, 3, 167, 177, 20],⟨areaIndex (2,5,8),true,(6839/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[8, 163, 4, 168, 167, 12],⟨areaIndex (5,8,9),true,(145143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[142, 13, 15, 18, 21, 7, 186],⟨areaIndex (1,2,7),true,(89429/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[143, 1, 9, 170, 140, 178],⟨areaIndex (2,3,8),false,(310803/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(310803/500000)⟩, ⟨areaIndex (1,2,7),true,(89429/500000)⟩, ⟨areaIndex (5,8,9),true,(145143/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(6839/40000)⟩, ⟨areaIndex (1,5,8),true,(201101/1000000)⟩, ⟨areaIndex (3,4,7),true,(55411/500000)⟩,
   ⟨areaIndex (1,5,7),true,(213011/500000)⟩, ⟨areaIndex (3,7,8),true,(123669/1000000)⟩, ⟨areaIndex (2,3,4),false,(598369/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(364517/1000000)⟩, ⟨areaIndex (3,8,9),true,(79863/250000)⟩, ⟨areaIndex (3,5,7),false,(53823/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[144, 2, 10, 171, 144],⟨areaIndex (3,8,9),false,(274497/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 164, 18, 8, 182, 4, 20],⟨areaIndex (2,5,7),true,(125979/500000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 188, 182],⟨areaIndex (1,2,3),true,(182429/500000)⟩⟩, .regular ⟨.polynomial 25,[188, 7, 170],⟨areaIndex (1,4,5),true,(387101/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[184, 181, 9],⟨areaIndex (2,3,4),true,(148411/500000)⟩⟩, .regular ⟨.polynomial 16,[176, 12, 171],⟨areaIndex (3,5,7),true,(309669/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 185, 194, 187, 168],⟨areaIndex (2,5,9),true,(147721/1000000)⟩⟩, .regular ⟨.polynomial 18,[2, 1, 187, 182, 148],⟨areaIndex (3,4,7),true,(110877/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[188, 178, 187, 2, 149],⟨areaIndex (3,7,9),true,(1608/15625)⟩⟩, .regular ⟨.polynomial 21,[190, 175, 7, 180, 20],⟨areaIndex (2,5,8),true,(10689/62500)⟩⟩,
   .regular ⟨.polynomial 19,[176, 189, 173, 191, 12, 190, 10],⟨areaIndex (5,7,9),true,(73009/500000)⟩⟩, .regular ⟨.polynomial 22,[8, 178, 192, 196, 20, 184, 172],⟨areaIndex (2,4,8),true,(27561/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(27561/200000)⟩, ⟨areaIndex (5,7,9),true,(73009/500000)⟩, ⟨areaIndex (2,5,8),true,(10689/62500)⟩,
   ⟨areaIndex (3,7,9),true,(1608/15625)⟩, ⟨areaIndex (3,4,7),true,(110877/1000000)⟩, ⟨areaIndex (2,5,9),true,(147721/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(309669/1000000)⟩, ⟨areaIndex (2,3,4),true,(148411/500000)⟩, ⟨areaIndex (1,4,5),true,(387101/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(182429/500000)⟩, ⟨areaIndex (2,5,7),true,(125979/500000)⟩, ⟨areaIndex (3,8,9),false,(274497/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 20,[192, 189, 4],⟨areaIndex (2,3,4),true,(296877/1000000)⟩⟩, .regular ⟨.polynomial 23,[1, 3, 180],⟨areaIndex (2,4,5),true,(401829/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[158, 5, 3],⟨areaIndex (3,5,7),false,(538207/1000000)⟩⟩, .regular ⟨.polynomial 10,[22, 6, 178],⟨areaIndex (3,8,9),true,(319581/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[13],⟨areaIndex (1,2,5),true,(182429/500000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,4),false,(598171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[177, 185, 22, 203, 204, 10, 12],⟨areaIndex (3,7,8),true,(123713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[1, 11, 196, 199, 2, 206, 15],⟨areaIndex (1,5,7),true,(6661/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[161, 14, 18, 200, 7, 195],⟨areaIndex (3,4,7),true,(22179/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 187, 2, 192, 208, 1],⟨areaIndex (1,5,8),true,(100579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[7, 188, 3, 193, 203, 20],⟨areaIndex (2,5,8),true,(21379/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[8, 189, 4, 194, 193, 12],⟨areaIndex (5,8,9),true,(145151/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(145151/1000000)⟩, ⟨areaIndex (2,5,8),true,(21379/125000)⟩, ⟨areaIndex (1,5,8),true,(100579/500000)⟩,
   ⟨areaIndex (3,4,7),true,(22179/200000)⟩, ⟨areaIndex (1,5,7),true,(6661/15625)⟩, ⟨areaIndex (3,7,8),true,(123713/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(598171/1000000)⟩, ⟨areaIndex (1,2,5),true,(182429/500000)⟩, ⟨areaIndex (3,8,9),true,(319581/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(538207/1000000)⟩, ⟨areaIndex (2,4,5),true,(401829/1000000)⟩, ⟨areaIndex (2,3,4),true,(296877/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[168, 13, 15, 18, 21, 7, 212],⟨areaIndex (1,2,7),true,(89487/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[169, 1, 9, 196, 166, 204],⟨areaIndex (2,3,8),false,(621597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[170, 2, 10, 197, 170],⟨areaIndex (3,8,9),false,(274493/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 190, 18, 8, 208, 4, 20],⟨areaIndex (2,5,7),true,(126029/500000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 214, 208],⟨areaIndex (1,2,3),true,(182487/500000)⟩⟩, .regular ⟨.polynomial 25,[214, 7, 196],⟨areaIndex (1,4,5),true,(193579/500000)⟩⟩,
   .regular ⟨.polynomial 15,[210, 207, 9],⟨areaIndex (2,3,4),true,(59379/200000)⟩⟩, .regular ⟨.polynomial 16,[202, 12, 197],⟨areaIndex (3,5,7),true,(309713/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 211, 220, 213, 194],⟨areaIndex (2,5,9),true,(147767/1000000)⟩⟩, .regular ⟨.polynomial 18,[2, 1, 213, 208, 174],⟨areaIndex (3,4,7),true,(27729/250000)⟩⟩,
   .regular ⟨.polynomial 3,[214, 204, 213, 2, 175],⟨areaIndex (3,7,9),true,(25729/250000)⟩⟩, .regular ⟨.polynomial 21,[216, 201, 7, 206, 20],⟨areaIndex (2,5,8),true,(171049/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(171049/1000000)⟩, ⟨areaIndex (3,7,9),true,(25729/250000)⟩, ⟨areaIndex (3,4,7),true,(27729/250000)⟩,
   ⟨areaIndex (2,5,9),true,(147767/1000000)⟩, ⟨areaIndex (3,5,7),true,(309713/1000000)⟩, ⟨areaIndex (2,3,4),true,(59379/200000)⟩,
   ⟨areaIndex (1,4,5),true,(193579/500000)⟩, ⟨areaIndex (1,2,3),true,(182487/500000)⟩, ⟨areaIndex (2,5,7),true,(126029/500000)⟩,
   ⟨areaIndex (3,8,9),false,(274493/500000)⟩, ⟨areaIndex (2,3,8),false,(621597/1000000)⟩, ⟨areaIndex (1,2,7),true,(89487/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 19,[202, 215, 199, 217, 12, 216, 10],⟨areaIndex (5,7,9),true,(146021/1000000)⟩⟩, .regular ⟨.polynomial 22,[8, 204, 218, 222, 20, 210, 198],⟨areaIndex (2,4,8),true,(17231/125000)⟩⟩,
   .regular ⟨.polynomial 20,[218, 215, 4],⟨areaIndex (2,3,4),true,(74229/250000)⟩⟩, .regular ⟨.polynomial 23,[1, 3, 206],⟨areaIndex (2,4,5),true,(401897/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[184, 5, 3],⟨areaIndex (3,5,7),false,(2691/5000)⟩⟩, .regular ⟨.polynomial 10,[22, 6, 204],⟨areaIndex (3,8,9),true,(319629/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[13],⟨areaIndex (1,2,5),true,(182487/500000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,4),false,(598103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[203, 211, 22, 229, 230, 10, 12],⟨areaIndex (3,7,8),true,(12373/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[1, 11, 222, 225, 2, 232, 15],⟨areaIndex (1,5,7),true,(533/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[187, 14, 18, 226, 7, 221],⟨areaIndex (3,4,7),true,(110923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 213, 2, 218, 234, 1],⟨areaIndex (1,5,8),true,(201177/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(201177/1000000)⟩, ⟨areaIndex (3,4,7),true,(110923/1000000)⟩, ⟨areaIndex (1,5,7),true,(533/1250)⟩,
   ⟨areaIndex (3,7,8),true,(12373/100000)⟩, ⟨areaIndex (2,3,4),false,(598103/1000000)⟩, ⟨areaIndex (1,2,5),true,(182487/500000)⟩,
   ⟨areaIndex (3,8,9),true,(319629/1000000)⟩, ⟨areaIndex (3,5,7),false,(2691/5000)⟩, ⟨areaIndex (2,4,5),true,(401897/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(74229/250000)⟩, ⟨areaIndex (2,4,8),true,(17231/125000)⟩, ⟨areaIndex (5,7,9),true,(146021/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[7, 214, 3, 219, 229, 20],⟨areaIndex (2,5,8),true,(171051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[8, 215, 4, 220, 219, 12],⟨areaIndex (5,8,9),true,(72577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[194, 13, 15, 18, 21, 7, 238],⟨areaIndex (1,2,7),true,(179013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[195, 1, 9, 222, 192, 230],⟨areaIndex (2,3,8),false,(621593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[196, 2, 10, 223, 196],⟨areaIndex (3,8,9),false,(548983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 216, 18, 8, 234, 4, 20],⟨areaIndex (2,5,7),true,(252091/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 240, 234],⟨areaIndex (1,2,3),true,(365013/1000000)⟩⟩, .regular ⟨.polynomial 25,[240, 7, 222],⟨areaIndex (1,4,5),true,(387177/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[236, 233, 9],⟨areaIndex (2,3,4),true,(296923/1000000)⟩⟩, .regular ⟨.polynomial 16,[228, 12, 223],⟨areaIndex (3,5,7),true,(30973/100000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 237, 246, 239, 220],⟨areaIndex (2,5,9),true,(73891/500000)⟩⟩, .regular ⟨.polynomial 18,[2, 1, 239, 234, 200],⟨areaIndex (3,4,7),true,(110931/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(110931/1000000)⟩, ⟨areaIndex (2,5,9),true,(73891/500000)⟩, ⟨areaIndex (3,5,7),true,(30973/100000)⟩,
   ⟨areaIndex (2,3,4),true,(296923/1000000)⟩, ⟨areaIndex (1,4,5),true,(387177/1000000)⟩, ⟨areaIndex (1,2,3),true,(365013/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(252091/1000000)⟩, ⟨areaIndex (3,8,9),false,(548983/1000000)⟩, ⟨areaIndex (2,3,8),false,(621593/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(179013/1000000)⟩, ⟨areaIndex (5,8,9),true,(72577/500000)⟩, ⟨areaIndex (2,5,8),true,(171051/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 3,[240, 230, 239, 2, 201],⟨areaIndex (3,7,9),true,(51459/500000)⟩⟩, .regular ⟨.polynomial 21,[242, 227, 7, 232, 20],⟨areaIndex (2,5,8),true,(171057/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[228, 241, 225, 243, 12, 242, 10],⟨areaIndex (5,7,9),true,(146023/1000000)⟩⟩, .regular ⟨.polynomial 22,[8, 230, 244, 248, 20, 236, 224],⟨areaIndex (2,4,8),true,(68931/500000)⟩⟩,
   .regular ⟨.polynomial 20,[244, 241, 4],⟨areaIndex (2,3,4),true,(296931/1000000)⟩⟩, .regular ⟨.polynomial 23,[1, 3, 232],⟨areaIndex (2,4,5),true,(401919/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[210, 5, 3],⟨areaIndex (3,5,7),false,(134549/250000)⟩⟩, .regular ⟨.polynomial 10,[22, 6, 230],⟨areaIndex (3,8,9),true,(9989/31250)⟩⟩,
   .regular ⟨.polynomial 12,[13],⟨areaIndex (1,2,5),true,(365013/1000000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,4),false,(598081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[229, 237, 22, 255, 256, 10, 12],⟨areaIndex (3,7,8),true,(123737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[1, 11, 248, 251, 2, 258, 15],⟨areaIndex (1,5,7),true,(6663/15625)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(6663/15625)⟩, ⟨areaIndex (3,7,8),true,(123737/1000000)⟩, ⟨areaIndex (2,3,4),false,(598081/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(365013/1000000)⟩, ⟨areaIndex (3,8,9),true,(9989/31250)⟩, ⟨areaIndex (3,5,7),false,(134549/250000)⟩,
   ⟨areaIndex (2,4,5),true,(401919/1000000)⟩, ⟨areaIndex (2,3,4),true,(296931/1000000)⟩, ⟨areaIndex (2,4,8),true,(68931/500000)⟩,
   ⟨areaIndex (5,7,9),true,(146023/1000000)⟩, ⟨areaIndex (2,5,8),true,(171057/1000000)⟩, ⟨areaIndex (3,7,9),true,(51459/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[213, 14, 18, 252, 7, 247],⟨areaIndex (3,4,7),true,(55467/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 239, 2, 244, 260, 1],⟨areaIndex (1,5,8),true,(6287/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[7, 240, 3, 245, 255, 20],⟨areaIndex (2,5,8),true,(85529/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[8, 241, 4, 246, 245, 12],⟨areaIndex (5,8,9),true,(29031/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[220, 13, 15, 18, 21, 7, 264],⟨areaIndex (1,2,7),true,(179027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[221, 1, 9, 248, 221],⟨areaIndex (3,8,9),false,(274491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 241, 17, 7, 259, 3, 19],⟨areaIndex (2,5,7),true,(252103/1000000)⟩⟩, .regular ⟨.polynomial 14,[2, 265, 259],⟨areaIndex (1,2,3),true,(365027/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[265, 6, 247],⟨areaIndex (1,4,5),true,(24199/62500)⟩⟩, .regular ⟨.polynomial 15,[261, 258, 8],⟨areaIndex (2,3,4),true,(148467/500000)⟩⟩,
   .regular ⟨.polynomial 16,[253, 11, 248],⟨areaIndex (3,5,7),true,(309737/1000000)⟩⟩, .regular ⟨.polynomial 18,[1, 0, 263, 258, 224],⟨areaIndex (3,4,7),true,(110937/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(110937/1000000)⟩, ⟨areaIndex (3,5,7),true,(309737/1000000)⟩, ⟨areaIndex (2,3,4),true,(148467/500000)⟩,
   ⟨areaIndex (1,4,5),true,(24199/62500)⟩, ⟨areaIndex (1,2,3),true,(365027/1000000)⟩, ⟨areaIndex (2,5,7),true,(252103/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(274491/500000)⟩, ⟨areaIndex (1,2,7),true,(179027/1000000)⟩, ⟨areaIndex (5,8,9),true,(29031/200000)⟩,
   ⟨areaIndex (2,5,8),true,(85529/500000)⟩, ⟨areaIndex (1,5,8),true,(6287/31250)⟩, ⟨areaIndex (3,4,7),true,(55467/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 3,[264, 254, 263, 1, 225],⟨areaIndex (3,7,9),true,(102919/1000000)⟩⟩, .regular ⟨.polynomial 21,[266, 251, 6, 256, 18],⟨areaIndex (2,5,8),true,(8553/50000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 253, 267, 271, 17, 259, 247],⟨areaIndex (2,4,8),true,(137867/1000000)⟩⟩, .regular ⟨.polynomial 26,[7, 24, 274, 263, 18, 2, 228],⟨areaIndex (1,7,9),true,(1099/6250)⟩⟩,
   .regular ⟨.polynomial 20,[268, 265, 4],⟨areaIndex (2,3,4),true,(296937/1000000)⟩⟩, .regular ⟨.polynomial 23,[2, 3, 256],⟨areaIndex (2,4,5),true,(401927/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[234, 5, 27],⟨areaIndex (3,5,7),false,(107639/200000)⟩⟩, .regular ⟨.polynomial 10,[20, 6, 254],⟨areaIndex (3,8,9),true,(39957/125000)⟩⟩,
   .regular ⟨.polynomial 12,[12],⟨areaIndex (1,2,5),true,(365027/1000000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(703063/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (2,3,4),false,(598073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[257, 275, 281, 18, 280, 8, 268],⟨areaIndex (4,7,8),true,(24753/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(24753/250000)⟩, ⟨areaIndex (2,3,4),false,(598073/1000000)⟩, ⟨areaIndex (2,4,5),false,(703063/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(365027/1000000)⟩, ⟨areaIndex (3,8,9),true,(39957/125000)⟩, ⟨areaIndex (3,5,7),false,(107639/200000)⟩,
   ⟨areaIndex (2,4,5),true,(401927/1000000)⟩, ⟨areaIndex (2,3,4),true,(296937/1000000)⟩, ⟨areaIndex (1,7,9),true,(1099/6250)⟩,
   ⟨areaIndex (2,4,8),true,(137867/1000000)⟩, ⟨areaIndex (2,5,8),true,(8553/50000)⟩, ⟨areaIndex (3,7,9),true,(102919/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[255, 263, 22, 281, 282, 12, 13],⟨areaIndex (3,7,8),true,(123739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[2, 13, 274, 277, 4, 284, 16],⟨areaIndex (1,5,7),true,(426443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[239, 15, 19, 278, 4, 241],⟨areaIndex (4,5,7),false,(487293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[8, 265, 2, 270, 286, 1],⟨areaIndex (1,5,8),true,(201187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,5, true⟩,[1, 266, 4, 267, 275, 9],⟨areaIndex (3,5,8),false,(308377/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(308377/1000000)⟩, ⟨areaIndex (1,5,8),true,(201187/1000000)⟩, ⟨areaIndex (4,5,7),false,(487293/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(426443/1000000)⟩, ⟨areaIndex (3,7,8),true,(123739/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(365027/1000000)⟩, ⟨areaIndex (1,4,5),true,(24199/62500)⟩, ⟨areaIndex (1,5,8),true,(201187/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(1099/6250)⟩, ⟨areaIndex (2,3,4),true,(296937/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),false,(308377/1000000)⟩, ⟨areaIndex (3,8,9),true,(39957/125000)⟩]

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
  have hb10 := replay_sound hs hx hr hb9 steps9_checked
  have hb11 := replay_sound hs hx hr hb10 steps10_checked
  have hb12 := replay_sound hs hx hr hb11 steps11_checked
  have hb13 := replay_sound hs hx hr hb12 steps12_checked
  have hb14 := replay_sound hs hx hr hb13 steps13_checked
  have hb15 := replay_sound hs hx hr hb14 steps14_checked
  have hb16 := replay_sound hs hx hr hb15 steps15_checked
  have hb17 := replay_sound hs hx hr hb16 steps16_checked
  have hb18 := replay_sound hs hx hr hb17 steps17_checked
  have hb19 := replay_sound hs hx hr hb18 steps18_checked
  have hb20 := replay_sound hs hx hr hb19 steps19_checked
  have hb21 := replay_sound hs hx hr hb20 steps20_checked
  have hb22 := replay_sound hs hx hr hb21 steps21_checked
  have hsub : exported.all (state21.contains) = true := by decide +kernel
  intro e he
  exact hb22 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmmpppStage1
