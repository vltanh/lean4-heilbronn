module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmpmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmpmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(153/500)), ((21139/200000),(72207/125000)), ((25601/62500),(881577/1000000)), ((83193/200000),(907/1000)), ((334783/1000000),(382049/500000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((13843/31250),(907/1000)), ((344021/1000000),(199241/250000)), ((30863/250000),(34089/62500)), ((29481/62500),(869829/1000000)), ((71/100),(1)), ((119863/1000000),(294353/500000))]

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
   Bracket.fact (0,4,8) true, Bracket.fact (2,4,7) false, Bracket.fact (4,7,9) true,
   Bracket.fact (1,3,7) true, Bracket.fact (0,3,8) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true,
   Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(317219318049/500000000000)⟩, ⟨areaIndex (2,3,5),false,(60119107/62500000)⟩, ⟨areaIndex (2,3,4),false,(658257531/1000000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(336255460713/500000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(390503542067/500000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(1132149497/7812500000)⟩, ⟨areaIndex (0,2,4),true,(193358551/500000000)⟩,
   ⟨areaIndex (0,2,3),true,(7535972401/31250000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (317219318049/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (60119107/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (658257531/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (336255460713/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (390503542067/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (1132149497/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (193358551/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (7535972401/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 4 2 5 7 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 4 0 3 7 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 3 5 0 2 4 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .affine (0,3,5,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,3,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,3,7,8)

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,5,7,8)

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (2,3,4,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,5,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def terms16 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation18 : Relation := .fan (0,3,8) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (2,4,9) 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .fan (2,5,7) 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,3,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,3,8) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def terms26 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   clause16_holds S hs,
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   clause26_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 28, 14],⟨areaIndex (0,5,7),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 24, 14],⟨areaIndex (0,3,8),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[35, 16, 30, 24, 7],⟨areaIndex (2,3,7),true,(98813/1000000)⟩⟩, .regular ⟨.polynomial 3,[32, 15, 31, 16, 1],⟨areaIndex (3,5,7),true,(105441/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[36, 13, 28, 24, 4],⟨areaIndex (0,4,7),true,(6099/62500)⟩⟩, .regular ⟨.polynomial 5,[37, 13, 30, 24, 8],⟨areaIndex (2,4,8),true,(38017/250000)⟩⟩,
   .regular ⟨.polynomial 6,[35, 13, 29, 2, 5],⟨areaIndex (3,5,8),true,(26777/250000)⟩⟩, .regular ⟨.polynomial 7,[25, 32, 14, 39, 24, 2, 11],⟨areaIndex (2,7,8),true,(21111/200000)⟩⟩,
   .regular ⟨.polynomial 8,[36, 2, 20, 40, 35, 28, 10],⟨areaIndex (0,7,8),true,(57769/500000)⟩⟩, .regular ⟨.polynomial 9,[41, 5, 29, 38, 40, 25, 10],⟨areaIndex (0,4,7),true,(123499/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 38, 6],⟨areaIndex (0,5,7),false,(21303/31250)⟩⟩, .regular ⟨.polynomial 11,[16, 34, 4],⟨areaIndex (0,3,8),false,(680029/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(680029/1000000)⟩, ⟨areaIndex (0,5,7),false,(21303/31250)⟩, ⟨areaIndex (0,4,7),true,(123499/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(57769/500000)⟩, ⟨areaIndex (2,7,8),true,(21111/200000)⟩, ⟨areaIndex (3,5,8),true,(26777/250000)⟩,
   ⟨areaIndex (2,4,8),true,(38017/250000)⟩, ⟨areaIndex (0,4,7),true,(6099/62500)⟩, ⟨areaIndex (3,5,7),true,(105441/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(98813/1000000)⟩, ⟨areaIndex (0,3,8),false,(694137/1000000)⟩, ⟨areaIndex (0,5,7),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[40, 3, 24],⟨areaIndex (0,3,8),true,(150769/500000)⟩⟩, .regular ⟨.polynomial 13,[36, 4, 20],⟨areaIndex (0,5,7),true,(150769/500000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 34, 29],⟨areaIndex (2,3,4),true,(284813/1000000)⟩⟩, .regular ⟨.polynomial 15,[32, 7, 22],⟨areaIndex (2,5,7),true,(58311/200000)⟩⟩,
   .regular ⟨.polynomial 16,[42],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 17,[33],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[24, 33, 8, 46, 48, 39, 37],⟨areaIndex (2,7,9),true,(28787/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[24, 15, 5, 47, 52, 41],⟨areaIndex (2,3,7),true,(102221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[25, 16, 6, 48, 3, 2],⟨areaIndex (2,5,7),false,(334539/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[26, 14, 44, 8, 54, 4],⟨areaIndex (0,2,8),true,(121067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[10, 34, 13, 50, 51, 15],⟨areaIndex (3,5,7),true,(54779/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[27, 33, 46, 48, 56, 8, 45],⟨areaIndex (2,3,8),true,(77453/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(77453/250000)⟩, ⟨areaIndex (3,5,7),true,(54779/500000)⟩, ⟨areaIndex (0,2,8),true,(121067/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(334539/500000)⟩, ⟨areaIndex (2,3,7),true,(102221/1000000)⟩, ⟨areaIndex (2,7,9),true,(28787/250000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(58311/200000)⟩,
   ⟨areaIndex (2,3,4),true,(284813/1000000)⟩, ⟨areaIndex (0,5,7),true,(150769/500000)⟩, ⟨areaIndex (0,3,8),true,(150769/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[28, 34, 47, 49, 55, 44, 8],⟨areaIndex (2,7,8),true,(31909/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,5, false⟩,[14, 32, 16, 48, 54, 2],⟨areaIndex (3,5,8),true,(13703/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[28, 41, 46, 6, 9, 55, 52],⟨areaIndex (0,5,7),true,(10551/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[29, 42, 47, 7, 5, 14, 52],⟨areaIndex (0,7,8),true,(31607/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[10, 2, 45, 4, 61, 33],⟨areaIndex (0,3,8),false,(20449/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[8, 36, 4, 46, 51, 6],⟨areaIndex (3,5,8),true,(27923/250000)⟩⟩,
   .regular ⟨.polynomial 0,[35, 58, 7],⟨areaIndex (0,5,7),false,(677579/1000000)⟩⟩, .regular ⟨.polynomial 18,[59, 3, 43],⟨areaIndex (0,3,8),true,(78107/250000)⟩⟩,
   .regular ⟨.polynomial 19,[52, 13, 41],⟨areaIndex (2,4,9),true,(75287/250000)⟩⟩, .regular ⟨.polynomial 20,[50, 8, 40],⟨areaIndex (2,5,7),true,(78409/250000)⟩⟩,
   .regular ⟨.polynomial 2,[67, 11, 62, 56, 39],⟨areaIndex (2,3,7),true,(103349/1000000)⟩⟩, .regular ⟨.polynomial 3,[64, 47, 63, 5, 6],⟨areaIndex (3,5,7),true,(57253/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(57253/500000)⟩, ⟨areaIndex (2,3,7),true,(103349/1000000)⟩, ⟨areaIndex (2,5,7),true,(78409/250000)⟩,
   ⟨areaIndex (2,4,9),true,(75287/250000)⟩, ⟨areaIndex (0,3,8),true,(78107/250000)⟩, ⟨areaIndex (0,5,7),false,(677579/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(27923/250000)⟩, ⟨areaIndex (0,3,8),false,(20449/31250)⟩, ⟨areaIndex (0,7,8),true,(31607/250000)⟩,
   ⟨areaIndex (0,5,7),true,(10551/31250)⟩, ⟨areaIndex (3,5,8),true,(13703/125000)⟩, ⟨areaIndex (2,7,8),true,(31909/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 21,[19, 6, 65, 53, 18],⟨areaIndex (0,5,8),true,(105517/1000000)⟩⟩, .regular ⟨.polynomial 6,[66, 44, 0, 1, 6],⟨areaIndex (3,5,8),true,(22617/200000)⟩⟩,
   .regular ⟨.polynomial 9,[70, 2, 58, 67, 69, 54, 20],⟨areaIndex (0,4,7),true,(3371/25000)⟩⟩, .regular ⟨.polynomial 10,[44, 67, 3],⟨areaIndex (0,5,7),false,(672631/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[65, 3, 50],⟨areaIndex (0,4,5),true,(291517/1000000)⟩⟩, .regular ⟨.polynomial 23,[6, 16, 53],⟨areaIndex (2,3,8),true,(64797/200000)⟩⟩,
   .regular ⟨.polynomial 16,[1],⟨areaIndex (0,2,5),true,(291517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[49, 58, 4, 71, 73, 64, 10],⟨areaIndex (2,7,9),true,(23557/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[49, 8, 17, 72, 77, 66],⟨areaIndex (2,3,7),true,(20941/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[50, 9, 18, 73, 2, 27],⟨areaIndex (2,5,7),false,(131047/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[51, 8, 9, 14, 79, 3],⟨areaIndex (0,2,8),true,(16549/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[18, 59, 19, 75, 76, 9],⟨areaIndex (3,5,7),true,(7169/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(7169/62500)⟩, ⟨areaIndex (0,2,8),true,(16549/125000)⟩, ⟨areaIndex (2,5,7),false,(131047/200000)⟩,
   ⟨areaIndex (2,3,7),true,(20941/200000)⟩, ⟨areaIndex (2,7,9),true,(23557/200000)⟩, ⟨areaIndex (0,2,5),true,(291517/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(64797/200000)⟩, ⟨areaIndex (0,4,5),true,(291517/1000000)⟩, ⟨areaIndex (0,5,7),false,(672631/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(3371/25000)⟩, ⟨areaIndex (3,5,8),true,(22617/200000)⟩, ⟨areaIndex (0,5,8),true,(105517/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[52, 58, 11, 73, 79, 68, 14],⟨areaIndex (2,7,8),true,(13069/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,5, false⟩,[9, 56, 21, 12, 78, 1],⟨areaIndex (3,5,8),true,(28487/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[52, 65, 70, 5, 7, 79, 9],⟨areaIndex (0,5,7),true,(17419/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[53, 66, 71, 6, 4, 19, 76],⟨areaIndex (0,7,8),true,(64783/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[34, 2, 69, 10, 85, 57],⟨areaIndex (0,3,8),false,(649023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[7, 60, 4, 70, 75, 5],⟨areaIndex (3,5,8),true,(57391/500000)⟩⟩,
   .regular ⟨.polynomial 18,[82, 2, 66],⟨areaIndex (0,3,8),true,(157783/500000)⟩⟩, .regular ⟨.polynomial 19,[75, 11, 64],⟨areaIndex (2,4,9),true,(60757/200000)⟩⟩,
   .regular ⟨.polynomial 20,[73, 7, 63],⟨areaIndex (2,5,7),true,(31669/100000)⟩⟩, .regular ⟨.polynomial 2,[90, 9, 85, 79, 62],⟨areaIndex (2,3,7),true,(104759/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[87, 70, 86, 4, 5],⟨areaIndex (3,5,7),true,(28973/250000)⟩⟩, .regular ⟨.polynomial 21,[16, 5, 88, 76, 41],⟨areaIndex (0,5,8),true,(108051/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(108051/1000000)⟩, ⟨areaIndex (3,5,7),true,(28973/250000)⟩, ⟨areaIndex (2,3,7),true,(104759/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(31669/100000)⟩, ⟨areaIndex (2,4,9),true,(60757/200000)⟩, ⟨areaIndex (0,3,8),true,(157783/500000)⟩,
   ⟨areaIndex (3,5,8),true,(57391/500000)⟩, ⟨areaIndex (0,3,8),false,(649023/1000000)⟩, ⟨areaIndex (0,7,8),true,(64783/500000)⟩,
   ⟨areaIndex (0,5,7),true,(17419/50000)⟩, ⟨areaIndex (3,5,8),true,(28487/250000)⟩, ⟨areaIndex (2,7,8),true,(13069/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 24,[82, 67, 77, 1, 14],⟨areaIndex (3,5,8),true,(114951/1000000)⟩⟩, .regular ⟨.polynomial 9,[93, 2, 81, 90, 92, 77, 43],⟨areaIndex (0,4,7),true,(135431/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[87, 2, 72],⟨areaIndex (0,4,5),true,(294051/1000000)⟩⟩, .regular ⟨.polynomial 23,[5, 14, 75],⟨areaIndex (2,3,8),true,(328449/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[1],⟨areaIndex (0,2,5),true,(294051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[71, 80, 3, 93, 95, 86, 9],⟨areaIndex (2,7,9),true,(118099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[71, 7, 15, 94, 99, 88],⟨areaIndex (2,3,7),true,(21017/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[72, 8, 16, 95, 2, 49],⟨areaIndex (2,5,7),false,(326507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[73, 7, 8, 13, 101, 3],⟨areaIndex (0,2,8),true,(67517/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[16, 81, 17, 97, 98, 8],⟨areaIndex (3,5,7),true,(28979/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[74, 80, 10, 95, 101, 90, 13],⟨areaIndex (2,7,8),true,(16389/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[73, 86, 91, 4, 6, 100, 8],⟨areaIndex (0,5,7),true,(87639/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(87639/250000)⟩, ⟨areaIndex (2,7,8),true,(16389/125000)⟩, ⟨areaIndex (3,5,7),true,(28979/250000)⟩,
   ⟨areaIndex (0,2,8),true,(67517/500000)⟩, ⟨areaIndex (2,5,7),false,(326507/500000)⟩, ⟨areaIndex (2,3,7),true,(21017/200000)⟩,
   ⟨areaIndex (2,7,9),true,(118099/1000000)⟩, ⟨areaIndex (0,2,5),true,(294051/1000000)⟩, ⟨areaIndex (2,3,8),true,(328449/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(294051/1000000)⟩, ⟨areaIndex (0,4,7),true,(135431/1000000)⟩, ⟨areaIndex (3,5,8),true,(114951/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[74, 87, 92, 5, 3, 17, 97],⟨areaIndex (0,7,8),true,(130383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[55, 12, 90, 9, 106, 78],⟨areaIndex (0,3,8),false,(647783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[6, 81, 3, 91, 96, 4],⟨areaIndex (3,5,8),true,(23069/200000)⟩⟩, .regular ⟨.polynomial 18,[103, 2, 87],⟨areaIndex (0,3,8),true,(316383/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[96, 10, 85],⟨areaIndex (2,4,9),true,(304099/1000000)⟩⟩, .regular ⟨.polynomial 20,[94, 6, 84],⟨areaIndex (2,5,7),true,(39639/125000)⟩⟩,
   .regular ⟨.polynomial 2,[111, 8, 106, 100, 83],⟨areaIndex (2,3,7),true,(105091/1000000)⟩⟩, .regular ⟨.polynomial 3,[108, 91, 107, 4, 5],⟨areaIndex (3,5,7),true,(58097/500000)⟩⟩,
   .regular ⟨.polynomial 21,[15, 5, 109, 97, 62],⟨areaIndex (0,5,8),true,(54277/500000)⟩⟩, .regular ⟨.polynomial 24,[103, 88, 98, 1, 13],⟨areaIndex (3,5,8),true,(23077/200000)⟩⟩,
   .regular ⟨.polynomial 9,[114, 2, 102, 111, 113, 98, 64],⟨areaIndex (0,4,7),true,(3389/25000)⟩⟩, .regular ⟨.polynomial 22,[108, 2, 93],⟨areaIndex (0,4,5),true,(147277/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(147277/500000)⟩, ⟨areaIndex (0,4,7),true,(3389/25000)⟩, ⟨areaIndex (3,5,8),true,(23077/200000)⟩,
   ⟨areaIndex (0,5,8),true,(54277/500000)⟩, ⟨areaIndex (3,5,7),true,(58097/500000)⟩, ⟨areaIndex (2,3,7),true,(105091/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(39639/125000)⟩, ⟨areaIndex (2,4,9),true,(304099/1000000)⟩, ⟨areaIndex (0,3,8),true,(316383/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(23069/200000)⟩, ⟨areaIndex (0,3,8),false,(647783/1000000)⟩, ⟨areaIndex (0,7,8),true,(130383/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 23,[5, 13, 96],⟨areaIndex (2,3,8),true,(329203/1000000)⟩⟩, .regular ⟨.polynomial 16,[1],⟨areaIndex (0,2,5),true,(147277/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[92, 101, 3, 114, 116, 107, 9],⟨areaIndex (2,7,9),true,(118137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[92, 7, 15, 115, 120, 109],⟨areaIndex (2,3,7),true,(6573/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[93, 8, 16, 116, 2, 70],⟨areaIndex (2,5,7),false,(130507/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[94, 7, 8, 13, 122, 3],⟨areaIndex (0,2,8),true,(67813/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[16, 102, 17, 118, 119, 8],⟨areaIndex (3,5,7),true,(581/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[95, 101, 10, 116, 122, 111, 13],⟨areaIndex (2,7,8),true,(131171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[94, 107, 112, 4, 6, 121, 8],⟨areaIndex (0,5,7),true,(87747/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[95, 108, 113, 5, 3, 17, 118],⟨areaIndex (0,7,8),true,(65291/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[76, 12, 111, 9, 127, 99],⟨areaIndex (0,3,8),false,(323623/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[6, 102, 3, 112, 117, 4],⟨areaIndex (3,5,8),true,(11547/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(11547/100000)⟩, ⟨areaIndex (0,3,8),false,(323623/500000)⟩, ⟨areaIndex (0,7,8),true,(65291/500000)⟩,
   ⟨areaIndex (0,5,7),true,(87747/250000)⟩, ⟨areaIndex (2,7,8),true,(131171/1000000)⟩, ⟨areaIndex (3,5,7),true,(581/5000)⟩,
   ⟨areaIndex (0,2,8),true,(67813/500000)⟩, ⟨areaIndex (2,5,7),false,(130507/200000)⟩, ⟨areaIndex (2,3,7),true,(6573/62500)⟩,
   ⟨areaIndex (2,7,9),true,(118137/1000000)⟩, ⟨areaIndex (0,2,5),true,(147277/500000)⟩, ⟨areaIndex (2,3,8),true,(329203/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 18,[124, 2, 108],⟨areaIndex (0,3,8),true,(158291/500000)⟩⟩, .regular ⟨.polynomial 19,[117, 10, 106],⟨areaIndex (2,4,9),true,(304137/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[115, 6, 105],⟨areaIndex (2,5,7),true,(317171/1000000)⟩⟩, .regular ⟨.polynomial 2,[132, 8, 127, 121, 104],⟨areaIndex (2,3,7),true,(105169/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[129, 112, 128, 4, 5],⟨areaIndex (3,5,7),true,(116309/1000000)⟩⟩, .regular ⟨.polynomial 21,[15, 5, 130, 118, 83],⟨areaIndex (0,5,8),true,(108659/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[124, 109, 119, 1, 13],⟨areaIndex (3,5,8),true,(57743/500000)⟩⟩, .regular ⟨.polynomial 9,[135, 2, 123, 132, 134, 119, 85],⟨areaIndex (0,4,7),true,(135609/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[129, 2, 114],⟨areaIndex (0,4,5),true,(294659/1000000)⟩⟩, .regular ⟨.polynomial 23,[5, 13, 117],⟨areaIndex (2,3,8),true,(16467/50000)⟩⟩,
   .regular ⟨.polynomial 16,[1],⟨areaIndex (0,2,5),true,(294659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[113, 122, 3, 135, 137, 128, 9],⟨areaIndex (2,7,9),true,(118141/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(118141/1000000)⟩, ⟨areaIndex (0,2,5),true,(294659/1000000)⟩, ⟨areaIndex (2,3,8),true,(16467/50000)⟩,
   ⟨areaIndex (0,4,5),true,(294659/1000000)⟩, ⟨areaIndex (0,4,7),true,(135609/1000000)⟩, ⟨areaIndex (3,5,8),true,(57743/500000)⟩,
   ⟨areaIndex (0,5,8),true,(108659/1000000)⟩, ⟨areaIndex (3,5,7),true,(116309/1000000)⟩, ⟨areaIndex (2,3,7),true,(105169/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(317171/1000000)⟩, ⟨areaIndex (2,4,9),true,(304137/1000000)⟩, ⟨areaIndex (0,3,8),true,(158291/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[113, 7, 15, 136, 141, 130],⟨areaIndex (2,3,7),true,(105199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[114, 8, 16, 137, 2, 91],⟨areaIndex (2,5,7),false,(163091/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[115, 7, 8, 13, 143, 3],⟨areaIndex (0,2,8),true,(135759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[16, 123, 17, 139, 140, 8],⟨areaIndex (3,5,7),true,(116311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[116, 122, 10, 137, 143, 132, 13],⟨areaIndex (2,7,8),true,(131179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[115, 128, 133, 4, 6, 142, 8],⟨areaIndex (0,5,7),true,(175539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[116, 129, 134, 5, 3, 17, 139],⟨areaIndex (0,7,8),true,(130629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[97, 12, 132, 9, 148, 120],⟨areaIndex (0,3,8),false,(647121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[6, 123, 3, 133, 138, 4],⟨areaIndex (3,5,8),true,(28879/250000)⟩⟩, .regular ⟨.polynomial 18,[145, 2, 129],⟨areaIndex (0,3,8),true,(316629/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[138, 10, 127],⟨areaIndex (2,4,9),true,(304141/1000000)⟩⟩, .regular ⟨.polynomial 20,[136, 6, 126],⟨areaIndex (2,5,7),true,(317179/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(317179/1000000)⟩, ⟨areaIndex (2,4,9),true,(304141/1000000)⟩, ⟨areaIndex (0,3,8),true,(316629/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(28879/250000)⟩, ⟨areaIndex (0,3,8),false,(647121/1000000)⟩, ⟨areaIndex (0,7,8),true,(130629/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(175539/500000)⟩, ⟨areaIndex (2,7,8),true,(131179/1000000)⟩, ⟨areaIndex (3,5,7),true,(116311/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(135759/1000000)⟩, ⟨areaIndex (2,5,7),false,(163091/250000)⟩, ⟨areaIndex (2,3,7),true,(105199/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 2,[153, 8, 148, 142, 125],⟨areaIndex (2,3,7),true,(263/2500)⟩⟩, .regular ⟨.polynomial 3,[150, 133, 149, 4, 5],⟨areaIndex (3,5,7),true,(58169/500000)⟩⟩,
   .regular ⟨.polynomial 21,[15, 5, 151, 139, 104],⟨areaIndex (0,5,8),true,(108687/1000000)⟩⟩, .regular ⟨.polynomial 24,[145, 130, 140, 1, 13],⟨areaIndex (3,5,8),true,(361/3125)⟩⟩,
   .regular ⟨.polynomial 9,[156, 2, 144, 153, 155, 140, 106],⟨areaIndex (0,4,7),true,(135621/1000000)⟩⟩, .regular ⟨.polynomial 22,[150, 2, 135],⟨areaIndex (0,4,5),true,(294687/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 13, 138],⟨areaIndex (2,3,8),true,(329379/1000000)⟩⟩, .regular ⟨.polynomial 16,[1],⟨areaIndex (0,2,5),true,(294687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[134, 143, 3, 156, 158, 149, 9],⟨areaIndex (2,7,9),true,(59071/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[134, 7, 15, 157, 162, 151],⟨areaIndex (2,3,7),true,(105207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[135, 8, 16, 158, 2, 112],⟨areaIndex (2,5,7),false,(652321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[136, 7, 8, 13, 164, 3],⟨areaIndex (0,2,8),true,(8487/62500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(8487/62500)⟩, ⟨areaIndex (2,5,7),false,(652321/1000000)⟩, ⟨areaIndex (2,3,7),true,(105207/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(59071/500000)⟩, ⟨areaIndex (0,2,5),true,(294687/1000000)⟩, ⟨areaIndex (2,3,8),true,(329379/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(294687/1000000)⟩, ⟨areaIndex (0,4,7),true,(135621/1000000)⟩, ⟨areaIndex (3,5,8),true,(361/3125)⟩,
   ⟨areaIndex (0,5,8),true,(108687/1000000)⟩, ⟨areaIndex (3,5,7),true,(58169/500000)⟩, ⟨areaIndex (2,3,7),true,(263/2500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[136, 142, 9, 157, 163, 152, 12],⟨areaIndex (2,7,8),true,(6559/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[135, 148, 153, 3, 5, 162, 7],⟨areaIndex (0,5,7),true,(175551/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[136, 149, 154, 4, 2, 16, 159],⟨areaIndex (0,7,8),true,(1633/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[117, 11, 152, 8, 168, 140],⟨areaIndex (0,3,8),false,(647079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 143, 3, 153, 158, 14],⟨areaIndex (3,5,8),true,(14441/125000)⟩⟩, .regular ⟨.polynomial 18,[165, 2, 149],⟨areaIndex (0,3,8),true,(1979/6250)⟩⟩,
   .regular ⟨.polynomial 25,[8, 5, 150],⟨areaIndex (2,3,8),true,(329387/1000000)⟩⟩, .regular ⟨.polynomial 19,[159, 10, 148],⟨areaIndex (2,4,9),true,(152071/500000)⟩⟩,
   .regular ⟨.polynomial 3,[169, 152, 168, 3, 4],⟨areaIndex (3,5,7),true,(116347/1000000)⟩⟩, .regular ⟨.polynomial 21,[13, 4, 170, 158, 123],⟨areaIndex (0,5,8),true,(21739/200000)⟩⟩,
   .regular ⟨.polynomial 24,[164, 149, 159, 1, 11],⟨areaIndex (3,5,8),true,(115529/1000000)⟩⟩, .regular ⟨.polynomial 22,[168, 1, 153],⟨areaIndex (0,4,5),true,(58939/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(58939/200000)⟩, ⟨areaIndex (3,5,8),true,(115529/1000000)⟩, ⟨areaIndex (0,5,8),true,(21739/200000)⟩,
   ⟨areaIndex (3,5,7),true,(116347/1000000)⟩, ⟨areaIndex (2,4,9),true,(152071/500000)⟩, ⟨areaIndex (2,3,8),true,(329387/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(1979/6250)⟩, ⟨areaIndex (3,5,8),true,(14441/125000)⟩, ⟨areaIndex (0,3,8),false,(647079/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(1633/12500)⟩, ⟨areaIndex (0,5,7),true,(175551/500000)⟩, ⟨areaIndex (2,7,8),true,(6559/50000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 26,[4],⟨areaIndex (2,4,5),false,(347929/500000)⟩⟩, .regular ⟨.polynomial 16,[1],⟨areaIndex (0,2,5),true,(58939/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[151, 5, 12, 174, 179, 168],⟨areaIndex (2,3,7),true,(105209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[152, 6, 13, 175, 1, 129],⟨areaIndex (2,5,7),false,(163077/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[153, 5, 6, 10, 181, 2],⟨areaIndex (0,2,8),true,(135801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[151, 164, 169, 2, 3, 178, 5],⟨areaIndex (0,5,7),true,(351109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[152, 165, 170, 3, 1, 12, 175],⟨areaIndex (0,7,8),true,(130643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[133, 8, 168, 12, 184, 156],⟨areaIndex (0,3,8),false,(161767/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 159, 19, 169, 174, 11],⟨areaIndex (3,5,8),true,(115531/1000000)⟩⟩, .regular ⟨.polynomial 18,[181, 2, 165],⟨areaIndex (0,3,8),true,(316643/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[183, 166, 182, 1, 2],⟨areaIndex (3,5,7),true,(2327/20000)⟩⟩, .regular ⟨.polynomial 21,[9, 2, 184, 172, 137],⟨areaIndex (0,5,8),true,(108697/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(108697/1000000)⟩, ⟨areaIndex (3,5,7),true,(2327/20000)⟩, ⟨areaIndex (0,3,8),true,(316643/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(115531/1000000)⟩, ⟨areaIndex (0,3,8),false,(161767/250000)⟩, ⟨areaIndex (0,7,8),true,(130643/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(351109/1000000)⟩, ⟨areaIndex (0,2,8),true,(135801/1000000)⟩, ⟨areaIndex (2,5,7),false,(163077/250000)⟩,
   ⟨areaIndex (2,3,7),true,(105209/1000000)⟩, ⟨areaIndex (0,2,5),true,(58939/200000)⟩, ⟨areaIndex (2,4,5),false,(347929/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 24,[178, 163, 173, 1, 8],⟨areaIndex (3,5,8),true,(28883/250000)⟩⟩, .regular ⟨.polynomial 22,[182, 1, 167],⟨areaIndex (0,4,5),true,(294697/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[0],⟨areaIndex (0,2,5),true,(294697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[164, 4, 9, 187, 192, 181],⟨areaIndex (2,3,7),true,(10521/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[165, 5, 10, 188, 1, 142],⟨areaIndex (2,5,7),false,(652303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[166, 4, 5, 7, 194, 2],⟨areaIndex (0,2,8),true,(33951/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[164, 177, 182, 2, 0, 8, 187],⟨areaIndex (0,7,8),true,(32661/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 170, 30, 180, 185, 8],⟨areaIndex (3,5,8),true,(115533/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[192, 1, 176],⟨areaIndex (0,3,8),true,(79161/250000)⟩⟩, .regular ⟨.polynomial 21,[6, 1, 194, 182, 147],⟨areaIndex (0,5,8),true,(54349/500000)⟩⟩,
   .regular ⟨.polynomial 22,[191, 0, 176],⟨areaIndex (0,4,5),true,(147349/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(147349/500000)⟩, ⟨areaIndex (0,5,8),true,(54349/500000)⟩, ⟨areaIndex (0,3,8),true,(79161/250000)⟩,
   ⟨areaIndex (3,5,8),true,(115533/1000000)⟩, ⟨areaIndex (0,7,8),true,(32661/250000)⟩, ⟨areaIndex (0,2,8),true,(33951/250000)⟩,
   ⟨areaIndex (2,5,7),false,(652303/1000000)⟩, ⟨areaIndex (2,3,7),true,(10521/100000)⟩, ⟨areaIndex (0,2,5),true,(294697/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(294697/1000000)⟩, ⟨areaIndex (3,5,8),true,(28883/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(79161/250000)⟩, ⟨areaIndex (0,4,5),true,(147349/500000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(54349/500000)⟩, ⟨areaIndex (2,4,5),false,(347929/500000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state13.contains) = true := by decide +kernel
  intro e he
  exact hb14 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmpmpStage1
