module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(692393/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((42747/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((79249/250000),(907/1000)), ((119863/1000000),(865791/1000000)), ((21133/200000),(645551/1000000)), ((212863/1000000),(177089/200000)), ((71/100),(1)), ((119863/1000000),(595037/1000000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) true, Bracket.fact (0,3,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(212338441/250000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (212338441/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (14375809/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,3,4,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 0 4 3 5 7 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 5 7 0 3 4 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (0,3,4,8)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,3,5,7)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (2,3,7,8)

def clause10 : Clause := [(relation10.index facts false).getD []]

def terms11 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation13 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨0,1,2,3,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (0,5,7) 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (2,3,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 5 0 3 8 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 7 9 0 2 3 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   clause11_holds S hbox hs,
   clause12_holds S hs,
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 28, 13],⟨areaIndex (0,4,7),false,(662841/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 25, 13],⟨areaIndex (0,3,8),false,(662841/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 30, 13],⟨areaIndex (0,5,7),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 3,[32, 27, 30, 29, 6],⟨areaIndex (0,5,8),true,(106603/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[36, 15, 32, 23, 6],⟨areaIndex (2,3,7),true,(24409/250000)⟩⟩, .regular ⟨.polynomial 5,[34, 14, 33, 15, 3],⟨areaIndex (3,5,7),true,(5521/50000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 30, 11, 36, 15, 32, 5],⟨areaIndex (3,5,8),true,(15739/125000)⟩⟩, .regular ⟨.polynomial 7,[37, 12, 31, 1, 34, 13, 4],⟨areaIndex (3,4,8),true,(29031/200000)⟩⟩,
   .regular ⟨.polynomial 8,[11, 32, 0],⟨areaIndex (0,3,8),false,(305343/500000)⟩⟩, .regular ⟨.polynomial 9,[11, 37, 3],⟨areaIndex (0,5,7),false,(676717/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 25, 19],⟨areaIndex (2,3,8),true,(70909/250000)⟩⟩, .regular ⟨.polynomial 11,[41],⟨areaIndex (0,1,3),false,(153/500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (2,3,8),true,(70909/250000)⟩, ⟨areaIndex (0,5,7),false,(676717/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(305343/500000)⟩, ⟨areaIndex (3,4,8),true,(29031/200000)⟩, ⟨areaIndex (3,5,8),true,(15739/125000)⟩,
   ⟨areaIndex (3,5,7),true,(5521/50000)⟩, ⟨areaIndex (2,3,7),true,(24409/250000)⟩, ⟨areaIndex (0,5,8),true,(106603/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(694137/1000000)⟩, ⟨areaIndex (0,3,8),false,(662841/1000000)⟩, ⟨areaIndex (0,4,7),false,(662841/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[26],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[4, 22, 36, 41, 43, 5],⟨areaIndex (3,4,7),true,(127793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[5, 23, 37, 42, 43, 7],⟨areaIndex (3,5,7),true,(62431/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[5, 20, 38, 11, 45, 29, 1],⟨areaIndex (3,4,8),true,(7243/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[3, 9, 32, 5, 51, 50, 49],⟨areaIndex (0,1,8),true,(98963/1000000)⟩⟩, .regular ⟨.polynomial 0,[20, 45, 3],⟨areaIndex (0,4,7),false,(39253/62500)⟩⟩,
   .regular ⟨.polynomial 1,[21, 42, 2],⟨areaIndex (0,3,8),false,(287383/500000)⟩⟩, .regular ⟨.polynomial 13,[54, 48, 52, 51, 7],⟨areaIndex (0,2,5),true,(280827/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[55, 47, 3, 52, 8],⟨areaIndex (0,2,8),true,(79591/500000)⟩⟩, .regular ⟨.polynomial 15,[56, 41, 54, 43, 9],⟨areaIndex (1,2,5),true,(119593/500000)⟩⟩,
   .regular ⟨.polynomial 16,[0, 40, 43, 41, 22],⟨areaIndex (1,2,3),true,(102179/1000000)⟩⟩, .regular ⟨.polynomial 4,[55, 8, 51, 42, 25],⟨areaIndex (2,3,7),true,(52981/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(52981/500000)⟩, ⟨areaIndex (1,2,3),true,(102179/1000000)⟩, ⟨areaIndex (1,2,5),true,(119593/500000)⟩,
   ⟨areaIndex (0,2,8),true,(79591/500000)⟩, ⟨areaIndex (0,2,5),true,(280827/1000000)⟩, ⟨areaIndex (0,3,8),false,(287383/500000)⟩,
   ⟨areaIndex (0,4,7),false,(39253/62500)⟩, ⟨areaIndex (0,1,8),true,(98963/1000000)⟩, ⟨areaIndex (3,4,8),true,(7243/40000)⟩,
   ⟨areaIndex (3,5,7),true,(62431/500000)⟩, ⟨areaIndex (3,4,7),true,(127793/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 17,[54, 33, 52, 8, 5],⟨areaIndex (3,4,7),true,(141591/1000000)⟩⟩, .regular ⟨.polynomial 5,[54, 34, 53, 18, 6],⟨areaIndex (3,5,7),true,(26533/200000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 19, 55, 42, 13],⟨areaIndex (0,5,8),true,(1721/15625)⟩⟩, .regular ⟨.polynomial 6,[1, 51, 32, 57, 36, 53, 9],⟨areaIndex (3,5,8),true,(68091/500000)⟩⟩,
   .regular ⟨.polynomial 19,[31, 56, 3],⟨areaIndex (0,4,7),false,(2457/4000)⟩⟩, .regular ⟨.polynomial 9,[31, 57, 3],⟨areaIndex (0,5,7),false,(81809/125000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 45, 39],⟨areaIndex (2,3,8),true,(145981/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[12, 40, 54, 59, 60, 3],⟨areaIndex (3,5,7),true,(134327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[2, 37, 55, 5, 62, 46, 7],⟨areaIndex (3,4,8),true,(186579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[20, 5, 49, 2, 13, 62],⟨areaIndex (0,5,8),true,(28331/250000)⟩⟩,
   .regular ⟨.polynomial 1,[37, 58, 1],⟨areaIndex (0,3,8),false,(284631/500000)⟩⟩, .regular ⟨.polynomial 15,[70, 55, 68, 12, 23],⟨areaIndex (1,2,5),true,(9679/40000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(9679/40000)⟩, ⟨areaIndex (0,3,8),false,(284631/500000)⟩, ⟨areaIndex (0,5,8),true,(28331/250000)⟩,
   ⟨areaIndex (3,4,8),true,(186579/1000000)⟩, ⟨areaIndex (3,5,7),true,(134327/1000000)⟩, ⟨areaIndex (2,3,8),true,(145981/500000)⟩,
   ⟨areaIndex (0,5,7),false,(81809/125000)⟩, ⟨areaIndex (0,4,7),false,(2457/4000)⟩, ⟨areaIndex (3,5,8),true,(68091/500000)⟩,
   ⟨areaIndex (0,5,8),true,(1721/15625)⟩, ⟨areaIndex (3,5,7),true,(26533/200000)⟩, ⟨areaIndex (3,4,7),true,(141591/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 16,[0, 54, 57, 55, 36],⟨areaIndex (1,2,3),true,(25621/250000)⟩⟩, .regular ⟨.polynomial 4,[69, 5, 65, 56, 39],⟨areaIndex (2,3,7),true,(27109/250000)⟩⟩,
   .regular ⟨.polynomial 17,[68, 47, 66, 5, 3],⟨areaIndex (3,4,7),true,(143859/1000000)⟩⟩, .regular ⟨.polynomial 5,[68, 48, 67, 11, 4],⟨areaIndex (3,5,7),true,(67813/500000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 64, 45, 70, 49, 66, 11],⟨areaIndex (3,5,8),true,(139689/1000000)⟩⟩, .regular ⟨.polynomial 19,[44, 69, 2],⟨areaIndex (0,4,7),false,(305991/500000)⟩⟩,
   .regular ⟨.polynomial 9,[44, 70, 2],⟨areaIndex (0,5,7),false,(651511/1000000)⟩⟩, .regular ⟨.polynomial 10,[5, 58, 52],⟨areaIndex (2,3,8),true,(73609/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[9, 53, 67, 72, 73, 3],⟨areaIndex (3,5,7),true,(136199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[2, 50, 68, 11, 75, 59, 6],⟨areaIndex (3,4,8),true,(46909/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[33, 5, 62, 2, 26, 75],⟨areaIndex (0,5,8),true,(11441/100000)⟩⟩, .regular ⟨.polynomial 1,[50, 71, 1],⟨areaIndex (0,3,8),false,(113641/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(113641/200000)⟩, ⟨areaIndex (0,5,8),true,(11441/100000)⟩, ⟨areaIndex (3,4,8),true,(46909/250000)⟩,
   ⟨areaIndex (3,5,7),true,(136199/1000000)⟩, ⟨areaIndex (2,3,8),true,(73609/250000)⟩, ⟨areaIndex (0,5,7),false,(651511/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(305991/500000)⟩, ⟨areaIndex (3,5,8),true,(139689/1000000)⟩, ⟨areaIndex (3,5,7),true,(67813/500000)⟩,
   ⟨areaIndex (3,4,7),true,(143859/1000000)⟩, ⟨areaIndex (2,3,7),true,(27109/250000)⟩, ⟨areaIndex (1,2,3),true,(25621/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 20,[1, 71, 53],⟨areaIndex (0,5,7),true,(30041/100000)⟩⟩, .regular ⟨.polynomial 15,[84, 69, 82, 12, 37],⟨areaIndex (1,2,5),true,(60517/250000)⟩⟩,
   .regular ⟨.polynomial 16,[0, 68, 71, 69, 50],⟨areaIndex (1,2,3),true,(51247/500000)⟩⟩, .regular ⟨.polynomial 16,[1, 69, 72, 70, 52],⟨areaIndex (2,5,9),true,(62719/500000)⟩⟩,
   .regular ⟨.polynomial 4,[84, 7, 80, 71, 54],⟨areaIndex (2,3,7),true,(4357/40000)⟩⟩, .regular ⟨.polynomial 17,[83, 62, 81, 7, 5],⟨areaIndex (3,4,7),true,(1443/10000)⟩⟩,
   .regular ⟨.polynomial 5,[83, 63, 82, 13, 6],⟨areaIndex (3,5,7),true,(34113/250000)⟩⟩, .regular ⟨.polynomial 6,[0, 79, 60, 85, 64, 81, 13],⟨areaIndex (3,5,8),true,(35083/250000)⟩⟩,
   .regular ⟨.polynomial 19,[59, 84, 2],⟨areaIndex (0,4,7),false,(611541/1000000)⟩⟩, .regular ⟨.polynomial 9,[59, 85, 2],⟨areaIndex (0,5,7),false,(130137/200000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 73, 67],⟨areaIndex (2,3,8),true,(11797/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[61, 4, 10, 87, 90, 77, 7],⟨areaIndex (2,7,9),true,(96427/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(96427/1000000)⟩, ⟨areaIndex (2,3,8),true,(11797/40000)⟩, ⟨areaIndex (0,5,7),false,(130137/200000)⟩,
   ⟨areaIndex (0,4,7),false,(611541/1000000)⟩, ⟨areaIndex (3,5,8),true,(35083/250000)⟩, ⟨areaIndex (3,5,7),true,(34113/250000)⟩,
   ⟨areaIndex (3,4,7),true,(1443/10000)⟩, ⟨areaIndex (2,3,7),true,(4357/40000)⟩, ⟨areaIndex (2,5,9),true,(62719/500000)⟩,
   ⟨areaIndex (1,2,3),true,(51247/500000)⟩, ⟨areaIndex (1,2,5),true,(60517/250000)⟩, ⟨areaIndex (0,5,7),true,(30041/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[12, 69, 83, 88, 89, 4],⟨areaIndex (3,5,7),true,(136557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[3, 66, 84, 14, 91, 75, 7],⟨areaIndex (3,4,8),true,(93959/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[49, 6, 78, 3, 42, 91],⟨areaIndex (0,5,8),true,(114609/1000000)⟩⟩, .regular ⟨.polynomial 1,[66, 87, 1],⟨areaIndex (0,3,8),false,(567923/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[99, 84, 97, 13, 52],⟨areaIndex (1,2,5),true,(242071/1000000)⟩⟩, .regular ⟨.polynomial 16,[0, 83, 86, 84, 65],⟨areaIndex (1,2,3),true,(20499/200000)⟩⟩,
   .regular ⟨.polynomial 4,[98, 5, 94, 85, 68],⟨areaIndex (2,3,7),true,(109019/1000000)⟩⟩, .regular ⟨.polynomial 17,[97, 76, 95, 5, 3],⟨areaIndex (3,4,7),true,(72209/500000)⟩⟩,
   .regular ⟨.polynomial 5,[97, 77, 96, 12, 4],⟨areaIndex (3,5,7),true,(1093/8000)⟩⟩, .regular ⟨.polynomial 6,[0, 93, 74, 99, 78, 95, 12],⟨areaIndex (3,5,8),true,(7023/50000)⟩⟩,
   .regular ⟨.polynomial 19,[73, 98, 2],⟨areaIndex (0,4,7),false,(611423/1000000)⟩⟩, .regular ⟨.polynomial 9,[73, 99, 2],⟨areaIndex (0,5,7),false,(40657/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(40657/62500)⟩, ⟨areaIndex (0,4,7),false,(611423/1000000)⟩, ⟨areaIndex (3,5,8),true,(7023/50000)⟩,
   ⟨areaIndex (3,5,7),true,(1093/8000)⟩, ⟨areaIndex (3,4,7),true,(72209/500000)⟩, ⟨areaIndex (2,3,7),true,(109019/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(20499/200000)⟩, ⟨areaIndex (1,2,5),true,(242071/1000000)⟩, ⟨areaIndex (0,3,8),false,(567923/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(114609/1000000)⟩, ⟨areaIndex (3,4,8),true,(93959/500000)⟩, ⟨areaIndex (3,5,7),true,(136557/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 10,[5, 87, 81],⟨areaIndex (2,3,8),true,(295019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[9, 82, 96, 101, 102, 3],⟨areaIndex (3,5,7),true,(68323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[2, 79, 97, 11, 104, 88, 6],⟨areaIndex (3,4,8),true,(9399/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[62, 5, 91, 2, 55, 104],⟨areaIndex (0,5,8),true,(114649/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[79, 100, 1],⟨areaIndex (0,3,8),false,(567861/1000000)⟩⟩, .regular ⟨.polynomial 20,[1, 100, 82],⟨areaIndex (0,5,7),true,(300649/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[113, 98, 111, 12, 66],⟨areaIndex (1,2,5),true,(30259/125000)⟩⟩, .regular ⟨.polynomial 16,[0, 97, 100, 98, 80],⟨areaIndex (2,5,9),true,(125439/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[112, 6, 108, 99, 82],⟨areaIndex (2,3,7),true,(54521/500000)⟩⟩, .regular ⟨.polynomial 17,[111, 90, 109, 6, 4],⟨areaIndex (3,4,7),true,(36111/250000)⟩⟩,
   .regular ⟨.polynomial 5,[111, 91, 110, 12, 5],⟨areaIndex (3,5,7),true,(136661/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 107, 88, 113, 92, 109, 12],⟨areaIndex (3,5,8),true,(35123/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(35123/250000)⟩, ⟨areaIndex (3,5,7),true,(136661/1000000)⟩, ⟨areaIndex (3,4,7),true,(36111/250000)⟩,
   ⟨areaIndex (2,3,7),true,(54521/500000)⟩, ⟨areaIndex (2,5,9),true,(125439/1000000)⟩, ⟨areaIndex (1,2,5),true,(30259/125000)⟩,
   ⟨areaIndex (0,5,7),true,(300649/1000000)⟩, ⟨areaIndex (0,3,8),false,(567861/1000000)⟩, ⟨areaIndex (0,5,8),true,(114649/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(9399/50000)⟩, ⟨areaIndex (3,5,7),true,(68323/500000)⟩, ⟨areaIndex (2,3,8),true,(295019/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 19,[87, 112, 2],⟨areaIndex (0,4,7),false,(611397/1000000)⟩⟩, .regular ⟨.polynomial 9,[87, 113, 2],⟨areaIndex (0,5,7),false,(162619/250000)⟩⟩,
   .regular ⟨.polynomial 21,[73, 102, 2],⟨areaIndex (2,3,8),false,(168377/250000)⟩⟩, .regular ⟨.polynomial 10,[6, 102, 96],⟨areaIndex (2,3,8),true,(147521/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,2, false⟩,[90, 5, 10, 116, 123, 22, 9],⟨areaIndex (1,2,7),true,(22399/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[3, 94, 112, 13, 119, 103, 7],⟨areaIndex (3,4,8),true,(187993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[77, 6, 106, 2, 70, 119],⟨areaIndex (0,5,8),true,(114659/1000000)⟩⟩, .regular ⟨.polynomial 1,[94, 115, 1],⟨areaIndex (0,3,8),false,(70981/125000)⟩⟩,
   .regular ⟨.polynomial 22,[124, 99, 119, 110, 5],⟨areaIndex (0,3,9),true,(133807/1000000)⟩⟩, .regular ⟨.polynomial 17,[123, 102, 121, 3, 1],⟨areaIndex (3,4,7),true,(144449/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[123, 103, 122, 10, 2],⟨areaIndex (3,5,7),true,(136669/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 119, 100, 125, 104, 121, 10],⟨areaIndex (3,5,8),true,(140499/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(140499/1000000)⟩, ⟨areaIndex (3,5,7),true,(136669/1000000)⟩, ⟨areaIndex (3,4,7),true,(144449/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(133807/1000000)⟩, ⟨areaIndex (0,3,8),false,(70981/125000)⟩, ⟨areaIndex (0,5,8),true,(114659/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(187993/1000000)⟩, ⟨areaIndex (1,2,7),true,(22399/200000)⟩, ⟨areaIndex (2,3,8),true,(147521/500000)⟩,
   ⟨areaIndex (2,3,8),false,(168377/250000)⟩, ⟨areaIndex (0,5,7),false,(162619/250000)⟩, ⟨areaIndex (0,4,7),false,(611397/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 23,[123, 16, 103, 76, 3, 112, 83],⟨areaIndex (0,8,9),true,(13869/100000)⟩⟩, .regular ⟨.polynomial 19,[100, 125, 3],⟨areaIndex (0,4,7),false,(9553/15625)⟩⟩,
   .regular ⟨.polynomial 9,[100, 126, 3],⟨areaIndex (0,5,7),false,(162617/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[7, 108, 122, 127, 128, 3],⟨areaIndex (3,5,7),true,(136671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[1, 105, 123, 9, 130, 114, 6],⟨areaIndex (3,4,8),true,(46999/250000)⟩⟩, .regular ⟨.polynomial 1,[104, 125, 0],⟨areaIndex (0,3,8),false,(113569/200000)⟩⟩,
   .regular ⟨.polynomial 4,[134, 2, 130, 121, 104],⟨areaIndex (2,3,7),true,(109049/1000000)⟩⟩, .regular ⟨.polynomial 6,[3, 127, 108, 133, 112, 129, 5],⟨areaIndex (3,5,8),true,(140501/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[91, 120, 0],⟨areaIndex (2,3,8),false,(673499/1000000)⟩⟩, .regular ⟨.polynomial 10,[2, 120, 114],⟨areaIndex (2,3,8),true,(295049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[4, 115, 129, 134, 135, 2],⟨areaIndex (3,5,7),true,(4271/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[94, 3, 123, 1, 87, 136],⟨areaIndex (0,5,8),true,(57331/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(57331/500000)⟩, ⟨areaIndex (3,5,7),true,(4271/31250)⟩, ⟨areaIndex (2,3,8),true,(295049/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(673499/1000000)⟩, ⟨areaIndex (3,5,8),true,(140501/1000000)⟩, ⟨areaIndex (2,3,7),true,(109049/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(113569/200000)⟩, ⟨areaIndex (3,4,8),true,(46999/250000)⟩, ⟨areaIndex (3,5,7),true,(136671/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(162617/250000)⟩, ⟨areaIndex (0,4,7),false,(9553/15625)⟩, ⟨areaIndex (0,8,9),true,(13869/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 20,[0, 131, 113],⟨areaIndex (0,5,7),true,(150331/500000)⟩⟩, .regular ⟨.polynomial 24,[141, 113, 136, 49, 88, 117, 4],⟨areaIndex (0,7,9),true,(93687/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(93687/1000000)⟩, ⟨areaIndex (0,5,7),true,(150331/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (0,2,5),true,(280827/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(150331/500000)⟩, ⟨areaIndex (0,5,8),true,(57331/500000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93687/1000000)⟩, ⟨areaIndex (0,8,9),true,(13869/100000)⟩,
   ⟨areaIndex (1,2,7),true,(22399/200000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (3,5,7),true,(4271/31250)⟩,
   ⟨areaIndex (3,5,8),true,(140501/1000000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state9.contains) = true := by decide +kernel
  intro e he
  exact hb10 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmmmpStage0
