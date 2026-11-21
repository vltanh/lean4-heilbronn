module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rpmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(837971/1000000)), ((21139/200000),(57397/100000)), ((53829/125000),(881577/1000000)), ((83193/200000),(907/1000)), ((53829/125000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21133/200000),(192827/250000)), ((119863/1000000),(667273/1000000)), ((21133/200000),(192827/250000)), ((35959/100000),(907/1000)), ((71/100),(1)), ((119863/1000000),(743661/1000000))]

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
   Bracket.fact (1,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,4),false,(47039125221/62500000000)⟩, ⟨areaIndex (0,2,8),false,(786373165853/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(53829/125000)⟩, ⟨areaIndex (0,2,3),true,(15460874779/62500000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (47039125221/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (786373165853/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (53829/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (15460874779/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .affine (0,4,5,8)

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .affine (1,2,4,7)

def clause6 : Clause := [(relation6.index facts true).getD []]

def terms7 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause7 : Clause := [(terms7.index facts).getD []]

theorem clause7_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause7).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms7 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms7,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms8 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause8 : Clause := [(terms8.index facts).getD []]

theorem clause8_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause8).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms9 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause9 : Clause := [(terms9.index facts).getD []]

theorem clause9_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause9).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation10 : Relation := .fan (0,4,5) 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .fan (1,2,4) 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .fan (1,3,4) 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 7 0 2 4 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (0,3,4) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .fan (1,2,8) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   clause7_holds S hs,
   clause8_holds S hs,
   clause9_holds S hs,
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 18, 11],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 0,[2, 21, 12],⟨areaIndex (2,5,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[23, 19, 22, 21, 0],⟨areaIndex (2,4,7),true,(105223/1000000)⟩⟩, .regular ⟨.polynomial 2,[43, 14, 37, 24, 8],⟨areaIndex (2,4,8),true,(134797/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[34, 15, 32, 16, 4],⟨areaIndex (1,5,8),true,(13833/125000)⟩⟩, .regular ⟨.polynomial 4,[43, 16, 39, 23, 4],⟨areaIndex (0,5,8),true,(101837/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[40, 0, 17],⟨areaIndex (0,4,5),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 6,[38, 34, 4],⟨areaIndex (1,2,4),true,(291223/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[1],⟨areaIndex (0,2,5),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 8,[25],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 9,[31],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[18, 28, 44, 50, 48, 36, 26],⟨areaIndex (3,4,7),true,(118003/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(118003/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (0,2,5),true,(287837/1000000)⟩, ⟨areaIndex (1,2,4),true,(291223/1000000)⟩, ⟨areaIndex (0,4,5),true,(287837/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(101837/1000000)⟩, ⟨areaIndex (1,5,8),true,(13833/125000)⟩, ⟨areaIndex (2,4,8),true,(134797/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(105223/1000000)⟩, ⟨areaIndex (2,5,8),false,(695577/1000000)⟩, ⟨areaIndex (2,4,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[18, 0, 47, 48, 56, 44, 4],⟨areaIndex (1,2,7),true,(117493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[18, 24, 7, 47, 4, 14],⟨areaIndex (2,5,8),false,(635747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,1,2, true⟩,[16, 25, 9, 40, 18, 17],⟨areaIndex (1,2,8),false,(694033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[5, 28, 34, 38, 59, 58, 57],⟨areaIndex (0,1,7),true,(100501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[17, 27, 34, 12, 7, 9],⟨areaIndex (0,5,8),true,(60729/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 26, 34, 36, 38, 13],⟨areaIndex (2,4,7),true,(3031/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[4, 27, 35, 37, 43, 34, 33],⟨areaIndex (3,4,7),true,(123927/1000000)⟩⟩, .regular ⟨.polynomial 10,[53, 2, 30],⟨areaIndex (0,4,5),true,(153729/500000)⟩⟩,
   .regular ⟨.polynomial 11,[7, 47, 2],⟨areaIndex (1,2,4),true,(331733/1000000)⟩⟩, .regular ⟨.polynomial 12,[50, 48, 2],⟨areaIndex (1,3,4),true,(309927/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[46, 36, 44, 38, 11],⟨areaIndex (3,5,9),true,(105607/500000)⟩⟩, .regular ⟨.polynomial 14,[14, 34, 3, 41, 24],⟨areaIndex (0,5,8),true,(31917/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(31917/250000)⟩, ⟨areaIndex (3,5,9),true,(105607/500000)⟩, ⟨areaIndex (1,3,4),true,(309927/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(331733/1000000)⟩, ⟨areaIndex (0,4,5),true,(153729/500000)⟩, ⟨areaIndex (3,4,7),true,(123927/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(3031/25000)⟩, ⟨areaIndex (0,5,8),true,(60729/500000)⟩, ⟨areaIndex (0,1,7),true,(100501/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(694033/1000000)⟩, ⟨areaIndex (2,5,8),false,(635747/1000000)⟩, ⟨areaIndex (1,2,7),true,(117493/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 15,[45, 8, 4, 11, 15, 51, 32],⟨areaIndex (1,5,7),true,(75229/500000)⟩⟩, .regular ⟨.polynomial 5,[59, 1, 36],⟨areaIndex (0,4,5),true,(78417/250000)⟩⟩,
   .regular ⟨.polynomial 7,[0],⟨areaIndex (0,2,5),true,(78417/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[33, 8, 62, 63, 71, 59, 6],⟨areaIndex (1,2,7),true,(122499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[33, 39, 4, 62, 12, 55, 3],⟨areaIndex (1,7,8),true,(20157/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[34, 40, 5, 63, 2, 30],⟨areaIndex (2,5,8),false,(632651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[15, 47, 1, 2, 8, 55, 45],⟨areaIndex (3,4,7),true,(125759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[32, 42, 49, 27, 4, 5],⟨areaIndex (0,5,8),true,(66179/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 41, 49, 51, 53, 28],⟨areaIndex (2,4,7),true,(121833/1000000)⟩⟩, .regular ⟨.polynomial 10,[67, 1, 44],⟨areaIndex (0,4,5),true,(159179/500000)⟩⟩,
   .regular ⟨.polynomial 11,[6, 61, 1],⟨areaIndex (1,2,4),true,(84333/250000)⟩⟩, .regular ⟨.polynomial 12,[64, 62, 4],⟨areaIndex (1,3,4),true,(311759/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(311759/1000000)⟩, ⟨areaIndex (1,2,4),true,(84333/250000)⟩, ⟨areaIndex (0,4,5),true,(159179/500000)⟩,
   ⟨areaIndex (2,4,7),true,(121833/1000000)⟩, ⟨areaIndex (0,5,8),true,(66179/500000)⟩, ⟨areaIndex (3,4,7),true,(125759/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(632651/1000000)⟩, ⟨areaIndex (1,7,8),true,(20157/200000)⟩, ⟨areaIndex (1,2,7),true,(122499/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(78417/250000)⟩, ⟨areaIndex (0,4,5),true,(78417/250000)⟩, ⟨areaIndex (1,5,7),true,(75229/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 14,[9, 47, 2, 54, 37],⟨areaIndex (0,5,8),true,(133843/1000000)⟩⟩, .regular ⟨.polynomial 15,[58, 21, 3, 9, 10, 64, 45],⟨areaIndex (1,5,7),true,(156443/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[72, 1, 49],⟨areaIndex (0,4,5),true,(319843/1000000)⟩⟩, .regular ⟨.polynomial 7,[0],⟨areaIndex (0,2,5),true,(319843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[46, 9, 75, 76, 84, 72, 5],⟨areaIndex (1,2,7),true,(123191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[46, 52, 4, 75, 25, 68, 3],⟨areaIndex (1,7,8),true,(101503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[47, 53, 5, 76, 2, 43],⟨areaIndex (2,5,8),false,(631911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[28, 60, 1, 2, 7, 68, 58],⟨areaIndex (3,4,7),true,(126031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[45, 55, 62, 40, 4, 5],⟨areaIndex (0,5,8),true,(33741/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 54, 62, 64, 66, 41],⟨areaIndex (2,4,7),true,(15247/125000)⟩⟩,
   .regular ⟨.polynomial 10,[80, 1, 57],⟨areaIndex (0,4,5),true,(80241/250000)⟩⟩, .regular ⟨.polynomial 11,[6, 74, 1],⟨areaIndex (1,2,4),true,(338167/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(338167/1000000)⟩, ⟨areaIndex (0,4,5),true,(80241/250000)⟩, ⟨areaIndex (2,4,7),true,(15247/125000)⟩,
   ⟨areaIndex (0,5,8),true,(33741/250000)⟩, ⟨areaIndex (3,4,7),true,(126031/1000000)⟩, ⟨areaIndex (2,5,8),false,(631911/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(101503/1000000)⟩, ⟨areaIndex (1,2,7),true,(123191/1000000)⟩, ⟨areaIndex (0,2,5),true,(319843/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(319843/1000000)⟩, ⟨areaIndex (1,5,7),true,(156443/1000000)⟩, ⟨areaIndex (0,5,8),true,(133843/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 12,[77, 75, 4],⟨areaIndex (1,3,4),true,(312031/1000000)⟩⟩, .regular ⟨.polynomial 14,[9, 60, 2, 67, 50],⟨areaIndex (0,5,8),true,(135319/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[71, 34, 3, 9, 10, 77, 58],⟨areaIndex (1,5,7),true,(157709/1000000)⟩⟩, .regular ⟨.polynomial 5,[85, 1, 62],⟨areaIndex (0,4,5),true,(321319/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[0],⟨areaIndex (0,2,5),true,(321319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[59, 9, 88, 89, 97, 85, 5],⟨areaIndex (1,2,7),true,(61647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[59, 65, 4, 88, 38, 81, 3],⟨areaIndex (1,7,8),true,(20331/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[60, 66, 5, 89, 2, 56],⟨areaIndex (2,5,8),false,(315867/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[41, 73, 1, 2, 7, 81, 71],⟨areaIndex (3,4,7),true,(126073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[58, 68, 75, 53, 4, 5],⟨areaIndex (0,5,8),true,(135587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 67, 75, 77, 79, 54],⟨areaIndex (2,4,7),true,(12201/100000)⟩⟩, .regular ⟨.polynomial 10,[93, 1, 70],⟨areaIndex (0,4,5),true,(321587/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(321587/1000000)⟩, ⟨areaIndex (2,4,7),true,(12201/100000)⟩, ⟨areaIndex (0,5,8),true,(135587/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(126073/1000000)⟩, ⟨areaIndex (2,5,8),false,(315867/500000)⟩, ⟨areaIndex (1,7,8),true,(20331/200000)⟩,
   ⟨areaIndex (1,2,7),true,(61647/500000)⟩, ⟨areaIndex (0,2,5),true,(321319/1000000)⟩, ⟨areaIndex (0,4,5),true,(321319/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(157709/1000000)⟩, ⟨areaIndex (0,5,8),true,(135319/1000000)⟩, ⟨areaIndex (1,3,4),true,(312031/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 11,[6, 87, 1],⟨areaIndex (1,2,4),true,(5286/15625)⟩⟩, .regular ⟨.polynomial 12,[90, 88, 4],⟨areaIndex (1,3,4),true,(312073/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 73, 2, 80, 63],⟨areaIndex (0,5,8),true,(16959/125000)⟩⟩, .regular ⟨.polynomial 15,[84, 47, 3, 9, 10, 90, 71],⟨areaIndex (1,5,7),true,(157989/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[98, 1, 75],⟨areaIndex (0,4,5),true,(40209/125000)⟩⟩, .regular ⟨.polynomial 7,[0],⟨areaIndex (0,2,5),true,(40209/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[72, 9, 101, 102, 110, 98, 5],⟨areaIndex (1,2,7),true,(123311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[72, 78, 4, 101, 51, 94, 3],⟨areaIndex (1,7,8),true,(12711/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[73, 79, 5, 102, 2, 69],⟨areaIndex (2,5,8),false,(631691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[54, 86, 1, 2, 7, 94, 84],⟨areaIndex (3,4,7),true,(394/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[71, 81, 88, 66, 4, 5],⟨areaIndex (0,5,8),true,(16967/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 80, 88, 90, 92, 67],⟨areaIndex (2,4,7),true,(61009/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(61009/500000)⟩, ⟨areaIndex (0,5,8),true,(16967/125000)⟩, ⟨areaIndex (3,4,7),true,(394/3125)⟩,
   ⟨areaIndex (2,5,8),false,(631691/1000000)⟩, ⟨areaIndex (1,7,8),true,(12711/125000)⟩, ⟨areaIndex (1,2,7),true,(123311/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(40209/125000)⟩, ⟨areaIndex (0,4,5),true,(40209/125000)⟩, ⟨areaIndex (1,5,7),true,(157989/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(16959/125000)⟩, ⟨areaIndex (1,3,4),true,(312073/1000000)⟩, ⟨areaIndex (1,2,4),true,(5286/15625)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 16,[108, 107, 2],⟨areaIndex (0,3,4),true,(3901/12500)⟩⟩, .regular ⟨.polynomial 10,[107, 2, 84],⟨areaIndex (0,4,5),true,(40217/125000)⟩⟩,
   .regular ⟨.polynomial 11,[7, 101, 2],⟨areaIndex (1,2,4),true,(338329/1000000)⟩⟩, .regular ⟨.polynomial 12,[104, 102, 5],⟨areaIndex (1,3,4),true,(3901/12500)⟩⟩,
   .regular ⟨.polynomial 17,[117, 90, 3, 98, 65],⟨areaIndex (0,3,9),true,(17003/100000)⟩⟩, .regular ⟨.polynomial 14,[11, 88, 3, 95, 78],⟨areaIndex (0,5,8),true,(33939/250000)⟩⟩,
   .regular ⟨.polynomial 15,[99, 62, 4, 11, 12, 105, 86],⟨areaIndex (1,5,7),true,(79027/500000)⟩⟩, .regular ⟨.polynomial 5,[113, 1, 90],⟨areaIndex (0,4,5),true,(80439/250000)⟩⟩,
   .regular ⟨.polynomial 7,[0],⟨areaIndex (0,2,5),true,(80439/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[87, 11, 116, 117, 125, 113, 6],⟨areaIndex (1,2,7),true,(61657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[87, 93, 4, 116, 66, 109, 3],⟨areaIndex (1,7,8),true,(1589/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[88, 94, 5, 117, 2, 84],⟨areaIndex (2,5,8),false,(631681/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(631681/1000000)⟩, ⟨areaIndex (1,7,8),true,(1589/15625)⟩, ⟨areaIndex (1,2,7),true,(61657/500000)⟩,
   ⟨areaIndex (0,2,5),true,(80439/250000)⟩, ⟨areaIndex (0,4,5),true,(80439/250000)⟩, ⟨areaIndex (1,5,7),true,(79027/500000)⟩,
   ⟨areaIndex (0,5,8),true,(33939/250000)⟩, ⟨areaIndex (0,3,9),true,(17003/100000)⟩, ⟨areaIndex (1,3,4),true,(3901/12500)⟩,
   ⟨areaIndex (1,2,4),true,(338329/1000000)⟩, ⟨areaIndex (0,4,5),true,(40217/125000)⟩, ⟨areaIndex (0,3,4),true,(3901/12500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[69, 101, 1, 2, 8, 109, 99],⟨areaIndex (3,4,7),true,(126081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[86, 96, 103, 81, 4, 5],⟨areaIndex (0,5,8),true,(135771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 95, 103, 105, 107, 82],⟨areaIndex (2,4,7),true,(6101/50000)⟩⟩, .regular ⟨.polynomial 10,[121, 1, 98],⟨areaIndex (0,4,5),true,(321771/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[6, 115, 1],⟨areaIndex (1,2,4),true,(169167/500000)⟩⟩, .regular ⟨.polynomial 14,[8, 100, 1, 107, 90],⟨areaIndex (0,5,8),true,(4243/31250)⟩⟩,
   .regular ⟨.polynomial 15,[111, 74, 2, 8, 9, 117, 98],⟨areaIndex (1,5,7),true,(39517/250000)⟩⟩, .regular ⟨.polynomial 5,[125, 1, 102],⟨areaIndex (0,4,5),true,(20111/62500)⟩⟩,
   .regular ⟨.polynomial 7,[0],⟨areaIndex (0,2,5),true,(20111/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[99, 8, 128, 129, 137, 125, 4],⟨areaIndex (1,2,7),true,(24663/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[99, 105, 4, 128, 78, 121, 3],⟨areaIndex (1,7,8),true,(50849/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[100, 106, 5, 129, 2, 96],⟨areaIndex (2,5,8),false,(631679/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(631679/1000000)⟩, ⟨areaIndex (1,7,8),true,(50849/500000)⟩, ⟨areaIndex (1,2,7),true,(24663/200000)⟩,
   ⟨areaIndex (0,2,5),true,(20111/62500)⟩, ⟨areaIndex (0,4,5),true,(20111/62500)⟩, ⟨areaIndex (1,5,7),true,(39517/250000)⟩,
   ⟨areaIndex (0,5,8),true,(4243/31250)⟩, ⟨areaIndex (1,2,4),true,(169167/500000)⟩, ⟨areaIndex (0,4,5),true,(321771/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(6101/50000)⟩, ⟨areaIndex (0,5,8),true,(135771/1000000)⟩, ⟨areaIndex (3,4,7),true,(126081/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[97, 107, 114, 92, 3, 4],⟨areaIndex (0,5,8),true,(6789/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 106, 114, 116, 118, 93],⟨areaIndex (2,4,7),true,(122021/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[132, 1, 109],⟨areaIndex (0,4,5),true,(16089/50000)⟩⟩, .regular ⟨.polynomial 11,[5, 126, 1],⟨areaIndex (1,2,4),true,(10573/31250)⟩⟩,
   .regular ⟨.polynomial 18,[6, 5, 117],⟨areaIndex (1,2,8),true,(318013/1000000)⟩⟩, .regular ⟨.polynomial 14,[8, 112, 2, 119, 102],⟨areaIndex (0,5,8),true,(135781/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[136, 0, 113],⟨areaIndex (0,4,5),true,(321781/1000000)⟩⟩, .regular ⟨.polynomial 7,[0],⟨areaIndex (0,2,5),true,(321781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[105, 115, 122, 100, 0, 1],⟨areaIndex (0,5,8),true,(67891/500000)⟩⟩, .regular ⟨.polynomial 10,[139, 0, 116],⟨areaIndex (0,4,5),true,(160891/500000)⟩⟩,
   .regular ⟨.polynomial 7,[0],⟨areaIndex (0,2,5),true,(160891/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[111, 9, 134, 13, 149, 0, 1],⟨areaIndex (0,5,7),true,(9799/62500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(9799/62500)⟩, ⟨areaIndex (0,2,5),true,(160891/500000)⟩, ⟨areaIndex (0,4,5),true,(160891/500000)⟩,
   ⟨areaIndex (0,5,8),true,(67891/500000)⟩, ⟨areaIndex (0,2,5),true,(321781/1000000)⟩, ⟨areaIndex (0,4,5),true,(321781/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(135781/1000000)⟩, ⟨areaIndex (1,2,8),true,(318013/1000000)⟩, ⟨areaIndex (1,2,4),true,(10573/31250)⟩,
   ⟨areaIndex (0,4,5),true,(16089/50000)⟩, ⟨areaIndex (2,4,7),true,(122021/1000000)⟩, ⟨areaIndex (0,5,8),true,(6789/50000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(160891/500000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(17003/100000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(9799/62500)⟩, ⟨areaIndex (0,5,8),true,(67891/500000)⟩,
   ⟨areaIndex (1,2,4),true,(10573/31250)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(24663/200000)⟩,
   ⟨areaIndex (1,2,8),true,(318013/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(50849/500000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(122021/1000000)⟩, ⟨areaIndex (2,4,8),true,(134797/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(105607/500000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state8.contains) = true := by decide +kernel
  intro e he
  exact hb9 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmStage0
