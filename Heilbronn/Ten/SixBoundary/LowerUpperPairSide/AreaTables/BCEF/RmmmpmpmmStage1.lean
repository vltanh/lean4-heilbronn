module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmmmpmpmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmpmpmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((70943/500000),(7689/10000)), ((108377/1000000),(201211/500000)), ((232277/500000),(881577/1000000)), ((151971/250000),(907/1000)), ((108377/1000000),(208731/250000)), ((24313/40000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((5143/15625),(391483/500000)), ((120279/1000000),(56143/100000)), ((1361/5000),(907/1000)), ((180419/500000),(801157/1000000)), ((71/100),(1)), ((120279/1000000),(556177/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (0,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(34128805611/40000000000)⟩, ⟨areaIndex (2,3,5),false,(478398239/500000000)⟩, ⟨areaIndex (1,3,5),false,(989920939/1000000000)⟩,
   ⟨areaIndex (1,2,4),false,(1933/2500)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩,
   ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (0,1,2),false,(14862837/25000000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(607831394243/1000000000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(289492489/2500000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(108377/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (34128805611/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (478398239/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (989920939/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (1933/2500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8906457837/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (4122372391/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (14862837/25000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (607831394243/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (289492489/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (108377/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .six 0 1 2 3 5 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .six 1 3 2 4 5 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 1 3 2 5 7 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 2 5 0 3 4 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .affine (0,1,3,8)

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .affine (0,2,4,7)

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (1,2,3,7)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (2,3,4,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (2,4,5,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,5,7,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def terms12 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation14 : Relation := .fan (0,1,3) 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (0,2,4) 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (1,3,9) 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .fan (2,3,4) 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (2,4,5) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 7 2 3 4 5

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 4 0 3 7 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,3,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def terms24 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (1,2,3) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (3,5,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,2,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 4 8 1 2 3 5

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,3,4,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,1,9) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 2 5 1 3 4 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,2,4,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   clause12_holds S hs,
   clause13_holds S hs,
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[22, 16, 21, 18, 0],⟨areaIndex (2,3,7),true,(21211/200000)⟩⟩, .regular ⟨.polynomial 1,[43, 27, 37, 32, 7],⟨areaIndex (2,3,8),true,(109753/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[12, 48, 17, 47, 0, 45, 3],⟨areaIndex (0,1,8),true,(101063/1000000)⟩⟩, .regular ⟨.polynomial 3,[22, 30, 19, 32, 21, 31, 7],⟨areaIndex (4,5,7),true,(39057/250000)⟩⟩,
   .regular ⟨.polynomial 4,[20, 30, 18, 32, 19, 31, 8],⟨areaIndex (5,7,8),true,(131303/1000000)⟩⟩, .regular ⟨.polynomial 5,[44, 21, 17, 46, 42, 24, 6],⟨areaIndex (0,4,7),true,(119729/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 42, 32],⟨areaIndex (0,1,3),true,(287063/1000000)⟩⟩, .regular ⟨.polynomial 7,[47, 1, 25],⟨areaIndex (0,2,4),true,(305729/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 35, 7],⟨areaIndex (1,2,3),true,(58411/200000)⟩⟩, .regular ⟨.polynomial 9,[7, 26, 20],⟨areaIndex (2,3,4),true,(295753/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[28, 26, 6],⟨areaIndex (2,4,5),true,(85557/250000)⟩⟩, .regular ⟨.polynomial 11,[27, 25, 6],⟨areaIndex (2,5,8),true,(317303/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(317303/1000000)⟩, ⟨areaIndex (2,4,5),true,(85557/250000)⟩, ⟨areaIndex (2,3,4),true,(295753/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(58411/200000)⟩, ⟨areaIndex (0,2,4),true,(305729/1000000)⟩, ⟨areaIndex (0,1,3),true,(287063/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(119729/1000000)⟩, ⟨areaIndex (5,7,8),true,(131303/1000000)⟩, ⟨areaIndex (4,5,7),true,(39057/250000)⟩,
   ⟨areaIndex (0,1,8),true,(101063/1000000)⟩, ⟨areaIndex (2,3,8),true,(109753/1000000)⟩, ⟨areaIndex (2,3,7),true,(21211/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[25],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (2,4,5),false,(704247/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[3],⟨areaIndex (2,3,4),false,(164443/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[21, 41, 51, 12, 61, 20],⟨areaIndex (0,2,8),false,(169807/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[22, 42, 52, 13, 23, 20],⟨areaIndex (1,2,8),false,(37781/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[23, 43, 53, 14, 59, 8],⟨areaIndex (2,3,8),true,(55613/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[23, 17, 55, 58, 53, 7, 31],⟨areaIndex (4,5,7),true,(2673/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,3, false⟩,[3, 33, 52, 59, 61, 1],⟨areaIndex (2,3,7),true,(110251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[24, 0, 47, 50, 64, 12, 59],⟨areaIndex (0,4,7),true,(135817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[4, 35, 45, 51, 46, 41, 29],⟨areaIndex (3,7,9),true,(24323/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[9, 32, 10, 4, 68, 15, 65],⟨areaIndex (0,1,8),true,(16089/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[9, 4, 39, 41, 28, 62, 61],⟨areaIndex (0,3,7),false,(627843/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(627843/1000000)⟩, ⟨areaIndex (0,1,8),true,(16089/100000)⟩, ⟨areaIndex (3,7,9),true,(24323/200000)⟩,
   ⟨areaIndex (0,4,7),true,(135817/1000000)⟩, ⟨areaIndex (2,3,7),true,(110251/1000000)⟩, ⟨areaIndex (4,5,7),true,(2673/15625)⟩,
   ⟨areaIndex (2,3,8),true,(55613/500000)⟩, ⟨areaIndex (1,2,8),false,(37781/62500)⟩, ⟨areaIndex (0,2,8),false,(169807/250000)⟩,
   ⟨areaIndex (2,3,4),false,(164443/250000)⟩, ⟨areaIndex (2,4,5),false,(704247/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 5, 40, 42, 14, 45],⟨areaIndex (2,3,7),true,(65351/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 6, 41, 43, 12, 38],⟨areaIndex (3,5,7),false,(65517/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[0, 21, 35, 36, 47, 1],⟨areaIndex (2,3,8),true,(14633/125000)⟩⟩, .regular ⟨.polynomial 14,[4, 63, 53],⟨areaIndex (0,1,3),true,(34689/100000)⟩⟩,
   .regular ⟨.polynomial 15,[68, 7, 46],⟨areaIndex (0,2,4),true,(321817/1000000)⟩⟩, .regular ⟨.polynomial 16,[56, 52, 7],⟨areaIndex (1,3,9),true,(61523/200000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 47, 41],⟨areaIndex (2,3,4),true,(37883/125000)⟩⟩, .regular ⟨.polynomial 18,[49, 47, 12],⟨areaIndex (2,4,5),true,(22317/62500)⟩⟩,
   .regular ⟨.polynomial 0,[1, 48, 53, 50, 18],⟨areaIndex (2,3,7),true,(32917/250000)⟩⟩, .regular ⟨.polynomial 19,[75, 42, 69, 0, 9],⟨areaIndex (2,3,8),true,(122303/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[75, 47, 69, 55, 20],⟨areaIndex (0,3,5),true,(12991/125000)⟩⟩, .regular ⟨.polynomial 21,[4, 69, 48, 75, 3, 72, 22],⟨areaIndex (0,4,7),true,(9403/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(9403/62500)⟩, ⟨areaIndex (0,3,5),true,(12991/125000)⟩, ⟨areaIndex (2,3,8),true,(122303/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(32917/250000)⟩, ⟨areaIndex (2,4,5),true,(22317/62500)⟩, ⟨areaIndex (2,3,4),true,(37883/125000)⟩,
   ⟨areaIndex (1,3,9),true,(61523/200000)⟩, ⟨areaIndex (0,2,4),true,(321817/1000000)⟩, ⟨areaIndex (0,1,3),true,(34689/100000)⟩,
   ⟨areaIndex (2,3,8),true,(14633/125000)⟩, ⟨areaIndex (3,5,7),false,(65517/100000)⟩, ⟨areaIndex (2,3,7),true,(65351/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 4,[52, 62, 50, 64, 24, 63, 40],⟨areaIndex (5,7,8),true,(27287/200000)⟩⟩, .regular ⟨.polynomial 22,[74, 54, 46, 8, 73, 55, 22],⟨areaIndex (0,7,8),true,(6131/62500)⟩⟩,
   .regular ⟨.polynomial 7,[78, 2, 56],⟨areaIndex (0,2,4),true,(5257/15625)⟩⟩, .regular ⟨.polynomial 23,[75, 1, 48],⟨areaIndex (0,3,7),true,(4439/15625)⟩⟩,
   .regular ⟨.polynomial 8,[70, 67, 7],⟨areaIndex (1,2,3),true,(79417/250000)⟩⟩, .regular ⟨.polynomial 9,[7, 58, 52],⟨areaIndex (2,3,4),true,(308303/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[58, 56, 5],⟨areaIndex (2,5,8),true,(64487/200000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (1,2,5),true,(79417/250000)⟩⟩,
   .regular ⟨.polynomial 13,[2],⟨areaIndex (2,4,5),false,(691697/1000000)⟩⟩, .regular ⟨.polynomial 13,[13],⟨areaIndex (2,3,4),false,(40183/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[51, 13, 6, 86, 81, 14, 59],⟨areaIndex (4,5,7),true,(177233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[30, 61, 71, 77, 17, 67, 55],⟨areaIndex (3,7,9),true,(126017/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(126017/1000000)⟩, ⟨areaIndex (4,5,7),true,(177233/1000000)⟩, ⟨areaIndex (2,3,4),false,(40183/62500)⟩,
   ⟨areaIndex (2,4,5),false,(691697/1000000)⟩, ⟨areaIndex (1,2,5),true,(79417/250000)⟩, ⟨areaIndex (2,5,8),true,(64487/200000)⟩,
   ⟨areaIndex (2,3,4),true,(308303/1000000)⟩, ⟨areaIndex (1,2,3),true,(79417/250000)⟩, ⟨areaIndex (0,3,7),true,(4439/15625)⟩,
   ⟨areaIndex (0,2,4),true,(5257/15625)⟩, ⟨areaIndex (0,7,8),true,(6131/62500)⟩, ⟨areaIndex (5,7,8),true,(27287/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[35, 58, 5, 14, 94, 20, 91],⟨areaIndex (0,1,8),true,(22907/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[4, 2, 65, 67, 54, 88, 14],⟨areaIndex (0,3,7),false,(310803/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[5, 3, 66, 68, 8, 71],⟨areaIndex (2,3,7),true,(134761/1000000)⟩⟩, .regular ⟨.polynomial 14,[2, 87, 77],⟨areaIndex (0,1,3),true,(46157/125000)⟩⟩,
   .regular ⟨.polynomial 25,[82, 79, 1],⟨areaIndex (1,2,3),true,(320761/1000000)⟩⟩, .regular ⟨.polynomial 16,[80, 76, 5],⟨areaIndex (1,3,9),true,(312017/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[72, 70, 7],⟨areaIndex (2,4,5),true,(363233/1000000)⟩⟩, .regular ⟨.polynomial 19,[97, 64, 91, 4, 5],⟨areaIndex (2,3,8),true,(15499/125000)⟩⟩,
   .regular ⟨.polynomial 26,[99, 77, 21, 12, 58],⟨areaIndex (0,2,5),true,(98549/1000000)⟩⟩, .regular ⟨.polynomial 20,[0, 70, 92, 78, 12],⟨areaIndex (0,3,5),true,(106559/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[74, 84, 72, 86, 15, 85, 62],⟨areaIndex (5,7,8),true,(137123/1000000)⟩⟩, .regular ⟨.polynomial 22,[19, 76, 68, 20, 95, 77, 13],⟨areaIndex (0,7,8),true,(51607/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(51607/500000)⟩, ⟨areaIndex (5,7,8),true,(137123/1000000)⟩, ⟨areaIndex (0,3,5),true,(106559/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(98549/1000000)⟩, ⟨areaIndex (2,3,8),true,(15499/125000)⟩, ⟨areaIndex (2,4,5),true,(363233/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(312017/1000000)⟩, ⟨areaIndex (1,2,3),true,(320761/1000000)⟩, ⟨areaIndex (0,1,3),true,(46157/125000)⟩,
   ⟨areaIndex (2,3,7),true,(134761/1000000)⟩, ⟨areaIndex (0,3,7),false,(310803/500000)⟩, ⟨areaIndex (0,1,8),true,(22907/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 5,[99, 76, 72, 3, 20, 5, 47],⟨areaIndex (0,4,7),true,(155961/1000000)⟩⟩, .regular ⟨.polynomial 7,[101, 0, 79],⟨areaIndex (0,2,4),true,(341961/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[98, 2, 71],⟨areaIndex (0,3,7),true,(144607/500000)⟩⟩, .regular ⟨.polynomial 9,[7, 80, 74],⟨areaIndex (2,3,4),true,(38749/125000)⟩⟩,
   .regular ⟨.polynomial 11,[80, 78, 5],⟨areaIndex (2,5,8),true,(323123/1000000)⟩⟩, .regular ⟨.polynomial 24,[12],⟨areaIndex (1,2,5),true,(320761/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[2],⟨areaIndex (2,4,5),false,(86251/125000)⟩⟩, .regular ⟨.polynomial 13,[12],⟨areaIndex (2,3,4),false,(636767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[73, 17, 5, 108, 103, 13, 81],⟨areaIndex (4,5,7),true,(180751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[52, 83, 93, 99, 15, 89, 77],⟨areaIndex (3,7,9),true,(25339/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[57, 80, 5, 14, 116, 18, 113],⟨areaIndex (0,1,8),true,(191417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[4, 2, 87, 89, 76, 110, 13],⟨areaIndex (0,3,7),false,(620593/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(620593/1000000)⟩, ⟨areaIndex (0,1,8),true,(191417/1000000)⟩, ⟨areaIndex (3,7,9),true,(25339/200000)⟩,
   ⟨areaIndex (4,5,7),true,(180751/1000000)⟩, ⟨areaIndex (2,3,4),false,(636767/1000000)⟩, ⟨areaIndex (2,4,5),false,(86251/125000)⟩,
   ⟨areaIndex (1,2,5),true,(320761/1000000)⟩, ⟨areaIndex (2,5,8),true,(323123/1000000)⟩, ⟨areaIndex (2,3,4),true,(38749/125000)⟩,
   ⟨areaIndex (0,3,7),true,(144607/500000)⟩, ⟨areaIndex (0,2,4),true,(341961/1000000)⟩, ⟨areaIndex (0,4,7),true,(155961/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[5, 3, 88, 90, 8, 93],⟨areaIndex (2,3,7),true,(135319/1000000)⟩⟩, .regular ⟨.polynomial 14,[2, 109, 99],⟨areaIndex (0,1,3),true,(377417/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[104, 101, 1],⟨areaIndex (1,2,3),true,(321319/1000000)⟩⟩, .regular ⟨.polynomial 16,[102, 98, 5],⟨areaIndex (1,3,9),true,(62539/200000)⟩⟩,
   .regular ⟨.polynomial 18,[94, 92, 7],⟨areaIndex (2,4,5),true,(366751/1000000)⟩⟩, .regular ⟨.polynomial 19,[119, 86, 113, 4, 5],⟨areaIndex (2,3,8),true,(62139/500000)⟩⟩,
   .regular ⟨.polynomial 26,[121, 99, 20, 12, 80],⟨areaIndex (0,2,5),true,(99727/1000000)⟩⟩, .regular ⟨.polynomial 20,[0, 92, 114, 100, 12],⟨areaIndex (0,3,5),true,(106979/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[96, 106, 94, 108, 15, 107, 84],⟨areaIndex (5,7,8),true,(27443/200000)⟩⟩, .regular ⟨.polynomial 22,[18, 98, 90, 19, 117, 99, 13],⟨areaIndex (0,7,8),true,(21153/200000)⟩⟩,
   .regular ⟨.polynomial 5,[121, 98, 94, 3, 19, 5, 69],⟨areaIndex (0,4,7),true,(31899/200000)⟩⟩, .regular ⟨.polynomial 7,[123, 0, 101],⟨areaIndex (0,2,4),true,(69099/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(69099/200000)⟩, ⟨areaIndex (0,4,7),true,(31899/200000)⟩, ⟨areaIndex (0,7,8),true,(21153/200000)⟩,
   ⟨areaIndex (5,7,8),true,(27443/200000)⟩, ⟨areaIndex (0,3,5),true,(106979/1000000)⟩, ⟨areaIndex (0,2,5),true,(99727/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(62139/500000)⟩, ⟨areaIndex (2,4,5),true,(366751/1000000)⟩, ⟨areaIndex (1,3,9),true,(62539/200000)⟩,
   ⟨areaIndex (1,2,3),true,(321319/1000000)⟩, ⟨areaIndex (0,1,3),true,(377417/1000000)⟩, ⟨areaIndex (2,3,7),true,(135319/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 23,[120, 2, 93],⟨areaIndex (0,3,7),true,(58353/200000)⟩⟩, .regular ⟨.polynomial 9,[7, 102, 96],⟨areaIndex (2,3,4),true,(155139/500000)⟩⟩,
   .regular ⟨.polynomial 11,[102, 100, 5],⟨areaIndex (2,5,8),true,(64643/200000)⟩⟩, .regular ⟨.polynomial 24,[12],⟨areaIndex (1,2,5),true,(321319/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[2],⟨areaIndex (2,4,5),false,(344861/500000)⟩⟩, .regular ⟨.polynomial 13,[12],⟨areaIndex (2,3,4),false,(633249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[95, 17, 5, 130, 125, 13, 103],⟨areaIndex (4,5,7),true,(182677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[74, 105, 115, 121, 15, 111, 99],⟨areaIndex (3,7,9),true,(126799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[79, 102, 5, 14, 138, 18, 135],⟨areaIndex (0,1,8),true,(194353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[4, 2, 109, 111, 98, 132, 13],⟨areaIndex (0,3,7),false,(77553/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[5, 3, 110, 112, 8, 115],⟨areaIndex (2,3,7),true,(135413/1000000)⟩⟩, .regular ⟨.polynomial 14,[2, 131, 121],⟨areaIndex (0,1,3),true,(380353/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(380353/1000000)⟩, ⟨areaIndex (2,3,7),true,(135413/1000000)⟩, ⟨areaIndex (0,3,7),false,(77553/125000)⟩,
   ⟨areaIndex (0,1,8),true,(194353/1000000)⟩, ⟨areaIndex (3,7,9),true,(126799/1000000)⟩, ⟨areaIndex (4,5,7),true,(182677/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(633249/1000000)⟩, ⟨areaIndex (2,4,5),false,(344861/500000)⟩, ⟨areaIndex (1,2,5),true,(321319/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(64643/200000)⟩, ⟨areaIndex (2,3,4),true,(155139/500000)⟩, ⟨areaIndex (0,3,7),true,(58353/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 25,[126, 123, 1],⟨areaIndex (1,2,3),true,(321413/1000000)⟩⟩, .regular ⟨.polynomial 16,[124, 120, 5],⟨areaIndex (1,3,9),true,(312799/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[116, 114, 7],⟨areaIndex (2,4,5),true,(368677/1000000)⟩⟩, .regular ⟨.polynomial 19,[141, 108, 135, 4, 5],⟨areaIndex (2,3,8),true,(62163/500000)⟩⟩,
   .regular ⟨.polynomial 26,[143, 121, 20, 12, 102],⟨areaIndex (0,2,5),true,(99923/1000000)⟩⟩, .regular ⟨.polynomial 20,[0, 114, 136, 122, 12],⟨areaIndex (0,3,5),true,(2141/20000)⟩⟩,
   .regular ⟨.polynomial 4,[118, 128, 116, 130, 15, 129, 106],⟨areaIndex (5,7,8),true,(34307/250000)⟩⟩, .regular ⟨.polynomial 22,[18, 120, 112, 19, 139, 121, 13],⟨areaIndex (0,7,8),true,(107247/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[143, 120, 116, 3, 19, 5, 91],⟨areaIndex (0,4,7),true,(80603/500000)⟩⟩, .regular ⟨.polynomial 7,[145, 0, 123],⟨areaIndex (0,2,4),true,(173603/500000)⟩⟩,
   .regular ⟨.polynomial 23,[142, 2, 115],⟨areaIndex (0,3,7),true,(293247/1000000)⟩⟩, .regular ⟨.polynomial 9,[7, 124, 118],⟨areaIndex (2,3,4),true,(155163/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(155163/500000)⟩, ⟨areaIndex (0,3,7),true,(293247/1000000)⟩, ⟨areaIndex (0,2,4),true,(173603/500000)⟩,
   ⟨areaIndex (0,4,7),true,(80603/500000)⟩, ⟨areaIndex (0,7,8),true,(107247/1000000)⟩, ⟨areaIndex (5,7,8),true,(34307/250000)⟩,
   ⟨areaIndex (0,3,5),true,(2141/20000)⟩, ⟨areaIndex (0,2,5),true,(99923/1000000)⟩, ⟨areaIndex (2,3,8),true,(62163/500000)⟩,
   ⟨areaIndex (2,4,5),true,(368677/1000000)⟩, ⟨areaIndex (1,3,9),true,(312799/1000000)⟩, ⟨areaIndex (1,2,3),true,(321413/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 11,[124, 122, 5],⟨areaIndex (2,5,8),true,(80807/250000)⟩⟩, .regular ⟨.polynomial 24,[12],⟨areaIndex (1,2,5),true,(321413/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[2],⟨areaIndex (2,4,5),false,(344837/500000)⟩⟩, .regular ⟨.polynomial 13,[12],⟨areaIndex (2,3,4),false,(631323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[117, 17, 5, 152, 147, 13, 125],⟨areaIndex (4,5,7),true,(183767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[96, 127, 137, 143, 15, 133, 121],⟨areaIndex (3,7,9),true,(25363/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[101, 124, 5, 14, 160, 18, 157],⟨areaIndex (0,1,8),true,(48851/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[4, 2, 131, 133, 120, 154, 13],⟨areaIndex (0,3,7),false,(155099/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[5, 3, 132, 134, 8, 137],⟨areaIndex (2,3,7),true,(135429/1000000)⟩⟩, .regular ⟨.polynomial 14,[2, 153, 143],⟨areaIndex (0,1,3),true,(95351/250000)⟩⟩,
   .regular ⟨.polynomial 25,[148, 145, 1],⟨areaIndex (1,2,3),true,(321429/1000000)⟩⟩, .regular ⟨.polynomial 16,[146, 142, 5],⟨areaIndex (1,3,9),true,(62563/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(62563/200000)⟩, ⟨areaIndex (1,2,3),true,(321429/1000000)⟩, ⟨areaIndex (0,1,3),true,(95351/250000)⟩,
   ⟨areaIndex (2,3,7),true,(135429/1000000)⟩, ⟨areaIndex (0,3,7),false,(155099/250000)⟩, ⟨areaIndex (0,1,8),true,(48851/250000)⟩,
   ⟨areaIndex (3,7,9),true,(25363/200000)⟩, ⟨areaIndex (4,5,7),true,(183767/1000000)⟩, ⟨areaIndex (2,3,4),false,(631323/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(344837/500000)⟩, ⟨areaIndex (1,2,5),true,(321413/1000000)⟩, ⟨areaIndex (2,5,8),true,(80807/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 18,[138, 136, 7],⟨areaIndex (2,4,5),true,(369767/1000000)⟩⟩, .regular ⟨.polynomial 19,[163, 130, 157, 4, 5],⟨areaIndex (2,3,8),true,(62167/500000)⟩⟩,
   .regular ⟨.polynomial 26,[165, 143, 20, 12, 124],⟨areaIndex (0,2,5),true,(24989/250000)⟩⟩, .regular ⟨.polynomial 20,[0, 136, 158, 144, 12],⟨areaIndex (0,3,5),true,(53531/500000)⟩⟩,
   .regular ⟨.polynomial 4,[140, 150, 138, 152, 15, 151, 128],⟨areaIndex (5,7,8),true,(137229/1000000)⟩⟩, .regular ⟨.polynomial 22,[18, 142, 134, 19, 161, 143, 13],⟨areaIndex (0,7,8),true,(27011/250000)⟩⟩,
   .regular ⟨.polynomial 5,[165, 142, 138, 3, 19, 5, 113],⟨areaIndex (0,4,7),true,(162171/1000000)⟩⟩, .regular ⟨.polynomial 7,[167, 0, 145],⟨areaIndex (0,2,4),true,(348171/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[164, 2, 137],⟨areaIndex (0,3,7),true,(73511/250000)⟩⟩, .regular ⟨.polynomial 9,[7, 146, 140],⟨areaIndex (2,3,4),true,(155167/500000)⟩⟩,
   .regular ⟨.polynomial 11,[146, 144, 5],⟨areaIndex (2,5,8),true,(323229/1000000)⟩⟩, .regular ⟨.polynomial 27,[141, 140, 6],⟨areaIndex (3,5,7),true,(323229/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(323229/1000000)⟩, ⟨areaIndex (2,5,8),true,(323229/1000000)⟩, ⟨areaIndex (2,3,4),true,(155167/500000)⟩,
   ⟨areaIndex (0,3,7),true,(73511/250000)⟩, ⟨areaIndex (0,2,4),true,(348171/1000000)⟩, ⟨areaIndex (0,4,7),true,(162171/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(27011/250000)⟩, ⟨areaIndex (5,7,8),true,(137229/1000000)⟩, ⟨areaIndex (0,3,5),true,(53531/500000)⟩,
   ⟨areaIndex (0,2,5),true,(24989/250000)⟩, ⟨areaIndex (2,3,8),true,(62167/500000)⟩, ⟨areaIndex (2,4,5),true,(369767/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 24,[13],⟨areaIndex (1,2,5),true,(321429/1000000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (2,4,5),false,(344833/500000)⟩⟩,
   .regular ⟨.polynomial 13,[13],⟨areaIndex (2,3,4),false,(630233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[140, 18, 6, 175, 170, 14, 148],⟨areaIndex (4,5,7),true,(184373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[119, 150, 160, 166, 16, 156, 144],⟨areaIndex (3,7,9),true,(126817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[124, 147, 6, 15, 183, 19, 180],⟨areaIndex (0,1,8),true,(97889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[4, 2, 154, 156, 143, 177, 14],⟨areaIndex (0,3,7),false,(620391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[5, 3, 155, 157, 9, 160],⟨areaIndex (2,3,7),true,(16929/125000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 176, 166],⟨areaIndex (0,1,3),true,(190889/500000)⟩⟩, .regular ⟨.polynomial 25,[171, 168, 1],⟨areaIndex (1,2,3),true,(40179/125000)⟩⟩,
   .regular ⟨.polynomial 16,[169, 165, 5],⟨areaIndex (1,3,9),true,(312817/1000000)⟩⟩, .regular ⟨.polynomial 18,[161, 159, 7],⟨areaIndex (2,4,5),true,(370373/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(370373/1000000)⟩, ⟨areaIndex (1,3,9),true,(312817/1000000)⟩, ⟨areaIndex (1,2,3),true,(40179/125000)⟩,
   ⟨areaIndex (0,1,3),true,(190889/500000)⟩, ⟨areaIndex (2,3,7),true,(16929/125000)⟩, ⟨areaIndex (0,3,7),false,(620391/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(97889/500000)⟩, ⟨areaIndex (3,7,9),true,(126817/1000000)⟩, ⟨areaIndex (4,5,7),true,(184373/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(630233/1000000)⟩, ⟨areaIndex (2,4,5),false,(344833/500000)⟩, ⟨areaIndex (1,2,5),true,(321429/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 19,[186, 153, 180, 4, 5],⟨areaIndex (2,3,8),true,(7771/62500)⟩⟩, .regular ⟨.polynomial 26,[188, 166, 21, 12, 147],⟨areaIndex (0,2,5),true,(49981/500000)⟩⟩,
   .regular ⟨.polynomial 20,[0, 159, 181, 167, 12],⟨areaIndex (0,3,5),true,(13383/125000)⟩⟩, .regular ⟨.polynomial 22,[18, 164, 156, 19, 183, 165, 12],⟨areaIndex (0,7,8),true,(108491/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[187, 164, 160, 2, 19, 4, 135],⟨areaIndex (0,4,7),true,(32539/200000)⟩⟩, .regular ⟨.polynomial 7,[189, 0, 167],⟨areaIndex (0,2,4),true,(69739/200000)⟩⟩,
   .regular ⟨.polynomial 23,[186, 2, 159],⟨areaIndex (0,3,7),true,(294491/1000000)⟩⟩, .regular ⟨.polynomial 9,[6, 168, 162],⟨areaIndex (2,3,4),true,(4849/15625)⟩⟩,
   .regular ⟨.polynomial 24,[10],⟨areaIndex (1,2,5),true,(40179/125000)⟩⟩, .regular ⟨.polynomial 13,[9],⟨areaIndex (2,3,4),false,(629627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[159, 14, 3, 194, 189, 10, 167],⟨areaIndex (4,5,7),true,(184713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[138, 169, 179, 185, 12, 175, 163],⟨areaIndex (3,7,9),true,(63409/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(63409/500000)⟩, ⟨areaIndex (4,5,7),true,(184713/1000000)⟩, ⟨areaIndex (2,3,4),false,(629627/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(40179/125000)⟩, ⟨areaIndex (2,3,4),true,(4849/15625)⟩, ⟨areaIndex (0,3,7),true,(294491/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(69739/200000)⟩, ⟨areaIndex (0,4,7),true,(32539/200000)⟩, ⟨areaIndex (0,7,8),true,(108491/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(13383/125000)⟩, ⟨areaIndex (0,2,5),true,(49981/500000)⟩, ⟨areaIndex (2,3,8),true,(7771/62500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[143, 166, 25, 11, 202, 15, 199],⟨areaIndex (0,1,8),true,(24489/125000)⟩⟩, .regular ⟨.polynomial 14,[0, 193, 183],⟨areaIndex (0,1,3),true,(47739/125000)⟩⟩,
   .regular ⟨.polynomial 16,[185, 181, 2],⟨areaIndex (1,3,9),true,(156409/500000)⟩⟩, .regular ⟨.polynomial 18,[177, 175, 4],⟨areaIndex (2,4,5),true,(370713/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[203, 181, 13, 7, 162],⟨areaIndex (0,2,5),true,(99963/1000000)⟩⟩, .regular ⟨.polynomial 22,[10, 178, 170, 11, 197, 179, 7],⟨areaIndex (0,7,8),true,(108739/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[201, 178, 174, 1, 11, 2, 149],⟨areaIndex (0,4,7),true,(40747/250000)⟩⟩, .regular ⟨.polynomial 7,[203, 0, 181],⟨areaIndex (0,2,4),true,(87247/250000)⟩⟩,
   .regular ⟨.polynomial 28,[204, 2, 178],⟨areaIndex (0,2,8),true,(294739/1000000)⟩⟩, .regular ⟨.polynomial 23,[201, 3, 174],⟨areaIndex (0,3,7),true,(294739/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[6],⟨areaIndex (2,3,4),false,(629287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[172, 27, 1, 207, 202, 7, 180],⟨areaIndex (4,5,7),true,(92451/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(92451/500000)⟩, ⟨areaIndex (2,3,4),false,(629287/1000000)⟩, ⟨areaIndex (0,3,7),true,(294739/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(294739/1000000)⟩, ⟨areaIndex (0,2,4),true,(87247/250000)⟩, ⟨areaIndex (0,4,7),true,(40747/250000)⟩,
   ⟨areaIndex (0,7,8),true,(108739/1000000)⟩, ⟨areaIndex (0,2,5),true,(99963/1000000)⟩, ⟨areaIndex (2,4,5),true,(370713/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(156409/500000)⟩, ⟨areaIndex (0,1,3),true,(47739/125000)⟩, ⟨areaIndex (0,1,8),true,(24489/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[173, 23, 204, 3, 203, 8, 181],⟨areaIndex (4,5,8),true,(60999/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[156, 179, 38, 24, 215, 11, 212],⟨areaIndex (0,1,8),true,(4899/25000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 206, 196],⟨areaIndex (0,1,3),true,(9549/25000)⟩⟩, .regular ⟨.polynomial 18,[189, 187, 3],⟨areaIndex (2,4,5),true,(185451/500000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 189, 181, 8, 208, 190, 5],⟨areaIndex (0,7,8),true,(54439/500000)⟩⟩, .regular ⟨.polynomial 29,[31, 4, 201, 190, 20, 184, 160],⟨areaIndex (1,4,8),true,(138517/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[210, 1, 183],⟨areaIndex (0,3,7),true,(147439/500000)⟩⟩, .regular ⟨.polynomial 30,[201, 1, 186],⟨areaIndex (1,3,4),true,(324517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[181, 36, 1, 216, 211, 4, 189],⟨areaIndex (4,5,7),true,(11563/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[164, 45, 193, 37, 223, 6, 220],⟨areaIndex (0,1,7),true,(30657/250000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 210, 201],⟨areaIndex (0,1,9),true,(77157/250000)⟩⟩, .regular ⟨.polynomial 18,[197, 195, 2],⟨areaIndex (2,4,5),true,(5797/15625)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(5797/15625)⟩, ⟨areaIndex (0,1,9),true,(77157/250000)⟩, ⟨areaIndex (0,1,7),true,(30657/250000)⟩,
   ⟨areaIndex (4,5,7),true,(11563/62500)⟩, ⟨areaIndex (1,3,4),true,(324517/1000000)⟩, ⟨areaIndex (0,3,7),true,(147439/500000)⟩,
   ⟨areaIndex (1,4,8),true,(138517/1000000)⟩, ⟨areaIndex (0,7,8),true,(54439/500000)⟩, ⟨areaIndex (2,4,5),true,(185451/500000)⟩,
   ⟨areaIndex (0,1,3),true,(9549/25000)⟩, ⟨areaIndex (0,1,8),true,(4899/25000)⟩, ⟨areaIndex (4,5,8),true,(60999/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 32,[4, 196, 192, 27, 207, 0, 167],⟨areaIndex (1,4,7),true,(170191/1000000)⟩⟩, .regular ⟨.polynomial 33,[211, 0, 199],⟨areaIndex (1,2,4),true,(356191/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(356191/1000000)⟩, ⟨areaIndex (1,4,7),true,(170191/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(77157/250000)⟩, ⟨areaIndex (1,2,4),true,(356191/1000000)⟩, ⟨areaIndex (1,2,4),false,(1933/2500)⟩,
   ⟨areaIndex (1,3,9),true,(156409/500000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(4849/15625)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩]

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
  have hb10 := replay_sound hs hx hr hb9 steps9_checked
  have hb11 := replay_sound hs hx hr hb10 steps10_checked
  have hb12 := replay_sound hs hx hr hb11 steps11_checked
  have hb13 := replay_sound hs hx hr hb12 steps12_checked
  have hb14 := replay_sound hs hx hr hb13 steps13_checked
  have hb15 := replay_sound hs hx hr hb14 steps14_checked
  have hb16 := replay_sound hs hx hr hb15 steps15_checked
  have hsub : exported.all (state15.contains) = true := by decide +kernel
  intro e he
  exact hb16 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmpmpmmStage1
