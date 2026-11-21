module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmmmpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmmpmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((591677/1000000),(881577/1000000)), ((647041/1000000),(907/1000)), ((591677/1000000),(881577/1000000)), ((647041/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((167939/500000),(184737/250000)), ((6473/50000),(67269/125000)), ((51803/200000),(738443/1000000)), ((184589/500000),(777879/1000000)), ((374087/500000),(1)), ((119863/1000000),(9184/15625))]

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
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false, Bracket.fact (0,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(607019113083/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(944974039/1000000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩, ⟨areaIndex (0,1,4),false,(1541688559/2000000000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(647041/1000000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(24491148891/200000000000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(1093542163/10000000000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (607019113083/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (944974039/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8906457837/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (1541688559/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (647041/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (24491148891/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (1093542163/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,3,4,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 3 2 4 5 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 3 2 4 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 3 2 5 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 4 0 3 5 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 5 0 1 3 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 5 0 3 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 4 7 2 3 5 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 7 8 2 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,1,3,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,2,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,2,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,2,3,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,4,5,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,5,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (4,5,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def terms24 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (0,1,3) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,2,3) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,3,9) 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨2,0,3,7,8⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 1 3 0 2 7 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 3 8 0 2 4 5

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,2,7,8)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,2,8) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (1,2,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 40, 21],⟨areaIndex (0,3,7),false,(352323/500000)⟩⟩, .regular ⟨.polynomial 1,[7, 41, 19],⟨areaIndex (0,4,7),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 20, 18],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 3,[48, 37, 46, 44, 11],⟨areaIndex (0,2,5),true,(94949/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[45, 40, 43, 42, 11],⟨areaIndex (0,4,8),true,(53361/500000)⟩⟩, .regular ⟨.polynomial 5,[47, 22, 44, 28, 11],⟨areaIndex (2,3,8),true,(11069/100000)⟩⟩,
   .regular ⟨.polynomial 6,[28, 20, 0, 22, 6],⟨areaIndex (2,3,7),true,(30821/250000)⟩⟩, .regular ⟨.polynomial 7,[26, 21, 24, 23, 7],⟨areaIndex (2,4,7),true,(60287/500000)⟩⟩,
   .regular ⟨.polynomial 8,[49, 17, 3, 0, 6],⟨areaIndex (2,4,8),true,(13911/125000)⟩⟩, .regular ⟨.polynomial 9,[28, 45, 24, 47, 0, 46, 16],⟨areaIndex (4,5,8),true,(59171/500000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 46, 19, 52, 24, 48, 9],⟨areaIndex (2,4,8),true,(121941/1000000)⟩⟩, .regular ⟨.polynomial 11,[27, 36, 25, 38, 26, 37, 16],⟨areaIndex (5,7,8),true,(136557/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(136557/1000000)⟩, ⟨areaIndex (2,4,8),true,(121941/1000000)⟩, ⟨areaIndex (4,5,8),true,(59171/500000)⟩,
   ⟨areaIndex (2,4,8),true,(13911/125000)⟩, ⟨areaIndex (2,4,7),true,(60287/500000)⟩, ⟨areaIndex (2,3,7),true,(30821/250000)⟩,
   ⟨areaIndex (2,3,8),true,(11069/100000)⟩, ⟨areaIndex (0,4,8),true,(53361/500000)⟩, ⟨areaIndex (0,2,5),true,(94949/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(695577/1000000)⟩, ⟨areaIndex (0,4,7),false,(695577/1000000)⟩, ⟨areaIndex (0,3,7),false,(352323/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[49, 1, 45, 35, 48, 31, 18],⟨areaIndex (3,5,8),true,(12321/125000)⟩⟩, .regular ⟨.polynomial 13,[57, 28, 38, 9, 49, 43, 15],⟨areaIndex (0,1,8),true,(103769/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[52, 29, 25, 10, 50, 33, 16],⟨areaIndex (0,4,8),true,(109931/1000000)⟩⟩, .regular ⟨.polynomial 15,[37, 24, 2, 7, 30, 27, 12],⟨areaIndex (2,3,8),true,(73589/500000)⟩⟩,
   .regular ⟨.polynomial 16,[39, 4, 29, 30, 38, 25, 17],⟨areaIndex (3,7,8),true,(50683/500000)⟩⟩, .regular ⟨.polynomial 17,[3, 53, 42],⟨areaIndex (0,1,3),true,(289769/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[24, 58, 10],⟨areaIndex (0,4,7),false,(668003/1000000)⟩⟩, .regular ⟨.polynomial 19,[25, 4, 8],⟨areaIndex (0,2,8),false,(129941/200000)⟩⟩,
   .regular ⟨.polynomial 20,[49, 46, 13],⟨areaIndex (1,2,3),true,(77321/250000)⟩⟩, .regular ⟨.polynomial 21,[22, 13, 37],⟨areaIndex (4,5,7),false,(668003/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[38, 36, 10],⟨areaIndex (2,5,8),true,(322557/1000000)⟩⟩, .regular ⟨.polynomial 23,[13, 32, 11],⟨areaIndex (4,5,7),true,(347899/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(347899/1000000)⟩, ⟨areaIndex (2,5,8),true,(322557/1000000)⟩, ⟨areaIndex (4,5,7),false,(668003/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(77321/250000)⟩, ⟨areaIndex (0,2,8),false,(129941/200000)⟩, ⟨areaIndex (0,4,7),false,(668003/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(289769/1000000)⟩, ⟨areaIndex (3,7,8),true,(50683/500000)⟩, ⟨areaIndex (2,3,8),true,(73589/500000)⟩,
   ⟨areaIndex (0,4,8),true,(109931/1000000)⟩, ⟨areaIndex (0,1,8),true,(103769/1000000)⟩, ⟨areaIndex (3,5,8),true,(12321/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[3],⟨areaIndex (1,2,5),true,(77321/250000)⟩⟩, .regular ⟨.polynomial 25,[38],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 26,[45],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[34, 11, 63, 66, 61, 46, 40],⟨areaIndex (4,5,8),true,(31151/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[34, 17, 13, 67, 63, 48, 38],⟨areaIndex (3,8,9),true,(118727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[9, 43, 61, 69, 64, 49, 0],⟨areaIndex (3,7,9),true,(123307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[11, 39, 62, 15, 72, 53, 23],⟨areaIndex (2,3,8),true,(39871/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[12, 40, 63, 16, 66, 41, 1],⟨areaIndex (3,8,9),true,(61941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[6, 19, 9, 1, 77, 14, 75],⟨areaIndex (0,1,8),true,(162977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[34, 9, 49, 25, 40, 71, 70],⟨areaIndex (0,3,7),false,(650619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[35, 10, 50, 26, 40, 68],⟨areaIndex (0,4,7),false,(163821/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[36, 7, 12, 24, 36],⟨areaIndex (2,5,8),false,(603881/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(603881/1000000)⟩, ⟨areaIndex (0,4,7),false,(163821/250000)⟩, ⟨areaIndex (0,3,7),false,(650619/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(162977/1000000)⟩, ⟨areaIndex (3,8,9),true,(61941/500000)⟩, ⟨areaIndex (2,3,8),true,(39871/200000)⟩,
   ⟨areaIndex (3,7,9),true,(123307/1000000)⟩, ⟨areaIndex (3,8,9),true,(118727/1000000)⟩, ⟨areaIndex (4,5,8),true,(31151/200000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(77321/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[0, 24, 50, 52, 58, 5],⟨areaIndex (2,3,7),true,(6879/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 25, 51, 53, 56, 26],⟨areaIndex (2,4,7),true,(62829/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[16, 26, 47, 10, 61, 60, 1],⟨areaIndex (2,3,8),true,(101511/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[17, 27, 48, 11, 58, 1],⟨areaIndex (2,4,8),true,(62959/500000)⟩⟩,
   .regular ⟨.polynomial 27,[54, 23],⟨areaIndex (0,2,3),true,(21913/31250)⟩⟩, .regular ⟨.polynomial 28,[55, 24],⟨areaIndex (2,3,5),true,(21913/31250)⟩⟩,
   .regular ⟨.polynomial 29,[9, 78, 67],⟨areaIndex (0,1,3),true,(348977/1000000)⟩⟩, .regular ⟨.polynomial 30,[50, 79, 4],⟨areaIndex (0,2,8),false,(9291/15625)⟩⟩,
   .regular ⟨.polynomial 31,[80, 75, 12],⟨areaIndex (0,3,9),true,(154941/500000)⟩⟩, .regular ⟨.polynomial 32,[4, 59, 85, 6, 1],⟨areaIndex (2,3,7),true,(8839/62500)⟩⟩,
   .regular ⟨.polynomial 33,[87, 60, 86, 6, 2],⟨areaIndex (2,4,7),true,(32059/250000)⟩⟩, .regular ⟨.polynomial 34,[90, 66, 81, 22, 50],⟨areaIndex (0,2,5),true,(105839/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(105839/1000000)⟩, ⟨areaIndex (2,4,7),true,(32059/250000)⟩, ⟨areaIndex (2,3,7),true,(8839/62500)⟩,
   ⟨areaIndex (0,3,9),true,(154941/500000)⟩, ⟨areaIndex (0,2,8),false,(9291/15625)⟩, ⟨areaIndex (0,1,3),true,(348977/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(21913/31250)⟩, ⟨areaIndex (0,2,3),true,(21913/31250)⟩, ⟨areaIndex (2,4,8),true,(62959/500000)⟩,
   ⟨areaIndex (2,3,8),true,(101511/500000)⟩, ⟨areaIndex (2,4,7),true,(62829/500000)⟩, ⟨areaIndex (2,3,7),true,(6879/50000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 10,[1, 84, 57, 7, 62, 86, 14],⟨areaIndex (2,4,8),true,(134193/1000000)⟩⟩, .regular ⟨.polynomial 35,[89, 74, 63, 6, 88, 75, 54],⟨areaIndex (0,7,8),true,(19323/200000)⟩⟩,
   .regular ⟨.polynomial 11,[66, 75, 64, 77, 27, 76, 55],⟨areaIndex (5,7,8),true,(71197/500000)⟩⟩, .regular ⟨.polynomial 13,[8, 28, 76, 3, 87, 26, 25],⟨areaIndex (0,1,8),true,(166671/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[90, 29, 63, 4, 88, 71, 26],⟨areaIndex (0,4,8),true,(120901/1000000)⟩⟩, .regular ⟨.polynomial 36,[72, 89, 87, 14, 5, 64, 59],⟨areaIndex (3,5,8),true,(52897/500000)⟩⟩,
   .regular ⟨.polynomial 16,[77, 3, 67, 68, 12, 63, 55],⟨areaIndex (3,7,8),true,(102911/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 91, 80],⟨areaIndex (0,1,3),true,(352671/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[96, 6, 70],⟨areaIndex (0,2,8),true,(56523/200000)⟩⟩, .regular ⟨.polynomial 20,[86, 83, 11],⟨areaIndex (1,2,3),true,(5116/15625)⟩⟩,
   .regular ⟨.polynomial 22,[74, 72, 7],⟨areaIndex (2,5,8),true,(164197/500000)⟩⟩, .regular ⟨.polynomial 23,[31, 68, 8],⟨areaIndex (4,5,7),true,(391149/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(391149/1000000)⟩, ⟨areaIndex (2,5,8),true,(164197/500000)⟩, ⟨areaIndex (1,2,3),true,(5116/15625)⟩,
   ⟨areaIndex (0,2,8),true,(56523/200000)⟩, ⟨areaIndex (0,1,3),true,(352671/1000000)⟩, ⟨areaIndex (3,7,8),true,(102911/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(52897/500000)⟩, ⟨areaIndex (0,4,8),true,(120901/1000000)⟩, ⟨areaIndex (0,1,8),true,(166671/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(71197/500000)⟩, ⟨areaIndex (0,7,8),true,(19323/200000)⟩, ⟨areaIndex (2,4,8),true,(134193/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 24,[2],⟨areaIndex (1,2,5),true,(5116/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[68, 22, 97, 4, 13, 35],⟨areaIndex (2,5,8),false,(581417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[68, 13, 9, 5, 17, 82, 72],⟨areaIndex (3,8,9),true,(126013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[19, 77, 13, 103, 104, 14],⟨areaIndex (2,4,7),true,(12953/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[20, 78, 14, 104, 19, 84, 1],⟨areaIndex (3,7,9),true,(132083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[30, 74, 15, 12, 24, 88, 19],⟨areaIndex (2,3,8),true,(102689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[31, 75, 16, 13, 21, 76, 1],⟨areaIndex (3,8,9),true,(130991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[41, 13, 8, 1, 112, 11, 110],⟨areaIndex (0,1,8),true,(93509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[69, 8, 84, 4, 75, 106, 105],⟨areaIndex (0,3,7),false,(640627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[70, 9, 85, 5, 75, 103],⟨areaIndex (0,4,7),false,(645383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[71, 10, 86, 6, 71],⟨areaIndex (4,5,7),false,(659047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[9, 20, 85, 87, 10, 99],⟨areaIndex (1,2,7),true,(96999/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(96999/1000000)⟩, ⟨areaIndex (4,5,7),false,(659047/1000000)⟩, ⟨areaIndex (0,4,7),false,(645383/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(640627/1000000)⟩, ⟨areaIndex (0,1,8),true,(93509/500000)⟩, ⟨areaIndex (3,8,9),true,(130991/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(102689/500000)⟩, ⟨areaIndex (3,7,9),true,(132083/1000000)⟩, ⟨areaIndex (2,4,7),true,(12953/100000)⟩,
   ⟨areaIndex (3,8,9),true,(126013/1000000)⟩, ⟨areaIndex (2,5,8),false,(581417/1000000)⟩, ⟨areaIndex (1,2,5),true,(5116/15625)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[10, 21, 86, 88, 30, 6],⟨areaIndex (2,3,7),true,(145013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[11, 22, 87, 89, 92, 24],⟨areaIndex (2,4,7),true,(16559/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[3, 23, 83, 46, 97, 32, 1],⟨areaIndex (2,3,8),true,(103473/500000)⟩⟩, .regular ⟨.polynomial 27,[89, 20],⟨areaIndex (0,2,3),true,(702761/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[90, 21],⟨areaIndex (2,3,5),true,(702761/1000000)⟩⟩, .regular ⟨.polynomial 29,[9, 113, 102],⟨areaIndex (0,1,3),true,(186509/500000)⟩⟩,
   .regular ⟨.polynomial 30,[85, 114, 3],⟨areaIndex (0,2,8),false,(5907/10000)⟩⟩, .regular ⟨.polynomial 31,[115, 110, 12],⟨areaIndex (0,3,9),true,(316991/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 104, 94],⟨areaIndex (1,2,8),true,(282999/1000000)⟩⟩, .regular ⟨.polynomial 2,[82, 7, 97],⟨areaIndex (4,5,7),false,(131221/200000)⟩⟩,
   .regular ⟨.polynomial 39,[21, 96, 1, 98, 20],⟨areaIndex (1,2,7),true,(97639/1000000)⟩⟩, .regular ⟨.polynomial 6,[6, 97, 8, 99, 21],⟨areaIndex (2,3,7),true,(145511/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(145511/1000000)⟩, ⟨areaIndex (1,2,7),true,(97639/1000000)⟩, ⟨areaIndex (4,5,7),false,(131221/200000)⟩,
   ⟨areaIndex (1,2,8),true,(282999/1000000)⟩, ⟨areaIndex (0,3,9),true,(316991/1000000)⟩, ⟨areaIndex (0,2,8),false,(5907/10000)⟩,
   ⟨areaIndex (0,1,3),true,(186509/500000)⟩, ⟨areaIndex (2,3,5),true,(702761/1000000)⟩, ⟨areaIndex (0,2,3),true,(702761/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(103473/500000)⟩, ⟨areaIndex (2,4,7),true,(16559/125000)⟩, ⟨areaIndex (2,3,7),true,(145013/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 34,[127, 103, 118, 23, 87],⟨areaIndex (0,2,5),true,(13469/125000)⟩⟩, .regular ⟨.polynomial 10,[11, 121, 94, 9, 99, 123, 16],⟨areaIndex (2,4,8),true,(1097/8000)⟩⟩,
   .regular ⟨.polynomial 35,[126, 111, 100, 8, 29, 112, 91],⟨areaIndex (0,7,8),true,(100321/1000000)⟩⟩, .regular ⟨.polynomial 11,[103, 112, 101, 114, 28, 113, 92],⟨areaIndex (5,7,8),true,(17897/125000)⟩⟩,
   .regular ⟨.polynomial 14,[126, 29, 99, 3, 124, 107, 62],⟨areaIndex (0,4,8),true,(121801/1000000)⟩⟩, .regular ⟨.polynomial 36,[108, 125, 123, 14, 4, 100, 95],⟨areaIndex (3,5,8),true,(10641/100000)⟩⟩,
   .regular ⟨.polynomial 16,[113, 2, 103, 104, 13, 99, 91],⟨areaIndex (3,7,8),true,(103179/1000000)⟩⟩, .regular ⟨.polynomial 37,[131, 4, 105],⟨areaIndex (0,2,8),true,(286321/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 118, 8],⟨areaIndex (1,2,3),true,(6723/20000)⟩⟩, .regular ⟨.polynomial 40,[10, 117, 107],⟨areaIndex (1,2,8),true,(283639/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[110, 108, 6],⟨areaIndex (2,5,8),true,(41147/125000)⟩⟩, .regular ⟨.polynomial 23,[67, 104, 7],⟨areaIndex (4,5,7),true,(391931/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(391931/1000000)⟩, ⟨areaIndex (2,5,8),true,(41147/125000)⟩, ⟨areaIndex (1,2,8),true,(283639/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(6723/20000)⟩, ⟨areaIndex (0,2,8),true,(286321/1000000)⟩, ⟨areaIndex (3,7,8),true,(103179/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(10641/100000)⟩, ⟨areaIndex (0,4,8),true,(121801/1000000)⟩, ⟨areaIndex (5,7,8),true,(17897/125000)⟩,
   ⟨areaIndex (0,7,8),true,(100321/1000000)⟩, ⟨areaIndex (2,4,8),true,(1097/8000)⟩, ⟨areaIndex (0,2,5),true,(13469/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 24,[3],⟨areaIndex (1,2,5),true,(6723/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[104, 22, 133, 5, 12, 71],⟨areaIndex (2,5,8),false,(57651/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[19, 112, 11, 138, 18, 118, 31],⟨areaIndex (3,7,9),true,(67123/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[29, 108, 12, 10, 23, 122, 15],⟨areaIndex (2,3,8),true,(103869/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[30, 109, 13, 11, 20, 110, 1],⟨areaIndex (3,8,9),true,(133061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[75, 11, 6, 1, 146, 23, 144],⟨areaIndex (0,1,8),true,(97313/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[103, 6, 118, 28, 109, 140, 139],⟨areaIndex (0,3,7),false,(19917/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[104, 7, 119, 29, 109, 137],⟨areaIndex (0,4,7),false,(642131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[6, 16, 118, 120, 7, 10],⟨areaIndex (1,2,7),true,(99981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[7, 17, 119, 121, 28, 5],⟨areaIndex (2,3,7),true,(146877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 18, 120, 122, 125, 20],⟨areaIndex (2,4,7),true,(134073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[25, 19, 116, 79, 130, 30, 1],⟨areaIndex (2,3,8),true,(41601/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(41601/200000)⟩, ⟨areaIndex (2,4,7),true,(134073/1000000)⟩, ⟨areaIndex (2,3,7),true,(146877/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(99981/1000000)⟩, ⟨areaIndex (0,4,7),false,(642131/1000000)⟩, ⟨areaIndex (0,3,7),false,(19917/31250)⟩,
   ⟨areaIndex (0,1,8),true,(97313/500000)⟩, ⟨areaIndex (3,8,9),true,(133061/1000000)⟩, ⟨areaIndex (2,3,8),true,(103869/500000)⟩,
   ⟨areaIndex (3,7,9),true,(67123/500000)⟩, ⟨areaIndex (2,5,8),false,(57651/100000)⟩, ⟨areaIndex (1,2,5),true,(6723/20000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 27,[122, 17],⟨areaIndex (0,2,3),true,(703029/1000000)⟩⟩, .regular ⟨.polynomial 28,[123, 18],⟨areaIndex (2,3,5),true,(703029/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 146, 135],⟨areaIndex (0,1,3),true,(190313/500000)⟩⟩, .regular ⟨.polynomial 30,[118, 147, 3],⟨areaIndex (0,2,8),false,(589641/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[148, 143, 11],⟨areaIndex (0,3,9),true,(319061/1000000)⟩⟩, .regular ⟨.polynomial 38,[8, 137, 127],⟨areaIndex (1,2,8),true,(285981/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[17, 128, 0, 130, 16],⟨areaIndex (1,2,7),true,(100359/1000000)⟩⟩, .regular ⟨.polynomial 6,[5, 129, 7, 131, 17],⟨areaIndex (2,3,7),true,(146963/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[159, 135, 150, 19, 119],⟨areaIndex (0,2,5),true,(108673/1000000)⟩⟩, .regular ⟨.polynomial 10,[10, 153, 126, 8, 131, 155, 14],⟨areaIndex (2,4,8),true,(27621/200000)⟩⟩,
   .regular ⟨.polynomial 35,[158, 143, 132, 7, 26, 144, 123],⟨areaIndex (0,7,8),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 11,[135, 144, 133, 146, 24, 145, 124],⟨areaIndex (5,7,8),true,(143281/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(143281/1000000)⟩, ⟨areaIndex (0,7,8),true,(101837/1000000)⟩, ⟨areaIndex (2,4,8),true,(27621/200000)⟩,
   ⟨areaIndex (0,2,5),true,(108673/1000000)⟩, ⟨areaIndex (2,3,7),true,(146963/1000000)⟩, ⟨areaIndex (1,2,7),true,(100359/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(285981/1000000)⟩, ⟨areaIndex (0,3,9),true,(319061/1000000)⟩, ⟨areaIndex (0,2,8),false,(589641/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(190313/500000)⟩, ⟨areaIndex (2,3,5),true,(703029/1000000)⟩, ⟨areaIndex (0,2,3),true,(703029/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 14,[158, 25, 131, 3, 156, 139, 94],⟨areaIndex (0,4,8),true,(12199/100000)⟩⟩, .regular ⟨.polynomial 36,[140, 157, 155, 13, 4, 132, 127],⟨areaIndex (3,5,8),true,(106619/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[145, 2, 135, 136, 12, 131, 123],⟨areaIndex (3,7,8),true,(51611/500000)⟩⟩, .regular ⟨.polynomial 37,[163, 4, 137],⟨areaIndex (0,2,8),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 150, 8],⟨areaIndex (1,2,3),true,(170161/500000)⟩⟩, .regular ⟨.polynomial 40,[10, 149, 139],⟨areaIndex (1,2,8),true,(286359/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[142, 140, 6],⟨areaIndex (2,5,8),true,(329281/1000000)⟩⟩, .regular ⟨.polynomial 23,[99, 136, 7],⟨areaIndex (4,5,7),true,(98009/250000)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (1,2,5),true,(170161/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[136, 21, 165, 5, 12, 103],⟨areaIndex (2,5,8),false,(35943/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[18, 144, 11, 170, 17, 150, 29],⟨areaIndex (3,7,9),true,(134973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[27, 140, 12, 10, 22, 154, 15],⟨areaIndex (2,3,8),true,(208513/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(208513/1000000)⟩, ⟨areaIndex (3,7,9),true,(134973/1000000)⟩, ⟨areaIndex (2,5,8),false,(35943/62500)⟩,
   ⟨areaIndex (1,2,5),true,(170161/500000)⟩, ⟨areaIndex (4,5,7),true,(98009/250000)⟩, ⟨areaIndex (2,5,8),true,(329281/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(286359/1000000)⟩, ⟨areaIndex (1,2,3),true,(170161/500000)⟩, ⟨areaIndex (0,2,8),true,(287837/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(51611/500000)⟩, ⟨areaIndex (3,5,8),true,(106619/1000000)⟩, ⟨areaIndex (0,4,8),true,(12199/100000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[28, 141, 13, 11, 19, 142, 1],⟨areaIndex (3,8,9),true,(66857/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[107, 11, 6, 1, 178, 22, 176],⟨areaIndex (0,1,8),true,(9871/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[135, 6, 150, 27, 141, 172, 171],⟨areaIndex (0,3,7),false,(317779/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[136, 7, 151, 28, 141, 169],⟨areaIndex (0,4,7),false,(640361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[6, 16, 150, 152, 7, 10],⟨areaIndex (1,2,7),true,(101343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 17, 151, 153, 156, 19],⟨areaIndex (2,4,7),true,(134563/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[152, 15],⟨areaIndex (0,2,3),true,(21971/31250)⟩⟩, .regular ⟨.polynomial 28,[153, 16],⟨areaIndex (2,3,5),true,(21971/31250)⟩⟩,
   .regular ⟨.polynomial 29,[6, 176, 165],⟨areaIndex (0,1,3),true,(19171/50000)⟩⟩, .regular ⟨.polynomial 30,[148, 177, 9],⟨areaIndex (0,2,8),false,(589133/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[178, 173, 9],⟨areaIndex (0,3,9),true,(159857/500000)⟩⟩, .regular ⟨.polynomial 38,[6, 167, 157],⟨areaIndex (1,2,8),true,(287343/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(287343/1000000)⟩, ⟨areaIndex (0,3,9),true,(159857/500000)⟩, ⟨areaIndex (0,2,8),false,(589133/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(19171/50000)⟩, ⟨areaIndex (2,3,5),true,(21971/31250)⟩, ⟨areaIndex (0,2,3),true,(21971/31250)⟩,
   ⟨areaIndex (2,4,7),true,(134563/1000000)⟩, ⟨areaIndex (1,2,7),true,(101343/1000000)⟩, ⟨areaIndex (0,4,7),false,(640361/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(317779/500000)⟩, ⟨areaIndex (0,1,8),true,(9871/50000)⟩, ⟨areaIndex (3,8,9),true,(66857/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 39,[15, 158, 0, 160, 14],⟨areaIndex (1,2,7),true,(50751/500000)⟩⟩, .regular ⟨.polynomial 6,[5, 159, 13, 161, 15],⟨areaIndex (2,3,7),true,(18427/125000)⟩⟩,
   .regular ⟨.polynomial 34,[189, 165, 180, 17, 149],⟨areaIndex (0,2,5),true,(109113/1000000)⟩⟩, .regular ⟨.polynomial 10,[9, 183, 156, 8, 161, 185, 12],⟨areaIndex (2,4,8),true,(138571/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[188, 173, 162, 7, 24, 174, 153],⟨areaIndex (0,7,8),true,(51207/500000)⟩⟩, .regular ⟨.polynomial 11,[165, 174, 163, 176, 22, 175, 154],⟨areaIndex (5,7,8),true,(28659/200000)⟩⟩,
   .regular ⟨.polynomial 14,[188, 23, 161, 3, 186, 169, 124],⟨areaIndex (0,4,8),true,(1907/15625)⟩⟩, .regular ⟨.polynomial 36,[170, 187, 185, 19, 4, 162, 157],⟨areaIndex (3,5,8),true,(106719/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[175, 2, 165, 166, 12, 161, 153],⟨areaIndex (3,7,8),true,(25807/250000)⟩⟩, .regular ⟨.polynomial 37,[193, 4, 167],⟨areaIndex (0,2,8),true,(144207/500000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 180, 8],⟨areaIndex (1,2,3),true,(170959/500000)⟩⟩, .regular ⟨.polynomial 40,[10, 179, 169],⟨areaIndex (1,2,8),true,(143751/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(143751/500000)⟩, ⟨areaIndex (1,2,3),true,(170959/500000)⟩, ⟨areaIndex (0,2,8),true,(144207/500000)⟩,
   ⟨areaIndex (3,7,8),true,(25807/250000)⟩, ⟨areaIndex (3,5,8),true,(106719/1000000)⟩, ⟨areaIndex (0,4,8),true,(1907/15625)⟩,
   ⟨areaIndex (5,7,8),true,(28659/200000)⟩, ⟨areaIndex (0,7,8),true,(51207/500000)⟩, ⟨areaIndex (2,4,8),true,(138571/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(109113/1000000)⟩, ⟨areaIndex (2,3,7),true,(18427/125000)⟩, ⟨areaIndex (1,2,7),true,(50751/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 22,[172, 170, 6],⟨areaIndex (2,5,8),true,(65859/200000)⟩⟩, .regular ⟨.polynomial 23,[129, 166, 7],⟨areaIndex (4,5,7),true,(7841/20000)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (1,2,5),true,(170959/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[166, 27, 195, 5, 12, 133],⟨areaIndex (2,5,8),false,(287203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[18, 174, 11, 200, 17, 180, 27],⟨areaIndex (3,7,9),true,(27043/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[25, 170, 12, 10, 22, 184, 15],⟨areaIndex (2,3,8),true,(208857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[26, 171, 13, 11, 19, 172, 1],⟨areaIndex (3,8,9),true,(133971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[137, 11, 6, 1, 208, 22, 206],⟨areaIndex (0,1,8),true,(198439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[165, 6, 180, 26, 171, 202, 201],⟨areaIndex (0,3,7),false,(635011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[166, 7, 181, 27, 171, 199],⟨areaIndex (0,4,7),false,(639819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[6, 16, 180, 182, 7, 10],⟨areaIndex (1,2,7),true,(101907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 17, 181, 183, 186, 19],⟨areaIndex (2,4,7),true,(67399/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(67399/500000)⟩, ⟨areaIndex (1,2,7),true,(101907/1000000)⟩, ⟨areaIndex (0,4,7),false,(639819/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(635011/1000000)⟩, ⟨areaIndex (0,1,8),true,(198439/1000000)⟩, ⟨areaIndex (3,8,9),true,(133971/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(208857/1000000)⟩, ⟨areaIndex (3,7,9),true,(27043/200000)⟩, ⟨areaIndex (2,5,8),false,(287203/500000)⟩,
   ⟨areaIndex (1,2,5),true,(170959/500000)⟩, ⟨areaIndex (4,5,7),true,(7841/20000)⟩, ⟨areaIndex (2,5,8),true,(65859/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 27,[182, 15],⟨areaIndex (0,2,3),true,(351539/500000)⟩⟩, .regular ⟨.polynomial 28,[183, 16],⟨areaIndex (2,3,5),true,(351539/500000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 206, 195],⟨areaIndex (0,1,3),true,(384439/1000000)⟩⟩, .regular ⟨.polynomial 30,[178, 207, 9],⟨areaIndex (0,2,8),false,(588789/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[208, 203, 9],⟨areaIndex (0,3,9),true,(319971/1000000)⟩⟩, .regular ⟨.polynomial 38,[6, 197, 187],⟨areaIndex (1,2,8),true,(287907/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 188, 0, 190, 14],⟨areaIndex (1,2,7),true,(25493/250000)⟩⟩, .regular ⟨.polynomial 6,[5, 189, 13, 191, 15],⟨areaIndex (2,3,7),true,(2307/15625)⟩⟩,
   .regular ⟨.polynomial 34,[219, 195, 210, 17, 179],⟨areaIndex (0,2,5),true,(109281/1000000)⟩⟩, .regular ⟨.polynomial 10,[9, 213, 186, 8, 191, 215, 12],⟨areaIndex (2,4,8),true,(5549/40000)⟩⟩,
   .regular ⟨.polynomial 35,[218, 203, 192, 7, 24, 204, 183],⟨areaIndex (0,7,8),true,(25657/250000)⟩⟩, .regular ⟨.polynomial 11,[195, 204, 193, 206, 22, 205, 184],⟨areaIndex (5,7,8),true,(143297/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(143297/1000000)⟩, ⟨areaIndex (0,7,8),true,(25657/250000)⟩, ⟨areaIndex (2,4,8),true,(5549/40000)⟩,
   ⟨areaIndex (0,2,5),true,(109281/1000000)⟩, ⟨areaIndex (2,3,7),true,(2307/15625)⟩, ⟨areaIndex (1,2,7),true,(25493/250000)⟩,
   ⟨areaIndex (1,2,8),true,(287907/1000000)⟩, ⟨areaIndex (0,3,9),true,(319971/1000000)⟩, ⟨areaIndex (0,2,8),false,(588789/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(384439/1000000)⟩, ⟨areaIndex (2,3,5),true,(351539/500000)⟩, ⟨areaIndex (0,2,3),true,(351539/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 14,[218, 23, 191, 3, 216, 199, 154],⟨areaIndex (0,4,8),true,(122067/1000000)⟩⟩, .regular ⟨.polynomial 36,[200, 217, 215, 19, 4, 192, 187],⟨areaIndex (3,5,8),true,(106773/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[205, 2, 195, 196, 12, 191, 183],⟨areaIndex (3,7,8),true,(103229/1000000)⟩⟩, .regular ⟨.polynomial 37,[223, 4, 197],⟨areaIndex (0,2,8),true,(72157/250000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 210, 8],⟨areaIndex (1,2,3),true,(17131/50000)⟩⟩, .regular ⟨.polynomial 40,[10, 209, 199],⟨areaIndex (1,2,8),true,(71993/250000)⟩⟩,
   .regular ⟨.polynomial 22,[202, 200, 6],⟨areaIndex (2,5,8),true,(329297/1000000)⟩⟩, .regular ⟨.polynomial 23,[159, 196, 7],⟨areaIndex (4,5,7),true,(98013/250000)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (1,2,5),true,(17131/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[196, 27, 225, 5, 12, 163],⟨areaIndex (2,5,8),false,(286987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[18, 204, 11, 230, 17, 210, 27],⟨areaIndex (3,7,9),true,(135321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[25, 200, 12, 10, 22, 214, 15],⟨areaIndex (2,3,8),true,(10449/50000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(10449/50000)⟩, ⟨areaIndex (3,7,9),true,(135321/1000000)⟩, ⟨areaIndex (2,5,8),false,(286987/500000)⟩,
   ⟨areaIndex (1,2,5),true,(17131/50000)⟩, ⟨areaIndex (4,5,7),true,(98013/250000)⟩, ⟨areaIndex (2,5,8),true,(329297/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(71993/250000)⟩, ⟨areaIndex (1,2,3),true,(17131/50000)⟩, ⟨areaIndex (0,2,8),true,(72157/250000)⟩,
   ⟨areaIndex (3,7,8),true,(103229/1000000)⟩, ⟨areaIndex (3,5,8),true,(106773/1000000)⟩, ⟨areaIndex (0,4,8),true,(122067/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[26, 201, 13, 11, 19, 202, 1],⟨areaIndex (3,8,9),true,(26813/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[167, 11, 6, 1, 238, 22, 236],⟨areaIndex (0,1,8),true,(19881/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[195, 6, 210, 26, 201, 232, 231],⟨areaIndex (0,3,7),false,(634749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[196, 7, 211, 27, 201, 229],⟨areaIndex (0,4,7),false,(639559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[6, 16, 210, 212, 7, 10],⟨areaIndex (1,2,7),true,(102173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[7, 17, 211, 213, 27, 5],⟨areaIndex (2,3,7),true,(147779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 18, 212, 214, 217, 20],⟨areaIndex (2,4,7),true,(33731/250000)⟩⟩, .regular ⟨.polynomial 27,[213, 16],⟨areaIndex (0,2,3),true,(703079/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[214, 17],⟨areaIndex (2,3,5),true,(703079/1000000)⟩⟩, .regular ⟨.polynomial 29,[7, 237, 226],⟨areaIndex (0,1,3),true,(38481/100000)⟩⟩,
   .regular ⟨.polynomial 30,[209, 238, 10],⟨areaIndex (0,2,8),false,(294333/500000)⟩⟩, .regular ⟨.polynomial 31,[239, 234, 10],⟨areaIndex (0,3,9),true,(64013/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(64013/200000)⟩, ⟨areaIndex (0,2,8),false,(294333/500000)⟩, ⟨areaIndex (0,1,3),true,(38481/100000)⟩,
   ⟨areaIndex (2,3,5),true,(703079/1000000)⟩, ⟨areaIndex (0,2,3),true,(703079/1000000)⟩, ⟨areaIndex (2,4,7),true,(33731/250000)⟩,
   ⟨areaIndex (2,3,7),true,(147779/1000000)⟩, ⟨areaIndex (1,2,7),true,(102173/1000000)⟩, ⟨areaIndex (0,4,7),false,(639559/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(634749/1000000)⟩, ⟨areaIndex (0,1,8),true,(19881/100000)⟩, ⟨areaIndex (3,8,9),true,(26813/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 38,[7, 228, 218],⟨areaIndex (1,2,8),true,(288173/1000000)⟩⟩, .regular ⟨.polynomial 39,[16, 219, 0, 221, 15],⟨areaIndex (1,2,7),true,(51103/500000)⟩⟩,
   .regular ⟨.polynomial 34,[249, 225, 240, 17, 209],⟨areaIndex (0,2,5),true,(21871/200000)⟩⟩, .regular ⟨.polynomial 10,[8, 243, 216, 7, 221, 245, 12],⟨areaIndex (2,4,8),true,(138801/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[248, 233, 222, 6, 24, 234, 213],⟨areaIndex (0,7,8),true,(102707/1000000)⟩⟩, .regular ⟨.polynomial 14,[247, 22, 220, 2, 245, 228, 183],⟨areaIndex (0,4,8),true,(4883/40000)⟩⟩,
   .regular ⟨.polynomial 36,[229, 246, 244, 18, 3, 221, 216],⟨areaIndex (3,5,8),true,(53397/500000)⟩⟩, .regular ⟨.polynomial 37,[251, 2, 225],⟨areaIndex (0,2,8),true,(288707/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 238, 14],⟨areaIndex (1,2,3),true,(68597/200000)⟩⟩, .regular ⟨.polynomial 40,[7, 237, 227],⟨areaIndex (1,2,8),true,(144103/500000)⟩⟩,
   .regular ⟨.polynomial 24,[1],⟨areaIndex (1,2,5),true,(68597/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[222, 23, 251, 3, 8, 189],⟨areaIndex (2,5,8),false,(573817/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(573817/1000000)⟩, ⟨areaIndex (1,2,5),true,(68597/200000)⟩, ⟨areaIndex (1,2,8),true,(144103/500000)⟩,
   ⟨areaIndex (1,2,3),true,(68597/200000)⟩, ⟨areaIndex (0,2,8),true,(288707/1000000)⟩, ⟨areaIndex (3,5,8),true,(53397/500000)⟩,
   ⟨areaIndex (0,4,8),true,(4883/40000)⟩, ⟨areaIndex (0,7,8),true,(102707/1000000)⟩, ⟨areaIndex (2,4,8),true,(138801/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(21871/200000)⟩, ⟨areaIndex (1,2,7),true,(51103/500000)⟩, ⟨areaIndex (1,2,8),true,(288173/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[13, 230, 7, 256, 12, 236, 23],⟨areaIndex (3,7,9),true,(423/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[21, 226, 8, 7, 17, 240, 19],⟨areaIndex (2,3,8),true,(104521/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[22, 227, 9, 8, 14, 228, 1],⟨areaIndex (3,8,9),true,(134103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[193, 8, 32, 1, 264, 17, 262],⟨areaIndex (0,1,8),true,(39789/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[221, 32, 236, 21, 226, 254],⟨areaIndex (0,4,7),false,(31971/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 41, 235, 237, 6, 7],⟨areaIndex (1,2,7),true,(51149/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 42, 236, 238, 21, 4],⟨areaIndex (2,3,7),true,(147829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 43, 237, 239, 242, 15],⟨areaIndex (2,4,7),true,(67487/500000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 260, 249],⟨areaIndex (0,1,3),true,(76989/200000)⟩⟩, .regular ⟨.polynomial 30,[232, 261, 7],⟨areaIndex (0,2,8),false,(147151/250000)⟩⟩,
   .regular ⟨.polynomial 31,[262, 257, 7],⟨areaIndex (0,3,9),true,(320103/1000000)⟩⟩, .regular ⟨.polynomial 38,[5, 251, 241],⟨areaIndex (1,2,8),true,(144149/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(144149/500000)⟩, ⟨areaIndex (0,3,9),true,(320103/1000000)⟩, ⟨areaIndex (0,2,8),false,(147151/250000)⟩,
   ⟨areaIndex (0,1,3),true,(76989/200000)⟩, ⟨areaIndex (2,4,7),true,(67487/500000)⟩, ⟨areaIndex (2,3,7),true,(147829/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(51149/500000)⟩, ⟨areaIndex (0,4,7),false,(31971/50000)⟩, ⟨areaIndex (0,1,8),true,(39789/200000)⟩,
   ⟨areaIndex (3,8,9),true,(134103/1000000)⟩, ⟨areaIndex (2,3,8),true,(104521/500000)⟩, ⟨areaIndex (3,7,9),true,(423/3125)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 39,[13, 242, 0, 244, 12],⟨areaIndex (1,2,7),true,(102313/1000000)⟩⟩, .regular ⟨.polynomial 34,[272, 248, 263, 14, 232],⟨areaIndex (0,2,5),true,(54697/500000)⟩⟩,
   .regular ⟨.polynomial 35,[270, 255, 244, 5, 18, 256, 235],⟨areaIndex (0,7,8),true,(20547/200000)⟩⟩, .regular ⟨.polynomial 14,[269, 44, 242, 1, 267, 250, 205],⟨areaIndex (0,4,8),true,(122079/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[251, 268, 266, 14, 2, 243, 238],⟨areaIndex (3,5,8),true,(26701/250000)⟩⟩, .regular ⟨.polynomial 37,[273, 2, 247],⟨areaIndex (0,2,8),true,(57747/200000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 260, 11],⟨areaIndex (1,2,3),true,(171571/500000)⟩⟩, .regular ⟨.polynomial 40,[6, 259, 249],⟨areaIndex (1,2,8),true,(288313/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[1],⟨areaIndex (1,2,5),true,(171571/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[244, 19, 273, 3, 7, 211],⟨areaIndex (2,5,8),false,(573737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[12, 252, 7, 278, 11, 258, 19],⟨areaIndex (3,7,9),true,(8461/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[18, 248, 8, 7, 39, 262, 16],⟨areaIndex (2,3,8),true,(13067/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(13067/62500)⟩, ⟨areaIndex (3,7,9),true,(8461/62500)⟩, ⟨areaIndex (2,5,8),false,(573737/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(171571/500000)⟩, ⟨areaIndex (1,2,8),true,(288313/1000000)⟩, ⟨areaIndex (1,2,3),true,(171571/500000)⟩,
   ⟨areaIndex (0,2,8),true,(57747/200000)⟩, ⟨areaIndex (3,5,8),true,(26701/250000)⟩, ⟨areaIndex (0,4,8),true,(122079/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(20547/200000)⟩, ⟨areaIndex (0,2,5),true,(54697/500000)⟩, ⟨areaIndex (1,2,7),true,(102313/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[19, 249, 9, 8, 13, 250, 1],⟨areaIndex (3,8,9),true,(134121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[215, 8, 54, 1, 286, 16, 284],⟨areaIndex (0,1,8),true,(99497/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[243, 54, 258, 18, 248, 276],⟨areaIndex (0,4,7),false,(127873/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 63, 257, 259, 6, 7],⟨areaIndex (1,2,7),true,(20471/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 64, 258, 260, 43, 4],⟨areaIndex (2,3,7),true,(29571/200000)⟩⟩, .regular ⟨.polynomial 29,[3, 281, 270],⟨areaIndex (0,1,3),true,(192497/500000)⟩⟩,
   .regular ⟨.polynomial 30,[253, 282, 6],⟨areaIndex (0,2,8),false,(294287/500000)⟩⟩, .regular ⟨.polynomial 31,[283, 278, 6],⟨areaIndex (0,3,9),true,(320121/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 272, 262],⟨areaIndex (1,2,8),true,(57671/200000)⟩⟩, .regular ⟨.polynomial 39,[12, 263, 0, 265, 11],⟨areaIndex (1,2,7),true,(51181/500000)⟩⟩,
   .regular ⟨.polynomial 34,[293, 269, 284, 13, 253],⟨areaIndex (0,2,5),true,(10941/100000)⟩⟩, .regular ⟨.polynomial 35,[291, 276, 265, 5, 17, 277, 256],⟨areaIndex (0,7,8),true,(51373/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(51373/500000)⟩, ⟨areaIndex (0,2,5),true,(10941/100000)⟩, ⟨areaIndex (1,2,7),true,(51181/500000)⟩,
   ⟨areaIndex (1,2,8),true,(57671/200000)⟩, ⟨areaIndex (0,3,9),true,(320121/1000000)⟩, ⟨areaIndex (0,2,8),false,(294287/500000)⟩,
   ⟨areaIndex (0,1,3),true,(192497/500000)⟩, ⟨areaIndex (2,3,7),true,(29571/200000)⟩, ⟨areaIndex (1,2,7),true,(20471/200000)⟩,
   ⟨areaIndex (0,4,7),false,(127873/200000)⟩, ⟨areaIndex (0,1,8),true,(99497/500000)⟩, ⟨areaIndex (3,8,9),true,(134121/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 14,[290, 65, 263, 1, 288, 271, 226],⟨areaIndex (0,4,8),true,(763/6250)⟩⟩, .regular ⟨.polynomial 36,[272, 289, 287, 13, 2, 264, 259],⟨areaIndex (3,5,8),true,(106809/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[294, 2, 268],⟨areaIndex (0,2,8),true,(144373/500000)⟩⟩, .regular ⟨.polynomial 20,[5, 281, 10],⟨areaIndex (1,2,3),true,(343217/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 280, 270],⟨areaIndex (1,2,8),true,(144181/500000)⟩⟩, .regular ⟨.polynomial 24,[1],⟨areaIndex (1,2,5),true,(343217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[265, 18, 294, 3, 7, 232],⟨areaIndex (2,5,8),false,(573699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[12, 273, 7, 299, 11, 279, 18],⟨areaIndex (3,7,9),true,(16923/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[17, 269, 8, 7, 60, 283, 15],⟨areaIndex (2,3,8),true,(52271/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[18, 270, 9, 8, 13, 271, 1],⟨areaIndex (3,8,9),true,(134129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[236, 8, 75, 1, 307, 16, 305],⟨areaIndex (0,1,8),true,(199011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[4, 83, 277, 279, 5, 6],⟨areaIndex (1,2,7),true,(51191/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(51191/500000)⟩, ⟨areaIndex (0,1,8),true,(199011/1000000)⟩, ⟨areaIndex (3,8,9),true,(134129/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(52271/250000)⟩, ⟨areaIndex (3,7,9),true,(16923/125000)⟩, ⟨areaIndex (2,5,8),false,(573699/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(343217/1000000)⟩, ⟨areaIndex (1,2,8),true,(144181/500000)⟩, ⟨areaIndex (1,2,3),true,(343217/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(144373/500000)⟩, ⟨areaIndex (3,5,8),true,(106809/1000000)⟩, ⟨areaIndex (0,4,8),true,(763/6250)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[5, 84, 278, 280, 63, 3],⟨areaIndex (2,3,7),true,(147867/1000000)⟩⟩, .regular ⟨.polynomial 29,[2, 301, 290],⟨areaIndex (0,1,3),true,(385011/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[302, 297, 4],⟨areaIndex (0,3,9),true,(320129/1000000)⟩⟩, .regular ⟨.polynomial 38,[3, 291, 281],⟨areaIndex (1,2,8),true,(144191/500000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 282, 0, 284, 9],⟨areaIndex (1,2,7),true,(20477/200000)⟩⟩, .regular ⟨.polynomial 34,[312, 288, 303, 11, 272],⟨areaIndex (0,2,5),true,(54709/500000)⟩⟩,
   .regular ⟨.polynomial 35,[310, 295, 284, 4, 15, 296, 275],⟨areaIndex (0,7,8),true,(102749/1000000)⟩⟩, .regular ⟨.polynomial 37,[311, 0, 285],⟨areaIndex (0,2,8),true,(288749/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[3, 298, 7],⟨areaIndex (1,2,3),true,(85813/250000)⟩⟩, .regular ⟨.polynomial 40,[4, 297, 287],⟨areaIndex (1,2,8),true,(57677/200000)⟩⟩,
   .regular ⟨.polynomial 24,[1],⟨areaIndex (1,2,5),true,(85813/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[282, 14, 311, 3, 5, 249],⟨areaIndex (2,5,8),false,(573683/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(573683/1000000)⟩, ⟨areaIndex (1,2,5),true,(85813/250000)⟩, ⟨areaIndex (1,2,8),true,(57677/200000)⟩,
   ⟨areaIndex (1,2,3),true,(85813/250000)⟩, ⟨areaIndex (0,2,8),true,(288749/1000000)⟩, ⟨areaIndex (0,7,8),true,(102749/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(54709/500000)⟩, ⟨areaIndex (1,2,7),true,(20477/200000)⟩, ⟨areaIndex (1,2,8),true,(144191/500000)⟩,
   ⟨areaIndex (0,3,9),true,(320129/1000000)⟩, ⟨areaIndex (0,1,3),true,(385011/1000000)⟩, ⟨areaIndex (2,3,7),true,(147867/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[0, 96, 290, 292, 1, 2],⟨areaIndex (1,2,7),true,(51197/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(51197/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(703079/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(320129/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(51197/500000)⟩, ⟨areaIndex (1,2,8),true,(57677/200000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,5,8),true,(329297/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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
  have hb17 := replay_sound hs hx hr hb16 steps16_checked
  have hb18 := replay_sound hs hx hr hb17 steps17_checked
  have hb19 := replay_sound hs hx hr hb18 steps18_checked
  have hb20 := replay_sound hs hx hr hb19 steps19_checked
  have hb21 := replay_sound hs hx hr hb20 steps20_checked
  have hb22 := replay_sound hs hx hr hb21 steps21_checked
  have hb23 := replay_sound hs hx hr hb22 steps22_checked
  have hb24 := replay_sound hs hx hr hb23 steps23_checked
  have hsub : exported.all (state23.contains) = true := by decide +kernel
  intro e he
  exact hb24 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmmpmStage1
