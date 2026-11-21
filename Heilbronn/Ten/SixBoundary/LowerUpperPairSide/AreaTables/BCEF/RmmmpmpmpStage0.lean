module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmmmpmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmpmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((461863/1000000),(881577/1000000)), ((60673/100000),(907/1000)), ((21139/200000),(83737/100000)), ((60673/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(783279/1000000)), ((119863/1000000),(56143/100000)), ((269773/1000000),(907/1000)), ((35959/100000),(801157/1000000)), ((127103/200000),(1)), ((119863/1000000),(367091/500000))]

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
   Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(85475528689/100000000000)⟩, ⟨areaIndex (2,3,5),false,(957046741/1000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,9),false,(142409649631/250000000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(60673/100000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(115459203/1000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (85475528689/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (957046741/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (142409649631/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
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
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (60673/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (115459203/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,0,2,3,9⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 0 1 2 3 5 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 2 1 3 7 9

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 3 0 2 7 8

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 3 2 4 5 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 3 2 5 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 7 0 2 3 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 3 5 1 2 4 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (0,1,3,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,2,7,8)

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,3,7,8)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (1,2,3,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,3,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,4,5,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,5,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (3,5,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def terms21 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,1,3) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,2,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,2,3) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,3,4) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,4,5) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (3,4,7) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 2 5 0 1 3 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 2 5 1 3 4 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 4 8 1 2 3 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,2,4,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,2,4) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (0,2,3,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 2 5 1 3 7 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (1,2,7,8)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (1,2,7,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[46, 26, 45, 30, 4],⟨areaIndex (0,1,9),true,(997/8000)⟩⟩, .regular ⟨.polynomial 1,[47, 23, 43, 31, 6],⟨areaIndex (1,2,3),true,(145731/500000)⟩⟩,
   .regular ⟨.polynomial 2,[26, 20, 25, 22, 2],⟨areaIndex (2,3,7),true,(21173/200000)⟩⟩, .regular ⟨.polynomial 3,[45, 30, 40, 1, 10],⟨areaIndex (2,3,8),true,(111159/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[3, 26, 40, 34, 9],⟨areaIndex (1,3,9),true,(128863/1000000)⟩⟩, .regular ⟨.polynomial 5,[17, 51, 22, 50, 1, 49, 6],⟨areaIndex (0,1,8),true,(101173/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[16, 52, 31, 48, 1, 47, 11],⟨areaIndex (1,3,7),true,(12273/100000)⟩⟩, .regular ⟨.polynomial 7,[48, 34, 23, 52, 47, 0, 11],⟨areaIndex (0,7,8),true,(99189/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[29, 1, 26, 37, 28, 36, 12],⟨areaIndex (4,5,7),true,(5251/31250)⟩⟩, .regular ⟨.polynomial 9,[27, 36, 25, 37, 26, 2, 13],⟨areaIndex (5,7,8),true,(143107/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[52, 35, 32, 53, 46, 42, 15],⟨areaIndex (1,3,7),true,(2857/20000)⟩⟩, .regular ⟨.polynomial 11,[44, 23, 30, 39, 42, 25, 12],⟨areaIndex (1,4,8),true,(113181/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(113181/1000000)⟩, ⟨areaIndex (1,3,7),true,(2857/20000)⟩, ⟨areaIndex (5,7,8),true,(143107/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(5251/31250)⟩, ⟨areaIndex (0,7,8),true,(99189/1000000)⟩, ⟨areaIndex (1,3,7),true,(12273/100000)⟩,
   ⟨areaIndex (0,1,8),true,(101173/1000000)⟩, ⟨areaIndex (1,3,9),true,(128863/1000000)⟩, ⟨areaIndex (2,3,8),true,(111159/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(21173/200000)⟩, ⟨areaIndex (1,2,3),true,(145731/500000)⟩, ⟨areaIndex (0,1,9),true,(997/8000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[6, 49, 39],⟨areaIndex (0,1,3),true,(287173/1000000)⟩⟩, .regular ⟨.polynomial 13,[54, 5, 29],⟨areaIndex (0,2,8),true,(285189/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[51, 6, 25],⟨areaIndex (0,3,7),true,(285189/1000000)⟩⟩, .regular ⟨.polynomial 15,[47, 4, 12],⟨areaIndex (1,2,3),true,(68343/200000)⟩⟩,
   .regular ⟨.polynomial 16,[43, 4, 29],⟨areaIndex (1,3,4),true,(299181/1000000)⟩⟩, .regular ⟨.polynomial 17,[13, 36, 30],⟨areaIndex (2,3,4),true,(297159/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[38, 36, 9],⟨areaIndex (2,4,5),true,(22127/62500)⟩⟩, .regular ⟨.polynomial 19,[37, 35, 9],⟨areaIndex (2,5,8),true,(329107/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[32, 31, 10],⟨areaIndex (3,5,7),true,(329107/1000000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (1,2,5),true,(68343/200000)⟩⟩,
   .regular ⟨.polynomial 22,[36],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 23,[5],⟨areaIndex (2,4,5),false,(702841/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(702841/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(68343/200000)⟩,
   ⟨areaIndex (3,5,7),true,(329107/1000000)⟩, ⟨areaIndex (2,5,8),true,(329107/1000000)⟩, ⟨areaIndex (2,4,5),true,(22127/62500)⟩,
   ⟨areaIndex (2,3,4),true,(297159/1000000)⟩, ⟨areaIndex (1,3,4),true,(299181/1000000)⟩, ⟨areaIndex (1,2,3),true,(68343/200000)⟩,
   ⟨areaIndex (0,3,7),true,(285189/1000000)⟩, ⟨areaIndex (0,2,8),true,(285189/1000000)⟩, ⟨areaIndex (0,1,3),true,(287173/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[31, 51, 61, 18, 70, 30],⟨areaIndex (0,2,8),false,(169807/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[32, 52, 62, 19, 67, 9],⟨areaIndex (2,3,8),true,(116827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[32, 23, 11, 67, 61, 7, 40],⟨areaIndex (4,5,7),true,(176583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,1, false⟩,[33, 1, 64, 13, 73, 14],⟨areaIndex (0,1,8),true,(20333/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[34, 2, 65, 14, 63, 9, 42],⟨areaIndex (4,5,8),true,(1879/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,3, false⟩,[4, 45, 21, 70, 71, 3],⟨areaIndex (2,3,7),true,(55509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[33, 45, 55, 62, 17, 72, 66],⟨areaIndex (0,3,7),true,(348087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[34, 46, 56, 63, 3, 17, 65],⟨areaIndex (0,7,8),true,(125791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[35, 47, 57, 64, 59, 6, 41],⟨areaIndex (3,7,8),true,(9689/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 12, 51, 3, 79, 20, 77],⟨areaIndex (0,1,7),true,(112909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[11, 46, 14, 8, 80, 21, 78],⟨areaIndex (0,1,8),true,(2554/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[11, 8, 53, 55, 41, 74, 73],⟨areaIndex (0,3,7),false,(313681/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(313681/500000)⟩, ⟨areaIndex (0,1,8),true,(2554/15625)⟩, ⟨areaIndex (0,1,7),true,(112909/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(9689/100000)⟩, ⟨areaIndex (0,7,8),true,(125791/1000000)⟩, ⟨areaIndex (0,3,7),true,(348087/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(55509/500000)⟩, ⟨areaIndex (4,5,8),true,(1879/15625)⟩, ⟨areaIndex (0,1,8),true,(20333/200000)⟩,
   ⟨areaIndex (4,5,7),true,(176583/1000000)⟩, ⟨areaIndex (2,3,8),true,(116827/1000000)⟩, ⟨areaIndex (0,2,8),false,(169807/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 9, 54, 56, 18, 59],⟨areaIndex (2,3,7),true,(2623/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 10, 55, 57, 14, 51],⟨areaIndex (3,5,7),false,(327333/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[0, 28, 5, 50, 61, 1],⟨areaIndex (2,3,8),true,(60671/500000)⟩⟩, .regular ⟨.polynomial 24,[55, 6],⟨areaIndex (0,2,3),true,(34837/50000)⟩⟩,
   .regular ⟨.polynomial 25,[56, 7],⟨areaIndex (2,3,5),true,(34837/50000)⟩⟩, .regular ⟨.polynomial 26,[6, 78, 68],⟨areaIndex (0,1,3),true,(21841/62500)⟩⟩,
   .regular ⟨.polynomial 27,[83, 10, 58],⟨areaIndex (0,2,8),true,(311791/1000000)⟩⟩, .regular ⟨.polynomial 28,[75, 32, 6],⟨areaIndex (1,2,3),true,(367/1000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 63, 57],⟨areaIndex (2,3,4),true,(153671/500000)⟩⟩, .regular ⟨.polynomial 30,[65, 63, 18],⟨areaIndex (2,4,5),true,(362583/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[59, 13, 54],⟨areaIndex (3,4,7),true,(28289/100000)⟩⟩, .regular ⟨.polynomial 2,[2, 65, 6, 67, 23],⟨areaIndex (2,3,7),true,(6643/50000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(6643/50000)⟩, ⟨areaIndex (3,4,7),true,(28289/100000)⟩, ⟨areaIndex (2,4,5),true,(362583/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(153671/500000)⟩, ⟨areaIndex (1,2,3),true,(367/1000)⟩, ⟨areaIndex (0,2,8),true,(311791/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(21841/62500)⟩, ⟨areaIndex (2,3,5),true,(34837/50000)⟩, ⟨areaIndex (0,2,3),true,(34837/50000)⟩,
   ⟨areaIndex (2,3,8),true,(60671/500000)⟩, ⟨areaIndex (3,5,7),false,(327333/500000)⟩, ⟨areaIndex (2,3,7),true,(2623/20000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[8, 15, 85, 0, 12],⟨areaIndex (2,3,8),true,(127299/1000000)⟩⟩, .regular ⟨.polynomial 33,[93, 8, 87, 27, 51],⟨areaIndex (0,2,5),true,(19507/200000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 64, 85, 9, 26],⟨areaIndex (0,3,5),true,(52549/500000)⟩⟩, .regular ⟨.polynomial 8,[5, 40, 69, 34, 71, 79, 55],⟨areaIndex (4,5,7),true,(196029/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[70, 79, 68, 80, 32, 41, 56],⟨areaIndex (5,7,8),true,(161509/1000000)⟩⟩, .regular ⟨.polynomial 10,[13, 78, 75, 19, 89, 85, 58],⟨areaIndex (1,3,7),true,(29177/200000)⟩⟩,
   .regular ⟨.polynomial 35,[12, 34, 81, 4, 91, 32, 31],⟨areaIndex (0,1,8),true,(171839/1000000)⟩⟩, .regular ⟨.polynomial 36,[38, 73, 8, 33, 1, 9, 32],⟨areaIndex (1,4,7),true,(7823/40000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 27, 84, 75, 34, 69, 33],⟨areaIndex (1,4,8),true,(36477/250000)⟩⟩, .regular ⟨.polynomial 12,[2, 94, 84],⟨areaIndex (0,1,3),true,(357839/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[90, 4, 10],⟨areaIndex (1,2,3),true,(74349/200000)⟩⟩, .regular ⟨.polynomial 38,[91, 3, 79],⟨areaIndex (1,2,4),true,(15263/40000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(15263/40000)⟩, ⟨areaIndex (1,2,3),true,(74349/200000)⟩, ⟨areaIndex (0,1,3),true,(357839/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(36477/250000)⟩, ⟨areaIndex (1,4,7),true,(7823/40000)⟩, ⟨areaIndex (0,1,8),true,(171839/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(29177/200000)⟩, ⟨areaIndex (5,7,8),true,(161509/1000000)⟩, ⟨areaIndex (4,5,7),true,(196029/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(52549/500000)⟩, ⟨areaIndex (0,2,5),true,(19507/200000)⟩, ⟨areaIndex (2,3,8),true,(127299/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 16,[87, 3, 73],⟨areaIndex (1,3,4),true,(82977/250000)⟩⟩, .regular ⟨.polynomial 17,[12, 80, 74],⟨areaIndex (2,3,4),true,(313299/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[82, 80, 10],⟨areaIndex (2,4,5),true,(382029/1000000)⟩⟩, .regular ⟨.polynomial 19,[81, 79, 10],⟨areaIndex (2,5,8),true,(347509/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[76, 31, 11],⟨areaIndex (3,5,7),true,(351399/1000000)⟩⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (1,2,5),true,(74349/200000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (2,4,5),false,(686701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[73, 19, 36, 108, 102, 4, 81],⟨areaIndex (4,5,7),true,(205959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[74, 19, 105, 25, 103, 5, 82],⟨areaIndex (4,5,8),true,(6159/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[72, 84, 94, 101, 11, 29, 105],⟨areaIndex (0,3,7),true,(45009/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[73, 85, 95, 102, 15, 27, 104],⟨areaIndex (0,7,8),true,(141591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[74, 86, 96, 103, 98, 22, 80],⟨areaIndex (3,7,8),true,(98599/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(98599/1000000)⟩, ⟨areaIndex (0,7,8),true,(141591/1000000)⟩, ⟨areaIndex (0,3,7),true,(45009/125000)⟩,
   ⟨areaIndex (4,5,8),true,(6159/50000)⟩, ⟨areaIndex (4,5,7),true,(205959/1000000)⟩, ⟨areaIndex (2,4,5),false,(686701/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(74349/200000)⟩, ⟨areaIndex (3,5,7),true,(351399/1000000)⟩, ⟨areaIndex (2,5,8),true,(347509/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(382029/1000000)⟩, ⟨areaIndex (2,3,4),true,(313299/1000000)⟩, ⟨areaIndex (1,3,4),true,(82977/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[49, 7, 90, 24, 118, 14, 116],⟨areaIndex (0,1,7),true,(24031/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[50, 85, 9, 24, 119, 15, 117],⟨areaIndex (0,1,8),true,(19447/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 6, 92, 94, 80, 113, 23],⟨areaIndex (0,3,7),false,(38721/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[8, 7, 93, 95, 15, 9],⟨areaIndex (1,2,7),true,(51011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 8, 94, 96, 14, 35],⟨areaIndex (2,3,7),true,(136789/1000000)⟩⟩, .regular ⟨.polynomial 24,[93, 5],⟨areaIndex (0,2,3),true,(698449/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[94, 6],⟨areaIndex (2,3,5),true,(698449/1000000)⟩⟩, .regular ⟨.polynomial 26,[5, 116, 106],⟨areaIndex (0,1,3),true,(38047/100000)⟩⟩,
   .regular ⟨.polynomial 27,[121, 9, 96],⟨areaIndex (0,2,8),true,(327591/1000000)⟩⟩, .regular ⟨.polynomial 28,[5, 27, 4],⟨areaIndex (1,2,3),true,(48087/125000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 26, 102],⟨areaIndex (1,2,4),true,(390597/1000000)⟩⟩, .regular ⟨.polynomial 30,[103, 101, 15],⟨areaIndex (2,4,5),true,(391959/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(391959/1000000)⟩, ⟨areaIndex (1,2,4),true,(390597/1000000)⟩, ⟨areaIndex (1,2,3),true,(48087/125000)⟩,
   ⟨areaIndex (0,2,8),true,(327591/1000000)⟩, ⟨areaIndex (0,1,3),true,(38047/100000)⟩, ⟨areaIndex (2,3,5),true,(698449/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(698449/1000000)⟩, ⟨areaIndex (2,3,7),true,(136789/1000000)⟩, ⟨areaIndex (1,2,7),true,(51011/500000)⟩,
   ⟨areaIndex (0,3,7),false,(38721/62500)⟩, ⟨areaIndex (0,1,8),true,(19447/100000)⟩, ⟨areaIndex (0,1,7),true,(24031/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 31,[97, 12, 92],⟨areaIndex (3,4,7),true,(284599/1000000)⟩⟩, .regular ⟨.polynomial 40,[2, 103, 19, 105, 18],⟨areaIndex (1,2,7),true,(25811/250000)⟩⟩,
   .regular ⟨.polynomial 2,[24, 104, 7, 106, 19],⟨areaIndex (2,3,7),true,(137021/1000000)⟩⟩, .regular ⟨.polynomial 32,[9, 15, 124, 0, 12],⟨areaIndex (2,3,8),true,(65863/500000)⟩⟩,
   .regular ⟨.polynomial 33,[132, 9, 37, 22, 90],⟨areaIndex (0,2,5),true,(52529/500000)⟩⟩, .regular ⟨.polynomial 34,[0, 103, 124, 10, 22],⟨areaIndex (0,3,5),true,(108819/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 36, 108, 29, 110, 118, 94],⟨areaIndex (4,5,7),true,(13011/62500)⟩⟩, .regular ⟨.polynomial 9,[109, 118, 107, 119, 27, 37, 95],⟨areaIndex (5,7,8),true,(166817/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 117, 114, 19, 128, 6, 97],⟨areaIndex (1,3,7),true,(151203/1000000)⟩⟩, .regular ⟨.polynomial 35,[13, 29, 120, 4, 130, 27, 70],⟨areaIndex (0,1,8),true,(194663/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[33, 112, 9, 28, 1, 10, 71],⟨areaIndex (1,4,7),true,(216021/1000000)⟩⟩, .regular ⟨.polynomial 37,[13, 26, 123, 114, 29, 108, 72],⟨areaIndex (1,4,8),true,(76287/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(76287/500000)⟩, ⟨areaIndex (1,4,7),true,(216021/1000000)⟩, ⟨areaIndex (0,1,8),true,(194663/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(151203/1000000)⟩, ⟨areaIndex (5,7,8),true,(166817/1000000)⟩, ⟨areaIndex (4,5,7),true,(13011/62500)⟩,
   ⟨areaIndex (0,3,5),true,(108819/1000000)⟩, ⟨areaIndex (0,2,5),true,(52529/500000)⟩, ⟨areaIndex (2,3,8),true,(65863/500000)⟩,
   ⟨areaIndex (2,3,7),true,(137021/1000000)⟩, ⟨areaIndex (1,2,7),true,(25811/250000)⟩, ⟨areaIndex (3,4,7),true,(284599/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 12,[2, 133, 123],⟨areaIndex (0,1,3),true,(380663/1000000)⟩⟩, .regular ⟨.polynomial 15,[11, 4, 10],⟨areaIndex (1,2,3),true,(97867/250000)⟩⟩,
   .regular ⟨.polynomial 38,[12, 3, 118],⟨areaIndex (1,2,4),true,(82453/200000)⟩⟩, .regular ⟨.polynomial 16,[126, 3, 112],⟨areaIndex (1,3,4),true,(169287/500000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 119, 113],⟨areaIndex (2,3,4),true,(158863/500000)⟩⟩, .regular ⟨.polynomial 18,[121, 119, 10],⟨areaIndex (2,4,5),true,(6159/15625)⟩⟩,
   .regular ⟨.polynomial 19,[120, 118, 10],⟨areaIndex (2,5,8),true,(352817/1000000)⟩⟩, .regular ⟨.polynomial 20,[115, 31, 11],⟨areaIndex (3,5,7),true,(22401/62500)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (1,2,5),true,(97867/250000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (2,4,5),false,(341137/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[112, 19, 36, 147, 141, 4, 120],⟨areaIndex (4,5,7),true,(5369/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[113, 19, 144, 26, 142, 5, 121],⟨areaIndex (4,5,8),true,(3889/31250)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(3889/31250)⟩, ⟨areaIndex (4,5,7),true,(5369/25000)⟩, ⟨areaIndex (2,4,5),false,(341137/500000)⟩,
   ⟨areaIndex (1,2,5),true,(97867/250000)⟩, ⟨areaIndex (3,5,7),true,(22401/62500)⟩, ⟨areaIndex (2,5,8),true,(352817/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(6159/15625)⟩, ⟨areaIndex (2,3,4),true,(158863/500000)⟩, ⟨areaIndex (1,3,4),true,(169287/500000)⟩,
   ⟨areaIndex (1,2,4),true,(82453/200000)⟩, ⟨areaIndex (1,2,3),true,(97867/250000)⟩, ⟨areaIndex (0,1,3),true,(380663/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[111, 123, 133, 22, 11, 30, 144],⟨areaIndex (0,3,7),true,(364077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[112, 124, 134, 23, 15, 28, 143],⟨areaIndex (0,7,8),true,(147897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[113, 125, 135, 24, 137, 22, 119],⟨areaIndex (3,7,8),true,(49661/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[88, 7, 129, 24, 157, 14, 155],⟨areaIndex (0,1,7),true,(24499/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[89, 124, 9, 24, 158, 15, 156],⟨areaIndex (0,1,8),true,(204899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 6, 131, 133, 119, 152, 23],⟨areaIndex (0,3,7),false,(617269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[8, 7, 132, 134, 15, 9],⟨areaIndex (1,2,7),true,(21911/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 8, 133, 135, 14, 36],⟨areaIndex (2,3,7),true,(138513/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[132, 5],⟨areaIndex (0,2,3),true,(174793/250000)⟩⟩, .regular ⟨.polynomial 25,[133, 6],⟨areaIndex (2,3,5),true,(174793/250000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 155, 145],⟨areaIndex (0,1,3),true,(390899/1000000)⟩⟩, .regular ⟨.polynomial 27,[160, 9, 135],⟨areaIndex (0,2,8),true,(333897/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(333897/1000000)⟩, ⟨areaIndex (0,1,3),true,(390899/1000000)⟩, ⟨areaIndex (2,3,5),true,(174793/250000)⟩,
   ⟨areaIndex (0,2,3),true,(174793/250000)⟩, ⟨areaIndex (2,3,7),true,(138513/1000000)⟩, ⟨areaIndex (1,2,7),true,(21911/200000)⟩,
   ⟨areaIndex (0,3,7),false,(617269/1000000)⟩, ⟨areaIndex (0,1,8),true,(204899/1000000)⟩, ⟨areaIndex (0,1,7),true,(24499/200000)⟩,
   ⟨areaIndex (3,7,8),true,(49661/500000)⟩, ⟨areaIndex (0,7,8),true,(147897/1000000)⟩, ⟨areaIndex (0,3,7),true,(364077/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 28,[5, 27, 4],⟨areaIndex (1,2,3),true,(399271/1000000)⟩⟩, .regular ⟨.polynomial 39,[6, 26, 141],⟨areaIndex (1,2,4),true,(26161/62500)⟩⟩,
   .regular ⟨.polynomial 30,[142, 140, 15],⟨areaIndex (2,4,5),true,(10019/25000)⟩⟩, .regular ⟨.polynomial 31,[136, 12, 131],⟨areaIndex (3,4,7),true,(142661/500000)⟩⟩,
   .regular ⟨.polynomial 40,[2, 142, 19, 144, 18],⟨areaIndex (1,2,7),true,(6901/62500)⟩⟩, .regular ⟨.polynomial 2,[24, 143, 7, 145, 19],⟨areaIndex (2,3,7),true,(34653/250000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 15, 163, 0, 12],⟨areaIndex (2,3,8),true,(16673/125000)⟩⟩, .regular ⟨.polynomial 33,[171, 9, 37, 22, 129],⟨areaIndex (0,2,5),true,(10869/100000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 142, 163, 10, 22],⟨areaIndex (0,3,5),true,(55059/500000)⟩⟩, .regular ⟨.polynomial 9,[147, 156, 145, 157, 26, 36, 133],⟨areaIndex (5,7,8),true,(42659/250000)⟩⟩,
   .regular ⟨.polynomial 10,[13, 155, 152, 18, 166, 5, 135],⟨areaIndex (1,3,7),true,(154497/1000000)⟩⟩, .regular ⟨.polynomial 36,[31, 149, 7, 26, 0, 8, 108],⟨areaIndex (1,4,7),true,(226127/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(226127/1000000)⟩, ⟨areaIndex (1,3,7),true,(154497/1000000)⟩, ⟨areaIndex (5,7,8),true,(42659/250000)⟩,
   ⟨areaIndex (0,3,5),true,(55059/500000)⟩, ⟨areaIndex (0,2,5),true,(10869/100000)⟩, ⟨areaIndex (2,3,8),true,(16673/125000)⟩,
   ⟨areaIndex (2,3,7),true,(34653/250000)⟩, ⟨areaIndex (1,2,7),true,(6901/62500)⟩, ⟨areaIndex (3,4,7),true,(142661/500000)⟩,
   ⟨areaIndex (2,4,5),true,(10019/25000)⟩, ⟨areaIndex (1,2,4),true,(26161/62500)⟩, ⟨areaIndex (1,2,3),true,(399271/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 37,[11, 24, 160, 151, 27, 145, 109],⟨areaIndex (1,4,8),true,(78567/500000)⟩⟩, .regular ⟨.polynomial 15,[8, 2, 7],⟨areaIndex (1,2,3),true,(16141/40000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 2, 154],⟨areaIndex (1,2,4),true,(429543/1000000)⟩⟩, .regular ⟨.polynomial 16,[162, 2, 148],⟨areaIndex (1,3,4),true,(171567/500000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 155, 149],⟨areaIndex (2,3,4),true,(39923/125000)⟩⟩, .regular ⟨.polynomial 19,[155, 153, 7],⟨areaIndex (2,5,8),true,(89159/250000)⟩⟩,
   .regular ⟨.polynomial 20,[150, 27, 8],⟨areaIndex (3,5,7),true,(181479/500000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (1,2,5),true,(16141/40000)⟩⟩,
   .regular ⟨.polynomial 23,[3],⟨areaIndex (2,4,5),false,(85077/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[147, 15, 32, 182, 176, 18, 155],⟨areaIndex (4,5,7),true,(43761/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[148, 15, 179, 22, 177, 19, 156],⟨areaIndex (4,5,8),true,(25027/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[146, 158, 168, 18, 24, 26, 179],⟨areaIndex (0,3,7),true,(182933/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(182933/500000)⟩, ⟨areaIndex (4,5,8),true,(25027/200000)⟩, ⟨areaIndex (4,5,7),true,(43761/200000)⟩,
   ⟨areaIndex (2,4,5),false,(85077/125000)⟩, ⟨areaIndex (1,2,5),true,(16141/40000)⟩, ⟨areaIndex (3,5,7),true,(181479/500000)⟩,
   ⟨areaIndex (2,5,8),true,(89159/250000)⟩, ⟨areaIndex (2,3,4),true,(39923/125000)⟩, ⟨areaIndex (1,3,4),true,(171567/500000)⟩,
   ⟨areaIndex (1,2,4),true,(429543/1000000)⟩, ⟨areaIndex (1,2,3),true,(16141/40000)⟩, ⟨areaIndex (1,4,8),true,(78567/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[147, 159, 169, 19, 31, 24, 178],⟨areaIndex (0,7,8),true,(150597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[148, 160, 170, 20, 172, 18, 154],⟨areaIndex (3,7,8),true,(99593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[123, 7, 164, 20, 192, 27, 190],⟨areaIndex (0,1,7),true,(24709/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[124, 159, 9, 20, 193, 28, 191],⟨areaIndex (0,1,8),true,(42027/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 6, 166, 168, 154, 187, 19],⟨areaIndex (0,3,7),false,(308213/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[8, 7, 167, 169, 14, 9],⟨areaIndex (1,2,7),true,(113831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 8, 168, 170, 13, 32],⟨areaIndex (2,3,7),true,(17397/125000)⟩⟩, .regular ⟨.polynomial 24,[167, 5],⟨areaIndex (0,2,3),true,(699443/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[168, 6],⟨areaIndex (2,3,5),true,(699443/1000000)⟩⟩, .regular ⟨.polynomial 26,[5, 190, 180],⟨areaIndex (0,1,3),true,(79227/200000)⟩⟩,
   .regular ⟨.polynomial 27,[195, 9, 170],⟨areaIndex (0,2,8),true,(336597/1000000)⟩⟩, .regular ⟨.polynomial 28,[5, 24, 4],⟨areaIndex (1,2,3),true,(25469/62500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(25469/62500)⟩, ⟨areaIndex (0,2,8),true,(336597/1000000)⟩, ⟨areaIndex (0,1,3),true,(79227/200000)⟩,
   ⟨areaIndex (2,3,5),true,(699443/1000000)⟩, ⟨areaIndex (0,2,3),true,(699443/1000000)⟩, ⟨areaIndex (2,3,7),true,(17397/125000)⟩,
   ⟨areaIndex (1,2,7),true,(113831/1000000)⟩, ⟨areaIndex (0,3,7),false,(308213/500000)⟩, ⟨areaIndex (0,1,8),true,(42027/200000)⟩,
   ⟨areaIndex (0,1,7),true,(24709/200000)⟩, ⟨areaIndex (3,7,8),true,(99593/1000000)⟩, ⟨areaIndex (0,7,8),true,(150597/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 39,[6, 24, 176],⟨areaIndex (1,2,4),true,(216479/500000)⟩⟩, .regular ⟨.polynomial 30,[177, 175, 15],⟨areaIndex (2,4,5),true,(80961/200000)⟩⟩,
   .regular ⟨.polynomial 31,[171, 12, 166],⟨areaIndex (3,4,7),true,(285593/1000000)⟩⟩, .regular ⟨.polynomial 40,[2, 177, 19, 179, 18],⟨areaIndex (1,2,7),true,(114297/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[23, 178, 7, 180, 19],⟨areaIndex (2,3,7),true,(139213/1000000)⟩⟩, .regular ⟨.polynomial 32,[9, 15, 198, 0, 12],⟨areaIndex (2,3,8),true,(16751/125000)⟩⟩,
   .regular ⟨.polynomial 33,[206, 9, 33, 22, 164],⟨areaIndex (0,2,5),true,(11057/100000)⟩⟩, .regular ⟨.polynomial 34,[0, 177, 198, 10, 22],⟨areaIndex (0,3,5),true,(2767/25000)⟩⟩,
   .regular ⟨.polynomial 9,[182, 191, 180, 192, 26, 33, 168],⟨areaIndex (5,7,8),true,(173161/1000000)⟩⟩, .regular ⟨.polynomial 10,[13, 190, 187, 18, 201, 5, 170],⟨areaIndex (1,3,7),true,(78117/500000)⟩⟩,
   .regular ⟨.polynomial 36,[30, 184, 7, 26, 0, 8, 143],⟨areaIndex (1,4,7),true,(231973/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 24, 195, 186, 27, 180, 144],⟨areaIndex (1,4,8),true,(2497/15625)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(2497/15625)⟩, ⟨areaIndex (1,4,7),true,(231973/1000000)⟩, ⟨areaIndex (1,3,7),true,(78117/500000)⟩,
   ⟨areaIndex (5,7,8),true,(173161/1000000)⟩, ⟨areaIndex (0,3,5),true,(2767/25000)⟩, ⟨areaIndex (0,2,5),true,(11057/100000)⟩,
   ⟨areaIndex (2,3,8),true,(16751/125000)⟩, ⟨areaIndex (2,3,7),true,(139213/1000000)⟩, ⟨areaIndex (1,2,7),true,(114297/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(285593/1000000)⟩, ⟨areaIndex (2,4,5),true,(80961/200000)⟩, ⟨areaIndex (1,2,4),true,(216479/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 15,[8, 2, 7],⟨areaIndex (1,2,3),true,(25609/62500)⟩⟩, .regular ⟨.polynomial 38,[9, 2, 189],⟨areaIndex (1,2,4),true,(43927/100000)⟩⟩,
   .regular ⟨.polynomial 16,[197, 2, 183],⟨areaIndex (1,3,4),true,(21613/62500)⟩⟩, .regular ⟨.polynomial 17,[9, 190, 184],⟨areaIndex (2,3,4),true,(40001/125000)⟩⟩,
   .regular ⟨.polynomial 19,[190, 188, 7],⟨areaIndex (2,5,8),true,(359161/1000000)⟩⟩, .regular ⟨.polynomial 20,[185, 27, 8],⟨areaIndex (3,5,7),true,(182877/500000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (1,2,5),true,(25609/62500)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (2,4,5),false,(84999/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[182, 15, 32, 217, 211, 18, 190],⟨areaIndex (4,5,7),true,(44217/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[183, 15, 214, 22, 212, 19, 191],⟨areaIndex (4,5,8),true,(62779/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[181, 193, 203, 18, 24, 26, 214],⟨areaIndex (0,3,7),true,(73353/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[182, 194, 204, 19, 31, 24, 213],⟨areaIndex (0,7,8),true,(151893/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(151893/1000000)⟩, ⟨areaIndex (0,3,7),true,(73353/200000)⟩, ⟨areaIndex (4,5,8),true,(62779/500000)⟩,
   ⟨areaIndex (4,5,7),true,(44217/200000)⟩, ⟨areaIndex (2,4,5),false,(84999/125000)⟩, ⟨areaIndex (1,2,5),true,(25609/62500)⟩,
   ⟨areaIndex (3,5,7),true,(182877/500000)⟩, ⟨areaIndex (2,5,8),true,(359161/1000000)⟩, ⟨areaIndex (2,3,4),true,(40001/125000)⟩,
   ⟨areaIndex (1,3,4),true,(21613/62500)⟩, ⟨areaIndex (1,2,4),true,(43927/100000)⟩, ⟨areaIndex (1,2,3),true,(25609/62500)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[183, 195, 205, 20, 207, 18, 189],⟨areaIndex (3,7,8),true,(19939/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[158, 7, 199, 20, 227, 27, 225],⟨areaIndex (0,1,7),true,(62041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[159, 194, 9, 20, 228, 28, 226],⟨areaIndex (0,1,8),true,(213037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 6, 201, 203, 189, 222, 19],⟨areaIndex (0,3,7),false,(616097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[8, 7, 202, 204, 14, 9],⟨areaIndex (1,2,7),true,(29029/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 8, 203, 205, 13, 32],⟨areaIndex (2,3,7),true,(69713/500000)⟩⟩,
   .regular ⟨.polynomial 24,[202, 5],⟨areaIndex (0,2,3),true,(139909/200000)⟩⟩, .regular ⟨.polynomial 25,[203, 6],⟨areaIndex (2,3,5),true,(139909/200000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 225, 215],⟨areaIndex (0,1,3),true,(399037/1000000)⟩⟩, .regular ⟨.polynomial 27,[230, 9, 205],⟨areaIndex (0,2,8),true,(337893/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 24, 4],⟨areaIndex (1,2,3),true,(6434/15625)⟩⟩, .regular ⟨.polynomial 39,[6, 24, 211],⟨areaIndex (1,2,4),true,(441089/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(441089/1000000)⟩, ⟨areaIndex (1,2,3),true,(6434/15625)⟩, ⟨areaIndex (0,2,8),true,(337893/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(399037/1000000)⟩, ⟨areaIndex (2,3,5),true,(139909/200000)⟩, ⟨areaIndex (0,2,3),true,(139909/200000)⟩,
   ⟨areaIndex (2,3,7),true,(69713/500000)⟩, ⟨areaIndex (1,2,7),true,(29029/250000)⟩, ⟨areaIndex (0,3,7),false,(616097/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(213037/1000000)⟩, ⟨areaIndex (0,1,7),true,(62041/500000)⟩, ⟨areaIndex (3,7,8),true,(19939/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 30,[212, 210, 15],⟨areaIndex (2,4,5),true,(81417/200000)⟩⟩, .regular ⟨.polynomial 31,[206, 12, 201],⟨areaIndex (3,4,7),true,(57139/200000)⟩⟩,
   .regular ⟨.polynomial 40,[2, 212, 19, 214, 18],⟨areaIndex (1,2,7),true,(23273/200000)⟩⟩, .regular ⟨.polynomial 2,[23, 213, 7, 215, 19],⟨areaIndex (2,3,7),true,(1743/12500)⟩⟩,
   .regular ⟨.polynomial 32,[9, 15, 233, 0, 12],⟨areaIndex (2,3,8),true,(67123/500000)⟩⟩, .regular ⟨.polynomial 33,[241, 9, 33, 22, 199],⟨areaIndex (0,2,5),true,(6969/62500)⟩⟩,
   .regular ⟨.polynomial 34,[0, 212, 233, 10, 22],⟨areaIndex (0,3,5),true,(27731/250000)⟩⟩, .regular ⟨.polynomial 9,[217, 226, 215, 227, 26, 33, 203],⟨areaIndex (5,7,8),true,(87311/500000)⟩⟩,
   .regular ⟨.polynomial 10,[13, 225, 222, 18, 236, 5, 205],⟨areaIndex (1,3,7),true,(157151/1000000)⟩⟩, .regular ⟨.polynomial 36,[30, 219, 7, 26, 0, 8, 178],⟨areaIndex (1,4,7),true,(47011/200000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 24, 230, 221, 27, 215, 179],⟨areaIndex (1,4,8),true,(40307/250000)⟩⟩, .regular ⟨.polynomial 15,[8, 2, 7],⟨areaIndex (1,2,3),true,(103239/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(103239/250000)⟩, ⟨areaIndex (1,4,8),true,(40307/250000)⟩, ⟨areaIndex (1,4,7),true,(47011/200000)⟩,
   ⟨areaIndex (1,3,7),true,(157151/1000000)⟩, ⟨areaIndex (5,7,8),true,(87311/500000)⟩, ⟨areaIndex (0,3,5),true,(27731/250000)⟩,
   ⟨areaIndex (0,2,5),true,(6969/62500)⟩, ⟨areaIndex (2,3,8),true,(67123/500000)⟩, ⟨areaIndex (2,3,7),true,(1743/12500)⟩,
   ⟨areaIndex (1,2,7),true,(23273/200000)⟩, ⟨areaIndex (3,4,7),true,(57139/200000)⟩, ⟨areaIndex (2,4,5),true,(81417/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 38,[9, 2, 224],⟨areaIndex (1,2,4),true,(22221/50000)⟩⟩, .regular ⟨.polynomial 16,[232, 2, 218],⟨areaIndex (1,3,4),true,(86807/250000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 225, 219],⟨areaIndex (2,3,4),true,(160123/500000)⟩⟩, .regular ⟨.polynomial 19,[225, 223, 7],⟨areaIndex (2,5,8),true,(180311/500000)⟩⟩,
   .regular ⟨.polynomial 20,[220, 27, 8],⟨areaIndex (3,5,7),true,(367317/1000000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (1,2,5),true,(103239/250000)⟩⟩,
   .regular ⟨.polynomial 23,[3],⟨areaIndex (2,4,5),false,(339877/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[217, 15, 32, 252, 246, 18, 225],⟨areaIndex (4,5,7),true,(222339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[218, 15, 249, 22, 247, 19, 226],⟨areaIndex (4,5,8),true,(31449/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[216, 228, 238, 18, 24, 26, 249],⟨areaIndex (0,3,7),true,(45907/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[217, 229, 239, 19, 31, 24, 248],⟨areaIndex (0,7,8),true,(76289/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[218, 230, 240, 20, 242, 18, 224],⟨areaIndex (3,7,8),true,(99733/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(99733/1000000)⟩, ⟨areaIndex (0,7,8),true,(76289/500000)⟩, ⟨areaIndex (0,3,7),true,(45907/125000)⟩,
   ⟨areaIndex (4,5,8),true,(31449/250000)⟩, ⟨areaIndex (4,5,7),true,(222339/1000000)⟩, ⟨areaIndex (2,4,5),false,(339877/500000)⟩,
   ⟨areaIndex (1,2,5),true,(103239/250000)⟩, ⟨areaIndex (3,5,7),true,(367317/1000000)⟩, ⟨areaIndex (2,5,8),true,(180311/500000)⟩,
   ⟨areaIndex (2,3,4),true,(160123/500000)⟩, ⟨areaIndex (1,3,4),true,(86807/250000)⟩, ⟨areaIndex (1,2,4),true,(22221/50000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[193, 7, 234, 20, 262, 27, 260],⟨areaIndex (0,1,7),true,(124379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[194, 229, 9, 20, 263, 28, 261],⟨areaIndex (0,1,8),true,(214679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 6, 236, 238, 224, 257, 19],⟨areaIndex (0,3,7),false,(19249/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[8, 7, 237, 239, 14, 9],⟨areaIndex (1,2,7),true,(117301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 8, 238, 240, 13, 32],⟨areaIndex (2,3,7),true,(139521/1000000)⟩⟩, .regular ⟨.polynomial 24,[237, 5],⟨areaIndex (0,2,3),true,(699583/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[238, 6],⟨areaIndex (2,3,5),true,(699583/1000000)⟩⟩, .regular ⟨.polynomial 26,[5, 260, 250],⟨areaIndex (0,1,3),true,(400679/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[265, 9, 240],⟨areaIndex (0,2,8),true,(169289/500000)⟩⟩, .regular ⟨.polynomial 28,[5, 24, 4],⟨areaIndex (1,2,3),true,(413973/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 24, 246],⟨areaIndex (1,2,4),true,(111339/250000)⟩⟩, .regular ⟨.polynomial 30,[247, 245, 15],⟨areaIndex (2,4,5),true,(408339/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(408339/1000000)⟩, ⟨areaIndex (1,2,4),true,(111339/250000)⟩, ⟨areaIndex (1,2,3),true,(413973/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(169289/500000)⟩, ⟨areaIndex (0,1,3),true,(400679/1000000)⟩, ⟨areaIndex (2,3,5),true,(699583/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(699583/1000000)⟩, ⟨areaIndex (2,3,7),true,(139521/1000000)⟩, ⟨areaIndex (1,2,7),true,(117301/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(19249/31250)⟩, ⟨areaIndex (0,1,8),true,(214679/1000000)⟩, ⟨areaIndex (0,1,7),true,(124379/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 31,[241, 12, 236],⟨areaIndex (3,4,7),true,(285733/1000000)⟩⟩, .regular ⟨.polynomial 40,[2, 247, 19, 249, 18],⟨areaIndex (1,2,7),true,(117429/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[23, 248, 7, 250, 19],⟨areaIndex (2,3,7),true,(139527/1000000)⟩⟩, .regular ⟨.polynomial 32,[9, 15, 268, 0, 12],⟨areaIndex (2,3,8),true,(134337/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[276, 9, 33, 22, 234],⟨areaIndex (0,2,5),true,(3499/31250)⟩⟩, .regular ⟨.polynomial 34,[0, 247, 268, 10, 22],⟨areaIndex (0,3,5),true,(111031/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[252, 261, 250, 262, 26, 33, 238],⟨areaIndex (5,7,8),true,(175427/1000000)⟩⟩, .regular ⟨.polynomial 10,[13, 260, 257, 18, 271, 5, 240],⟨areaIndex (1,3,7),true,(19703/125000)⟩⟩,
   .regular ⟨.polynomial 36,[30, 254, 7, 26, 0, 8, 213],⟨areaIndex (1,4,7),true,(11833/50000)⟩⟩, .regular ⟨.polynomial 37,[11, 24, 265, 256, 27, 250, 214],⟨areaIndex (1,4,8),true,(16197/100000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 2, 7],⟨areaIndex (1,2,3),true,(20729/50000)⟩⟩, .regular ⟨.polynomial 38,[9, 2, 259],⟨areaIndex (1,2,4),true,(447089/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(447089/1000000)⟩, ⟨areaIndex (1,2,3),true,(20729/50000)⟩, ⟨areaIndex (1,4,8),true,(16197/100000)⟩,
   ⟨areaIndex (1,4,7),true,(11833/50000)⟩, ⟨areaIndex (1,3,7),true,(19703/125000)⟩, ⟨areaIndex (5,7,8),true,(175427/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(111031/1000000)⟩, ⟨areaIndex (0,2,5),true,(3499/31250)⟩, ⟨areaIndex (2,3,8),true,(134337/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(139527/1000000)⟩, ⟨areaIndex (1,2,7),true,(117429/1000000)⟩, ⟨areaIndex (3,4,7),true,(285733/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 16,[267, 2, 253],⟨areaIndex (1,3,4),true,(34797/100000)⟩⟩, .regular ⟨.polynomial 17,[9, 260, 254],⟨areaIndex (2,3,4),true,(320337/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[260, 258, 7],⟨areaIndex (2,5,8),true,(361427/1000000)⟩⟩, .regular ⟨.polynomial 20,[255, 27, 8],⟨areaIndex (3,5,7),true,(2301/6250)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (1,2,5),true,(20729/50000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (2,4,5),false,(679663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[252, 15, 32, 287, 281, 18, 260],⟨areaIndex (4,5,7),true,(223029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[253, 15, 284, 22, 282, 19, 261],⟨areaIndex (4,5,8),true,(125927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[251, 263, 273, 18, 24, 26, 284],⟨areaIndex (0,3,7),true,(36753/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[252, 264, 274, 19, 31, 24, 283],⟨areaIndex (0,7,8),true,(76479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[253, 265, 275, 20, 277, 18, 259],⟨areaIndex (3,7,8),true,(24937/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[228, 7, 269, 20, 297, 27, 295],⟨areaIndex (0,1,7),true,(31137/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(31137/250000)⟩, ⟨areaIndex (3,7,8),true,(24937/250000)⟩, ⟨areaIndex (0,7,8),true,(76479/500000)⟩,
   ⟨areaIndex (0,3,7),true,(36753/100000)⟩, ⟨areaIndex (4,5,8),true,(125927/1000000)⟩, ⟨areaIndex (4,5,7),true,(223029/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(679663/1000000)⟩, ⟨areaIndex (1,2,5),true,(20729/50000)⟩, ⟨areaIndex (3,5,7),true,(2301/6250)⟩,
   ⟨areaIndex (2,5,8),true,(361427/1000000)⟩, ⟨areaIndex (2,3,4),true,(320337/1000000)⟩, ⟨areaIndex (1,3,4),true,(34797/100000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[229, 264, 9, 20, 298, 28, 296],⟨areaIndex (0,1,8),true,(43121/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 6, 271, 273, 259, 292, 19],⟨areaIndex (0,3,7),false,(153979/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[8, 7, 272, 274, 14, 9],⟨areaIndex (1,2,7),true,(7369/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 8, 273, 275, 13, 32],⟨areaIndex (2,3,7),true,(69779/500000)⟩⟩,
   .regular ⟨.polynomial 24,[272, 5],⟨areaIndex (0,2,3),true,(349799/500000)⟩⟩, .regular ⟨.polynomial 25,[273, 6],⟨areaIndex (2,3,5),true,(349799/500000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 295, 285],⟨areaIndex (0,1,3),true,(80321/200000)⟩⟩, .regular ⟨.polynomial 27,[300, 9, 275],⟨areaIndex (0,2,8),true,(169479/500000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 24, 4],⟨areaIndex (1,2,3),true,(207543/500000)⟩⟩, .regular ⟨.polynomial 39,[6, 24, 281],⟨areaIndex (1,2,4),true,(111891/250000)⟩⟩,
   .regular ⟨.polynomial 30,[282, 280, 15],⟨areaIndex (2,4,5),true,(409029/1000000)⟩⟩, .regular ⟨.polynomial 31,[276, 12, 271],⟨areaIndex (3,4,7),true,(71437/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(71437/250000)⟩, ⟨areaIndex (2,4,5),true,(409029/1000000)⟩, ⟨areaIndex (1,2,4),true,(111891/250000)⟩,
   ⟨areaIndex (1,2,3),true,(207543/500000)⟩, ⟨areaIndex (0,2,8),true,(169479/500000)⟩, ⟨areaIndex (0,1,3),true,(80321/200000)⟩,
   ⟨areaIndex (2,3,5),true,(349799/500000)⟩, ⟨areaIndex (0,2,3),true,(349799/500000)⟩, ⟨areaIndex (2,3,7),true,(69779/500000)⟩,
   ⟨areaIndex (1,2,7),true,(7369/62500)⟩, ⟨areaIndex (0,3,7),false,(153979/250000)⟩, ⟨areaIndex (0,1,8),true,(43121/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 40,[2, 282, 19, 284, 18],⟨areaIndex (1,2,7),true,(117969/1000000)⟩⟩, .regular ⟨.polynomial 2,[23, 283, 7, 285, 19],⟨areaIndex (2,3,7),true,(3489/25000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 15, 303, 0, 12],⟨areaIndex (2,3,8),true,(134373/1000000)⟩⟩, .regular ⟨.polynomial 33,[311, 9, 33, 22, 269],⟨areaIndex (0,2,5),true,(28049/250000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 282, 303, 10, 22],⟨areaIndex (0,3,5),true,(111079/1000000)⟩⟩, .regular ⟨.polynomial 9,[287, 296, 285, 297, 26, 33, 273],⟨areaIndex (5,7,8),true,(10991/62500)⟩⟩,
   .regular ⟨.polynomial 10,[13, 295, 292, 18, 306, 5, 275],⟨areaIndex (1,3,7),true,(31573/200000)⟩⟩, .regular ⟨.polynomial 36,[30, 289, 7, 26, 0, 8, 248],⟨areaIndex (1,4,7),true,(237483/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 24, 300, 291, 27, 285, 249],⟨areaIndex (1,4,8),true,(162351/1000000)⟩⟩, .regular ⟨.polynomial 15,[8, 2, 7],⟨areaIndex (1,2,3),true,(207697/500000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 2, 294],⟨areaIndex (1,2,4),true,(112113/250000)⟩⟩, .regular ⟨.polynomial 16,[302, 2, 288],⟨areaIndex (1,3,4),true,(348351/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(348351/1000000)⟩, ⟨areaIndex (1,2,4),true,(112113/250000)⟩, ⟨areaIndex (1,2,3),true,(207697/500000)⟩,
   ⟨areaIndex (1,4,8),true,(162351/1000000)⟩, ⟨areaIndex (1,4,7),true,(237483/1000000)⟩, ⟨areaIndex (1,3,7),true,(31573/200000)⟩,
   ⟨areaIndex (5,7,8),true,(10991/62500)⟩, ⟨areaIndex (0,3,5),true,(111079/1000000)⟩, ⟨areaIndex (0,2,5),true,(28049/250000)⟩,
   ⟨areaIndex (2,3,8),true,(134373/1000000)⟩, ⟨areaIndex (2,3,7),true,(3489/25000)⟩, ⟨areaIndex (1,2,7),true,(117969/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 17,[9, 295, 289],⟨areaIndex (2,3,4),true,(320373/1000000)⟩⟩, .regular ⟨.polynomial 19,[295, 293, 7],⟨areaIndex (2,5,8),true,(5654/15625)⟩⟩,
   .regular ⟨.polynomial 20,[290, 27, 8],⟨areaIndex (3,5,7),true,(92151/250000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (1,2,5),true,(207697/500000)⟩⟩,
   .regular ⟨.polynomial 23,[3],⟨areaIndex (2,4,5),false,(679627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[287, 15, 32, 322, 316, 18, 295],⟨areaIndex (4,5,7),true,(223411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[288, 15, 319, 22, 317, 19, 296],⟨areaIndex (4,5,8),true,(125999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[286, 298, 308, 18, 24, 26, 319],⟨areaIndex (0,3,7),true,(91921/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[287, 299, 309, 19, 31, 24, 318],⟨areaIndex (0,7,8),true,(38293/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[288, 300, 310, 20, 312, 18, 294],⟨areaIndex (3,7,8),true,(49877/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[263, 7, 304, 20, 332, 27, 330],⟨areaIndex (0,1,7),true,(124643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[264, 299, 9, 20, 333, 28, 331],⟨areaIndex (0,1,8),true,(5403/25000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(5403/25000)⟩, ⟨areaIndex (0,1,7),true,(124643/1000000)⟩, ⟨areaIndex (3,7,8),true,(49877/500000)⟩,
   ⟨areaIndex (0,7,8),true,(38293/250000)⟩, ⟨areaIndex (0,3,7),true,(91921/250000)⟩, ⟨areaIndex (4,5,8),true,(125999/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(223411/1000000)⟩, ⟨areaIndex (2,4,5),false,(679627/1000000)⟩, ⟨areaIndex (1,2,5),true,(207697/500000)⟩,
   ⟨areaIndex (3,5,7),true,(92151/250000)⟩, ⟨areaIndex (2,5,8),true,(5654/15625)⟩, ⟨areaIndex (2,3,4),true,(320373/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 6, 306, 308, 294, 327, 19],⟨areaIndex (0,3,7),false,(123179/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[8, 7, 307, 309, 14, 9],⟨areaIndex (1,2,7),true,(1847/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 8, 308, 310, 13, 32],⟨areaIndex (2,3,7),true,(34893/250000)⟩⟩, .regular ⟨.polynomial 24,[307, 5],⟨areaIndex (0,2,3),true,(174901/250000)⟩⟩,
   .regular ⟨.polynomial 25,[308, 6],⟨areaIndex (2,3,5),true,(174901/250000)⟩⟩, .regular ⟨.polynomial 26,[5, 330, 320],⟨areaIndex (0,1,3),true,(10053/25000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 23, 3],⟨areaIndex (1,2,3),true,(83129/200000)⟩⟩, .regular ⟨.polynomial 39,[5, 23, 315],⟨areaIndex (1,2,4),true,(448691/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[316, 314, 14],⟨areaIndex (2,4,5),true,(409411/1000000)⟩⟩, .regular ⟨.polynomial 31,[310, 11, 305],⟨areaIndex (3,4,7),true,(142877/500000)⟩⟩,
   .regular ⟨.polynomial 40,[2, 316, 18, 318, 17],⟨areaIndex (1,2,7),true,(118241/1000000)⟩⟩, .regular ⟨.polynomial 2,[22, 317, 6, 319, 18],⟨areaIndex (2,3,7),true,(139573/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(139573/1000000)⟩, ⟨areaIndex (1,2,7),true,(118241/1000000)⟩, ⟨areaIndex (3,4,7),true,(142877/500000)⟩,
   ⟨areaIndex (2,4,5),true,(409411/1000000)⟩, ⟨areaIndex (1,2,4),true,(448691/1000000)⟩, ⟨areaIndex (1,2,3),true,(83129/200000)⟩,
   ⟨areaIndex (0,1,3),true,(10053/25000)⟩, ⟨areaIndex (2,3,5),true,(174901/250000)⟩, ⟨areaIndex (0,2,3),true,(174901/250000)⟩,
   ⟨areaIndex (2,3,7),true,(34893/250000)⟩, ⟨areaIndex (1,2,7),true,(1847/15625)⟩, ⟨areaIndex (0,3,7),false,(123179/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 32,[8, 14, 337, 0, 11],⟨areaIndex (2,3,8),true,(134387/1000000)⟩⟩, .regular ⟨.polynomial 33,[345, 8, 32, 21, 303],⟨areaIndex (0,2,5),true,(28077/250000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 316, 337, 9, 21],⟨areaIndex (0,3,5),true,(111101/1000000)⟩⟩, .regular ⟨.polynomial 9,[321, 330, 319, 331, 25, 32, 307],⟨areaIndex (5,7,8),true,(176079/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[12, 329, 326, 17, 340, 5, 309],⟨areaIndex (1,3,7),true,(39497/250000)⟩⟩, .regular ⟨.polynomial 36,[29, 323, 7, 25, 0, 8, 282],⟨areaIndex (1,4,7),true,(14869/62500)⟩⟩,
   .regular ⟨.polynomial 37,[11, 23, 334, 325, 26, 319, 283],⟨areaIndex (1,4,8),true,(32509/200000)⟩⟩, .regular ⟨.polynomial 41,[313, 344, 6],⟨areaIndex (0,2,8),false,(663259/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 3, 8],⟨areaIndex (1,2,3),true,(207901/500000)⟩⟩, .regular ⟨.polynomial 38,[10, 3, 329],⟨areaIndex (1,2,4),true,(89829/200000)⟩⟩,
   .regular ⟨.polynomial 16,[337, 3, 323],⟨areaIndex (1,3,4),true,(69709/200000)⟩⟩, .regular ⟨.polynomial 17,[10, 330, 324],⟨areaIndex (2,3,4),true,(320387/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(320387/1000000)⟩, ⟨areaIndex (1,3,4),true,(69709/200000)⟩, ⟨areaIndex (1,2,4),true,(89829/200000)⟩,
   ⟨areaIndex (1,2,3),true,(207901/500000)⟩, ⟨areaIndex (0,2,8),false,(663259/1000000)⟩, ⟨areaIndex (1,4,8),true,(32509/200000)⟩,
   ⟨areaIndex (1,4,7),true,(14869/62500)⟩, ⟨areaIndex (1,3,7),true,(39497/250000)⟩, ⟨areaIndex (5,7,8),true,(176079/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(111101/1000000)⟩, ⟨areaIndex (0,2,5),true,(28077/250000)⟩, ⟨areaIndex (2,3,8),true,(134387/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 19,[330, 328, 8],⟨areaIndex (2,5,8),true,(362079/1000000)⟩⟩, .regular ⟨.polynomial 20,[325, 27, 9],⟨areaIndex (3,5,7),true,(368833/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (1,2,5),true,(207901/500000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (2,4,5),false,(679613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[322, 16, 32, 357, 351, 19, 330],⟨areaIndex (4,5,7),true,(223623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[9, 333, 32, 358, 353, 339, 326],⟨areaIndex (3,7,9),true,(2977/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[321, 333, 343, 19, 24, 26, 354],⟨areaIndex (0,3,7),true,(367769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[322, 334, 344, 20, 346, 18, 328],⟨areaIndex (3,7,8),true,(24939/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[297, 6, 338, 20, 366, 26, 364],⟨areaIndex (0,1,7),true,(24939/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[298, 333, 8, 20, 367, 27, 365],⟨areaIndex (0,1,8),true,(108201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[6, 5, 340, 342, 328, 361, 19],⟨areaIndex (0,3,7),false,(615887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[7, 6, 341, 343, 13, 8],⟨areaIndex (1,2,7),true,(118361/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(118361/1000000)⟩, ⟨areaIndex (0,3,7),false,(615887/1000000)⟩, ⟨areaIndex (0,1,8),true,(108201/500000)⟩,
   ⟨areaIndex (0,1,7),true,(24939/200000)⟩, ⟨areaIndex (3,7,8),true,(24939/250000)⟩, ⟨areaIndex (0,3,7),true,(367769/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(2977/25000)⟩, ⟨areaIndex (4,5,7),true,(223623/1000000)⟩, ⟨areaIndex (2,4,5),false,(679613/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(207901/500000)⟩, ⟨areaIndex (3,5,7),true,(368833/1000000)⟩, ⟨areaIndex (2,5,8),true,(362079/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 7, 342, 344, 12, 31],⟨areaIndex (2,3,7),true,(69789/500000)⟩⟩, .regular ⟨.polynomial 24,[341, 5],⟨areaIndex (0,2,3),true,(349803/500000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 363, 353],⟨areaIndex (0,1,3),true,(201201/500000)⟩⟩, .regular ⟨.polynomial 28,[3, 22, 2],⟨areaIndex (1,2,3),true,(415927/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 22, 348],⟨areaIndex (1,2,4),true,(89853/200000)⟩⟩, .regular ⟨.polynomial 30,[349, 347, 12],⟨areaIndex (2,4,5),true,(409623/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[343, 10, 338],⟨areaIndex (3,4,7),true,(71439/250000)⟩⟩, .regular ⟨.polynomial 40,[2, 349, 16, 351, 15],⟨areaIndex (1,2,7),true,(59189/500000)⟩⟩,
   .regular ⟨.polynomial 42,[5, 354, 368, 4, 338],⟨areaIndex (1,3,9),true,(172309/1000000)⟩⟩, .regular ⟨.polynomial 32,[7, 13, 370, 8, 10],⟨areaIndex (2,3,8),true,(16799/125000)⟩⟩,
   .regular ⟨.polynomial 9,[352, 361, 350, 362, 21, 29, 338],⟨areaIndex (5,7,8),true,(88097/500000)⟩⟩, .regular ⟨.polynomial 10,[9, 360, 357, 14, 371, 3, 340],⟨areaIndex (1,3,7),true,(158051/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(158051/1000000)⟩, ⟨areaIndex (5,7,8),true,(88097/500000)⟩, ⟨areaIndex (2,3,8),true,(16799/125000)⟩,
   ⟨areaIndex (1,3,9),true,(172309/1000000)⟩, ⟨areaIndex (1,2,7),true,(59189/500000)⟩, ⟨areaIndex (3,4,7),true,(71439/250000)⟩,
   ⟨areaIndex (2,4,5),true,(409623/1000000)⟩, ⟨areaIndex (1,2,4),true,(89853/200000)⟩, ⟨areaIndex (1,2,3),true,(415927/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(201201/500000)⟩, ⟨areaIndex (0,2,3),true,(349803/500000)⟩, ⟨areaIndex (2,3,7),true,(69789/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 36,[25, 354, 5, 21, 0, 6, 313],⟨areaIndex (1,4,7),true,(119059/500000)⟩⟩, .regular ⟨.polynomial 43,[1, 24, 17, 22, 364, 355, 314],⟨areaIndex (1,7,8),true,(59181/500000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 2, 13],⟨areaIndex (1,2,3),true,(416007/1000000)⟩⟩, .regular ⟨.polynomial 38,[7, 2, 359],⟨areaIndex (1,2,4),true,(56187/125000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 2, 356],⟨areaIndex (1,2,8),true,(16487/50000)⟩⟩, .regular ⟨.polynomial 45,[9, 366, 356],⟨areaIndex (1,2,9),true,(152189/500000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 361, 355],⟨areaIndex (2,3,4),true,(40049/125000)⟩⟩, .regular ⟨.polynomial 19,[361, 359, 8],⟨areaIndex (2,5,8),true,(181097/500000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (1,2,5),true,(416007/1000000)⟩⟩, .regular ⟨.polynomial 23,[2],⟨areaIndex (2,4,5),false,(84951/125000)⟩⟩,
   .regular ⟨.polynomial 23,[16],⟨areaIndex (2,3,4),false,(590377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[353, 22, 28, 388, 382, 17, 361],⟨areaIndex (4,5,7),true,(223741/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(223741/1000000)⟩, ⟨areaIndex (2,3,4),false,(590377/1000000)⟩, ⟨areaIndex (2,4,5),false,(84951/125000)⟩,
   ⟨areaIndex (1,2,5),true,(416007/1000000)⟩, ⟨areaIndex (2,5,8),true,(181097/500000)⟩, ⟨areaIndex (2,3,4),true,(40049/125000)⟩,
   ⟨areaIndex (1,2,9),true,(152189/500000)⟩, ⟨areaIndex (1,2,8),true,(16487/50000)⟩, ⟨areaIndex (1,2,4),true,(56187/125000)⟩,
   ⟨areaIndex (1,2,3),true,(416007/1000000)⟩, ⟨areaIndex (1,7,8),true,(59181/500000)⟩, ⟨areaIndex (1,4,7),true,(119059/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[351, 363, 373, 16, 21, 22, 384],⟨areaIndex (0,3,7),true,(73563/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[3, 1, 367, 369, 9, 4],⟨areaIndex (1,2,7),true,(59219/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(59219/500000)⟩, ⟨areaIndex (0,3,7),true,(73563/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(201201/500000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(349803/500000)⟩, ⟨areaIndex (0,3,7),true,(73563/200000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(59219/500000)⟩, ⟨areaIndex (1,2,8),true,(16487/50000)⟩,
   ⟨areaIndex (1,2,9),true,(152189/500000)⟩, ⟨areaIndex (1,3,7),true,(158051/1000000)⟩, ⟨areaIndex (1,3,9),true,(172309/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(119059/500000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(40049/125000)⟩,
   ⟨areaIndex (2,3,4),false,(590377/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(181097/500000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(2977/25000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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
  have hb25 := replay_sound hs hx hr hb24 steps24_checked
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hsub : exported.all (state29.contains) = true := by decide +kernel
  intro e he
  exact hb30 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmpmpmpStage0
