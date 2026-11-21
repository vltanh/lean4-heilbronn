module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmmmpmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmpmpmmStage0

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
   Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(85475528689/100000000000)⟩, ⟨areaIndex (2,3,5),false,(957046741/1000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩,
   ⟨areaIndex (0,1,2),false,(2982878349/5000000000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(60673/100000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(115459203/1000000000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((-1),[0, 1]), ((1),[0, 2])] (2982878349/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (60673/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (115459203/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
  [.regular ⟨.polynomial 0,[21, 15, 20, 17, 0],⟨areaIndex (2,3,7),true,(21173/200000)⟩⟩, .regular ⟨.polynomial 1,[45, 26, 39, 33, 6],⟨areaIndex (2,3,8),true,(109753/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 50, 16, 49, 0, 47, 3],⟨areaIndex (0,1,8),true,(25259/250000)⟩⟩, .regular ⟨.polynomial 3,[21, 29, 18, 31, 20, 30, 6],⟨areaIndex (4,5,7),true,(1951/12500)⟩⟩,
   .regular ⟨.polynomial 4,[19, 29, 17, 31, 18, 30, 7],⟨areaIndex (5,7,8),true,(26231/200000)⟩⟩, .regular ⟨.polynomial 5,[46, 20, 16, 48, 44, 23, 6],⟨areaIndex (0,4,7),true,(23933/200000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 44, 31],⟨areaIndex (0,1,3),true,(71759/250000)⟩⟩, .regular ⟨.polynomial 7,[49, 1, 24],⟨areaIndex (0,2,4),true,(61133/200000)⟩⟩,
   .regular ⟨.polynomial 8,[39, 34, 7],⟨areaIndex (1,2,3),true,(58373/200000)⟩⟩, .regular ⟨.polynomial 9,[7, 25, 19],⟨areaIndex (2,3,4),true,(295753/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[27, 25, 6],⟨areaIndex (2,4,5),true,(1069/3125)⟩⟩, .regular ⟨.polynomial 11,[26, 24, 6],⟨areaIndex (2,5,8),true,(63431/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(63431/200000)⟩, ⟨areaIndex (2,4,5),true,(1069/3125)⟩, ⟨areaIndex (2,3,4),true,(295753/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(58373/200000)⟩, ⟨areaIndex (0,2,4),true,(61133/200000)⟩, ⟨areaIndex (0,1,3),true,(71759/250000)⟩,
   ⟨areaIndex (0,4,7),true,(23933/200000)⟩, ⟨areaIndex (5,7,8),true,(26231/200000)⟩, ⟨areaIndex (4,5,7),true,(1951/12500)⟩,
   ⟨areaIndex (0,1,8),true,(25259/250000)⟩, ⟨areaIndex (2,3,8),true,(109753/1000000)⟩, ⟨areaIndex (2,3,7),true,(21173/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[24],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (2,4,5),false,(704247/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[3],⟨areaIndex (2,3,4),false,(2056/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[20, 40, 53, 12, 63, 19],⟨areaIndex (0,2,8),false,(169807/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[21, 41, 54, 13, 22, 19],⟨areaIndex (1,2,8),false,(604729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[22, 42, 55, 14, 61, 8],⟨areaIndex (2,3,8),true,(27801/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[22, 17, 57, 60, 54, 7, 30],⟨areaIndex (4,5,7),true,(6841/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,3, false⟩,[3, 32, 53, 61, 63, 1],⟨areaIndex (2,3,7),true,(13781/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[23, 0, 46, 51, 66, 12, 61],⟨areaIndex (0,4,7),true,(669/5000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[4, 34, 44, 52, 45, 40, 28],⟨areaIndex (3,7,9),true,(30401/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[9, 31, 10, 4, 70, 15, 67],⟨areaIndex (0,1,8),true,(160849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[9, 4, 38, 40, 27, 64, 63],⟨areaIndex (0,3,7),false,(39243/62500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(39243/62500)⟩, ⟨areaIndex (0,1,8),true,(160849/1000000)⟩, ⟨areaIndex (3,7,9),true,(30401/250000)⟩,
   ⟨areaIndex (0,4,7),true,(669/5000)⟩, ⟨areaIndex (2,3,7),true,(13781/125000)⟩, ⟨areaIndex (4,5,7),true,(6841/40000)⟩,
   ⟨areaIndex (2,3,8),true,(27801/250000)⟩, ⟨areaIndex (1,2,8),false,(604729/1000000)⟩, ⟨areaIndex (0,2,8),false,(169807/250000)⟩,
   ⟨areaIndex (2,3,4),false,(2056/3125)⟩, ⟨areaIndex (2,4,5),false,(704247/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 5, 39, 41, 14, 44],⟨areaIndex (2,3,7),true,(65351/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 6, 40, 42, 12, 37],⟨areaIndex (3,5,7),false,(65517/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[0, 21, 34, 35, 46, 1],⟨areaIndex (2,3,8),true,(14633/125000)⟩⟩, .regular ⟨.polynomial 14,[4, 65, 52],⟨areaIndex (0,1,3),true,(346849/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[70, 7, 45],⟨areaIndex (0,2,4),true,(1599/5000)⟩⟩, .regular ⟨.polynomial 16,[55, 51, 7],⟨areaIndex (1,3,9),true,(76901/250000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 46, 40],⟨areaIndex (2,3,4),true,(37883/125000)⟩⟩, .regular ⟨.polynomial 18,[48, 46, 12],⟨areaIndex (2,4,5),true,(14281/40000)⟩⟩,
   .regular ⟨.polynomial 0,[1, 47, 52, 49, 18],⟨areaIndex (2,3,7),true,(32917/250000)⟩⟩, .regular ⟨.polynomial 19,[77, 41, 71, 0, 9],⟨areaIndex (2,3,8),true,(61147/500000)⟩⟩,
   .regular ⟨.polynomial 20,[77, 46, 70, 54, 20],⟨areaIndex (0,3,5),true,(12991/125000)⟩⟩, .regular ⟨.polynomial 21,[4, 70, 47, 77, 3, 74, 22],⟨areaIndex (0,4,7),true,(75217/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(75217/500000)⟩, ⟨areaIndex (0,3,5),true,(12991/125000)⟩, ⟨areaIndex (2,3,8),true,(61147/500000)⟩,
   ⟨areaIndex (2,3,7),true,(32917/250000)⟩, ⟨areaIndex (2,4,5),true,(14281/40000)⟩, ⟨areaIndex (2,3,4),true,(37883/125000)⟩,
   ⟨areaIndex (1,3,9),true,(76901/250000)⟩, ⟨areaIndex (0,2,4),true,(1599/5000)⟩, ⟨areaIndex (0,1,3),true,(346849/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(14633/125000)⟩, ⟨areaIndex (3,5,7),false,(65517/100000)⟩, ⟨areaIndex (2,3,7),true,(65351/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 4,[51, 61, 49, 63, 24, 62, 39],⟨areaIndex (5,7,8),true,(34067/250000)⟩⟩, .regular ⟨.polynomial 22,[76, 53, 45, 8, 75, 54, 22],⟨areaIndex (0,7,8),true,(97789/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[80, 2, 55],⟨areaIndex (0,2,4),true,(168217/500000)⟩⟩, .regular ⟨.polynomial 23,[77, 1, 47],⟨areaIndex (0,3,7),true,(283789/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[71, 66, 7],⟨areaIndex (1,2,3),true,(79417/250000)⟩⟩, .regular ⟨.polynomial 9,[7, 57, 51],⟨areaIndex (2,3,4),true,(154147/500000)⟩⟩,
   .regular ⟨.polynomial 11,[57, 55, 5],⟨areaIndex (2,5,8),true,(80567/250000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (1,2,5),true,(79417/250000)⟩⟩,
   .regular ⟨.polynomial 13,[2],⟨areaIndex (2,4,5),false,(345853/500000)⟩⟩, .regular ⟨.polynomial 13,[13],⟨areaIndex (2,3,4),false,(25719/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[50, 13, 6, 88, 82, 14, 58],⟨areaIndex (4,5,7),true,(177127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[30, 60, 70, 78, 17, 66, 54],⟨areaIndex (3,7,9),true,(126003/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(126003/1000000)⟩, ⟨areaIndex (4,5,7),true,(177127/1000000)⟩, ⟨areaIndex (2,3,4),false,(25719/40000)⟩,
   ⟨areaIndex (2,4,5),false,(345853/500000)⟩, ⟨areaIndex (1,2,5),true,(79417/250000)⟩, ⟨areaIndex (2,5,8),true,(80567/250000)⟩,
   ⟨areaIndex (2,3,4),true,(154147/500000)⟩, ⟨areaIndex (1,2,3),true,(79417/250000)⟩, ⟨areaIndex (0,3,7),true,(283789/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(168217/500000)⟩, ⟨areaIndex (0,7,8),true,(97789/1000000)⟩, ⟨areaIndex (5,7,8),true,(34067/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[35, 57, 5, 14, 96, 20, 93],⟨areaIndex (0,1,8),true,(36639/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[4, 2, 64, 66, 53, 90, 14],⟨areaIndex (0,3,7),false,(124331/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[5, 3, 65, 67, 8, 70],⟨areaIndex (2,3,7),true,(67379/500000)⟩⟩, .regular ⟨.polynomial 14,[2, 89, 76],⟨areaIndex (0,1,3),true,(73839/200000)⟩⟩,
   .regular ⟨.polynomial 25,[83, 78, 1],⟨areaIndex (1,2,3),true,(160379/500000)⟩⟩, .regular ⟨.polynomial 16,[79, 75, 5],⟨areaIndex (1,3,9),true,(312003/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[71, 69, 7],⟨areaIndex (2,4,5),true,(363127/1000000)⟩⟩, .regular ⟨.polynomial 19,[99, 63, 93, 4, 5],⟨areaIndex (2,3,8),true,(61991/500000)⟩⟩,
   .regular ⟨.polynomial 26,[101, 76, 21, 12, 58],⟨areaIndex (0,2,5),true,(3941/40000)⟩⟩, .regular ⟨.polynomial 20,[0, 69, 93, 77, 12],⟨areaIndex (0,3,5),true,(21311/200000)⟩⟩,
   .regular ⟨.polynomial 4,[73, 83, 71, 85, 15, 84, 61],⟨areaIndex (5,7,8),true,(136953/1000000)⟩⟩, .regular ⟨.polynomial 22,[19, 75, 67, 20, 97, 76, 13],⟨areaIndex (0,7,8),true,(2579/25000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(2579/25000)⟩, ⟨areaIndex (5,7,8),true,(136953/1000000)⟩, ⟨areaIndex (0,3,5),true,(21311/200000)⟩,
   ⟨areaIndex (0,2,5),true,(3941/40000)⟩, ⟨areaIndex (2,3,8),true,(61991/500000)⟩, ⟨areaIndex (2,4,5),true,(363127/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(312003/1000000)⟩, ⟨areaIndex (1,2,3),true,(160379/500000)⟩, ⟨areaIndex (0,1,3),true,(73839/200000)⟩,
   ⟨areaIndex (2,3,7),true,(67379/500000)⟩, ⟨areaIndex (0,3,7),false,(124331/200000)⟩, ⟨areaIndex (0,1,8),true,(36639/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 5,[101, 75, 71, 3, 20, 5, 47],⟨areaIndex (0,4,7),true,(155763/1000000)⟩⟩, .regular ⟨.polynomial 7,[103, 0, 78],⟨areaIndex (0,2,4),true,(341763/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[100, 2, 70],⟨areaIndex (0,3,7),true,(7229/25000)⟩⟩, .regular ⟨.polynomial 9,[7, 79, 73],⟨areaIndex (2,3,4),true,(154991/500000)⟩⟩,
   .regular ⟨.polynomial 11,[79, 77, 5],⟨areaIndex (2,5,8),true,(322953/1000000)⟩⟩, .regular ⟨.polynomial 24,[12],⟨areaIndex (1,2,5),true,(160379/500000)⟩⟩,
   .regular ⟨.polynomial 13,[2],⟨areaIndex (2,4,5),false,(345009/500000)⟩⟩, .regular ⟨.polynomial 13,[12],⟨areaIndex (2,3,4),false,(636873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[72, 17, 5, 110, 104, 13, 80],⟨areaIndex (4,5,7),true,(1807/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[52, 82, 92, 100, 15, 88, 76],⟨areaIndex (3,7,9),true,(3167/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[57, 79, 5, 14, 118, 18, 115],⟨areaIndex (0,1,8),true,(191343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[4, 2, 86, 88, 75, 112, 13],⟨areaIndex (0,3,7),false,(620643/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(620643/1000000)⟩, ⟨areaIndex (0,1,8),true,(191343/1000000)⟩, ⟨areaIndex (3,7,9),true,(3167/25000)⟩,
   ⟨areaIndex (4,5,7),true,(1807/10000)⟩, ⟨areaIndex (2,3,4),false,(636873/1000000)⟩, ⟨areaIndex (2,4,5),false,(345009/500000)⟩,
   ⟨areaIndex (1,2,5),true,(160379/500000)⟩, ⟨areaIndex (2,5,8),true,(322953/1000000)⟩, ⟨areaIndex (2,3,4),true,(154991/500000)⟩,
   ⟨areaIndex (0,3,7),true,(7229/25000)⟩, ⟨areaIndex (0,2,4),true,(341763/1000000)⟩, ⟨areaIndex (0,4,7),true,(155763/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[5, 3, 87, 89, 8, 92],⟨areaIndex (2,3,7),true,(27063/200000)⟩⟩, .regular ⟨.polynomial 14,[2, 111, 98],⟨areaIndex (0,1,3),true,(377343/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[105, 100, 1],⟨areaIndex (1,2,3),true,(64263/200000)⟩⟩, .regular ⟨.polynomial 16,[101, 97, 5],⟨areaIndex (1,3,9),true,(7817/25000)⟩⟩,
   .regular ⟨.polynomial 18,[93, 91, 7],⟨areaIndex (2,4,5),true,(3667/10000)⟩⟩, .regular ⟨.polynomial 19,[121, 85, 115, 4, 5],⟨areaIndex (2,3,8),true,(31067/250000)⟩⟩,
   .regular ⟨.polynomial 26,[123, 98, 20, 12, 80],⟨areaIndex (0,2,5),true,(997/10000)⟩⟩, .regular ⟨.polynomial 20,[0, 91, 115, 99, 12],⟨areaIndex (0,3,5),true,(53487/500000)⟩⟩,
   .regular ⟨.polynomial 4,[95, 105, 93, 107, 15, 106, 83],⟨areaIndex (5,7,8),true,(27409/200000)⟩⟩, .regular ⟨.polynomial 22,[18, 97, 89, 19, 119, 98, 13],⟨areaIndex (0,7,8),true,(105711/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[123, 97, 93, 3, 19, 5, 69],⟨areaIndex (0,4,7),true,(79707/500000)⟩⟩, .regular ⟨.polynomial 7,[125, 0, 100],⟨areaIndex (0,2,4),true,(172707/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(172707/500000)⟩, ⟨areaIndex (0,4,7),true,(79707/500000)⟩, ⟨areaIndex (0,7,8),true,(105711/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(27409/200000)⟩, ⟨areaIndex (0,3,5),true,(53487/500000)⟩, ⟨areaIndex (0,2,5),true,(997/10000)⟩,
   ⟨areaIndex (2,3,8),true,(31067/250000)⟩, ⟨areaIndex (2,4,5),true,(3667/10000)⟩, ⟨areaIndex (1,3,9),true,(7817/25000)⟩,
   ⟨areaIndex (1,2,3),true,(64263/200000)⟩, ⟨areaIndex (0,1,3),true,(377343/1000000)⟩, ⟨areaIndex (2,3,7),true,(27063/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 23,[122, 2, 92],⟨areaIndex (0,3,7),true,(291711/1000000)⟩⟩, .regular ⟨.polynomial 9,[7, 101, 95],⟨areaIndex (2,3,4),true,(77567/250000)⟩⟩,
   .regular ⟨.polynomial 11,[101, 99, 5],⟨areaIndex (2,5,8),true,(64609/200000)⟩⟩, .regular ⟨.polynomial 24,[12],⟨areaIndex (1,2,5),true,(64263/200000)⟩⟩,
   .regular ⟨.polynomial 13,[2],⟨areaIndex (2,4,5),false,(172433/250000)⟩⟩, .regular ⟨.polynomial 13,[12],⟨areaIndex (2,3,4),false,(6333/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[94, 17, 5, 132, 126, 13, 102],⟨areaIndex (4,5,7),true,(45661/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[74, 104, 114, 122, 15, 110, 98],⟨areaIndex (3,7,9),true,(1981/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[79, 101, 5, 14, 140, 18, 137],⟨areaIndex (0,1,8),true,(97137/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[4, 2, 108, 110, 97, 134, 13],⟨areaIndex (0,3,7),false,(310237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[5, 3, 109, 111, 8, 114],⟨areaIndex (2,3,7),true,(13541/100000)⟩⟩, .regular ⟨.polynomial 14,[2, 133, 120],⟨areaIndex (0,1,3),true,(190137/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(190137/500000)⟩, ⟨areaIndex (2,3,7),true,(13541/100000)⟩, ⟨areaIndex (0,3,7),false,(310237/500000)⟩,
   ⟨areaIndex (0,1,8),true,(97137/500000)⟩, ⟨areaIndex (3,7,9),true,(1981/15625)⟩, ⟨areaIndex (4,5,7),true,(45661/250000)⟩,
   ⟨areaIndex (2,3,4),false,(6333/10000)⟩, ⟨areaIndex (2,4,5),false,(172433/250000)⟩, ⟨areaIndex (1,2,5),true,(64263/200000)⟩,
   ⟨areaIndex (2,5,8),true,(64609/200000)⟩, ⟨areaIndex (2,3,4),true,(77567/250000)⟩, ⟨areaIndex (0,3,7),true,(291711/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 25,[127, 122, 1],⟨areaIndex (1,2,3),true,(32141/100000)⟩⟩, .regular ⟨.polynomial 16,[123, 119, 5],⟨areaIndex (1,3,9),true,(19549/62500)⟩⟩,
   .regular ⟨.polynomial 18,[115, 113, 7],⟨areaIndex (2,4,5),true,(92161/250000)⟩⟩, .regular ⟨.polynomial 19,[143, 107, 137, 4, 5],⟨areaIndex (2,3,8),true,(31079/250000)⟩⟩,
   .regular ⟨.polynomial 26,[145, 120, 20, 12, 102],⟨areaIndex (0,2,5),true,(12487/125000)⟩⟩, .regular ⟨.polynomial 20,[0, 113, 137, 121, 12],⟨areaIndex (0,3,5),true,(26761/250000)⟩⟩,
   .regular ⟨.polynomial 4,[117, 127, 115, 129, 15, 128, 105],⟨areaIndex (5,7,8),true,(137057/1000000)⟩⟩, .regular ⟨.polynomial 22,[18, 119, 111, 19, 141, 120, 13],⟨areaIndex (0,7,8),true,(53609/500000)⟩⟩,
   .regular ⟨.polynomial 5,[145, 119, 115, 3, 19, 5, 91],⟨areaIndex (0,4,7),true,(161131/1000000)⟩⟩, .regular ⟨.polynomial 7,[147, 0, 122],⟨areaIndex (0,2,4),true,(347131/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[144, 2, 114],⟨areaIndex (0,3,7),true,(146609/500000)⟩⟩, .regular ⟨.polynomial 9,[7, 123, 117],⟨areaIndex (2,3,4),true,(77579/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(77579/250000)⟩, ⟨areaIndex (0,3,7),true,(146609/500000)⟩, ⟨areaIndex (0,2,4),true,(347131/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(161131/1000000)⟩, ⟨areaIndex (0,7,8),true,(53609/500000)⟩, ⟨areaIndex (5,7,8),true,(137057/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(26761/250000)⟩, ⟨areaIndex (0,2,5),true,(12487/125000)⟩, ⟨areaIndex (2,3,8),true,(31079/250000)⟩,
   ⟨areaIndex (2,4,5),true,(92161/250000)⟩, ⟨areaIndex (1,3,9),true,(19549/62500)⟩, ⟨areaIndex (1,2,3),true,(32141/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 11,[123, 121, 5],⟨areaIndex (2,5,8),true,(323057/1000000)⟩⟩, .regular ⟨.polynomial 24,[12],⟨areaIndex (1,2,5),true,(32141/100000)⟩⟩,
   .regular ⟨.polynomial 13,[2],⟨areaIndex (2,4,5),false,(172421/250000)⟩⟩, .regular ⟨.polynomial 13,[12],⟨areaIndex (2,3,4),false,(157839/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[116, 17, 5, 154, 148, 13, 124],⟨areaIndex (4,5,7),true,(183747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[96, 126, 136, 144, 15, 132, 120],⟨areaIndex (3,7,9),true,(317/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[101, 123, 5, 14, 162, 18, 159],⟨areaIndex (0,1,8),true,(195321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[4, 2, 130, 132, 119, 156, 13],⟨areaIndex (0,3,7),false,(310223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[5, 3, 131, 133, 8, 136],⟨areaIndex (2,3,7),true,(67713/500000)⟩⟩, .regular ⟨.polynomial 14,[2, 155, 142],⟨areaIndex (0,1,3),true,(381321/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[149, 144, 1],⟨areaIndex (1,2,3),true,(160713/500000)⟩⟩, .regular ⟨.polynomial 16,[145, 141, 5],⟨areaIndex (1,3,9),true,(391/1250)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(391/1250)⟩, ⟨areaIndex (1,2,3),true,(160713/500000)⟩, ⟨areaIndex (0,1,3),true,(381321/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(67713/500000)⟩, ⟨areaIndex (0,3,7),false,(310223/500000)⟩, ⟨areaIndex (0,1,8),true,(195321/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(317/2500)⟩, ⟨areaIndex (4,5,7),true,(183747/1000000)⟩, ⟨areaIndex (2,3,4),false,(157839/250000)⟩,
   ⟨areaIndex (2,4,5),false,(172421/250000)⟩, ⟨areaIndex (1,2,5),true,(32141/100000)⟩, ⟨areaIndex (2,5,8),true,(323057/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 18,[137, 135, 7],⟨areaIndex (2,4,5),true,(369747/1000000)⟩⟩, .regular ⟨.polynomial 19,[165, 129, 159, 4, 5],⟨areaIndex (2,3,8),true,(31081/250000)⟩⟩,
   .regular ⟨.polynomial 26,[167, 142, 20, 12, 124],⟨areaIndex (0,2,5),true,(99929/1000000)⟩⟩, .regular ⟨.polynomial 20,[0, 135, 159, 143, 12],⟨areaIndex (0,3,5),true,(6691/62500)⟩⟩,
   .regular ⟨.polynomial 4,[139, 149, 137, 151, 15, 150, 127],⟨areaIndex (5,7,8),true,(137059/1000000)⟩⟩, .regular ⟨.polynomial 22,[18, 141, 133, 19, 163, 142, 13],⟨areaIndex (0,7,8),true,(108023/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[167, 141, 137, 3, 19, 5, 113],⟨areaIndex (0,4,7),true,(16211/100000)⟩⟩, .regular ⟨.polynomial 7,[169, 0, 144],⟨areaIndex (0,2,4),true,(34811/100000)⟩⟩,
   .regular ⟨.polynomial 23,[166, 2, 136],⟨areaIndex (0,3,7),true,(294023/1000000)⟩⟩, .regular ⟨.polynomial 9,[7, 145, 139],⟨areaIndex (2,3,4),true,(77581/250000)⟩⟩,
   .regular ⟨.polynomial 11,[145, 143, 5],⟨areaIndex (2,5,8),true,(323059/1000000)⟩⟩, .regular ⟨.polynomial 27,[140, 139, 6],⟨areaIndex (3,5,7),true,(323059/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(323059/1000000)⟩, ⟨areaIndex (2,5,8),true,(323059/1000000)⟩, ⟨areaIndex (2,3,4),true,(77581/250000)⟩,
   ⟨areaIndex (0,3,7),true,(294023/1000000)⟩, ⟨areaIndex (0,2,4),true,(34811/100000)⟩, ⟨areaIndex (0,4,7),true,(16211/100000)⟩,
   ⟨areaIndex (0,7,8),true,(108023/1000000)⟩, ⟨areaIndex (5,7,8),true,(137059/1000000)⟩, ⟨areaIndex (0,3,5),true,(6691/62500)⟩,
   ⟨areaIndex (0,2,5),true,(99929/1000000)⟩, ⟨areaIndex (2,3,8),true,(31081/250000)⟩, ⟨areaIndex (2,4,5),true,(369747/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 24,[13],⟨areaIndex (1,2,5),true,(160713/500000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (2,4,5),false,(172419/250000)⟩⟩,
   .regular ⟨.polynomial 13,[13],⟨areaIndex (2,3,4),false,(630253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[139, 18, 6, 177, 171, 14, 147],⟨areaIndex (4,5,7),true,(4609/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[119, 149, 159, 167, 16, 155, 143],⟨areaIndex (3,7,9),true,(63401/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[124, 146, 6, 15, 185, 19, 182],⟨areaIndex (0,1,8),true,(39139/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[125, 147, 7, 16, 5, 165],⟨areaIndex (1,5,8),true,(49813/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[5, 3, 154, 156, 143, 180, 15],⟨areaIndex (0,3,7),false,(620441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[6, 4, 155, 157, 10, 160],⟨areaIndex (2,3,7),true,(135429/1000000)⟩⟩, .regular ⟨.polynomial 14,[3, 179, 166],⟨areaIndex (0,1,3),true,(76339/200000)⟩⟩,
   .regular ⟨.polynomial 25,[173, 168, 1],⟨areaIndex (1,2,3),true,(321429/1000000)⟩⟩, .regular ⟨.polynomial 16,[169, 165, 6],⟨areaIndex (1,3,9),true,(156401/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(156401/500000)⟩, ⟨areaIndex (1,2,3),true,(321429/1000000)⟩, ⟨areaIndex (0,1,3),true,(76339/200000)⟩,
   ⟨areaIndex (2,3,7),true,(135429/1000000)⟩, ⟨areaIndex (0,3,7),false,(620441/1000000)⟩, ⟨areaIndex (1,5,8),true,(49813/200000)⟩,
   ⟨areaIndex (0,1,8),true,(39139/200000)⟩, ⟨areaIndex (3,7,9),true,(63401/500000)⟩, ⟨areaIndex (4,5,7),true,(4609/25000)⟩,
   ⟨areaIndex (2,3,4),false,(630253/1000000)⟩, ⟨areaIndex (2,4,5),false,(172419/250000)⟩, ⟨areaIndex (1,2,5),true,(160713/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 18,[161, 159, 8],⟨areaIndex (2,4,5),true,(9259/25000)⟩⟩, .regular ⟨.polynomial 19,[189, 153, 183, 4, 5],⟨areaIndex (2,3,8),true,(4973/40000)⟩⟩,
   .regular ⟨.polynomial 26,[191, 166, 22, 13, 148],⟨areaIndex (0,2,5),true,(49967/500000)⟩⟩, .regular ⟨.polynomial 20,[0, 159, 183, 167, 13],⟨areaIndex (0,3,5),true,(53529/500000)⟩⟩,
   .regular ⟨.polynomial 22,[19, 164, 156, 20, 186, 165, 13],⟨areaIndex (0,7,8),true,(27119/250000)⟩⟩, .regular ⟨.polynomial 5,[190, 164, 160, 2, 20, 4, 136],⟨areaIndex (0,4,7),true,(162639/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[192, 0, 167],⟨areaIndex (0,2,4),true,(348639/1000000)⟩⟩, .regular ⟨.polynomial 23,[189, 2, 159],⟨areaIndex (0,3,7),true,(73619/250000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 168, 162],⟨areaIndex (2,3,4),true,(12413/40000)⟩⟩, .regular ⟨.polynomial 24,[10],⟨areaIndex (1,2,5),true,(321429/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[1],⟨areaIndex (2,4,5),false,(27587/40000)⟩⟩, .regular ⟨.polynomial 13,[10],⟨areaIndex (2,3,4),false,(15741/25000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(15741/25000)⟩, ⟨areaIndex (2,4,5),false,(27587/40000)⟩, ⟨areaIndex (1,2,5),true,(321429/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(12413/40000)⟩, ⟨areaIndex (0,3,7),true,(73619/250000)⟩, ⟨areaIndex (0,2,4),true,(348639/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(162639/1000000)⟩, ⟨areaIndex (0,7,8),true,(27119/250000)⟩, ⟨areaIndex (0,3,5),true,(53529/500000)⟩,
   ⟨areaIndex (0,2,5),true,(49967/500000)⟩, ⟨areaIndex (2,3,8),true,(4973/40000)⟩, ⟨areaIndex (2,4,5),true,(9259/25000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[160, 15, 4, 198, 192, 11, 168],⟨areaIndex (4,5,7),true,(2886/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[144, 166, 26, 11, 205, 15, 202],⟨areaIndex (0,1,8),true,(48957/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[3, 1, 173, 175, 162, 199, 10],⟨areaIndex (0,3,7),false,(15511/25000)⟩⟩, .regular ⟨.polynomial 14,[1, 197, 184],⟨areaIndex (0,1,3),true,(95457/250000)⟩⟩,
   .regular ⟨.polynomial 18,[177, 175, 3],⟨areaIndex (2,4,5),true,(23169/62500)⟩⟩, .regular ⟨.polynomial 19,[205, 169, 199, 20, 2],⟨areaIndex (2,3,8),true,(62163/500000)⟩⟩,
   .regular ⟨.polynomial 26,[207, 182, 14, 8, 164],⟨areaIndex (0,2,5),true,(19987/200000)⟩⟩, .regular ⟨.polynomial 22,[11, 179, 171, 12, 201, 180, 7],⟨areaIndex (0,7,8),true,(54363/500000)⟩⟩,
   .regular ⟨.polynomial 5,[205, 179, 175, 1, 12, 3, 151],⟨areaIndex (0,4,7),true,(20367/125000)⟩⟩, .regular ⟨.polynomial 7,[207, 0, 182],⟨areaIndex (0,2,4),true,(43617/125000)⟩⟩,
   .regular ⟨.polynomial 28,[208, 2, 179],⟨areaIndex (0,2,8),true,(147363/500000)⟩⟩, .regular ⟨.polynomial 23,[205, 3, 175],⟨areaIndex (0,3,7),true,(147363/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(147363/500000)⟩, ⟨areaIndex (0,2,8),true,(147363/500000)⟩, ⟨areaIndex (0,2,4),true,(43617/125000)⟩,
   ⟨areaIndex (0,4,7),true,(20367/125000)⟩, ⟨areaIndex (0,7,8),true,(54363/500000)⟩, ⟨areaIndex (0,2,5),true,(19987/200000)⟩,
   ⟨areaIndex (2,3,8),true,(62163/500000)⟩, ⟨areaIndex (2,4,5),true,(23169/62500)⟩, ⟨areaIndex (0,1,3),true,(95457/250000)⟩,
   ⟨areaIndex (0,3,7),false,(15511/25000)⟩, ⟨areaIndex (0,1,8),true,(48957/250000)⟩, ⟨areaIndex (4,5,7),true,(2886/15625)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 9,[6, 184, 178],⟨areaIndex (2,3,4),true,(155163/500000)⟩⟩, .regular ⟨.polynomial 13,[8],⟨areaIndex (2,3,4),false,(39331/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[174, 29, 2, 212, 206, 9, 182],⟨areaIndex (4,5,7),true,(36979/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[175, 9, 209, 4, 207, 10, 183],⟨areaIndex (4,5,8),true,(121997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[159, 181, 41, 10, 220, 12, 217],⟨areaIndex (0,1,8),true,(1567/8000)⟩⟩, .regular ⟨.polynomial 14,[0, 211, 198],⟨areaIndex (0,1,3),true,(611/1600)⟩⟩,
   .regular ⟨.polynomial 18,[191, 189, 3],⟨areaIndex (2,4,5),true,(74179/200000)⟩⟩, .regular ⟨.polynomial 22,[7, 191, 183, 9, 213, 192, 5],⟨areaIndex (0,7,8),true,(54433/500000)⟩⟩,
   .regular ⟨.polynomial 29,[33, 4, 203, 192, 22, 186, 163],⟨areaIndex (1,4,8),true,(138403/1000000)⟩⟩, .regular ⟨.polynomial 23,[215, 1, 185],⟨areaIndex (0,3,7),true,(147433/500000)⟩⟩,
   .regular ⟨.polynomial 30,[203, 1, 188],⟨areaIndex (1,3,4),true,(324403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[183, 38, 1, 221, 215, 4, 191],⟨areaIndex (4,5,7),true,(92501/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(92501/500000)⟩, ⟨areaIndex (1,3,4),true,(324403/1000000)⟩, ⟨areaIndex (0,3,7),true,(147433/500000)⟩,
   ⟨areaIndex (1,4,8),true,(138403/1000000)⟩, ⟨areaIndex (0,7,8),true,(54433/500000)⟩, ⟨areaIndex (2,4,5),true,(74179/200000)⟩,
   ⟨areaIndex (0,1,3),true,(611/1600)⟩, ⟨areaIndex (0,1,8),true,(1567/8000)⟩, ⟨areaIndex (4,5,8),true,(121997/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(36979/200000)⟩, ⟨areaIndex (2,3,4),false,(39331/62500)⟩, ⟨areaIndex (2,3,4),true,(155163/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[167, 48, 195, 39, 228, 6, 225],⟨areaIndex (0,1,7),true,(6131/50000)⟩⟩, .regular ⟨.polynomial 31,[0, 214, 203],⟨areaIndex (0,1,9),true,(15431/50000)⟩⟩,
   .regular ⟨.polynomial 18,[199, 197, 2],⟨areaIndex (2,4,5),true,(185501/500000)⟩⟩, .regular ⟨.polynomial 32,[4, 198, 194, 29, 209, 0, 170],⟨areaIndex (1,4,7),true,(170177/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[215, 0, 201],⟨areaIndex (1,2,4),true,(356177/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(356177/1000000)⟩, ⟨areaIndex (1,4,7),true,(170177/1000000)⟩, ⟨areaIndex (2,4,5),true,(185501/500000)⟩,
   ⟨areaIndex (0,1,9),true,(15431/50000)⟩, ⟨areaIndex (0,1,7),true,(6131/50000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(15431/50000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(321429/1000000)⟩, ⟨areaIndex (1,2,4),true,(356177/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(156401/500000)⟩, ⟨areaIndex (1,5,8),true,(49813/200000)⟩,
   ⟨areaIndex (2,3,4),true,(155163/500000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmpmpmmStage0
