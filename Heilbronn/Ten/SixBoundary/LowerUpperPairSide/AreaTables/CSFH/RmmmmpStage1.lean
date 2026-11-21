module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmmmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((206651/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(431147/500000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(214493/250000)), ((119863/1000000),(302143/500000)), ((21133/200000),(697867/1000000)), ((42773/200000),(193069/250000)), ((71/100),(1)), ((119863/1000000),(600773/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,9),false,(230905851813/500000000000)⟩, ⟨areaIndex (2,3,5),false,(480781457/500000000)⟩, ⟨areaIndex (2,3,4),false,(865697549/1000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,4,7),false,(378969020039/500000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(879265681771/1000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(560085993/5000000000)⟩,
   ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (230905851813/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (480781457/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (865697549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,7) false false
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (378969020039/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (82874830239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (879265681771/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (560085993/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨7,0,2,3,4⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨8,0,2,3,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 3 2 5 7 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 5 7 0 2 3 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (0,2,3,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,2,4,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,8,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,3,4,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,4,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def terms16 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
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

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation19 : Relation := .fan (0,2,4) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (0,3,9) 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .fan (2,3,4) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (2,4,5) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (4,5,7) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,3,4,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (3,5,7) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 2 4 3 5 7 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (2,3,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (3,5,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,3,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 39, 29],⟨areaIndex (0,2,7),false,(259323/500000)⟩⟩, .regular ⟨.polynomial 0,[10, 44, 30],⟨areaIndex (0,3,7),false,(352323/500000)⟩⟩,
   .regular ⟨.polynomial 1,[11, 40, 30],⟨areaIndex (0,2,8),false,(259323/500000)⟩⟩, .regular ⟨.polynomial 1,[12, 45, 41],⟨areaIndex (2,3,8),false,(352323/500000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 33, 27],⟨areaIndex (3,5,7),false,(775563/1000000)⟩⟩, .regular ⟨.polynomial 3,[50, 38, 48, 43, 3],⟨areaIndex (0,2,8),true,(103869/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[51, 28, 0, 35, 2],⟨areaIndex (0,2,7),true,(105303/1000000)⟩⟩, .regular ⟨.polynomial 5,[37, 32, 36, 33, 9],⟨areaIndex (2,5,7),true,(104527/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[48, 36, 46, 38, 17],⟨areaIndex (3,5,8),true,(101599/1000000)⟩⟩, .regular ⟨.polynomial 7,[48, 34, 45, 38, 8],⟨areaIndex (3,4,7),true,(12507/125000)⟩⟩,
   .regular ⟨.polynomial 8,[48, 30, 42, 38, 7],⟨areaIndex (3,8,9),true,(12507/125000)⟩⟩, .regular ⟨.polynomial 9,[3, 49, 22, 56, 33, 51, 9],⟨areaIndex (2,5,8),true,(3677/31250)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(3677/31250)⟩, ⟨areaIndex (3,8,9),true,(12507/125000)⟩, ⟨areaIndex (3,4,7),true,(12507/125000)⟩,
   ⟨areaIndex (3,5,8),true,(101599/1000000)⟩, ⟨areaIndex (2,5,7),true,(104527/1000000)⟩, ⟨areaIndex (0,2,7),true,(105303/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(103869/1000000)⟩, ⟨areaIndex (3,5,7),false,(775563/1000000)⟩, ⟨areaIndex (2,3,8),false,(352323/500000)⟩,
   ⟨areaIndex (0,2,8),false,(259323/500000)⟩, ⟨areaIndex (0,3,7),false,(352323/500000)⟩, ⟨areaIndex (0,2,7),false,(259323/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[57, 23, 40, 46, 50, 4, 7],⟨areaIndex (0,2,8),true,(129209/1000000)⟩⟩, .regular ⟨.polynomial 11,[22, 6, 42],⟨areaIndex (0,3,7),false,(692343/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[1, 49, 38],⟨areaIndex (0,2,4),true,(315209/1000000)⟩⟩, .regular ⟨.polynomial 13,[53, 47, 4],⟨areaIndex (0,3,9),true,(35757/125000)⟩⟩,
   .regular ⟨.polynomial 14,[45, 41, 6],⟨areaIndex (2,3,4),true,(35757/125000)⟩⟩, .regular ⟨.polynomial 15,[41, 5, 30],⟨areaIndex (2,4,5),true,(18979/62500)⟩⟩,
   .regular ⟨.polynomial 16,[49],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 17,[38],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 17,[50],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 18,[4],⟨areaIndex (2,4,5),false,(89243/125000)⟩⟩,
   .regular ⟨.polynomial 18,[4],⟨areaIndex (2,3,4),false,(43521/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[32, 52, 62, 16, 64, 6],⟨areaIndex (3,4,7),true,(20261/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(20261/200000)⟩, ⟨areaIndex (2,3,4),false,(43521/62500)⟩, ⟨areaIndex (2,4,5),false,(89243/125000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),true,(18979/62500)⟩, ⟨areaIndex (2,3,4),true,(35757/125000)⟩, ⟨areaIndex (0,3,9),true,(35757/125000)⟩,
   ⟨areaIndex (0,2,4),true,(315209/1000000)⟩, ⟨areaIndex (0,3,7),false,(692343/1000000)⟩, ⟨areaIndex (0,2,8),true,(129209/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[32, 48, 59, 11, 8, 51, 41],⟨areaIndex (3,8,9),true,(113419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[11, 41, 58, 63, 62, 44, 39],⟨areaIndex (4,5,8),true,(3687/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[31, 1, 58, 64, 33, 26],⟨areaIndex (2,8,9),false,(146143/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[31, 39, 60, 62, 11, 44, 42],⟨areaIndex (3,8,9),true,(7293/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[5, 4, 53, 57, 73, 13],⟨areaIndex (0,2,7),true,(67393/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[6, 5, 54, 58, 38, 70],⟨areaIndex (0,3,7),false,(637783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[7, 6, 55, 59, 38, 36],⟨areaIndex (0,4,7),false,(47193/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 7, 56, 60, 61, 13],⟨areaIndex (2,5,7),true,(33311/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[9, 8, 57, 61, 9],⟨areaIndex (3,4,7),false,(7974/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 9, 58, 62, 13, 52],⟨areaIndex (3,5,7),false,(652309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 10, 59, 63, 12, 13],⟨areaIndex (4,5,7),false,(564109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[8, 45, 56, 57, 18, 53, 52],⟨areaIndex (3,4,7),true,(123713/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(123713/1000000)⟩, ⟨areaIndex (4,5,7),false,(564109/1000000)⟩, ⟨areaIndex (3,5,7),false,(652309/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(7974/15625)⟩, ⟨areaIndex (2,5,7),true,(33311/250000)⟩, ⟨areaIndex (0,4,7),false,(47193/62500)⟩,
   ⟨areaIndex (0,3,7),false,(637783/1000000)⟩, ⟨areaIndex (0,2,7),true,(67393/500000)⟩, ⟨areaIndex (3,8,9),true,(7293/62500)⟩,
   ⟨areaIndex (2,8,9),false,(146143/250000)⟩, ⟨areaIndex (4,5,8),true,(3687/31250)⟩, ⟨areaIndex (3,8,9),true,(113419/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 47, 52, 27, 81, 80, 7],⟨areaIndex (0,2,8),true,(185193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 48, 53, 28, 67, 5],⟨areaIndex (2,5,8),true,(119697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[3, 49, 50, 12, 75, 7],⟨areaIndex (0,4,8),false,(245393/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[4, 50, 51, 13, 18, 6],⟨areaIndex (3,4,8),false,(196257/500000)⟩⟩,
   .regular ⟨.polynomial 19,[3, 75, 64],⟨areaIndex (0,2,4),true,(371193/1000000)⟩⟩, .regular ⟨.polynomial 20,[79, 73, 13],⟨areaIndex (0,3,9),true,(9459/31250)⟩⟩,
   .regular ⟨.polynomial 21,[71, 67, 6],⟨areaIndex (2,3,4),true,(309713/1000000)⟩⟩, .regular ⟨.polynomial 22,[67, 5, 17],⟨areaIndex (2,4,5),true,(330681/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[18, 56, 55],⟨areaIndex (4,5,7),true,(18999/62500)⟩⟩, .regular ⟨.polynomial 5,[75, 70, 74, 1, 22],⟨areaIndex (2,5,7),true,(34213/250000)⟩⟩,
   .regular ⟨.polynomial 24,[90, 65, 83, 76, 24],⟨areaIndex (0,3,5),true,(25629/250000)⟩⟩, .regular ⟨.polynomial 9,[1, 85, 58, 92, 69, 0, 17],⟨areaIndex (2,5,8),true,(136101/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(136101/1000000)⟩, ⟨areaIndex (0,3,5),true,(25629/250000)⟩, ⟨areaIndex (2,5,7),true,(34213/250000)⟩,
   ⟨areaIndex (4,5,7),true,(18999/62500)⟩, ⟨areaIndex (2,4,5),true,(330681/1000000)⟩, ⟨areaIndex (2,3,4),true,(309713/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(9459/31250)⟩, ⟨areaIndex (0,2,4),true,(371193/1000000)⟩, ⟨areaIndex (3,4,8),false,(196257/500000)⟩,
   ⟨areaIndex (0,4,8),false,(245393/500000)⟩, ⟨areaIndex (2,5,8),true,(119697/1000000)⟩, ⟨areaIndex (0,2,8),true,(185193/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 25,[86, 9, 8],⟨areaIndex (0,3,4),false,(7903/10000)⟩⟩, .regular ⟨.polynomial 15,[73, 1, 23],⟨areaIndex (2,4,5),true,(69417/200000)⟩⟩,
   .regular ⟨.polynomial 18,[7],⟨areaIndex (2,4,5),false,(690287/1000000)⟩⟩, .regular ⟨.polynomial 18,[1],⟨areaIndex (2,3,4),false,(130583/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[61, 80, 90, 15, 59, 52],⟨areaIndex (2,8,9),false,(114651/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[62, 81, 91, 16, 6, 83],⟨areaIndex (3,5,8),true,(5229/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[24, 70, 87, 92, 91, 73, 9],⟨areaIndex (4,5,8),true,(24753/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[24, 67, 88, 90, 13, 72, 70],⟨areaIndex (3,8,9),true,(59413/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 20, 81, 85, 101, 15],⟨areaIndex (0,2,7),true,(37931/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[5, 21, 82, 86, 66, 98],⟨areaIndex (0,3,7),false,(620967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[6, 22, 83, 87, 66, 9],⟨areaIndex (0,4,7),false,(741353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[7, 23, 84, 88, 7],⟨areaIndex (3,4,7),false,(93383/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(93383/200000)⟩, ⟨areaIndex (0,4,7),false,(741353/1000000)⟩, ⟨areaIndex (0,3,7),false,(620967/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(37931/250000)⟩, ⟨areaIndex (3,8,9),true,(59413/500000)⟩, ⟨areaIndex (4,5,8),true,(24753/200000)⟩,
   ⟨areaIndex (3,5,8),true,(5229/50000)⟩, ⟨areaIndex (2,8,9),false,(114651/200000)⟩, ⟨areaIndex (2,3,4),false,(130583/200000)⟩,
   ⟨areaIndex (2,4,5),false,(690287/1000000)⟩, ⟨areaIndex (2,4,5),true,(69417/200000)⟩, ⟨areaIndex (0,3,4),false,(7903/10000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 24, 85, 89, 40, 79],⟨areaIndex (3,5,7),false,(635371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 25, 86, 90, 10, 40],⟨areaIndex (4,5,7),false,(537227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 72, 83, 84, 19, 80, 79],⟨areaIndex (3,4,7),true,(128157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 74, 79, 9, 108, 107, 6],⟨areaIndex (0,2,8),true,(95317/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[2, 75, 76, 9, 101, 5],⟨areaIndex (0,4,8),false,(468581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[3, 76, 77, 10, 44, 5],⟨areaIndex (3,4,8),false,(358231/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[2, 101, 90],⟨areaIndex (0,2,4),true,(188317/500000)⟩⟩, .regular ⟨.polynomial 20,[105, 99, 11],⟨areaIndex (0,3,9),true,(152413/500000)⟩⟩,
   .regular ⟨.polynomial 21,[97, 93, 5],⟨areaIndex (2,3,4),true,(314157/1000000)⟩⟩, .regular ⟨.polynomial 22,[93, 21, 14],⟨areaIndex (2,4,5),true,(176433/500000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 86, 81],⟨areaIndex (3,5,7),true,(14529/50000)⟩⟩, .regular ⟨.polynomial 23,[16, 83, 82],⟨areaIndex (4,5,7),true,(61953/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(61953/200000)⟩, ⟨areaIndex (3,5,7),true,(14529/50000)⟩, ⟨areaIndex (2,4,5),true,(176433/500000)⟩,
   ⟨areaIndex (2,3,4),true,(314157/1000000)⟩, ⟨areaIndex (0,3,9),true,(152413/500000)⟩, ⟨areaIndex (0,2,4),true,(188317/500000)⟩,
   ⟨areaIndex (3,4,8),false,(358231/1000000)⟩, ⟨areaIndex (0,4,8),false,(468581/1000000)⟩, ⟨areaIndex (0,2,8),true,(95317/500000)⟩,
   ⟨areaIndex (3,4,7),true,(128157/1000000)⟩, ⟨areaIndex (4,5,7),false,(537227/1000000)⟩, ⟨areaIndex (3,5,7),false,(635371/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 5,[102, 97, 101, 2, 20],⟨areaIndex (2,5,7),true,(149113/1000000)⟩⟩, .regular ⟨.polynomial 27,[119, 103, 26, 54, 76],⟨areaIndex (0,2,5),true,(23517/250000)⟩⟩,
   .regular ⟨.polynomial 24,[0, 93, 111, 104, 23],⟨areaIndex (0,3,5),true,(106173/1000000)⟩⟩, .regular ⟨.polynomial 9,[2, 113, 86, 120, 97, 0, 17],⟨areaIndex (2,5,8),true,(142171/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 100, 87, 7, 22, 101, 25],⟨areaIndex (3,7,8),true,(95563/1000000)⟩⟩, .regular ⟨.polynomial 25,[115, 12, 11],⟨areaIndex (0,3,4),false,(183453/250000)⟩⟩,
   .regular ⟨.polynomial 29,[107, 100, 1],⟨areaIndex (2,3,8),true,(281563/1000000)⟩⟩, .regular ⟨.polynomial 15,[103, 3, 24],⟨areaIndex (2,4,5),true,(44867/125000)⟩⟩,
   .regular ⟨.polynomial 18,[11],⟨areaIndex (2,4,5),false,(685843/1000000)⟩⟩, .regular ⟨.polynomial 18,[1],⟨areaIndex (2,3,4),false,(80133/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[91, 3, 120, 18, 89, 82],⟨areaIndex (2,8,9),false,(142959/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[92, 4, 121, 19, 8, 113],⟨areaIndex (3,5,8),true,(106031/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(106031/1000000)⟩, ⟨areaIndex (2,8,9),false,(142959/250000)⟩, ⟨areaIndex (2,3,4),false,(80133/125000)⟩,
   ⟨areaIndex (2,4,5),false,(685843/1000000)⟩, ⟨areaIndex (2,4,5),true,(44867/125000)⟩, ⟨areaIndex (2,3,8),true,(281563/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(183453/250000)⟩, ⟨areaIndex (3,7,8),true,(95563/1000000)⟩, ⟨areaIndex (2,5,8),true,(142171/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(106173/1000000)⟩, ⟨areaIndex (0,2,5),true,(23517/250000)⟩, ⟨areaIndex (2,5,7),true,(149113/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[26, 7, 117, 122, 121, 103, 12],⟨areaIndex (4,5,8),true,(15683/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[26, 97, 118, 120, 17, 102, 100],⟨areaIndex (3,8,9),true,(29893/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 23, 111, 115, 131, 19],⟨areaIndex (0,2,7),true,(77659/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[5, 24, 112, 116, 96, 128],⟨areaIndex (0,3,7),false,(615981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[6, 25, 113, 117, 96, 10],⟨areaIndex (0,4,7),false,(730609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[7, 26, 114, 118, 7],⟨areaIndex (3,4,7),false,(56883/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 27, 115, 119, 70, 109],⟨areaIndex (3,5,7),false,(630349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 28, 116, 120, 10, 70],⟨areaIndex (4,5,7),false,(531243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 102, 113, 114, 23, 110, 109],⟨areaIndex (3,4,7),true,(128967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 104, 16, 9, 138, 19, 6],⟨areaIndex (0,2,8),true,(192883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[2, 105, 106, 9, 131, 5],⟨areaIndex (0,4,8),false,(229263/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[3, 106, 107, 10, 74, 5],⟨areaIndex (3,4,8),false,(69861/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(69861/200000)⟩, ⟨areaIndex (0,4,8),false,(229263/500000)⟩, ⟨areaIndex (0,2,8),true,(192883/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(128967/1000000)⟩, ⟨areaIndex (4,5,7),false,(531243/1000000)⟩, ⟨areaIndex (3,5,7),false,(630349/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(56883/125000)⟩, ⟨areaIndex (0,4,7),false,(730609/1000000)⟩, ⟨areaIndex (0,3,7),false,(615981/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(77659/500000)⟩, ⟨areaIndex (3,8,9),true,(29893/250000)⟩, ⟨areaIndex (4,5,8),true,(15683/125000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 19,[2, 131, 120],⟨areaIndex (0,2,4),true,(378883/1000000)⟩⟩, .regular ⟨.polynomial 20,[135, 129, 11],⟨areaIndex (0,3,9),true,(76393/250000)⟩⟩,
   .regular ⟨.polynomial 21,[127, 123, 5],⟨areaIndex (2,3,4),true,(314967/1000000)⟩⟩, .regular ⟨.polynomial 22,[123, 23, 14],⟨areaIndex (2,4,5),true,(72127/200000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 23, 111],⟨areaIndex (3,5,7),true,(147297/500000)⟩⟩, .regular ⟨.polynomial 23,[16, 113, 112],⟨areaIndex (4,5,7),true,(38933/125000)⟩⟩,
   .regular ⟨.polynomial 5,[132, 127, 131, 2, 20],⟨areaIndex (2,5,7),true,(152997/1000000)⟩⟩, .regular ⟨.polynomial 27,[149, 133, 28, 84, 106],⟨areaIndex (0,2,5),true,(95099/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[0, 123, 141, 134, 23],⟨areaIndex (0,3,5),true,(107001/1000000)⟩⟩, .regular ⟨.polynomial 9,[2, 143, 116, 150, 127, 0, 17],⟨areaIndex (2,5,8),true,(144033/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 130, 117, 7, 22, 131, 25],⟨areaIndex (3,7,8),true,(97033/1000000)⟩⟩, .regular ⟨.polynomial 25,[145, 12, 11],⟨areaIndex (0,3,4),false,(714831/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(714831/1000000)⟩, ⟨areaIndex (3,7,8),true,(97033/1000000)⟩, ⟨areaIndex (2,5,8),true,(144033/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(107001/1000000)⟩, ⟨areaIndex (0,2,5),true,(95099/1000000)⟩, ⟨areaIndex (2,5,7),true,(152997/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(38933/125000)⟩, ⟨areaIndex (3,5,7),true,(147297/500000)⟩, ⟨areaIndex (2,4,5),true,(72127/200000)⟩,
   ⟨areaIndex (2,3,4),true,(314967/1000000)⟩, ⟨areaIndex (0,3,9),true,(76393/250000)⟩, ⟨areaIndex (0,2,4),true,(378883/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 29,[137, 130, 1],⟨areaIndex (2,3,8),true,(283033/1000000)⟩⟩, .regular ⟨.polynomial 15,[133, 3, 24],⟨areaIndex (2,4,5),true,(362497/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11],⟨areaIndex (2,4,5),false,(685033/1000000)⟩⟩, .regular ⟨.polynomial 18,[1],⟨areaIndex (2,3,4),false,(637503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[121, 3, 150, 18, 119, 112],⟨areaIndex (2,8,9),false,(457/800)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[122, 4, 151, 19, 8, 143],⟨areaIndex (3,5,8),true,(106469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[26, 7, 147, 152, 151, 133, 12],⟨areaIndex (4,5,8),true,(125983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[26, 127, 148, 150, 17, 132, 130],⟨areaIndex (3,8,9),true,(60029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 23, 141, 145, 161, 19],⟨areaIndex (0,2,7),true,(156513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[5, 24, 142, 146, 126, 158],⟨areaIndex (0,3,7),false,(614447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[6, 25, 143, 147, 126, 10],⟨areaIndex (0,4,7),false,(727009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[7, 26, 144, 148, 7],⟨areaIndex (3,4,7),false,(451503/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(451503/1000000)⟩, ⟨areaIndex (0,4,7),false,(727009/1000000)⟩, ⟨areaIndex (0,3,7),false,(614447/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(156513/1000000)⟩, ⟨areaIndex (3,8,9),true,(60029/500000)⟩, ⟨areaIndex (4,5,8),true,(125983/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(106469/1000000)⟩, ⟨areaIndex (2,8,9),false,(457/800)⟩, ⟨areaIndex (2,3,4),false,(637503/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(685033/1000000)⟩, ⟨areaIndex (2,4,5),true,(362497/1000000)⟩, ⟨areaIndex (2,3,8),true,(283033/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 27, 145, 149, 100, 139],⟨areaIndex (3,5,7),false,(157201/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 28, 146, 150, 10, 100],⟨areaIndex (4,5,7),false,(264903/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 132, 143, 144, 23, 140, 139],⟨areaIndex (3,4,7),true,(8071/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 134, 16, 9, 168, 19, 6],⟨areaIndex (0,2,8),true,(97037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[2, 135, 136, 9, 161, 5],⟨areaIndex (0,4,8),false,(113863/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[3, 136, 137, 10, 104, 5],⟨areaIndex (3,4,8),false,(346707/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[2, 161, 150],⟨areaIndex (0,2,4),true,(190037/500000)⟩⟩, .regular ⟨.polynomial 20,[165, 159, 11],⟨areaIndex (0,3,9),true,(153029/500000)⟩⟩,
   .regular ⟨.polynomial 21,[157, 153, 5],⟨areaIndex (2,3,4),true,(4924/15625)⟩⟩, .regular ⟨.polynomial 22,[153, 23, 14],⟨areaIndex (2,4,5),true,(45377/125000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 23, 141],⟨areaIndex (3,5,7),true,(148251/500000)⟩⟩, .regular ⟨.polynomial 23,[16, 143, 142],⟨areaIndex (4,5,7),true,(311983/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(311983/1000000)⟩, ⟨areaIndex (3,5,7),true,(148251/500000)⟩, ⟨areaIndex (2,4,5),true,(45377/125000)⟩,
   ⟨areaIndex (2,3,4),true,(4924/15625)⟩, ⟨areaIndex (0,3,9),true,(153029/500000)⟩, ⟨areaIndex (0,2,4),true,(190037/500000)⟩,
   ⟨areaIndex (3,4,8),false,(346707/1000000)⟩, ⟨areaIndex (0,4,8),false,(113863/250000)⟩, ⟨areaIndex (0,2,8),true,(97037/500000)⟩,
   ⟨areaIndex (3,4,7),true,(8071/62500)⟩, ⟨areaIndex (4,5,7),false,(264903/500000)⟩, ⟨areaIndex (3,5,7),false,(157201/250000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 5,[162, 157, 161, 2, 20],⟨areaIndex (2,5,7),true,(154199/1000000)⟩⟩, .regular ⟨.polynomial 27,[179, 163, 28, 114, 136],⟨areaIndex (0,2,5),true,(23833/250000)⟩⟩,
   .regular ⟨.polynomial 24,[0, 153, 171, 164, 23],⟨areaIndex (0,3,5),true,(107159/1000000)⟩⟩, .regular ⟨.polynomial 9,[2, 173, 146, 180, 157, 0, 17],⟨areaIndex (2,5,8),true,(72299/500000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 160, 147, 7, 22, 161, 25],⟨areaIndex (3,7,8),true,(9749/100000)⟩⟩, .regular ⟨.polynomial 25,[175, 12, 11],⟨areaIndex (0,3,4),false,(709159/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[167, 160, 1],⟨areaIndex (2,3,8),true,(28349/100000)⟩⟩, .regular ⟨.polynomial 15,[163, 3, 24],⟨areaIndex (2,4,5),true,(363581/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11],⟨areaIndex (2,4,5),false,(10701/15625)⟩⟩, .regular ⟨.polynomial 18,[1],⟨areaIndex (2,3,4),false,(636419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[151, 3, 180, 18, 149, 142],⟨areaIndex (2,8,9),false,(28547/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[152, 4, 181, 19, 8, 173],⟨areaIndex (3,5,8),true,(53287/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(53287/500000)⟩, ⟨areaIndex (2,8,9),false,(28547/50000)⟩, ⟨areaIndex (2,3,4),false,(636419/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(10701/15625)⟩, ⟨areaIndex (2,4,5),true,(363581/1000000)⟩, ⟨areaIndex (2,3,8),true,(28349/100000)⟩,
   ⟨areaIndex (0,3,4),false,(709159/1000000)⟩, ⟨areaIndex (3,7,8),true,(9749/100000)⟩, ⟨areaIndex (2,5,8),true,(72299/500000)⟩,
   ⟨areaIndex (0,3,5),true,(107159/1000000)⟩, ⟨areaIndex (0,2,5),true,(23833/250000)⟩, ⟨areaIndex (2,5,7),true,(154199/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[26, 7, 177, 182, 181, 163, 12],⟨areaIndex (4,5,8),true,(1971/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[26, 157, 178, 180, 17, 162, 160],⟨areaIndex (3,8,9),true,(60127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 23, 171, 175, 191, 19],⟨areaIndex (0,2,7),true,(78477/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[5, 24, 172, 176, 156, 188],⟨areaIndex (0,3,7),false,(613977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[6, 25, 173, 177, 156, 10],⟨areaIndex (0,4,7),false,(725921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[7, 26, 174, 178, 7],⟨areaIndex (3,4,7),false,(450419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 27, 175, 179, 130, 169],⟨areaIndex (3,5,7),false,(62833/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 28, 176, 180, 10, 130],⟨areaIndex (4,5,7),false,(264711/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 162, 173, 174, 23, 170, 169],⟨areaIndex (3,4,7),true,(129183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 164, 16, 9, 198, 19, 6],⟨areaIndex (0,2,8),true,(194393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[2, 165, 166, 9, 191, 5],⟨areaIndex (0,4,8),false,(9091/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[3, 166, 167, 10, 134, 5],⟨areaIndex (3,4,8),false,(43241/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(43241/125000)⟩, ⟨areaIndex (0,4,8),false,(9091/20000)⟩, ⟨areaIndex (0,2,8),true,(194393/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(129183/1000000)⟩, ⟨areaIndex (4,5,7),false,(264711/500000)⟩, ⟨areaIndex (3,5,7),false,(62833/100000)⟩,
   ⟨areaIndex (3,4,7),false,(450419/1000000)⟩, ⟨areaIndex (0,4,7),false,(725921/1000000)⟩, ⟨areaIndex (0,3,7),false,(613977/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(78477/500000)⟩, ⟨areaIndex (3,8,9),true,(60127/500000)⟩, ⟨areaIndex (4,5,8),true,(1971/15625)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 19,[2, 191, 180],⟨areaIndex (0,2,4),true,(380393/1000000)⟩⟩, .regular ⟨.polynomial 20,[195, 189, 11],⟨areaIndex (0,3,9),true,(153127/500000)⟩⟩,
   .regular ⟨.polynomial 21,[187, 183, 5],⟨areaIndex (2,3,4),true,(315183/1000000)⟩⟩, .regular ⟨.polynomial 22,[183, 23, 14],⟨areaIndex (2,4,5),true,(181871/500000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 23, 171],⟨areaIndex (3,5,7),true,(37133/125000)⟩⟩, .regular ⟨.polynomial 23,[16, 173, 172],⟨areaIndex (4,5,7),true,(19509/62500)⟩⟩,
   .regular ⟨.polynomial 5,[192, 187, 191, 2, 20],⟨areaIndex (2,5,7),true,(154567/1000000)⟩⟩, .regular ⟨.polynomial 27,[209, 193, 28, 144, 166],⟨areaIndex (0,2,5),true,(5961/62500)⟩⟩,
   .regular ⟨.polynomial 24,[0, 183, 201, 194, 23],⟨areaIndex (0,3,5),true,(13399/125000)⟩⟩, .regular ⟨.polynomial 9,[2, 203, 176, 210, 187, 0, 17],⟨areaIndex (2,5,8),true,(14477/100000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 190, 177, 7, 22, 191, 25],⟨areaIndex (3,7,8),true,(97611/1000000)⟩⟩, .regular ⟨.polynomial 25,[205, 12, 11],⟨areaIndex (0,3,4),false,(353739/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(353739/500000)⟩, ⟨areaIndex (3,7,8),true,(97611/1000000)⟩, ⟨areaIndex (2,5,8),true,(14477/100000)⟩,
   ⟨areaIndex (0,3,5),true,(13399/125000)⟩, ⟨areaIndex (0,2,5),true,(5961/62500)⟩, ⟨areaIndex (2,5,7),true,(154567/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(19509/62500)⟩, ⟨areaIndex (3,5,7),true,(37133/125000)⟩, ⟨areaIndex (2,4,5),true,(181871/500000)⟩,
   ⟨areaIndex (2,3,4),true,(315183/1000000)⟩, ⟨areaIndex (0,3,9),true,(153127/500000)⟩, ⟨areaIndex (0,2,4),true,(380393/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 29,[197, 190, 1],⟨areaIndex (2,3,8),true,(283611/1000000)⟩⟩, .regular ⟨.polynomial 15,[193, 3, 24],⟨areaIndex (2,4,5),true,(181957/500000)⟩⟩,
   .regular ⟨.polynomial 18,[11],⟨areaIndex (2,4,5),false,(684817/1000000)⟩⟩, .regular ⟨.polynomial 18,[1],⟨areaIndex (2,3,4),false,(318043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[181, 3, 210, 18, 179, 172],⟨areaIndex (2,8,9),false,(71357/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[182, 4, 211, 19, 8, 203],⟨areaIndex (3,5,8),true,(106599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[26, 7, 207, 212, 211, 193, 12],⟨areaIndex (4,5,8),true,(63097/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[26, 187, 208, 210, 17, 192, 190],⟨areaIndex (3,8,9),true,(376/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 23, 201, 205, 221, 19],⟨areaIndex (0,2,7),true,(157083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[5, 24, 202, 206, 186, 218],⟨areaIndex (0,3,7),false,(76729/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[6, 25, 203, 207, 186, 10],⟨areaIndex (0,4,7),false,(145119/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[7, 26, 204, 208, 7],⟨areaIndex (3,4,7),false,(225043/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(225043/500000)⟩, ⟨areaIndex (0,4,7),false,(145119/200000)⟩, ⟨areaIndex (0,3,7),false,(76729/125000)⟩,
   ⟨areaIndex (0,2,7),true,(157083/1000000)⟩, ⟨areaIndex (3,8,9),true,(376/3125)⟩, ⟨areaIndex (4,5,8),true,(63097/500000)⟩,
   ⟨areaIndex (3,5,8),true,(106599/1000000)⟩, ⟨areaIndex (2,8,9),false,(71357/125000)⟩, ⟨areaIndex (2,3,4),false,(318043/500000)⟩,
   ⟨areaIndex (2,4,5),false,(684817/1000000)⟩, ⟨areaIndex (2,4,5),true,(181957/500000)⟩, ⟨areaIndex (2,3,8),true,(283611/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 27, 205, 209, 160, 199],⟨areaIndex (3,5,7),false,(78523/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 28, 206, 210, 10, 160],⟨areaIndex (4,5,7),false,(529307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 192, 203, 204, 23, 200, 199],⟨areaIndex (3,4,7),true,(32299/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 194, 16, 9, 228, 19, 6],⟨areaIndex (0,2,8),true,(194471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[2, 195, 196, 9, 221, 5],⟨areaIndex (0,4,8),false,(454279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[3, 196, 197, 10, 164, 5],⟨areaIndex (3,4,8),false,(34569/100000)⟩⟩,
   .regular ⟨.polynomial 19,[2, 221, 210],⟨areaIndex (0,2,4),true,(380471/1000000)⟩⟩, .regular ⟨.polynomial 20,[225, 219, 11],⟨areaIndex (0,3,9),true,(3829/12500)⟩⟩,
   .regular ⟨.polynomial 21,[217, 213, 5],⟨areaIndex (2,3,4),true,(78799/250000)⟩⟩, .regular ⟨.polynomial 22,[213, 23, 14],⟨areaIndex (2,4,5),true,(90991/250000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 23, 201],⟨areaIndex (3,5,7),true,(29721/100000)⟩⟩, .regular ⟨.polynomial 23,[16, 203, 202],⟨areaIndex (4,5,7),true,(156097/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(156097/500000)⟩, ⟨areaIndex (3,5,7),true,(29721/100000)⟩, ⟨areaIndex (2,4,5),true,(90991/250000)⟩,
   ⟨areaIndex (2,3,4),true,(78799/250000)⟩, ⟨areaIndex (0,3,9),true,(3829/12500)⟩, ⟨areaIndex (0,2,4),true,(380471/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(34569/100000)⟩, ⟨areaIndex (0,4,8),false,(454279/1000000)⟩, ⟨areaIndex (0,2,8),true,(194471/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(32299/250000)⟩, ⟨areaIndex (4,5,7),false,(529307/1000000)⟩, ⟨areaIndex (3,5,7),false,(78523/125000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 5,[222, 217, 221, 2, 20],⟨areaIndex (2,5,7),true,(154681/1000000)⟩⟩, .regular ⟨.polynomial 27,[239, 223, 28, 174, 196],⟨areaIndex (0,2,5),true,(47693/500000)⟩⟩,
   .regular ⟨.polynomial 24,[0, 213, 231, 224, 23],⟨areaIndex (0,3,5),true,(67/625)⟩⟩, .regular ⟨.polynomial 9,[2, 233, 206, 240, 217, 0, 17],⟨areaIndex (2,5,8),true,(72411/500000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 220, 207, 7, 22, 221, 25],⟨areaIndex (3,7,8),true,(48821/500000)⟩⟩, .regular ⟨.polynomial 25,[235, 12, 11],⟨areaIndex (0,3,4),false,(706969/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[227, 220, 1],⟨areaIndex (2,3,8),true,(141821/500000)⟩⟩, .regular ⟨.polynomial 15,[223, 3, 24],⟨areaIndex (2,4,5),true,(22751/62500)⟩⟩,
   .regular ⟨.polynomial 18,[11],⟨areaIndex (2,4,5),false,(171201/250000)⟩⟩, .regular ⟨.polynomial 18,[1],⟨areaIndex (2,3,4),false,(39749/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[211, 3, 240, 18, 209, 202],⟨areaIndex (2,8,9),false,(142709/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[212, 4, 241, 19, 8, 233],⟨areaIndex (3,5,8),true,(53303/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(53303/500000)⟩, ⟨areaIndex (2,8,9),false,(142709/250000)⟩, ⟨areaIndex (2,3,4),false,(39749/62500)⟩,
   ⟨areaIndex (2,4,5),false,(171201/250000)⟩, ⟨areaIndex (2,4,5),true,(22751/62500)⟩, ⟨areaIndex (2,3,8),true,(141821/500000)⟩,
   ⟨areaIndex (0,3,4),false,(706969/1000000)⟩, ⟨areaIndex (3,7,8),true,(48821/500000)⟩, ⟨areaIndex (2,5,8),true,(72411/500000)⟩,
   ⟨areaIndex (0,3,5),true,(67/625)⟩, ⟨areaIndex (0,2,5),true,(47693/500000)⟩, ⟨areaIndex (2,5,7),true,(154681/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[26, 7, 237, 242, 241, 223, 12],⟨areaIndex (4,5,8),true,(126209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[26, 217, 238, 240, 17, 222, 220],⟨areaIndex (3,8,9),true,(120341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 23, 231, 235, 251, 19],⟨areaIndex (0,2,7),true,(157119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[5, 24, 232, 236, 216, 248],⟨areaIndex (0,3,7),false,(153447/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[6, 25, 233, 237, 216, 10],⟨areaIndex (0,4,7),false,(90687/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[7, 26, 234, 238, 7],⟨areaIndex (3,4,7),false,(7031/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 27, 235, 239, 190, 229],⟨areaIndex (3,5,7),false,(31407/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 28, 236, 240, 10, 190],⟨areaIndex (4,5,7),false,(529273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 222, 233, 234, 23, 230, 229],⟨areaIndex (3,4,7),true,(129199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 224, 16, 9, 258, 19, 6],⟨areaIndex (0,2,8),true,(194491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[2, 225, 226, 9, 251, 5],⟨areaIndex (0,4,8),false,(454197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[3, 226, 227, 10, 194, 5],⟨areaIndex (3,4,8),false,(345617/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(345617/1000000)⟩, ⟨areaIndex (0,4,8),false,(454197/1000000)⟩, ⟨areaIndex (0,2,8),true,(194491/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(129199/1000000)⟩, ⟨areaIndex (4,5,7),false,(529273/1000000)⟩, ⟨areaIndex (3,5,7),false,(31407/50000)⟩,
   ⟨areaIndex (3,4,7),false,(7031/15625)⟩, ⟨areaIndex (0,4,7),false,(90687/125000)⟩, ⟨areaIndex (0,3,7),false,(153447/250000)⟩,
   ⟨areaIndex (0,2,7),true,(157119/1000000)⟩, ⟨areaIndex (3,8,9),true,(120341/1000000)⟩, ⟨areaIndex (4,5,8),true,(126209/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 19,[2, 251, 240],⟨areaIndex (0,2,4),true,(380491/1000000)⟩⟩, .regular ⟨.polynomial 20,[255, 249, 11],⟨areaIndex (0,3,9),true,(306341/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[247, 243, 5],⟨areaIndex (2,3,4),true,(315199/1000000)⟩⟩, .regular ⟨.polynomial 22,[243, 23, 14],⟨areaIndex (2,4,5),true,(364031/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 23, 231],⟨areaIndex (3,5,7),true,(9289/31250)⟩⟩, .regular ⟨.polynomial 23,[16, 233, 232],⟨areaIndex (4,5,7),true,(312209/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[252, 247, 251, 2, 20],⟨areaIndex (2,5,7),true,(30943/200000)⟩⟩, .regular ⟨.polynomial 27,[269, 253, 28, 204, 226],⟨areaIndex (0,2,5),true,(23847/250000)⟩⟩,
   .regular ⟨.polynomial 24,[0, 243, 261, 254, 23],⟨areaIndex (0,3,5),true,(107203/1000000)⟩⟩, .regular ⟨.polynomial 9,[2, 263, 236, 270, 247, 0, 17],⟨areaIndex (2,5,8),true,(72419/500000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 250, 237, 7, 22, 251, 25],⟨areaIndex (3,7,8),true,(97651/1000000)⟩⟩, .regular ⟨.polynomial 25,[265, 12, 11],⟨areaIndex (0,3,4),false,(353407/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(353407/500000)⟩, ⟨areaIndex (3,7,8),true,(97651/1000000)⟩, ⟨areaIndex (2,5,8),true,(72419/500000)⟩,
   ⟨areaIndex (0,3,5),true,(107203/1000000)⟩, ⟨areaIndex (0,2,5),true,(23847/250000)⟩, ⟨areaIndex (2,5,7),true,(30943/200000)⟩,
   ⟨areaIndex (4,5,7),true,(312209/1000000)⟩, ⟨areaIndex (3,5,7),true,(9289/31250)⟩, ⟨areaIndex (2,4,5),true,(364031/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(315199/1000000)⟩, ⟨areaIndex (0,3,9),true,(306341/1000000)⟩, ⟨areaIndex (0,2,4),true,(380491/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 29,[257, 250, 1],⟨areaIndex (2,3,8),true,(283651/1000000)⟩⟩, .regular ⟨.polynomial 15,[253, 3, 24],⟨areaIndex (2,4,5),true,(364047/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11],⟨areaIndex (2,4,5),false,(684801/1000000)⟩⟩, .regular ⟨.polynomial 18,[1],⟨areaIndex (2,3,4),false,(635953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[241, 3, 270, 18, 239, 232],⟨areaIndex (2,8,9),false,(570831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[242, 4, 271, 19, 8, 263],⟨areaIndex (3,5,8),true,(6663/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[26, 7, 267, 272, 271, 253, 12],⟨areaIndex (4,5,8),true,(63107/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[26, 247, 268, 270, 17, 252, 250],⟨areaIndex (3,8,9),true,(120347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 23, 261, 265, 281, 19],⟨areaIndex (0,2,7),true,(15713/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[5, 24, 262, 266, 246, 278],⟨areaIndex (0,3,7),false,(306887/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[6, 25, 263, 267, 246, 10],⟨areaIndex (0,4,7),false,(362733/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 26, 264, 268, 219, 258],⟨areaIndex (3,5,7),false,(314063/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(314063/500000)⟩, ⟨areaIndex (0,4,7),false,(362733/500000)⟩, ⟨areaIndex (0,3,7),false,(306887/500000)⟩,
   ⟨areaIndex (0,2,7),true,(15713/100000)⟩, ⟨areaIndex (3,8,9),true,(120347/1000000)⟩, ⟨areaIndex (4,5,8),true,(63107/500000)⟩,
   ⟨areaIndex (3,5,8),true,(6663/62500)⟩, ⟨areaIndex (2,8,9),false,(570831/1000000)⟩, ⟨areaIndex (2,3,4),false,(635953/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(684801/1000000)⟩, ⟨areaIndex (2,4,5),true,(364047/1000000)⟩, ⟨areaIndex (2,3,8),true,(283651/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[7, 250, 261, 262, 21, 258, 257],⟨areaIndex (3,4,7),true,(323/2500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[1, 252, 14, 7, 286, 17, 4],⟨areaIndex (0,2,8),true,(194497/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[280, 274, 6],⟨areaIndex (0,3,9),true,(306347/1000000)⟩⟩, .regular ⟨.polynomial 21,[272, 268, 2],⟨areaIndex (2,3,4),true,(197/625)⟩⟩,
   .regular ⟨.polynomial 22,[268, 18, 9],⟨areaIndex (2,4,5),true,(91013/250000)⟩⟩, .regular ⟨.polynomial 26,[11, 18, 256],⟨areaIndex (3,5,7),true,(297259/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 258, 257],⟨areaIndex (4,5,7),true,(156107/500000)⟩⟩, .regular ⟨.polynomial 5,[277, 272, 276, 2, 15],⟨areaIndex (2,5,7),true,(77363/500000)⟩⟩,
   .regular ⟨.polynomial 9,[0, 286, 259, 293, 270, 23, 10],⟨areaIndex (2,5,8),true,(144843/1000000)⟩⟩, .regular ⟨.polynomial 28,[3, 273, 260, 5, 15, 274, 18],⟨areaIndex (3,7,8),true,(97653/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[279, 272, 0],⟨areaIndex (2,3,8),true,(283653/1000000)⟩⟩, .regular ⟨.polynomial 15,[275, 2, 16],⟨areaIndex (2,4,5),true,(364057/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(364057/1000000)⟩, ⟨areaIndex (2,3,8),true,(283653/1000000)⟩, ⟨areaIndex (3,7,8),true,(97653/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(144843/1000000)⟩, ⟨areaIndex (2,5,7),true,(77363/500000)⟩, ⟨areaIndex (4,5,7),true,(156107/500000)⟩,
   ⟨areaIndex (3,5,7),true,(297259/1000000)⟩, ⟨areaIndex (2,4,5),true,(91013/250000)⟩, ⟨areaIndex (2,3,4),true,(197/625)⟩,
   ⟨areaIndex (0,3,9),true,(306347/1000000)⟩, ⟨areaIndex (0,2,8),true,(194497/1000000)⟩, ⟨areaIndex (3,4,7),true,(323/2500)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 30,[18, 2, 263],⟨areaIndex (3,5,7),true,(297261/1000000)⟩⟩, .regular ⟨.polynomial 18,[9],⟨areaIndex (2,4,5),false,(428/625)⟩⟩,
   .regular ⟨.polynomial 18,[2],⟨areaIndex (2,3,4),false,(635943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[264, 4, 293, 13, 262, 255],⟨areaIndex (2,8,9),false,(570829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[18, 6, 289, 294, 293, 275, 9],⟨areaIndex (4,5,8),true,(25243/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[18, 269, 290, 292, 14, 274, 272],⟨areaIndex (3,8,9),true,(120349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[3, 17, 283, 287, 267, 299],⟨areaIndex (0,3,7),false,(61377/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[4, 18, 284, 288, 289, 7],⟨areaIndex (2,5,7),true,(154729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[4, 270, 281, 282, 16, 278, 277],⟨areaIndex (3,4,7),true,(129201/1000000)⟩⟩, .regular ⟨.polynomial 20,[299, 293, 3],⟨areaIndex (0,3,9),true,(306349/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[291, 287, 1],⟨areaIndex (2,3,4),true,(315201/1000000)⟩⟩, .regular ⟨.polynomial 23,[6, 275, 274],⟨areaIndex (4,5,7),true,(62443/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(62443/200000)⟩, ⟨areaIndex (2,3,4),true,(315201/1000000)⟩, ⟨areaIndex (0,3,9),true,(306349/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(129201/1000000)⟩, ⟨areaIndex (2,5,7),true,(154729/1000000)⟩, ⟨areaIndex (0,3,7),false,(61377/100000)⟩,
   ⟨areaIndex (3,8,9),true,(120349/1000000)⟩, ⟨areaIndex (4,5,8),true,(25243/200000)⟩, ⟨areaIndex (2,8,9),false,(570829/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(635943/1000000)⟩, ⟨areaIndex (2,4,5),false,(428/625)⟩, ⟨areaIndex (3,5,7),true,(297261/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 9,[4, 302, 275, 309, 286, 39, 5],⟨areaIndex (2,5,8),true,(28969/200000)⟩⟩, .regular ⟨.polynomial 28,[12, 289, 276, 2, 31, 290, 11],⟨areaIndex (3,7,8),true,(48827/500000)⟩⟩,
   .regular ⟨.polynomial 31,[304, 299, 0],⟨areaIndex (0,3,7),true,(141827/500000)⟩⟩, .regular ⟨.polynomial 29,[296, 289, 1],⟨areaIndex (2,3,8),true,(141827/500000)⟩⟩,
   .regular ⟨.polynomial 15,[292, 3, 11],⟨areaIndex (2,4,5),true,(18203/50000)⟩⟩, .regular ⟨.polynomial 18,[6],⟨areaIndex (2,4,5),false,(684799/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[1],⟨areaIndex (2,3,4),false,(31797/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[12, 5, 304, 309, 308, 290, 7],⟨areaIndex (4,5,8),true,(15777/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[1, 11, 297, 301, 252, 291],⟨areaIndex (3,5,7),false,(15703/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[2, 12, 298, 302, 3, 252],⟨areaIndex (4,5,7),false,(529259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,5, true⟩,[0, 285, 286, 2, 293, 1],⟨areaIndex (3,5,8),false,(97759/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(97759/250000)⟩, ⟨areaIndex (4,5,7),false,(529259/1000000)⟩, ⟨areaIndex (3,5,7),false,(15703/25000)⟩,
   ⟨areaIndex (4,5,8),true,(15777/125000)⟩, ⟨areaIndex (2,3,4),false,(31797/50000)⟩, ⟨areaIndex (2,4,5),false,(684799/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(18203/50000)⟩, ⟨areaIndex (2,3,8),true,(141827/500000)⟩, ⟨areaIndex (0,3,7),true,(141827/500000)⟩,
   ⟨areaIndex (3,7,8),true,(48827/500000)⟩, ⟨areaIndex (2,5,8),true,(28969/200000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(141827/500000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(306349/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(315201/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(141827/500000)⟩,
   ⟨areaIndex (3,5,8),false,(97759/250000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hsub : exported.all (state22.contains) = true := by decide +kernel
  intro e he
  exact hb23 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmpStage1
