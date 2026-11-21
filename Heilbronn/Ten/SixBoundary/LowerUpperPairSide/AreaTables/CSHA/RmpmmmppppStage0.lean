module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmmmpppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmppppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((1291/10000),(20209/31250)), ((53393/500000),(201211/500000)), ((14931/31250),(206781/250000)), ((606801/1000000),(907/1000)), ((242703/1000000),(763493/1000000)), ((606779/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((495777/1000000),(82711/100000)), ((208939/1000000),(308367/500000)), ((53393/500000),(139987/250000)), ((273109/1000000),(835329/1000000)), ((33237/40000),(1)), ((369087/1000000),(22591/31250))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (1,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(847274971/976562500)⟩, ⟨areaIndex (2,4,9),false,(21629895599/31250000000)⟩, ⟨areaIndex (2,3,5),false,(29861417/31250000)⟩,
   ⟨areaIndex (2,3,4),false,(735433723/1000000000)⟩, ⟨areaIndex (1,5,9),false,(15162670013/15625000000)⟩, ⟨areaIndex (1,4,5),false,(763493/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(495034451/500000000)⟩, ⟨areaIndex (1,2,9),false,(8136577879/15625000000)⟩, ⟨areaIndex (1,2,5),false,(360169/500000)⟩,
   ⟨areaIndex (1,2,3),false,(326673283/500000000)⟩, ⟨areaIndex (0,3,5),false,(8709/10000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(151695337323/250000000000)⟩, ⟨areaIndex (1,3,4),true,(270086603/1000000000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(10180086399/31250000000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(90055889493/500000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (847274971/976562500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (21629895599/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (29861417/31250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (735433723/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (15162670013/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (763493/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (495034451/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (8136577879/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (360169/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (326673283/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (8709/10000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (151695337323/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (270086603/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (10180086399/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (90055889493/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨7,1,2,5,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨9,1,2,5,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 5 1 3 7 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 4 1 2 7 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 4 8 1 2 5 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 9 1 2 3 4

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,3,4,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def terms19 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (1,2,3) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (1,2,9) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,3,4) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,5,7) 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨2,1,5,7,9⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 1 7 2 3 5 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 2 5 1 3 4 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 5 1 3 7 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 4 8 1 2 3 5

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 7 9 1 2 3 5

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (1,4,5,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,5,7,8)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (2,3,5,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,5,7) 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (2,4,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (1,3,5,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (2,5,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (1,3,5) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (2,3,8) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨5,1,2,3,4⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 2 5 1 3 8 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 5 8 1 2 3 7

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (1,2,7,9)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (2,5,7,9)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (1,5,9) 8

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨9,1,3,5,7⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 1 9 2 3 5 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 3 7 1 4 5 8

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (1,3,5,7)

def clause62 : Clause := [(relation62.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 27, 22],⟨areaIndex (3,5,7),false,(291783/500000)⟩⟩, .regular ⟨.polynomial 1,[1, 23, 20],⟨areaIndex (5,7,9),false,(49561/100000)⟩⟩,
   .regular ⟨.polynomial 2,[47, 25, 44, 40, 13],⟨areaIndex (1,2,4),true,(168349/1000000)⟩⟩, .regular ⟨.polynomial 3,[48, 23, 44, 41, 14],⟨areaIndex (1,2,5),true,(130387/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[31, 24, 30, 26, 6],⟨areaIndex (2,7,9),true,(11837/125000)⟩⟩, .regular ⟨.polynomial 5,[41, 20, 40, 21, 4],⟨areaIndex (1,3,9),true,(697/6250)⟩⟩,
   .regular ⟨.polynomial 6,[34, 23, 32, 24, 9],⟨areaIndex (3,5,9),true,(311/3125)⟩⟩, .regular ⟨.polynomial 7,[3, 0, 43, 27, 9],⟨areaIndex (1,5,9),true,(454267/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[33, 1, 28, 26, 10],⟨areaIndex (4,5,9),true,(483/5000)⟩⟩, .regular ⟨.polynomial 9,[41, 4, 39, 31, 7],⟨areaIndex (1,2,7),true,(52831/500000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 5, 40, 30, 17],⟨areaIndex (5,7,9),true,(4131/20000)⟩⟩, .regular ⟨.polynomial 11,[37, 2, 31, 28, 12],⟨areaIndex (3,5,9),true,(106227/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(106227/1000000)⟩, ⟨areaIndex (5,7,9),true,(4131/20000)⟩, ⟨areaIndex (1,2,7),true,(52831/500000)⟩,
   ⟨areaIndex (4,5,9),true,(483/5000)⟩, ⟨areaIndex (1,5,9),true,(454267/1000000)⟩, ⟨areaIndex (3,5,9),true,(311/3125)⟩,
   ⟨areaIndex (1,3,9),true,(697/6250)⟩, ⟨areaIndex (2,7,9),true,(11837/125000)⟩, ⟨areaIndex (1,2,5),true,(130387/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(168349/1000000)⟩, ⟨areaIndex (5,7,9),false,(49561/100000)⟩, ⟨areaIndex (3,5,7),false,(291783/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[27, 8, 42, 40, 6, 34, 12],⟨areaIndex (1,3,7),true,(31057/250000)⟩⟩, .regular ⟨.polynomial 13,[3, 30, 8, 50, 43, 42, 20],⟨areaIndex (3,4,7),true,(29453/250000)⟩⟩,
   .regular ⟨.polynomial 14,[10, 27, 34, 47, 52, 28, 18],⟨areaIndex (2,4,8),true,(105743/1000000)⟩⟩, .regular ⟨.polynomial 15,[44, 45, 52, 10, 12, 30, 24],⟨areaIndex (4,7,9),true,(102823/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 3, 43],⟨areaIndex (1,2,3),true,(32289/100000)⟩⟩, .regular ⟨.polynomial 17,[44, 41, 3],⟨areaIndex (2,3,4),true,(75953/250000)⟩⟩,
   .regular ⟨.polynomial 18,[3, 39, 32],⟨areaIndex (2,4,5),true,(291743/1000000)⟩⟩, .regular ⟨.polynomial 19,[2],⟨areaIndex (1,2,5),true,(32289/100000)⟩⟩,
   .regular ⟨.polynomial 20,[38],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (2,4,5),false,(174047/250000)⟩⟩,
   .regular ⟨.polynomial 21,[3],⟨areaIndex (2,3,4),false,(708257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,2,5, false⟩,[30, 18, 53, 13, 3, 23],⟨areaIndex (2,5,7),false,(124043/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(124043/250000)⟩, ⟨areaIndex (2,3,4),false,(708257/1000000)⟩, ⟨areaIndex (2,4,5),false,(174047/250000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(32289/100000)⟩, ⟨areaIndex (2,4,5),true,(291743/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(75953/250000)⟩, ⟨areaIndex (1,2,3),true,(32289/100000)⟩, ⟨areaIndex (4,7,9),true,(102823/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(105743/1000000)⟩, ⟨areaIndex (3,4,7),true,(29453/250000)⟩, ⟨areaIndex (1,3,7),true,(31057/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[31, 19, 54, 14, 61, 6, 41],⟨areaIndex (3,4,7),true,(40713/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[32, 20, 55, 15, 61, 53, 13],⟨areaIndex (3,5,7),true,(302223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[31, 40, 57, 59, 16, 50, 48],⟨areaIndex (2,7,8),true,(58599/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[32, 41, 58, 60, 14, 2, 1],⟨areaIndex (3,7,8),true,(75307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, false⟩,[33, 42, 59, 61, 58, 12, 17],⟨areaIndex (7,8,9),true,(108027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 4, 53, 56, 74, 73, 72],⟨areaIndex (0,1,7),true,(128861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 5, 54, 57, 10, 66, 64],⟨areaIndex (1,5,7),true,(83033/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[10, 5, 53, 58, 14, 11],⟨areaIndex (1,2,7),true,(132431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[11, 6, 54, 59, 58, 52],⟨areaIndex (2,7,9),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[12, 7, 55, 60, 12],⟨areaIndex (3,5,7),false,(107/200)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[10, 46, 7, 55, 16, 52, 9],⟨areaIndex (3,4,8),true,(72803/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[11, 47, 8, 56, 63, 9],⟨areaIndex (3,5,8),true,(186727/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(186727/1000000)⟩, ⟨areaIndex (3,4,8),true,(72803/500000)⟩, ⟨areaIndex (3,5,7),false,(107/200)⟩,
   ⟨areaIndex (2,7,9),true,(99767/1000000)⟩, ⟨areaIndex (1,2,7),true,(132431/1000000)⟩, ⟨areaIndex (1,5,7),true,(83033/250000)⟩,
   ⟨areaIndex (0,1,7),true,(128861/1000000)⟩, ⟨areaIndex (7,8,9),true,(108027/1000000)⟩, ⟨areaIndex (3,7,8),true,(75307/500000)⟩,
   ⟨areaIndex (2,7,8),true,(58599/500000)⟩, ⟨areaIndex (3,5,7),true,(302223/1000000)⟩, ⟨areaIndex (3,4,7),true,(40713/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 22,[8, 48],⟨areaIndex (2,3,5),true,(11726/15625)⟩⟩, .regular ⟨.polynomial 23,[49, 8],⟨areaIndex (2,5,9),true,(707877/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 25, 65],⟨areaIndex (1,2,3),true,(349659/1000000)⟩⟩, .regular ⟨.polynomial 25,[7, 69, 6],⟨areaIndex (1,2,9),true,(162599/500000)⟩⟩,
   .regular ⟨.polynomial 26,[67, 64, 15],⟨areaIndex (2,3,4),true,(87213/250000)⟩⟩, .regular ⟨.polynomial 27,[62, 14, 53],⟨areaIndex (2,5,7),true,(151599/500000)⟩⟩,
   .regular ⟨.polynomial 28,[22, 9, 2, 0, 42],⟨areaIndex (1,2,7),true,(75387/500000)⟩⟩, .regular ⟨.polynomial 4,[70, 5, 69, 1, 22],⟨areaIndex (2,7,9),true,(103671/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[80, 59, 31, 32, 10],⟨areaIndex (1,3,9),true,(130143/1000000)⟩⟩, .regular ⟨.polynomial 6,[8, 62, 71, 63, 22],⟨areaIndex (3,5,9),true,(110753/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[26, 10, 82, 67, 25],⟨areaIndex (1,5,8),true,(128691/1000000)⟩⟩, .regular ⟨.polynomial 8,[28, 1, 9, 65, 26],⟨areaIndex (4,5,9),true,(108207/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(108207/1000000)⟩, ⟨areaIndex (1,5,8),true,(128691/1000000)⟩, ⟨areaIndex (3,5,9),true,(110753/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(130143/1000000)⟩, ⟨areaIndex (2,7,9),true,(103671/1000000)⟩, ⟨areaIndex (1,2,7),true,(75387/500000)⟩,
   ⟨areaIndex (2,5,7),true,(151599/500000)⟩, ⟨areaIndex (2,3,4),true,(87213/250000)⟩, ⟨areaIndex (1,2,9),true,(162599/500000)⟩,
   ⟨areaIndex (1,2,3),true,(349659/1000000)⟩, ⟨areaIndex (2,5,9),true,(707877/1000000)⟩, ⟨areaIndex (2,3,5),true,(11726/15625)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[11, 60, 69, 22, 24],⟨areaIndex (3,5,8),true,(19731/100000)⟩⟩, .regular ⟨.polynomial 31,[12, 79, 3, 6, 75, 18, 49],⟨areaIndex (1,3,7),true,(135291/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[87, 71, 15, 30, 83, 13, 28],⟨areaIndex (1,3,8),true,(203861/1000000)⟩⟩, .regular ⟨.polynomial 33,[1, 72, 23, 31, 0, 9, 30],⟨areaIndex (1,7,8),true,(67819/500000)⟩⟩,
   .regular ⟨.polynomial 12,[67, 32, 82, 15, 7, 10, 52],⟨areaIndex (1,3,7),true,(80267/500000)⟩⟩, .regular ⟨.polynomial 34,[14, 67, 16, 86, 33, 18, 59],⟨areaIndex (2,4,8),true,(18853/125000)⟩⟩,
   .regular ⟨.polynomial 35,[17, 84, 90, 10, 34, 69, 63],⟨areaIndex (5,7,9),true,(249067/1000000)⟩⟩, .regular ⟨.polynomial 16,[12, 2, 82],⟨areaIndex (1,2,3),true,(101077/250000)⟩⟩,
   .regular ⟨.polynomial 36,[89, 9, 70],⟨areaIndex (1,4,5),true,(314691/1000000)⟩⟩, .regular ⟨.polynomial 37,[10, 5, 69],⟨areaIndex (1,5,7),true,(357329/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[37, 85, 16],⟨areaIndex (3,5,7),false,(255401/500000)⟩⟩, .regular ⟨.polynomial 18,[5, 80, 73],⟨areaIndex (2,4,5),true,(42103/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(42103/125000)⟩, ⟨areaIndex (3,5,7),false,(255401/500000)⟩, ⟨areaIndex (1,5,7),true,(357329/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(314691/1000000)⟩, ⟨areaIndex (1,2,3),true,(101077/250000)⟩, ⟨areaIndex (5,7,9),true,(249067/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(18853/125000)⟩, ⟨areaIndex (1,3,7),true,(80267/500000)⟩, ⟨areaIndex (1,7,8),true,(67819/500000)⟩,
   ⟨areaIndex (1,3,8),true,(203861/1000000)⟩, ⟨areaIndex (1,3,7),true,(135291/1000000)⟩, ⟨areaIndex (3,5,8),true,(19731/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 19,[4],⟨areaIndex (1,2,5),true,(101077/250000)⟩⟩, .regular ⟨.polynomial 21,[20],⟨areaIndex (2,4,5),false,(162787/250000)⟩⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,4),false,(82897/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[73, 14, 102, 103, 33, 10, 5],⟨areaIndex (1,7,8),true,(979/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,2,5, false⟩,[71, 20, 94, 21, 3, 64],⟨areaIndex (2,5,7),false,(114861/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[72, 21, 95, 22, 102, 24, 82],⟨areaIndex (3,4,7),true,(43487/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[73, 22, 96, 23, 102, 29, 20],⟨areaIndex (3,5,7),true,(323751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[74, 23, 97, 24, 10, 7, 19],⟨areaIndex (4,5,7),true,(190143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[74, 19, 21, 17, 98, 83, 13],⟨areaIndex (7,8,9),true,(25027/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[74, 83, 22, 102, 13, 28, 32],⟨areaIndex (2,3,8),true,(202263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[75, 84, 23, 103, 27, 94, 28],⟨areaIndex (2,7,8),true,(125641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[76, 85, 24, 104, 18, 5, 4],⟨areaIndex (3,7,8),true,(45669/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(45669/250000)⟩, ⟨areaIndex (2,7,8),true,(125641/1000000)⟩, ⟨areaIndex (2,3,8),true,(202263/500000)⟩,
   ⟨areaIndex (7,8,9),true,(25027/200000)⟩, ⟨areaIndex (4,5,7),true,(190143/1000000)⟩, ⟨areaIndex (3,5,7),true,(323751/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(43487/250000)⟩, ⟨areaIndex (2,5,7),false,(114861/250000)⟩, ⟨areaIndex (1,7,8),true,(979/6250)⟩,
   ⟨areaIndex (2,3,4),false,(82897/125000)⟩, ⟨areaIndex (2,4,5),false,(162787/250000)⟩, ⟨areaIndex (1,2,5),true,(101077/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 6, 96, 99, 11, 108, 15],⟨areaIndex (1,5,7),true,(189579/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[52, 6, 31, 100, 17, 12],⟨areaIndex (1,2,7),true,(17661/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[53, 25, 95, 4, 53],⟨areaIndex (3,5,8),false,(204737/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[10, 87, 4, 96, 14, 2],⟨areaIndex (1,5,8),true,(39647/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 88, 5, 97, 35, 94, 10],⟨areaIndex (3,4,8),true,(80587/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[12, 89, 6, 98, 17, 9],⟨areaIndex (4,5,8),true,(106667/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 90],⟨areaIndex (2,3,5),true,(391263/500000)⟩⟩, .regular ⟨.polynomial 23,[91, 10],⟨areaIndex (2,5,9),true,(144997/200000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 27, 107],⟨areaIndex (1,2,3),true,(6721/15625)⟩⟩, .regular ⟨.polynomial 39,[5, 17, 93],⟨areaIndex (1,5,7),true,(102057/250000)⟩⟩,
   .regular ⟨.polynomial 26,[109, 106, 16],⟨areaIndex (2,3,4),true,(89987/250000)⟩⟩, .regular ⟨.polynomial 40,[29, 104, 5],⟨areaIndex (2,4,5),true,(350491/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(350491/1000000)⟩, ⟨areaIndex (2,3,4),true,(89987/250000)⟩, ⟨areaIndex (1,5,7),true,(102057/250000)⟩,
   ⟨areaIndex (1,2,3),true,(6721/15625)⟩, ⟨areaIndex (2,5,9),true,(144997/200000)⟩, ⟨areaIndex (2,3,5),true,(391263/500000)⟩,
   ⟨areaIndex (4,5,8),true,(106667/1000000)⟩, ⟨areaIndex (3,4,8),true,(80587/500000)⟩, ⟨areaIndex (1,5,8),true,(39647/250000)⟩,
   ⟨areaIndex (3,5,8),false,(204737/500000)⟩, ⟨areaIndex (1,2,7),true,(17661/100000)⟩, ⟨areaIndex (1,5,7),true,(189579/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 27,[105, 13, 96],⟨areaIndex (2,5,7),true,(311641/1000000)⟩⟩, .regular ⟨.polynomial 41,[4, 0, 24, 112, 64],⟨areaIndex (1,2,7),true,(189251/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[113, 6, 112, 1, 65],⟨areaIndex (2,7,9),true,(106291/1000000)⟩⟩, .regular ⟨.polynomial 42,[6, 105, 123, 4, 66],⟨areaIndex (1,3,4),true,(284909/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[124, 103, 35, 42, 29],⟨areaIndex (1,3,9),true,(145281/1000000)⟩⟩, .regular ⟨.polynomial 6,[10, 106, 115, 107, 26],⟨areaIndex (3,5,9),true,(61389/500000)⟩⟩,
   .regular ⟨.polynomial 43,[29, 102, 8, 111, 25],⟨areaIndex (1,5,8),true,(20559/125000)⟩⟩, .regular ⟨.polynomial 8,[7, 1, 11, 109, 70],⟨areaIndex (4,5,9),true,(121781/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 104, 113, 25, 27],⟨areaIndex (3,5,8),true,(223931/1000000)⟩⟩, .regular ⟨.polynomial 44,[9, 105, 114, 25, 28],⟨areaIndex (4,5,8),true,(54717/500000)⟩⟩,
   .regular ⟨.polynomial 45,[24, 106, 115, 22, 19],⟨areaIndex (2,7,8),true,(26673/200000)⟩⟩, .regular ⟨.polynomial 32,[7, 116, 18, 34, 128, 16, 33],⟨areaIndex (1,3,8),true,(252531/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(252531/1000000)⟩, ⟨areaIndex (2,7,8),true,(26673/200000)⟩, ⟨areaIndex (4,5,8),true,(54717/500000)⟩,
   ⟨areaIndex (3,5,8),true,(223931/1000000)⟩, ⟨areaIndex (4,5,9),true,(121781/1000000)⟩, ⟨areaIndex (1,5,8),true,(20559/125000)⟩,
   ⟨areaIndex (3,5,9),true,(61389/500000)⟩, ⟨areaIndex (1,3,9),true,(145281/1000000)⟩, ⟨areaIndex (1,3,4),true,(284909/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(106291/1000000)⟩, ⟨areaIndex (1,2,7),true,(189251/1000000)⟩, ⟨areaIndex (2,5,7),true,(311641/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 33,[43, 117, 24, 35, 0, 11, 75],⟨areaIndex (1,7,8),true,(184659/1000000)⟩⟩, .regular ⟨.polynomial 12,[112, 36, 127, 18, 8, 12, 97],⟨areaIndex (1,3,7),true,(89701/500000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 4, 19, 131, 37, 21, 104],⟨areaIndex (2,4,8),true,(186867/1000000)⟩⟩, .regular ⟨.polynomial 35,[20, 129, 135, 12, 38, 114, 108],⟨areaIndex (5,7,9),true,(133827/500000)⟩⟩,
   .regular ⟨.polynomial 16,[14, 2, 127],⟨areaIndex (1,2,3),true,(461653/1000000)⟩⟩, .regular ⟨.polynomial 46,[5, 10, 8],⟨areaIndex (1,3,5),true,(320467/500000)⟩⟩,
   .regular ⟨.polynomial 36,[135, 11, 8],⟨areaIndex (1,4,5),true,(183453/500000)⟩⟩, .regular ⟨.polynomial 37,[12, 6, 115],⟨areaIndex (1,5,7),true,(442131/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 125, 10],⟨areaIndex (2,4,5),true,(389301/1000000)⟩⟩, .regular ⟨.polynomial 47,[126, 10, 117],⟨areaIndex (2,5,7),true,(63873/200000)⟩⟩,
   .regular ⟨.polynomial 19,[5],⟨areaIndex (1,2,5),true,(461653/1000000)⟩⟩, .regular ⟨.polynomial 21,[24],⟨areaIndex (2,4,5),false,(160013/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(160013/250000)⟩, ⟨areaIndex (1,2,5),true,(461653/1000000)⟩, ⟨areaIndex (2,5,7),true,(63873/200000)⟩,
   ⟨areaIndex (2,4,5),true,(389301/1000000)⟩, ⟨areaIndex (1,5,7),true,(442131/1000000)⟩, ⟨areaIndex (1,4,5),true,(183453/500000)⟩,
   ⟨areaIndex (1,3,5),true,(320467/500000)⟩, ⟨areaIndex (1,2,3),true,(461653/1000000)⟩, ⟨areaIndex (5,7,9),true,(133827/500000)⟩,
   ⟨areaIndex (2,4,8),true,(186867/1000000)⟩, ⟨areaIndex (1,3,7),true,(89701/500000)⟩, ⟨areaIndex (1,7,8),true,(184659/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 21,[3],⟨areaIndex (2,3,4),false,(610699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,1,5, false⟩,[116, 22, 139, 23, 117, 113],⟨areaIndex (1,5,7),false,(29107/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,2,5, false⟩,[117, 23, 140, 24, 3, 110],⟨areaIndex (2,5,7),false,(22067/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[118, 24, 141, 25, 23, 28, 128],⟨areaIndex (3,4,7),true,(89923/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[119, 25, 142, 26, 10, 33, 22],⟨areaIndex (3,5,7),true,(173183/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[120, 26, 143, 27, 10, 8, 21],⟨areaIndex (4,5,7),true,(219591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[120, 21, 23, 18, 144, 129, 14],⟨areaIndex (7,8,9),true,(137547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[120, 21, 24, 148, 14, 32, 36],⟨areaIndex (2,3,8),true,(425999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[121, 22, 25, 149, 30, 140, 10],⟨areaIndex (2,7,8),true,(134369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[122, 23, 26, 150, 19, 5, 4],⟨areaIndex (3,7,8),true,(39967/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[8, 130, 21, 27, 29, 28, 133],⟨areaIndex (3,8,9),true,(53619/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[98, 6, 13, 146, 18, 12],⟨areaIndex (1,2,7),true,(209889/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(209889/1000000)⟩, ⟨areaIndex (3,8,9),true,(53619/500000)⟩, ⟨areaIndex (3,7,8),true,(39967/200000)⟩,
   ⟨areaIndex (2,7,8),true,(134369/1000000)⟩, ⟨areaIndex (2,3,8),true,(425999/1000000)⟩, ⟨areaIndex (7,8,9),true,(137547/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(219591/1000000)⟩, ⟨areaIndex (3,5,7),true,(173183/500000)⟩, ⟨areaIndex (3,4,7),true,(89923/500000)⟩,
   ⟨areaIndex (2,5,7),false,(22067/50000)⟩, ⟨areaIndex (1,5,7),false,(29107/40000)⟩, ⟨areaIndex (2,3,4),false,(610699/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[99, 7, 14, 147, 146, 40],⟨areaIndex (2,7,9),true,(107083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[100, 8, 15, 148, 100],⟨areaIndex (3,5,7),false,(98927/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[101, 29, 143, 6, 101],⟨areaIndex (3,5,8),false,(388001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[12, 135, 6, 144, 16, 19],⟨areaIndex (1,5,8),true,(190447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[13, 136, 7, 145, 41, 142, 12],⟨areaIndex (3,4,8),true,(2618/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[14, 137, 8, 146, 46, 12],⟨areaIndex (3,5,8),true,(118941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[15, 138, 9, 147, 21, 12],⟨areaIndex (4,5,8),true,(64153/500000)⟩⟩, .regular ⟨.polynomial 22,[9, 139],⟨areaIndex (2,3,5),true,(159937/200000)⟩⟩,
   .regular ⟨.polynomial 23,[140, 13],⟨areaIndex (2,5,9),true,(737397/1000000)⟩⟩, .regular ⟨.polynomial 24,[9, 31, 156],⟨areaIndex (1,2,3),true,(482291/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[137, 160, 9],⟨areaIndex (1,2,7),false,(160329/500000)⟩⟩, .regular ⟨.polynomial 48,[35, 7, 5],⟨areaIndex (1,3,5),true,(34043/50000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(34043/50000)⟩, ⟨areaIndex (1,2,7),false,(160329/500000)⟩, ⟨areaIndex (1,2,3),true,(482291/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(737397/1000000)⟩, ⟨areaIndex (2,3,5),true,(159937/200000)⟩, ⟨areaIndex (4,5,8),true,(64153/500000)⟩,
   ⟨areaIndex (3,5,8),true,(118941/500000)⟩, ⟨areaIndex (3,4,8),true,(2618/15625)⟩, ⟨areaIndex (1,5,8),true,(190447/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(388001/1000000)⟩, ⟨areaIndex (3,5,7),false,(98927/200000)⟩, ⟨areaIndex (2,7,9),true,(107083/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 39,[8, 35, 144],⟨areaIndex (1,5,7),true,(234053/500000)⟩⟩, .regular ⟨.polynomial 26,[160, 157, 21],⟨areaIndex (2,3,4),true,(182923/500000)⟩⟩,
   .regular ⟨.polynomial 49,[161, 17, 16],⟨areaIndex (2,3,8),true,(106801/250000)⟩⟩, .regular ⟨.polynomial 40,[36, 156, 8],⟨areaIndex (2,4,5),true,(408173/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[157, 19, 148],⟨areaIndex (2,5,7),true,(320369/1000000)⟩⟩, .regular ⟨.polynomial 41,[7, 0, 30, 164, 116],⟨areaIndex (1,2,7),true,(217689/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 156, 6, 4, 117],⟨areaIndex (1,3,4),true,(162041/500000)⟩⟩, .regular ⟨.polynomial 5,[7, 154, 41, 49, 17],⟨areaIndex (1,3,9),true,(2696/15625)⟩⟩,
   .regular ⟨.polynomial 6,[12, 157, 166, 158, 31],⟨areaIndex (3,5,9),true,(67971/500000)⟩⟩, .regular ⟨.polynomial 50,[147, 33, 34, 159, 13],⟨areaIndex (1,4,5),false,(92343/125000)⟩⟩,
   .regular ⟨.polynomial 43,[35, 154, 9, 163, 31],⟨areaIndex (1,5,8),true,(2449/12500)⟩⟩, .regular ⟨.polynomial 44,[7, 155, 164, 29, 32],⟨areaIndex (4,5,8),true,(132283/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(132283/1000000)⟩, ⟨areaIndex (1,5,8),true,(2449/12500)⟩, ⟨areaIndex (1,4,5),false,(92343/125000)⟩,
   ⟨areaIndex (3,5,9),true,(67971/500000)⟩, ⟨areaIndex (1,3,9),true,(2696/15625)⟩, ⟨areaIndex (1,3,4),true,(162041/500000)⟩,
   ⟨areaIndex (1,2,7),true,(217689/1000000)⟩, ⟨areaIndex (2,5,7),true,(320369/1000000)⟩, ⟨areaIndex (2,4,5),true,(408173/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(106801/250000)⟩, ⟨areaIndex (2,3,4),true,(182923/500000)⟩, ⟨areaIndex (1,5,7),true,(234053/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 51,[171, 44, 7, 159, 22],⟨areaIndex (2,7,9),true,(55279/500000)⟩⟩, .regular ⟨.polynomial 45,[10, 157, 166, 27, 22],⟨areaIndex (2,7,8),true,(30059/200000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 167, 21, 39, 179, 18, 38],⟨areaIndex (1,3,8),true,(56827/200000)⟩⟩, .regular ⟨.polynomial 33,[49, 168, 29, 40, 0, 10, 126],⟨areaIndex (1,7,8),true,(22047/100000)⟩⟩,
   .regular ⟨.polynomial 12,[163, 41, 178, 20, 8, 11, 148],⟨areaIndex (1,3,7),true,(49729/250000)⟩⟩, .regular ⟨.polynomial 52,[2, 20, 30, 42, 9, 170, 128],⟨areaIndex (1,8,9),true,(151639/500000)⟩⟩,
   .regular ⟨.polynomial 34,[20, 6, 22, 183, 43, 25, 156],⟨areaIndex (2,4,8),true,(108841/500000)⟩⟩, .regular ⟨.polynomial 53,[21, 163, 178, 8, 2, 172, 20],⟨areaIndex (3,5,8),true,(254391/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[24, 182, 20, 7, 45, 167, 161],⟨areaIndex (5,7,9),true,(294757/1000000)⟩⟩, .regular ⟨.polynomial 16,[15, 4, 180],⟨areaIndex (1,2,3),true,(101921/200000)⟩⟩,
   .regular ⟨.polynomial 54,[161, 184, 9],⟨areaIndex (1,2,7),false,(317183/1000000)⟩⟩, .regular ⟨.polynomial 46,[8, 12, 3],⟨areaIndex (1,3,5),true,(367223/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(367223/500000)⟩, ⟨areaIndex (1,2,7),false,(317183/1000000)⟩, ⟨areaIndex (1,2,3),true,(101921/200000)⟩,
   ⟨areaIndex (5,7,9),true,(294757/1000000)⟩, ⟨areaIndex (3,5,8),true,(254391/1000000)⟩, ⟨areaIndex (2,4,8),true,(108841/500000)⟩,
   ⟨areaIndex (1,8,9),true,(151639/500000)⟩, ⟨areaIndex (1,3,7),true,(49729/250000)⟩, ⟨areaIndex (1,7,8),true,(22047/100000)⟩,
   ⟨areaIndex (1,3,8),true,(56827/200000)⟩, ⟨areaIndex (2,7,8),true,(30059/200000)⟩, ⟨areaIndex (2,7,9),true,(55279/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 37,[13, 8, 168],⟨areaIndex (1,5,7),true,(50939/100000)⟩⟩, .regular ⟨.polynomial 18,[6, 178, 13],⟨areaIndex (2,4,5),true,(88593/200000)⟩⟩,
   .regular ⟨.polynomial 47,[179, 12, 170],⟨areaIndex (2,5,7),true,(67259/200000)⟩⟩, .regular ⟨.polynomial 55,[0, 14, 6],⟨areaIndex (2,5,9),true,(74161/100000)⟩⟩,
   .regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(101921/200000)⟩⟩, .regular ⟨.polynomial 21,[27],⟨areaIndex (2,4,5),false,(317077/500000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,3,4),false,(111407/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,1,5, false⟩,[170, 18, 193, 25, 171, 167],⟨areaIndex (1,5,7),false,(719723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,2,5, false⟩,[171, 19, 194, 26, 3, 164],⟨areaIndex (2,5,7),false,(420267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[172, 20, 195, 27, 26, 31, 182],⟨areaIndex (3,4,7),true,(47697/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[173, 21, 196, 28, 10, 38, 25],⟨areaIndex (3,5,7),true,(95387/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[25, 23, 24, 200, 18, 1, 0],⟨areaIndex (3,7,8),true,(108129/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(108129/500000)⟩, ⟨areaIndex (3,5,7),true,(95387/250000)⟩, ⟨areaIndex (3,4,7),true,(47697/250000)⟩,
   ⟨areaIndex (2,5,7),false,(420267/1000000)⟩, ⟨areaIndex (1,5,7),false,(719723/1000000)⟩, ⟨areaIndex (2,3,4),false,(111407/200000)⟩,
   ⟨areaIndex (2,4,5),false,(317077/500000)⟩, ⟨areaIndex (1,2,5),true,(101921/200000)⟩, ⟨areaIndex (2,5,9),true,(74161/100000)⟩,
   ⟨areaIndex (2,5,7),true,(67259/200000)⟩, ⟨areaIndex (2,4,5),true,(88593/200000)⟩, ⟨areaIndex (1,5,7),true,(50939/100000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[147, 1, 9, 195, 14, 7],⟨areaIndex (1,2,7),true,(120601/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, false⟩,[148, 2, 10, 196, 178, 13],⟨areaIndex (1,3,7),false,(268803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[149, 3, 11, 197, 149],⟨areaIndex (3,5,7),false,(95541/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[150, 4, 12, 198, 171, 30],⟨areaIndex (5,7,9),false,(81311/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,3, true⟩,[7, 184, 26, 193, 18, 178, 23],⟨areaIndex (1,3,8),false,(197551/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[8, 185, 27, 194, 12, 16],⟨areaIndex (1,5,8),true,(225491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 186, 28, 195, 40, 192, 8],⟨areaIndex (3,4,8),true,(21877/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 187, 29, 196, 47, 8],⟨areaIndex (3,5,8),true,(16337/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,7, false⟩,[11, 188, 30, 197, 203, 5],⟨areaIndex (3,7,8),false,(49141/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[12, 189, 31, 198, 17, 24],⟨areaIndex (5,8,9),true,(45867/200000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 190],⟨areaIndex (2,3,5),true,(204027/250000)⟩⟩, .regular ⟨.polynomial 24,[10, 30, 206],⟨areaIndex (1,2,3),true,(266559/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(266559/500000)⟩, ⟨areaIndex (2,3,5),true,(204027/250000)⟩, ⟨areaIndex (5,8,9),true,(45867/200000)⟩,
   ⟨areaIndex (3,7,8),false,(49141/200000)⟩, ⟨areaIndex (3,5,8),true,(16337/62500)⟩, ⟨areaIndex (3,4,8),true,(21877/125000)⟩,
   ⟨areaIndex (1,5,8),true,(225491/1000000)⟩, ⟨areaIndex (1,3,8),false,(197551/500000)⟩, ⟨areaIndex (5,7,9),false,(81311/200000)⟩,
   ⟨areaIndex (3,5,7),false,(95541/200000)⟩, ⟨areaIndex (1,3,7),false,(268803/1000000)⟩, ⟨areaIndex (1,2,7),true,(120601/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 48,[33, 6, 4],⟨areaIndex (1,3,5),true,(385509/500000)⟩⟩, .regular ⟨.polynomial 39,[7, 33, 193],⟨areaIndex (1,5,7),true,(538961/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[8, 32, 4],⟨areaIndex (1,5,9),true,(94763/125000)⟩⟩, .regular ⟨.polynomial 26,[210, 207, 17],⟨areaIndex (2,3,4),true,(94197/250000)⟩⟩,
   .regular ⟨.polynomial 41,[4, 25, 23, 211, 163],⟨areaIndex (1,2,7),true,(781/3125)⟩⟩, .regular ⟨.polynomial 42,[5, 203, 4, 1, 164],⟨areaIndex (1,3,4),true,(374961/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[7, 203, 212, 204, 23],⟨areaIndex (3,5,9),true,(7589/50000)⟩⟩, .regular ⟨.polynomial 50,[193, 25, 26, 205, 8],⟨areaIndex (1,4,5),false,(355629/500000)⟩⟩,
   .regular ⟨.polynomial 43,[27, 200, 6, 209, 23],⟨areaIndex (1,5,8),true,(116017/500000)⟩⟩, .regular ⟨.polynomial 30,[10, 201, 210, 22, 24],⟨areaIndex (3,5,8),true,(132513/500000)⟩⟩,
   .regular ⟨.polynomial 57,[8, 205, 220, 23, 20],⟨areaIndex (5,7,9),true,(79619/250000)⟩⟩, .regular ⟨.polynomial 51,[218, 0, 32, 206, 20],⟨areaIndex (2,7,9),true,(127471/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(127471/1000000)⟩, ⟨areaIndex (5,7,9),true,(79619/250000)⟩, ⟨areaIndex (3,5,8),true,(132513/500000)⟩,
   ⟨areaIndex (1,5,8),true,(116017/500000)⟩, ⟨areaIndex (1,4,5),false,(355629/500000)⟩, ⟨areaIndex (3,5,9),true,(7589/50000)⟩,
   ⟨areaIndex (1,3,4),true,(374961/1000000)⟩, ⟨areaIndex (1,2,7),true,(781/3125)⟩, ⟨areaIndex (2,3,4),true,(94197/250000)⟩,
   ⟨areaIndex (1,5,9),true,(94763/125000)⟩, ⟨areaIndex (1,5,7),true,(538961/1000000)⟩, ⟨areaIndex (1,3,5),true,(385509/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 58,[225, 2, 3, 17, 19],⟨areaIndex (4,5,8),true,(33033/200000)⟩⟩, .regular ⟨.polynomial 59,[10, 208, 223, 6, 21],⟨areaIndex (1,3,9),true,(208137/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[15, 224, 35, 0, 221, 11, 201],⟨areaIndex (3,5,7),true,(103889/250000)⟩⟩, .regular ⟨.polynomial 32,[9, 216, 20, 34, 228, 16, 33],⟨areaIndex (1,3,8),true,(63063/200000)⟩⟩,
   .regular ⟨.polynomial 12,[211, 35, 226, 17, 2, 37, 196],⟨areaIndex (1,3,7),true,(11139/50000)⟩⟩, .regular ⟨.polynomial 13,[12, 214, 5, 11, 227, 13, 204],⟨areaIndex (3,4,7),true,(20371/100000)⟩⟩,
   .regular ⟨.polynomial 61,[5, 1, 9, 0, 231, 3, 21],⟨areaIndex (1,4,5),true,(499419/1000000)⟩⟩, .regular ⟨.polynomial 53,[19, 211, 226, 10, 2, 220, 44],⟨areaIndex (3,5,8),true,(289667/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[3, 36, 29],⟨areaIndex (1,3,5),false,(121831/125000)⟩⟩, .regular ⟨.polynomial 46,[5, 12, 1],⟨areaIndex (1,3,5),true,(104627/125000)⟩⟩,
   .regular ⟨.polynomial 17,[229, 226, 4],⟨areaIndex (2,3,4),true,(38971/100000)⟩⟩, .regular ⟨.polynomial 38,[230, 44, 8],⟨areaIndex (2,3,5),true,(844851/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(844851/1000000)⟩, ⟨areaIndex (2,3,4),true,(38971/100000)⟩, ⟨areaIndex (1,3,5),true,(104627/125000)⟩,
   ⟨areaIndex (1,3,5),false,(121831/125000)⟩, ⟨areaIndex (3,5,8),true,(289667/1000000)⟩, ⟨areaIndex (1,4,5),true,(499419/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(20371/100000)⟩, ⟨areaIndex (1,3,7),true,(11139/50000)⟩, ⟨areaIndex (1,3,8),true,(63063/200000)⟩,
   ⟨areaIndex (3,5,7),true,(103889/250000)⟩, ⟨areaIndex (1,3,9),true,(208137/1000000)⟩, ⟨areaIndex (4,5,8),true,(33033/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[211, 12, 234, 19, 18, 1, 221],⟨areaIndex (3,4,7),true,(21501/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[212, 13, 235, 20, 3, 1, 18],⟨areaIndex (3,5,7),true,(221647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,4,5, false⟩,[5, 6, 17, 10, 7, 224],⟨areaIndex (4,5,8),true,(21321/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[19, 0, 18, 240, 10, 2, 1],⟨areaIndex (3,7,8),true,(123361/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(123361/500000)⟩, ⟨areaIndex (4,5,8),true,(21321/125000)⟩, ⟨areaIndex (3,5,7),true,(221647/500000)⟩,
   ⟨areaIndex (3,4,7),true,(21501/100000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 31)
    (index := areaIndex (3,7,8)) (low := (123361/500000))
    (high := (49141/200000)) hb18
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmppppStage0
