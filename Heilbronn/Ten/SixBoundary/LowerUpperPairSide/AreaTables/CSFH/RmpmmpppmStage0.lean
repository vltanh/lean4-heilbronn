module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpmmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmpppmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(721/1000)), ((21139/200000),(201211/500000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(907/1000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(788577/1000000)), ((119863/1000000),(117717/200000)), ((21133/200000),(588147/1000000)), ((302423/1000000),(862161/1000000)), ((365581/500000),(1)), ((119863/1000000),(344117/500000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (2,4,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(37871881/40000000)⟩, ⟨areaIndex (2,3,4),false,(17117/40000)⟩,
   ⟨areaIndex (1,3,4),false,(30582513541/50000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,3,4),false,(12039905583/20000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(149578551/200000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(19417486459/50000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(347/500)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(7960094417/20000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(8079835297/50000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (37871881/40000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (17117/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (30582513541/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (12039905583/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (149578551/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (19417486459/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (7960094417/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (8079835297/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(1,2,4)]), ((-1),[(1,7,8)]), ((-1),[(2,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,2,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,2,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,4,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,1,4,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨7,1,2,5,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 3 1 2 4 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 4 0 2 3 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 4 2 5 7 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 4 0 1 3 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 7 8 0 1 2 4

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 7 8 1 2 4 5

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,2,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,2,3,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,2,4,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,2,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,3,4,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,4,5,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,4,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (4,5,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def terms31 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation35 : Relation := .fan (2,3,8) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,4,5) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,4,8) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨8,0,1,2,3⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨8,0,2,5,7⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨8,1,2,3,5⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨8,1,2,3,7⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨8,1,2,5,7⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 14],⟨areaIndex (1,7,8),false,(5501/31250)⟩⟩, .regular ⟨.polynomial 1,[5, 30, 18],⟨areaIndex (1,4,7),false,(294941/500000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 26, 18],⟨areaIndex (1,2,8),false,(201941/500000)⟩⟩, .regular ⟨.polynomial 2,[7, 31, 27],⟨areaIndex (2,4,8),false,(294941/500000)⟩⟩,
   .regular ⟨.polynomial 3,[46, 37, 43, 40, 12],⟨areaIndex (0,2,5),true,(48931/500000)⟩⟩, .regular ⟨.polynomial 4,[42, 37, 41, 39, 10],⟨areaIndex (0,2,8),true,(168699/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[48, 24, 1, 36, 13],⟨areaIndex (1,2,5),true,(150251/1000000)⟩⟩, .regular ⟨.polynomial 6,[49, 23, 1, 37, 14],⟨areaIndex (1,2,8),true,(40559/250000)⟩⟩,
   .regular ⟨.polynomial 6,[15, 5, 50, 24, 38],⟨areaIndex (0,2,8),false,(237829/500000)⟩⟩, .regular ⟨.polynomial 7,[6, 9, 2, 25, 39],⟨areaIndex (2,5,8),false,(226321/500000)⟩⟩,
   .regular ⟨.polynomial 8,[40, 24, 2, 27, 6],⟨areaIndex (1,2,7),true,(134993/1000000)⟩⟩, .regular ⟨.polynomial 9,[29, 25, 28, 26, 7],⟨areaIndex (2,5,7),true,(124077/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(124077/1000000)⟩, ⟨areaIndex (1,2,7),true,(134993/1000000)⟩, ⟨areaIndex (2,5,8),false,(226321/500000)⟩,
   ⟨areaIndex (0,2,8),false,(237829/500000)⟩, ⟨areaIndex (1,2,8),true,(40559/250000)⟩, ⟨areaIndex (1,2,5),true,(150251/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(168699/1000000)⟩, ⟨areaIndex (0,2,5),true,(48931/500000)⟩, ⟨areaIndex (2,4,8),false,(294941/500000)⟩,
   ⟨areaIndex (1,2,8),false,(201941/500000)⟩, ⟨areaIndex (1,4,7),false,(294941/500000)⟩, ⟨areaIndex (1,7,8),false,(5501/31250)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[49, 23, 47, 31, 14],⟨areaIndex (0,3,9),true,(147131/1000000)⟩⟩, .regular ⟨.polynomial 11,[53, 29, 49, 37, 17],⟨areaIndex (0,4,8),true,(70647/500000)⟩⟩,
   .regular ⟨.polynomial 12,[39, 30, 38, 32, 18],⟨areaIndex (4,5,8),true,(13927/62500)⟩⟩, .regular ⟨.polynomial 13,[8, 25, 42, 3, 16],⟨areaIndex (1,5,7),true,(123699/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 25, 0, 30, 15],⟨areaIndex (2,5,7),true,(13667/100000)⟩⟩, .regular ⟨.polynomial 15,[51, 33, 3, 37, 8],⟨areaIndex (3,4,8),true,(68713/500000)⟩⟩,
   .regular ⟨.polynomial 16,[34, 27, 32, 3, 8],⟨areaIndex (4,7,8),true,(51553/500000)⟩⟩, .regular ⟨.polynomial 17,[49, 53, 35, 60, 43, 56, 24],⟨areaIndex (1,2,8),true,(248067/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[57, 44, 40, 60, 54, 50, 23],⟨areaIndex (0,2,8),true,(239747/1000000)⟩⟩, .regular ⟨.polynomial 19,[4, 45, 30, 51, 35, 46, 19],⟨areaIndex (2,5,8),true,(192189/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[63, 38, 56, 52, 60, 45, 29],⟨areaIndex (1,3,8),true,(69951/500000)⟩⟩, .regular ⟨.polynomial 21,[30, 22, 65, 4, 63, 37, 53],⟨areaIndex (0,7,8),false,(188139/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,7,8),false,(188139/1000000)⟩, ⟨areaIndex (1,3,8),true,(69951/500000)⟩, ⟨areaIndex (2,5,8),true,(192189/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(239747/1000000)⟩, ⟨areaIndex (1,2,8),true,(248067/1000000)⟩, ⟨areaIndex (4,7,8),true,(51553/500000)⟩,
   ⟨areaIndex (3,4,8),true,(68713/500000)⟩, ⟨areaIndex (2,5,7),true,(13667/100000)⟩, ⟨areaIndex (1,5,7),true,(123699/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(13927/62500)⟩, ⟨areaIndex (0,4,8),true,(70647/500000)⟩, ⟨areaIndex (0,3,9),true,(147131/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[54, 33, 49, 38, 17, 5, 24],⟨areaIndex (1,7,8),true,(16469/125000)⟩⟩, .regular ⟨.polynomial 22,[25, 24, 55, 34, 50, 39, 6],⟨areaIndex (1,2,5),false,(528847/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 2, 40],⟨areaIndex (0,2,7),true,(4519/31250)⟩⟩, .regular ⟨.polynomial 24,[16, 53, 48],⟨areaIndex (1,2,3),true,(320993/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[32, 8, 52],⟨areaIndex (2,4,8),false,(86963/200000)⟩⟩, .regular ⟨.polynomial 26,[9, 28, 43],⟨areaIndex (1,2,7),true,(33007/200000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 54, 12],⟨areaIndex (1,3,4),true,(46291/125000)⟩⟩, .regular ⟨.polynomial 28,[47, 9, 16],⟨areaIndex (2,4,5),true,(694021/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[49, 46, 13],⟨areaIndex (2,4,8),true,(144553/500000)⟩⟩, .regular ⟨.polynomial 30,[18, 14, 42],⟨areaIndex (4,5,7),true,(209469/500000)⟩⟩,
   .regular ⟨.polynomial 31,[6],⟨areaIndex (1,2,5),true,(320993/1000000)⟩⟩, .regular ⟨.polynomial 31,[9],⟨areaIndex (1,2,3),false,(528847/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,3),false,(528847/1000000)⟩, ⟨areaIndex (1,2,5),true,(320993/1000000)⟩, ⟨areaIndex (4,5,7),true,(209469/500000)⟩,
   ⟨areaIndex (2,4,8),true,(144553/500000)⟩, ⟨areaIndex (2,4,5),true,(694021/1000000)⟩, ⟨areaIndex (1,3,4),true,(46291/125000)⟩,
   ⟨areaIndex (1,2,7),true,(33007/200000)⟩, ⟨areaIndex (2,4,8),false,(86963/200000)⟩, ⟨areaIndex (1,2,3),true,(320993/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(4519/31250)⟩, ⟨areaIndex (1,2,5),false,(528847/1000000)⟩, ⟨areaIndex (1,7,8),true,(16469/125000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 32,[48],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 32,[59],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 33,[6],⟨areaIndex (2,3,4),false,(305979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[46, 6, 25, 18, 26, 58, 50],⟨areaIndex (3,8,9),true,(110751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[46, 53, 71, 13, 74, 60, 0],⟨areaIndex (3,7,8),true,(121623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[5, 62, 67, 11, 79, 20, 75],⟨areaIndex (0,7,8),true,(59403/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,2, true⟩,[46, 9, 66, 22, 84, 49],⟨areaIndex (0,2,8),false,(206383/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[47, 10, 67, 23, 7, 4],⟨areaIndex (2,3,8),false,(197101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[48, 11, 68, 24, 9, 44],⟨areaIndex (2,5,8),false,(81953/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[49, 12, 69, 25, 14, 68],⟨areaIndex (3,4,8),true,(19023/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,3,5, false⟩,[50, 13, 70, 26, 73, 68, 8],⟨areaIndex (3,5,8),true,(9607/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,5, false⟩,[51, 14, 71, 27, 72, 15],⟨areaIndex (4,5,8),true,(227893/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(227893/1000000)⟩, ⟨areaIndex (3,5,8),true,(9607/62500)⟩, ⟨areaIndex (3,4,8),true,(19023/125000)⟩,
   ⟨areaIndex (2,5,8),false,(81953/250000)⟩, ⟨areaIndex (2,3,8),false,(197101/500000)⟩, ⟨areaIndex (0,2,8),false,(206383/500000)⟩,
   ⟨areaIndex (0,7,8),true,(59403/500000)⟩, ⟨areaIndex (3,7,8),true,(121623/1000000)⟩, ⟨areaIndex (3,8,9),true,(110751/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(305979/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[11, 1, 26, 68, 90, 89, 87],⟨areaIndex (0,1,8),true,(109581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[12, 2, 27, 69, 10, 11],⟨areaIndex (3,4,8),false,(241157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[6, 9, 64, 71, 92, 91, 1],⟨areaIndex (0,1,7),true,(28843/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[7, 10, 65, 72, 73, 29],⟨areaIndex (2,5,7),true,(209069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[8, 11, 66, 73, 13, 2],⟨areaIndex (3,4,7),false,(437/2000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,8, false⟩,[9, 12, 67, 74, 20, 7],⟨areaIndex (4,7,8),true,(1251/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[54, 20, 2, 71, 77, 76],⟨areaIndex (2,3,7),true,(6331/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[55, 21, 3, 72, 55],⟨areaIndex (4,5,7),false,(144877/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[56, 8, 34, 23, 86, 21],⟨areaIndex (1,2,8),true,(256563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[28, 3, 71, 74, 87, 0],⟨areaIndex (1,2,7),true,(20331/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 67, 4, 10, 98, 97, 7],⟨areaIndex (0,1,8),true,(56403/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 68, 5, 11, 89, 24, 1],⟨areaIndex (1,2,8),true,(15373/50000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(15373/50000)⟩, ⟨areaIndex (0,1,8),true,(56403/500000)⟩, ⟨areaIndex (1,2,7),true,(20331/100000)⟩,
   ⟨areaIndex (1,2,8),true,(256563/1000000)⟩, ⟨areaIndex (4,5,7),false,(144877/250000)⟩, ⟨areaIndex (2,3,7),true,(6331/62500)⟩,
   ⟨areaIndex (4,7,8),true,(1251/10000)⟩, ⟨areaIndex (3,4,7),false,(437/2000)⟩, ⟨areaIndex (2,5,7),true,(209069/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(28843/250000)⟩, ⟨areaIndex (3,4,8),false,(241157/1000000)⟩, ⟨areaIndex (0,1,8),true,(109581/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[4, 69, 6, 12, 28, 8],⟨areaIndex (2,5,8),true,(96797/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[5, 70, 7, 13, 23, 8],⟨areaIndex (3,4,8),false,(55621/250000)⟩⟩,
   .regular ⟨.polynomial 34,[20, 76],⟨areaIndex (0,2,4),true,(11229/15625)⟩⟩, .regular ⟨.polynomial 0,[38, 77],⟨areaIndex (1,2,4),true,(365801/500000)⟩⟩,
   .regular ⟨.polynomial 2,[68, 4, 88],⟨areaIndex (2,4,8),false,(187711/500000)⟩⟩, .regular ⟨.polynomial 35,[10, 79, 24],⟨areaIndex (2,3,8),true,(315919/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[83, 14, 32],⟨areaIndex (2,4,5),true,(721007/1000000)⟩⟩, .regular ⟨.polynomial 37,[84, 81, 13],⟨areaIndex (2,4,8),true,(3111/10000)⟩⟩,
   .regular ⟨.polynomial 38,[110, 93, 107, 4, 42],⟨areaIndex (0,1,4),true,(49237/250000)⟩⟩, .regular ⟨.polynomial 9,[2, 83, 86, 8, 4],⟨areaIndex (2,5,7),true,(113283/500000)⟩⟩,
   .regular ⟨.polynomial 11,[1, 2, 7, 94, 74],⟨areaIndex (0,4,8),true,(165109/1000000)⟩⟩, .regular ⟨.polynomial 12,[96, 3, 95, 4, 75],⟨areaIndex (4,5,8),true,(30267/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(30267/125000)⟩, ⟨areaIndex (0,4,8),true,(165109/1000000)⟩, ⟨areaIndex (2,5,7),true,(113283/500000)⟩,
   ⟨areaIndex (0,1,4),true,(49237/250000)⟩, ⟨areaIndex (2,4,8),true,(3111/10000)⟩, ⟨areaIndex (2,4,5),true,(721007/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(315919/1000000)⟩, ⟨areaIndex (2,4,8),false,(187711/500000)⟩, ⟨areaIndex (1,2,4),true,(365801/500000)⟩,
   ⟨areaIndex (0,2,4),true,(11229/15625)⟩, ⟨areaIndex (3,4,8),false,(55621/250000)⟩, ⟨areaIndex (2,5,8),true,(96797/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 39,[5, 81, 2, 0, 16],⟨areaIndex (2,5,8),true,(105187/500000)⟩⟩, .regular ⟨.polynomial 40,[14, 7, 107, 13, 30],⟨areaIndex (1,3,8),true,(155611/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[108, 6, 3, 8, 12],⟨areaIndex (0,2,8),true,(36449/100000)⟩⟩, .regular ⟨.polynomial 15,[32, 13, 109, 7, 4],⟨areaIndex (2,3,8),false,(38097/100000)⟩⟩,
   .regular ⟨.polynomial 41,[1, 29, 110, 3, 0],⟨areaIndex (0,5,8),true,(198417/1000000)⟩⟩, .regular ⟨.polynomial 42,[2, 86, 0, 91, 53],⟨areaIndex (2,5,8),true,(278253/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[4, 10, 102, 12, 16],⟨areaIndex (1,2,8),true,(349647/1000000)⟩⟩, .regular ⟨.polynomial 44,[0, 32, 5, 1, 3],⟨areaIndex (1,5,8),true,(254729/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[79, 4, 6, 94, 1],⟨areaIndex (3,7,8),false,(37603/250000)⟩⟩, .regular ⟨.polynomial 46,[2, 90, 1, 95, 36],⟨areaIndex (1,7,8),true,(8573/50000)⟩⟩,
   .regular ⟨.polynomial 46,[81, 37, 3, 91, 96],⟨areaIndex (1,5,8),false,(135421/500000)⟩⟩, .regular ⟨.polynomial 47,[9, 92, 1, 36, 2],⟨areaIndex (1,5,8),true,(67859/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(67859/250000)⟩, ⟨areaIndex (1,5,8),false,(135421/500000)⟩, ⟨areaIndex (1,7,8),true,(8573/50000)⟩,
   ⟨areaIndex (3,7,8),false,(37603/250000)⟩, ⟨areaIndex (1,5,8),true,(254729/1000000)⟩, ⟨areaIndex (1,2,8),true,(349647/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(278253/1000000)⟩, ⟨areaIndex (0,5,8),true,(198417/1000000)⟩, ⟨areaIndex (2,3,8),false,(38097/100000)⟩,
   ⟨areaIndex (0,2,8),true,(36449/100000)⟩, ⟨areaIndex (1,3,8),true,(155611/1000000)⟩, ⟨areaIndex (2,5,8),true,(105187/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (1,5,8)) (low := (67859/250000))
    (high := (135421/500000)) hb7
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmpppmStage0
