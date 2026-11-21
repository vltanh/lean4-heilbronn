module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpppmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(669361/1000000)), ((21139/200000),(129537/250000)), ((117281/250000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((477303/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((256979/1000000),(181481/250000)), ((212863/1000000),(624479/1000000)), ((293983/1000000),(907/1000)), ((29253/62500),(54979/62500)), ((71/100),(1)), ((119863/1000000),(273939/500000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,7) true, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,4,5),false,(741088112283/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(239092867/250000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,8),false,(21328608239/31250000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(1920978861/12500000000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (741088112283/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (239092867/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (21328608239/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (1920978861/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (2,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,5,9) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (3,5,9) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,1,5,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨7,3,4,5,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 7 2 3 5 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 7 2 3 5 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 7 3 5 8 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 4 7 0 1 3 5

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 4 7 2 3 5 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 4 8 2 3 5 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 7 8 1 2 3 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (1,2,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,3,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,4,5,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (3,4,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (4,5,7,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def terms28 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[(3,4,7),(3,4,9)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(4,7,9)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms32 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (1,2,4) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,3,4) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (4,5,9) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (5,8,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨4,1,3,7,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨4,2,3,7,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨7,1,3,8,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨8,2,4,7,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨9,2,3,4,7⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 2 4 1 3 7 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 3 5 1 2 4 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 3 5 2 4 8 9

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 4 7 1 2 3 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 4 9 1 3 5 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 4 9 3 5 7 8

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 5 7 1 2 3 9

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 5 9 1 2 4 7

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 5 9 2 3 4 7

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (1,3,7,8)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (1,7,8,9)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (3,4,7,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (3,5,7,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (3,5,7,9)

def clause62 : Clause := [(relation62.index facts false).getD []]

def terms63 : SignedPoly := [((1),[(3,4,9),(3,4,7)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,7,9)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 7) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation64 : Relation := .fan (2,3,5) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (2,4,5) 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (3,4,7) 8

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (3,4,9) 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨4,2,7,8,9⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨7,2,3,4,9⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨8,1,3,4,7⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 1 8 2 4 5 7

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 2 9 3 4 7 8

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 3 5 1 7 8 9

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 4 7 1 3 5 8

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 4 9 1 5 7 8

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 8 9 1 2 4 7

def clause81 : Clause := [(relation81.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   clause28_holds S hbox hs,
   clause29_holds S hbox hs,
   clause30_holds S hbox hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   clause63_holds S hs,
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 10],⟨areaIndex (3,7,8),false,(214257/1000000)⟩⟩, .regular ⟨.polynomial 0,[1, 19],⟨areaIndex (7,8,9),false,(214257/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 28, 22],⟨areaIndex (2,3,8),false,(146093/250000)⟩⟩, .regular ⟨.polynomial 2,[3, 24, 15],⟨areaIndex (3,7,9),false,(442107/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[4, 24, 15],⟨areaIndex (3,8,9),false,(442107/1000000)⟩⟩, .regular ⟨.polynomial 4,[47, 40, 45, 44, 8],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[47, 35, 46, 36, 14],⟨areaIndex (2,5,9),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 6,[38, 34, 37, 35, 8],⟨areaIndex (2,3,7),true,(61051/500000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 28, 44, 38, 13],⟨areaIndex (2,3,8),true,(205051/1000000)⟩⟩, .regular ⟨.polynomial 8,[3, 28, 47, 38, 11],⟨areaIndex (1,3,9),true,(14091/100000)⟩⟩,
   .regular ⟨.polynomial 9,[46, 29, 0, 30, 15],⟨areaIndex (3,8,9),true,(104391/500000)⟩⟩, .regular ⟨.polynomial 10,[49, 22, 44, 31, 11],⟨areaIndex (1,5,8),true,(127697/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(127697/500000)⟩, ⟨areaIndex (3,8,9),true,(104391/500000)⟩, ⟨areaIndex (1,3,9),true,(14091/100000)⟩,
   ⟨areaIndex (2,3,8),true,(205051/1000000)⟩, ⟨areaIndex (2,3,7),true,(61051/500000)⟩, ⟨areaIndex (2,5,9),true,(52731/500000)⟩,
   ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (3,8,9),false,(442107/1000000)⟩, ⟨areaIndex (3,7,9),false,(442107/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(146093/250000)⟩, ⟨areaIndex (7,8,9),false,(214257/1000000)⟩, ⟨areaIndex (3,7,8),false,(214257/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[42, 24, 5, 33, 12],⟨areaIndex (2,5,7),true,(57711/500000)⟩⟩, .regular ⟨.polynomial 12,[50, 38, 45, 5, 12],⟨areaIndex (1,2,7),true,(46683/500000)⟩⟩,
   .regular ⟨.polynomial 13,[51, 30, 46, 37, 13],⟨areaIndex (1,4,7),true,(161469/1000000)⟩⟩, .regular ⟨.polynomial 14,[38, 27, 36, 30, 11],⟨areaIndex (4,5,7),true,(58689/500000)⟩⟩,
   .regular ⟨.polynomial 15,[56, 35, 49, 45, 20],⟨areaIndex (2,5,9),true,(111989/1000000)⟩⟩, .regular ⟨.polynomial 16,[47, 49, 37, 3, 43, 54, 14],⟨areaIndex (1,5,7),true,(169707/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[37, 4, 1, 55, 47, 0, 20],⟨areaIndex (1,7,9),true,(11893/125000)⟩⟩, .regular ⟨.polynomial 18,[39, 0, 30, 56, 38, 51, 14],⟨areaIndex (1,5,7),true,(22469/100000)⟩⟩,
   .regular ⟨.polynomial 19,[66, 4, 64, 5, 65, 43, 25],⟨areaIndex (0,4,7),true,(4191/40000)⟩⟩, .regular ⟨.polynomial 20,[40, 49, 4, 44, 50, 5, 23],⟨areaIndex (4,7,9),true,(11157/100000)⟩⟩,
   .regular ⟨.polynomial 21,[52, 36, 5, 44, 51, 39, 22],⟨areaIndex (2,4,8),true,(12837/125000)⟩⟩, .regular ⟨.polynomial 22,[52, 55, 13, 48, 63, 41, 21],⟨areaIndex (1,2,3),true,(141897/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(141897/1000000)⟩, ⟨areaIndex (2,4,8),true,(12837/125000)⟩, ⟨areaIndex (4,7,9),true,(11157/100000)⟩,
   ⟨areaIndex (0,4,7),true,(4191/40000)⟩, ⟨areaIndex (1,5,7),true,(22469/100000)⟩, ⟨areaIndex (1,7,9),true,(11893/125000)⟩,
   ⟨areaIndex (1,5,7),true,(169707/1000000)⟩, ⟨areaIndex (2,5,9),true,(111989/1000000)⟩, ⟨areaIndex (4,5,7),true,(58689/500000)⟩,
   ⟨areaIndex (1,4,7),true,(161469/1000000)⟩, ⟨areaIndex (1,2,7),true,(46683/500000)⟩, ⟨areaIndex (2,5,7),true,(57711/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[10, 9, 52],⟨areaIndex (1,2,4),true,(69567/200000)⟩⟩, .regular ⟨.polynomial 24,[16, 2, 47],⟨areaIndex (2,3,4),true,(400747/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[54, 13, 10],⟨areaIndex (2,4,5),true,(1629/5000)⟩⟩, .regular ⟨.polynomial 26,[49, 16, 41],⟨areaIndex (3,4,9),true,(197391/500000)⟩⟩,
   .regular ⟨.polynomial 27,[12, 6, 40],⟨areaIndex (4,5,9),true,(80487/250000)⟩⟩, .regular ⟨.polynomial 28,[68],⟨areaIndex (0,1,4),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 29,[1],⟨areaIndex (3,4,9),false,(558189/1000000)⟩⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (4,5,9),false,(97071/200000)⟩⟩,
   .regular ⟨.polynomial 30,[56],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 30,[52],⟨areaIndex (3,4,5),false,(186137/1000000)⟩⟩,
   .support 31 ⟨areaIndex (3,4,7), areaIndex (3,4,9), areaIndex (4,7,9), (1023/1000)⟩ [57, 3] ⟨areaIndex (4,7,9),true,(63383/500000)⟩, .regular ⟨.polynomial 32,[11],⟨areaIndex (1,2,5),true,(141897/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(141897/1000000)⟩, ⟨areaIndex (4,7,9),true,(63383/500000)⟩, ⟨areaIndex (3,4,5),false,(186137/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(97071/200000)⟩, ⟨areaIndex (3,4,9),false,(558189/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (4,5,9),true,(80487/250000)⟩, ⟨areaIndex (3,4,9),true,(197391/500000)⟩,
   ⟨areaIndex (2,4,5),true,(1629/5000)⟩, ⟨areaIndex (2,3,4),true,(400747/1000000)⟩, ⟨areaIndex (1,2,4),true,(69567/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 33,[60],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 34,[11],⟨areaIndex (2,4,5),false,(599253/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[11],⟨areaIndex (2,3,4),false,(3371/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[48, 4, 82, 18, 86, 14, 79],⟨areaIndex (1,2,7),true,(119927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[46, 65, 72, 0, 74, 13, 57],⟨areaIndex (4,5,7),true,(126451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[46, 62, 21, 78, 81, 70, 24],⟨areaIndex (2,7,9),true,(94783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[47, 62, 30, 78, 18, 72],⟨areaIndex (2,3,8),true,(1671/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[48, 63, 31, 79, 83, 72, 26],⟨areaIndex (2,8,9),true,(1967/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[6, 3, 31, 72, 18, 74],⟨areaIndex (2,3,7),true,(184891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 4, 32, 73, 74, 17, 64],⟨areaIndex (3,7,9),true,(244397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[8, 5, 33, 74, 2, 60, 57],⟨areaIndex (7,8,9),true,(61497/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[16, 61, 36, 69, 2, 75, 5],⟨areaIndex (2,7,8),true,(108607/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(108607/1000000)⟩, ⟨areaIndex (7,8,9),true,(61497/500000)⟩, ⟨areaIndex (3,7,9),true,(244397/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(184891/1000000)⟩, ⟨areaIndex (2,8,9),true,(1967/20000)⟩, ⟨areaIndex (2,3,8),true,(1671/8000)⟩,
   ⟨areaIndex (2,7,9),true,(94783/1000000)⟩, ⟨areaIndex (4,5,7),true,(126451/1000000)⟩, ⟨areaIndex (1,2,7),true,(119927/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(3371/5000)⟩, ⟨areaIndex (2,4,5),false,(599253/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,3,9, false⟩,[17, 62, 37, 70, 17],⟨areaIndex (3,8,9),false,(372189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,3, true⟩,[16, 61, 3, 70, 12, 78],⟨areaIndex (2,3,7),false,(44539/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,9, false⟩,[17, 62, 4, 71, 17],⟨areaIndex (3,7,9),false,(415137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,9, false⟩,[18, 63, 5, 72, 23, 19],⟨areaIndex (4,7,9),false,(104667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[20, 64, 17, 11, 27, 16, 92],⟨areaIndex (1,2,7),true,(773/5000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,3,4, true⟩,[21, 65, 18, 12, 19, 22],⟨areaIndex (3,4,7),false,(17703/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,3,9, true⟩,[22, 66, 19, 13, 26, 73],⟨areaIndex (3,7,9),true,(51381/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[23, 67, 20, 14, 23],⟨areaIndex (4,5,7),false,(265589/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 74],⟨areaIndex (2,3,5),true,(708457/1000000)⟩⟩, .regular ⟨.polynomial 0,[75, 10],⟨areaIndex (3,5,9),true,(180711/250000)⟩⟩,
   .regular ⟨.polynomial 0,[25, 11],⟨areaIndex (3,7,8),false,(157293/1000000)⟩⟩, .regular ⟨.polynomial 0,[26, 77],⟨areaIndex (7,8,9),false,(187287/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(187287/1000000)⟩, ⟨areaIndex (3,7,8),false,(157293/1000000)⟩, ⟨areaIndex (3,5,9),true,(180711/250000)⟩,
   ⟨areaIndex (2,3,5),true,(708457/1000000)⟩, ⟨areaIndex (4,5,7),false,(265589/1000000)⟩, ⟨areaIndex (3,7,9),true,(51381/200000)⟩,
   ⟨areaIndex (3,4,7),false,(17703/50000)⟩, ⟨areaIndex (1,2,7),true,(773/5000)⟩, ⟨areaIndex (4,7,9),false,(104667/500000)⟩,
   ⟨areaIndex (3,7,9),false,(415137/1000000)⟩, ⟨areaIndex (2,3,7),false,(44539/100000)⟩, ⟨areaIndex (3,8,9),false,(372189/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[7, 45, 88],⟨areaIndex (1,2,4),true,(409069/1000000)⟩⟩, .regular ⟨.polynomial 37,[18, 38, 83],⟨areaIndex (2,3,4),true,(404571/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[21, 27, 74],⟨areaIndex (4,5,9),true,(346217/1000000)⟩⟩, .regular ⟨.polynomial 39,[76, 75, 16],⟨areaIndex (5,8,9),true,(154497/500000)⟩⟩,
   .regular ⟨.polynomial 40,[111, 98, 109, 3, 34],⟨areaIndex (1,2,5),true,(156447/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 94, 105, 8, 73],⟨areaIndex (2,5,9),true,(57951/500000)⟩⟩,
   .regular ⟨.polynomial 8,[42, 8, 104, 95, 29],⟨areaIndex (1,3,9),true,(92123/500000)⟩⟩, .regular ⟨.polynomial 9,[103, 9, 0, 87, 72],⟨areaIndex (3,8,9),true,(11049/50000)⟩⟩,
   .regular ⟨.polynomial 41,[107, 33, 53, 40, 14],⟨areaIndex (1,4,9),true,(107129/250000)⟩⟩, .regular ⟨.polynomial 42,[30, 17, 97, 41, 92],⟨areaIndex (2,4,9),false,(374259/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 12, 108, 4, 33],⟨areaIndex (1,5,9),true,(42673/200000)⟩⟩, .regular ⟨.polynomial 11,[14, 83, 5, 92, 38],⟨areaIndex (2,5,7),true,(24957/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(24957/200000)⟩, ⟨areaIndex (1,5,9),true,(42673/200000)⟩, ⟨areaIndex (2,4,9),false,(374259/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(107129/250000)⟩, ⟨areaIndex (3,8,9),true,(11049/50000)⟩, ⟨areaIndex (1,3,9),true,(92123/500000)⟩,
   ⟨areaIndex (2,5,9),true,(57951/500000)⟩, ⟨areaIndex (1,2,5),true,(156447/1000000)⟩, ⟨areaIndex (5,8,9),true,(154497/500000)⟩,
   ⟨areaIndex (4,5,9),true,(346217/1000000)⟩, ⟨areaIndex (2,3,4),true,(404571/1000000)⟩, ⟨areaIndex (1,2,4),true,(409069/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 13,[109, 88, 104, 95, 13],⟨areaIndex (1,4,7),true,(109973/500000)⟩⟩, .regular ⟨.polynomial 44,[110, 26, 105, 18, 14],⟨areaIndex (1,7,9),true,(28077/125000)⟩⟩,
   .regular ⟨.polynomial 45,[24, 18, 102, 95, 97],⟨areaIndex (2,5,7),false,(330981/1000000)⟩⟩, .regular ⟨.polynomial 14,[98, 87, 96, 40, 24],⟨areaIndex (4,5,7),true,(147697/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[28, 90, 32, 92, 16],⟨areaIndex (2,4,8),true,(102767/1000000)⟩⟩, .regular ⟨.polynomial 47,[117, 49, 8, 106, 7],⟨areaIndex (1,3,9),true,(102291/500000)⟩⟩,
   .regular ⟨.polynomial 15,[118, 20, 7, 107, 82],⟨areaIndex (2,5,9),true,(24737/200000)⟩⟩, .regular ⟨.polynomial 48,[108, 44, 37, 51, 28],⟨areaIndex (2,4,9),true,(59267/500000)⟩⟩,
   .regular ⟨.polynomial 18,[100, 6, 16, 117, 22, 112, 31],⟨areaIndex (1,5,7),true,(313953/1000000)⟩⟩, .regular ⟨.polynomial 49,[118, 4, 113, 19, 117, 109, 88],⟨areaIndex (3,7,8),true,(94253/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[119, 5, 114, 20, 118, 110, 23],⟨areaIndex (1,2,4),true,(116231/250000)⟩⟩, .regular ⟨.polynomial 50,[0, 25, 3, 121, 123, 107, 46],⟨areaIndex (1,4,9),true,(470759/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(470759/1000000)⟩, ⟨areaIndex (1,2,4),true,(116231/250000)⟩, ⟨areaIndex (3,7,8),true,(94253/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(313953/1000000)⟩, ⟨areaIndex (2,4,9),true,(59267/500000)⟩, ⟨areaIndex (2,5,9),true,(24737/200000)⟩,
   ⟨areaIndex (1,3,9),true,(102291/500000)⟩, ⟨areaIndex (2,4,8),true,(102767/1000000)⟩, ⟨areaIndex (4,5,7),true,(147697/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(330981/1000000)⟩, ⟨areaIndex (1,7,9),true,(28077/125000)⟩, ⟨areaIndex (1,4,7),true,(109973/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 51,[98, 27, 40, 108, 4, 104, 51],⟨areaIndex (2,4,8),true,(6833/62500)⟩⟩, .regular ⟨.polynomial 52,[114, 12, 7, 113, 125, 108, 33],⟨areaIndex (1,2,3),true,(312553/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[28, 114, 7, 109, 115, 10, 49],⟨areaIndex (4,7,9),true,(31827/250000)⟩⟩, .regular ⟨.polynomial 53,[125, 101, 107, 3, 123, 24, 56],⟨areaIndex (1,5,8),true,(36711/100000)⟩⟩,
   .regular ⟨.polynomial 54,[109, 102, 6, 25, 108, 1, 57],⟨areaIndex (5,7,8),true,(25231/200000)⟩⟩, .regular ⟨.polynomial 55,[3, 101, 118, 8, 129, 110, 14],⟨areaIndex (1,3,9),true,(254431/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[7, 102, 118, 19, 17, 11, 58],⟨areaIndex (1,2,7),true,(93009/500000)⟩⟩, .regular ⟨.polynomial 57,[29, 103, 114, 12, 119, 33, 59],⟨areaIndex (2,3,7),true,(2297/8000)⟩⟩,
   .regular ⟨.polynomial 23,[1, 19, 120],⟨areaIndex (1,2,4),true,(124741/250000)⟩⟩, .regular ⟨.polynomial 58,[130, 125, 11],⟨areaIndex (1,3,8),true,(280253/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[126, 20, 47],⟨areaIndex (1,8,9),true,(44061/100000)⟩⟩, .regular ⟨.polynomial 25,[123, 23, 19],⟨areaIndex (2,4,5),true,(182741/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(182741/500000)⟩, ⟨areaIndex (1,8,9),true,(44061/100000)⟩, ⟨areaIndex (1,3,8),true,(280253/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(124741/250000)⟩, ⟨areaIndex (2,3,7),true,(2297/8000)⟩, ⟨areaIndex (1,2,7),true,(93009/500000)⟩,
   ⟨areaIndex (1,3,9),true,(254431/1000000)⟩, ⟨areaIndex (5,7,8),true,(25231/200000)⟩, ⟨areaIndex (1,5,8),true,(36711/100000)⟩,
   ⟨areaIndex (4,7,9),true,(31827/250000)⟩, ⟨areaIndex (1,2,3),true,(312553/1000000)⟩, ⟨areaIndex (2,4,8),true,(6833/62500)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 60,[118, 14, 112],⟨areaIndex (3,4,7),true,(280253/1000000)⟩⟩, .regular ⟨.polynomial 26,[119, 29, 111],⟨areaIndex (3,4,9),true,(20349/50000)⟩⟩,
   .regular ⟨.polynomial 61,[118, 16, 9],⟨areaIndex (3,5,7),true,(4897/15625)⟩⟩, .regular ⟨.polynomial 62,[0, 66, 111],⟨areaIndex (3,7,9),false,(380729/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[24, 13, 112],⟨areaIndex (4,5,9),true,(73601/200000)⟩⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (3,4,9),false,(128033/250000)⟩⟩,
   .regular ⟨.polynomial 29,[4],⟨areaIndex (4,5,9),false,(473157/1000000)⟩⟩, .regular ⟨.polynomial 30,[45],⟨areaIndex (3,4,5),false,(157293/1000000)⟩⟩,
   .support 31 ⟨areaIndex (3,4,7), areaIndex (3,4,9), areaIndex (4,7,9), (1023/1000)⟩ [7, 2] ⟨areaIndex (4,7,9),true,(139953/1000000)⟩, .support 63 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [7, 51] ⟨areaIndex (3,7,9),true,(66531/250000)⟩,
   .regular ⟨.polynomial 32,[20],⟨areaIndex (1,2,5),true,(312553/1000000)⟩⟩, .regular ⟨.polynomial 34,[11],⟨areaIndex (2,3,4),false,(317259/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(317259/500000)⟩, ⟨areaIndex (1,2,5),true,(312553/1000000)⟩, ⟨areaIndex (3,7,9),true,(66531/250000)⟩,
   ⟨areaIndex (4,7,9),true,(139953/1000000)⟩, ⟨areaIndex (3,4,5),false,(157293/1000000)⟩, ⟨areaIndex (4,5,9),false,(473157/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(128033/250000)⟩, ⟨areaIndex (4,5,9),true,(73601/200000)⟩, ⟨areaIndex (3,7,9),false,(380729/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(4897/15625)⟩, ⟨areaIndex (3,4,9),true,(20349/50000)⟩, ⟨areaIndex (3,4,7),true,(280253/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[115, 136, 35, 17, 13, 64, 122],⟨areaIndex (7,8,9),true,(68091/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[114, 10, 28, 146, 149, 138, 30],⟨areaIndex (2,7,9),true,(47941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[115, 130, 22, 16, 24, 53],⟨areaIndex (2,3,8),true,(114937/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[116, 131, 23, 17, 21, 53],⟨areaIndex (3,8,9),true,(228487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[4, 134, 27, 1, 120, 119],⟨areaIndex (1,2,8),false,(129611/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[11, 127, 1, 135, 21, 141, 3],⟨areaIndex (2,7,8),true,(5151/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,3,9, false⟩,[12, 128, 2, 136, 12],⟨areaIndex (3,8,9),false,(81533/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[82, 127, 9, 16, 58, 36],⟨areaIndex (2,5,7),true,(2659/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, false⟩,[83, 128, 10, 17, 140, 15],⟨areaIndex (4,5,7),true,(157513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,9, false⟩,[84, 129, 11, 18, 19, 14],⟨areaIndex (4,7,9),false,(22597/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[15, 130, 13, 1, 25, 11, 158],⟨areaIndex (1,2,7),true,(237733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,3,4, true⟩,[16, 131, 14, 2, 15, 17],⟨areaIndex (3,4,7),false,(76629/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(76629/250000)⟩, ⟨areaIndex (1,2,7),true,(237733/1000000)⟩, ⟨areaIndex (4,7,9),false,(22597/125000)⟩,
   ⟨areaIndex (4,5,7),true,(157513/1000000)⟩, ⟨areaIndex (2,5,7),true,(2659/20000)⟩, ⟨areaIndex (3,8,9),false,(81533/250000)⟩,
   ⟨areaIndex (2,7,8),true,(5151/40000)⟩, ⟨areaIndex (1,2,8),false,(129611/200000)⟩, ⟨areaIndex (3,8,9),true,(228487/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(114937/500000)⟩, ⟨areaIndex (2,7,9),true,(47941/500000)⟩, ⟨areaIndex (7,8,9),true,(68091/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,3,5, true⟩,[17, 132, 15, 3, 144, 87],⟨areaIndex (3,5,7),false,(381321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,3,8, true⟩,[18, 133, 16, 4, 143, 141, 6],⟨areaIndex (3,7,8),false,(59889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,3,9, true⟩,[19, 134, 17, 5, 24, 64],⟨areaIndex (3,7,9),true,(293799/1000000)⟩⟩, .regular ⟨.polynomial 0,[41, 14],⟨areaIndex (3,5,9),true,(147457/200000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 51, 152],⟨areaIndex (1,2,4),true,(550679/1000000)⟩⟩, .regular ⟨.polynomial 37,[14, 40, 147],⟨areaIndex (2,3,4),true,(216101/500000)⟩⟩,
   .regular ⟨.polynomial 64,[34, 10, 27],⟨areaIndex (2,3,5),true,(733483/1000000)⟩⟩, .regular ⟨.polynomial 65,[155, 11, 10],⟨areaIndex (2,4,5),true,(383463/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[8, 46, 144],⟨areaIndex (3,4,8),false,(119263/1000000)⟩⟩, .regular ⟨.polynomial 67,[151, 17, 143],⟨areaIndex (3,4,9),true,(414487/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 25, 142],⟨areaIndex (4,5,9),true,(195233/500000)⟩⟩, .regular ⟨.polynomial 39,[42, 143, 22],⟨areaIndex (5,8,9),true,(355337/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(355337/1000000)⟩, ⟨areaIndex (4,5,9),true,(195233/500000)⟩, ⟨areaIndex (3,4,9),true,(414487/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(119263/1000000)⟩, ⟨areaIndex (2,4,5),true,(383463/1000000)⟩, ⟨areaIndex (2,3,5),true,(733483/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(216101/500000)⟩, ⟨areaIndex (1,2,4),true,(550679/1000000)⟩, ⟨areaIndex (3,5,9),true,(147457/200000)⟩,
   ⟨areaIndex (3,7,9),true,(293799/1000000)⟩, ⟨areaIndex (3,7,8),false,(59889/500000)⟩, ⟨areaIndex (3,5,7),false,(381321/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 68,[7, 161, 172, 6, 140],⟨areaIndex (2,4,9),true,(131711/1000000)⟩⟩, .regular ⟨.polynomial 5,[26, 162, 173, 6, 141],⟨areaIndex (2,5,9),true,(70087/500000)⟩⟩,
   .regular ⟨.polynomial 69,[173, 10, 138, 30, 32],⟨areaIndex (1,3,5),true,(156581/200000)⟩⟩, .regular ⟨.polynomial 70,[174, 151, 62, 157, 15],⟨areaIndex (1,4,8),true,(2773/10000)⟩⟩,
   .regular ⟨.polynomial 71,[164, 150, 3, 152, 18],⟨areaIndex (2,4,8),true,(57801/500000)⟩⟩, .regular ⟨.polynomial 43,[30, 13, 2, 3, 100],⟨areaIndex (1,5,9),true,(46883/125000)⟩⟩,
   .regular ⟨.polynomial 12,[175, 24, 170, 46, 16],⟨areaIndex (1,2,7),true,(322919/1000000)⟩⟩, .regular ⟨.polynomial 13,[176, 155, 171, 42, 17],⟨areaIndex (1,4,7),true,(289807/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[177, 31, 172, 17, 18],⟨areaIndex (1,7,9),true,(83463/250000)⟩⟩, .regular ⟨.polynomial 72,[169, 18, 31, 44, 23],⟨areaIndex (2,3,7),true,(74947/250000)⟩⟩,
   .regular ⟨.polynomial 73,[0, 154, 32, 43, 42],⟨areaIndex (2,5,7),true,(38039/250000)⟩⟩, .regular ⟨.polynomial 74,[49, 160, 7, 163, 14],⟨areaIndex (1,5,8),true,(434773/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(434773/1000000)⟩, ⟨areaIndex (2,5,7),true,(38039/250000)⟩, ⟨areaIndex (2,3,7),true,(74947/250000)⟩,
   ⟨areaIndex (1,7,9),true,(83463/250000)⟩, ⟨areaIndex (1,4,7),true,(289807/1000000)⟩, ⟨areaIndex (1,2,7),true,(322919/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(46883/125000)⟩, ⟨areaIndex (2,4,8),true,(57801/500000)⟩, ⟨areaIndex (1,4,8),true,(2773/10000)⟩,
   ⟨areaIndex (1,3,5),true,(156581/200000)⟩, ⟨areaIndex (2,5,9),true,(70087/500000)⟩, ⟨areaIndex (2,4,9),true,(131711/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 75,[50, 160, 176, 166, 22],⟨areaIndex (1,4,8),true,(289807/1000000)⟩⟩, .regular ⟨.polynomial 15,[185, 21, 7, 174, 149],⟨areaIndex (2,5,9),true,(36739/250000)⟩⟩,
   .regular ⟨.polynomial 48,[175, 41, 36, 16, 46],⟨areaIndex (2,4,9),true,(138569/1000000)⟩⟩, .regular ⟨.polynomial 18,[167, 6, 15, 184, 23, 179, 32],⟨areaIndex (1,5,7),true,(203387/500000)⟩⟩,
   .regular ⟨.polynomial 76,[20, 180, 5, 3, 176, 4, 35],⟨areaIndex (4,5,7),true,(37093/200000)⟩⟩, .regular ⟨.polynomial 49,[186, 12, 181, 23, 55, 177, 156],⟨areaIndex (3,7,8),true,(99253/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[166, 179, 0, 3, 172, 40, 30],⟨areaIndex (2,8,9),true,(51089/500000)⟩⟩, .regular ⟨.polynomial 78,[183, 27, 42, 16, 10, 171, 30],⟨areaIndex (1,8,9),true,(540839/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[17, 168, 172, 12, 58, 3, 32],⟨areaIndex (1,5,8),true,(99009/200000)⟩⟩, .regular ⟨.polynomial 20,[29, 181, 7, 56, 182, 4, 116],⟨areaIndex (4,7,9),true,(70011/500000)⟩⟩,
   .regular ⟨.polynomial 80,[6, 168, 186, 23, 1, 0, 157],⟨areaIndex (5,7,8),true,(32083/200000)⟩⟩, .regular ⟨.polynomial 81,[183, 3, 15, 4, 16, 169, 162],⟨areaIndex (7,8,9),true,(70849/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(70849/500000)⟩, ⟨areaIndex (5,7,8),true,(32083/200000)⟩, ⟨areaIndex (4,7,9),true,(70011/500000)⟩,
   ⟨areaIndex (1,5,8),true,(99009/200000)⟩, ⟨areaIndex (1,8,9),true,(540839/1000000)⟩, ⟨areaIndex (2,8,9),true,(51089/500000)⟩,
   ⟨areaIndex (3,7,8),true,(99253/1000000)⟩, ⟨areaIndex (4,5,7),true,(37093/200000)⟩, ⟨areaIndex (1,5,7),true,(203387/500000)⟩,
   ⟨areaIndex (2,4,9),true,(138569/1000000)⟩, ⟨areaIndex (2,5,9),true,(36739/250000)⟩, ⟨areaIndex (1,4,8),true,(289807/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 58,[193, 188, 6],⟨areaIndex (1,3,8),true,(285253/1000000)⟩⟩, .regular ⟨.polynomial 59,[189, 16, 1],⟨areaIndex (1,8,9),true,(11371/20000)⟩⟩,
   .regular ⟨.polynomial 61,[178, 8, 3],⟨areaIndex (3,5,7),true,(88167/250000)⟩⟩, .regular ⟨.polynomial 62,[0, 126, 171],⟨areaIndex (3,7,9),false,(341469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[167, 188, 20, 21, 2, 9, 174],⟨areaIndex (7,8,9),true,(153429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, true⟩,[166, 181, 8, 4, 20, 1, 173],⟨areaIndex (7,8,9),false,(152877/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(152877/1000000)⟩, ⟨areaIndex (7,8,9),true,(153429/1000000)⟩, ⟨areaIndex (3,7,9),false,(341469/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(88167/250000)⟩, ⟨areaIndex (1,8,9),true,(11371/20000)⟩, ⟨areaIndex (1,3,8),true,(285253/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 1) (u := 0)
    (index := areaIndex (7,8,9)) (low := (153429/1000000))
    (high := (152877/1000000)) hb14
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpmmmStage0
