module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmpmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmpmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(153/500)), ((21139/200000),(72207/125000)), ((25601/62500),(881577/1000000)), ((83193/200000),(907/1000)), ((85139/250000),(190331/250000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((447707/1000000),(907/1000)), ((345429/1000000),(49693/62500)), ((5169/40000),(26691/50000)), ((475329/1000000),(429573/500000)), ((71/100),(1)), ((119863/1000000),(146649/250000))]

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
   Bracket.fact (0,4,8) true, Bracket.fact (2,4,7) false, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (0,3,8) true, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true, Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(44655991/62500000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,4,9),false,(7886178997/12500000000)⟩,
   ⟨areaIndex (2,4,5),false,(783707532661/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(60119107/62500000)⟩, ⟨areaIndex (1,4,9),false,(866153855957/1000000000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(167517355347/250000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(36058273/100000000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(13001800663/62500000000)⟩,
   ⟨areaIndex (0,2,4),true,(9712091/25000000)⟩, ⟨areaIndex (0,2,3),true,(7535972401/31250000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (44655991/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (7886178997/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (783707532661/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (60119107/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (866153855957/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (167517355347/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (36058273/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (13001800663/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (9712091/25000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (7535972401/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (3,5,9) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (4,5,9) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (4,5,9) 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,5,7,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,5,7,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨4,1,7,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨4,2,5,7,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨4,2,7,8,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨7,3,4,5,8⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨7,3,4,8,9⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨8,3,4,5,7⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨9,0,2,4,5⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨9,2,4,5,7⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 0 2 4 5 7 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 0 2 4 5 8 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 0 4 5 7 8 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 3 5 0 2 4 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 3 5 0 2 4 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 3 5 0 2 4 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 4 7 0 1 2 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 5 8 0 2 4 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 5 8 0 4 7 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 7 8 3 4 5 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,3,4,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,3,4,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (0,3,5,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,4,5,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,4,7,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,4,7,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,4,7,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (3,7,8,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (5,7,8,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def terms43 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation48 : Relation := .fan (0,3,8) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (3,8,9) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨3,0,4,5,8⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨3,0,4,5,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨3,0,4,7,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   clause43_holds S hbox hs,
   clause44_holds S hbox hs,
   clause45_holds S hbox hs,
   clause46_holds S hbox hs,
   clause47_holds S hs,
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 12],⟨areaIndex (4,7,8),false,(57323/500000)⟩⟩, .regular ⟨.polynomial 1,[9, 36, 21],⟨areaIndex (0,5,7),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 34, 21],⟨areaIndex (0,3,8),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 3,[4, 22, 13],⟨areaIndex (3,8,9),false,(628107/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 20, 18],⟨areaIndex (5,7,9),false,(33031/62500)⟩⟩, .regular ⟨.polynomial 5,[5, 18, 15],⟨areaIndex (4,5,8),false,(10703/31250)⟩⟩,
   .regular ⟨.polynomial 6,[46, 24, 42, 33, 10],⟨areaIndex (0,3,9),true,(60271/250000)⟩⟩, .regular ⟨.polynomial 7,[43, 24, 42, 26, 4],⟨areaIndex (3,5,7),true,(105441/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[43, 26, 1, 0, 16],⟨areaIndex (3,7,9),true,(102213/1000000)⟩⟩, .regular ⟨.polynomial 9,[28, 0, 27, 26, 5],⟨areaIndex (3,5,7),true,(11789/100000)⟩⟩,
   .regular ⟨.polynomial 10,[49, 25, 44, 35, 13],⟨areaIndex (0,4,9),true,(443339/1000000)⟩⟩, .regular ⟨.polynomial 10,[50, 26, 45, 36, 17],⟨areaIndex (2,4,5),true,(197383/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(197383/500000)⟩, ⟨areaIndex (0,4,9),true,(443339/1000000)⟩, ⟨areaIndex (3,5,7),true,(11789/100000)⟩,
   ⟨areaIndex (3,7,9),true,(102213/1000000)⟩, ⟨areaIndex (3,5,7),true,(105441/1000000)⟩, ⟨areaIndex (0,3,9),true,(60271/250000)⟩,
   ⟨areaIndex (4,5,8),false,(10703/31250)⟩, ⟨areaIndex (5,7,9),false,(33031/62500)⟩, ⟨areaIndex (3,8,9),false,(628107/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(694137/1000000)⟩, ⟨areaIndex (0,5,7),false,(694137/1000000)⟩, ⟨areaIndex (4,7,8),false,(57323/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[51, 26, 1, 38, 14],⟨areaIndex (0,4,7),true,(61309/500000)⟩⟩, .regular ⟨.polynomial 12,[52, 26, 46, 38, 19],⟨areaIndex (2,4,8),true,(38157/250000)⟩⟩,
   .regular ⟨.polynomial 13,[19, 13, 43, 28, 27],⟨areaIndex (1,4,7),false,(162459/500000)⟩⟩, .regular ⟨.polynomial 14,[3, 29, 41, 30, 17],⟨areaIndex (4,5,7),true,(80247/500000)⟩⟩,
   .regular ⟨.polynomial 15,[42, 29, 2, 30, 15],⟨areaIndex (2,4,9),true,(350133/1000000)⟩⟩, .regular ⟨.polynomial 16,[53, 29, 49, 7, 15],⟨areaIndex (3,5,8),true,(13597/125000)⟩⟩,
   .regular ⟨.polynomial 17,[54, 28, 49, 0, 19],⟨areaIndex (0,5,8),true,(63729/500000)⟩⟩, .regular ⟨.polynomial 18,[3, 29, 34, 31, 14],⟨areaIndex (4,5,8),true,(75183/500000)⟩⟩,
   .regular ⟨.polynomial 19,[43, 32, 37, 4, 19],⟨areaIndex (3,5,7),true,(3213/15625)⟩⟩, .regular ⟨.polynomial 20,[44, 30, 38, 35, 20],⟨areaIndex (3,7,9),true,(150881/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[44, 34, 39, 2, 21],⟨areaIndex (3,5,8),true,(24677/125000)⟩⟩, .regular ⟨.polynomial 22,[60, 38, 54, 6, 29],⟨areaIndex (2,5,9),true,(216777/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(216777/1000000)⟩, ⟨areaIndex (3,5,8),true,(24677/125000)⟩, ⟨areaIndex (3,7,9),true,(150881/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(3213/15625)⟩, ⟨areaIndex (4,5,8),true,(75183/500000)⟩, ⟨areaIndex (0,5,8),true,(63729/500000)⟩,
   ⟨areaIndex (3,5,8),true,(13597/125000)⟩, ⟨areaIndex (2,4,9),true,(350133/1000000)⟩, ⟨areaIndex (4,5,7),true,(80247/500000)⟩,
   ⟨areaIndex (1,4,7),false,(162459/500000)⟩, ⟨areaIndex (2,4,8),true,(38157/250000)⟩, ⟨areaIndex (0,4,7),true,(61309/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[7, 35, 0, 38, 24],⟨areaIndex (2,7,9),true,(164937/1000000)⟩⟩, .regular ⟨.polynomial 24,[9, 62, 36, 64, 39, 63, 25],⟨areaIndex (0,2,7),true,(12479/62500)⟩⟩,
   .regular ⟨.polynomial 25,[6, 63, 36, 65, 39, 64, 26],⟨areaIndex (0,2,8),true,(151369/1000000)⟩⟩, .regular ⟨.polynomial 26,[39, 16, 37, 14, 38, 60, 34],⟨areaIndex (7,8,9),true,(14659/125000)⟩⟩,
   .regular ⟨.polynomial 27,[67, 7, 54, 64, 2, 52, 32],⟨areaIndex (0,4,7),true,(3389/20000)⟩⟩, .regular ⟨.polynomial 28,[68, 6, 62, 57, 2, 53, 37],⟨areaIndex (2,4,8),true,(176463/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[69, 48, 13, 66, 67, 54, 34],⟨areaIndex (0,4,9),true,(541891/1000000)⟩⟩, .regular ⟨.polynomial 30,[73, 45, 61, 2, 72, 57, 16],⟨areaIndex (0,2,9),true,(101739/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[71, 42, 15, 13, 0, 12, 38],⟨areaIndex (2,5,8),true,(21827/200000)⟩⟩, .regular ⟨.polynomial 32,[4, 43, 47, 14, 2, 45, 27],⟨areaIndex (0,7,9),true,(56941/250000)⟩⟩,
   .regular ⟨.polynomial 33,[58, 6, 49, 51, 55, 46, 33],⟨areaIndex (3,5,9),true,(366769/500000)⟩⟩, .regular ⟨.polynomial 33,[36, 34, 59, 7, 50, 52, 47],⟨areaIndex (3,4,9),false,(192321/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(192321/1000000)⟩, ⟨areaIndex (3,5,9),true,(366769/500000)⟩, ⟨areaIndex (0,7,9),true,(56941/250000)⟩,
   ⟨areaIndex (2,5,8),true,(21827/200000)⟩, ⟨areaIndex (0,2,9),true,(101739/1000000)⟩, ⟨areaIndex (0,4,9),true,(541891/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(176463/1000000)⟩, ⟨areaIndex (0,4,7),true,(3389/20000)⟩, ⟨areaIndex (7,8,9),true,(14659/125000)⟩,
   ⟨areaIndex (0,2,8),true,(151369/1000000)⟩, ⟨areaIndex (0,2,7),true,(12479/62500)⟩, ⟨areaIndex (2,7,9),true,(164937/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[71, 7, 59],⟨areaIndex (0,3,4),true,(7109/20000)⟩⟩, .regular ⟨.polynomial 35,[0, 43, 1],⟨areaIndex (0,3,9),false,(44813/62500)⟩⟩,
   .regular ⟨.polynomial 36,[46, 73, 17],⟨areaIndex (0,5,7),false,(116301/200000)⟩⟩, .regular ⟨.polynomial 37,[72, 20, 19],⟨areaIndex (0,4,5),true,(46353/125000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 73, 39],⟨areaIndex (0,7,8),true,(36951/250000)⟩⟩, .regular ⟨.polynomial 39,[67, 11, 40],⟨areaIndex (2,7,8),true,(154817/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[68, 17, 56],⟨areaIndex (2,4,9),true,(350937/1000000)⟩⟩, .regular ⟨.polynomial 41,[60, 21, 15],⟨areaIndex (3,8,9),true,(361153/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[56, 54, 16],⟨areaIndex (5,7,9),true,(37909/125000)⟩⟩, .regular ⟨.polynomial 43,[2],⟨areaIndex (2,4,5),false,(649063/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[61],⟨areaIndex (2,5,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 45,[62],⟨areaIndex (3,4,9),false,(186137/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(186137/1000000)⟩, ⟨areaIndex (2,5,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(649063/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(37909/125000)⟩, ⟨areaIndex (3,8,9),true,(361153/1000000)⟩, ⟨areaIndex (2,4,9),true,(350937/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(154817/1000000)⟩, ⟨areaIndex (0,7,8),true,(36951/250000)⟩, ⟨areaIndex (0,4,5),true,(46353/125000)⟩,
   ⟨areaIndex (0,5,7),false,(116301/200000)⟩, ⟨areaIndex (0,3,9),false,(44813/62500)⟩, ⟨areaIndex (0,3,4),true,(7109/20000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[72],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 46,[14],⟨areaIndex (3,4,5),false,(146599/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[10],⟨areaIndex (0,2,5),true,(46353/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[57, 65, 17, 22, 0, 5, 4],⟨areaIndex (2,5,7),false,(29703/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[13, 64, 11, 33, 15, 76, 75],⟨areaIndex (3,4,8),true,(134973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[1, 65, 11, 20, 10, 68, 67],⟨areaIndex (4,8,9),true,(339257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,7,9, true⟩,[2, 66, 12, 21, 29, 9],⟨areaIndex (7,8,9),true,(13107/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,3, true⟩,[6, 65, 11, 32, 63, 48],⟨areaIndex (0,3,8),false,(15467/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[7, 66, 12, 33, 7],⟨areaIndex (3,8,9),false,(496721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[8, 67, 13, 34, 81, 72],⟨areaIndex (4,5,8),true,(46261/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,3, true⟩,[1, 3, 36, 75, 2, 51],⟨areaIndex (0,3,7),false,(113269/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[2, 4, 37, 76, 83, 1, 74],⟨areaIndex (4,5,7),true,(116741/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(116741/500000)⟩, ⟨areaIndex (0,3,7),false,(113269/500000)⟩, ⟨areaIndex (4,5,8),true,(46261/250000)⟩,
   ⟨areaIndex (3,8,9),false,(496721/1000000)⟩, ⟨areaIndex (0,3,8),false,(15467/31250)⟩, ⟨areaIndex (7,8,9),true,(13107/100000)⟩,
   ⟨areaIndex (4,8,9),true,(339257/1000000)⟩, ⟨areaIndex (3,4,8),true,(134973/1000000)⟩, ⟨areaIndex (2,5,7),false,(29703/62500)⟩,
   ⟨areaIndex (0,2,5),true,(46353/125000)⟩, ⟨areaIndex (3,4,5),false,(146599/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,5,9, true⟩,[60, 15, 74, 0, 60],⟨areaIndex (5,7,9),false,(194007/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, true⟩,[61, 71, 7, 3, 11, 13],⟨areaIndex (3,4,8),false,(4473/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,0,3, true⟩,[1, 7, 72, 74, 70, 3, 55],⟨areaIndex (0,3,8),false,(90949/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[2, 8, 73, 75, 42, 28],⟨areaIndex (3,5,8),true,(112551/500000)⟩⟩,
   .regular ⟨.polynomial 48,[99, 23, 81],⟨areaIndex (0,3,8),true,(83451/250000)⟩⟩, .regular ⟨.polynomial 3,[16, 1, 75],⟨areaIndex (3,8,9),false,(93807/200000)⟩⟩,
   .regular ⟨.polynomial 49,[0, 83, 11],⟨areaIndex (3,7,9),false,(48993/200000)⟩⟩, .regular ⟨.polynomial 50,[75, 5, 30, 3, 2],⟨areaIndex (3,4,5),false,(68853/500000)⟩⟩,
   .regular ⟨.polynomial 51,[76, 20, 30, 0, 33],⟨areaIndex (0,3,4),false,(17897/50000)⟩⟩, .regular ⟨.polynomial 51,[32, 34, 31, 1, 77],⟨areaIndex (3,4,9),true,(92031/500000)⟩⟩,
   .regular ⟨.polynomial 51,[33, 35, 78, 22, 2],⟨areaIndex (0,3,9),true,(140749/200000)⟩⟩, .regular ⟨.polynomial 52,[34, 88, 106, 18, 8],⟨areaIndex (3,4,7),true,(12537/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(12537/125000)⟩, ⟨areaIndex (0,3,9),true,(140749/200000)⟩, ⟨areaIndex (3,4,9),true,(92031/500000)⟩,
   ⟨areaIndex (0,3,4),false,(17897/50000)⟩, ⟨areaIndex (3,4,5),false,(68853/500000)⟩, ⟨areaIndex (3,7,9),false,(48993/200000)⟩,
   ⟨areaIndex (3,8,9),false,(93807/200000)⟩, ⟨areaIndex (0,3,8),true,(83451/250000)⟩, ⟨areaIndex (3,5,8),true,(112551/500000)⟩,
   ⟨areaIndex (0,3,8),false,(90949/200000)⟩, ⟨areaIndex (3,4,8),false,(4473/31250)⟩, ⟨areaIndex (5,7,9),false,(194007/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 53,[107, 2, 1, 0, 5],⟨areaIndex (0,3,4),true,(89503/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(89503/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 4)
    (index := areaIndex (0,3,4)) (low := (89503/250000))
    (high := (17897/50000)) hb7
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmpmpmmStage0
