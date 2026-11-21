module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(281953/500000)), ((21139/200000),(201211/500000)), ((115097/200000),(881577/1000000)), ((606061/1000000),(907/1000)), ((115097/200000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((509807/1000000),(788577/1000000)), ((152929/500000),(117717/200000)), ((159283/1000000),(34639/62500)), ((164407/500000),(748437/1000000)), ((184393/250000),(1)), ((119863/1000000),(205051/500000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true,
   Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true,
   Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,9),false,(83799456123/100000000000)⟩, ⟨areaIndex (1,3,4),false,(60958360281/100000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(60033734397/100000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(67262037943/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(39041639719/100000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(347/500)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(39966265603/100000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(16200543877/100000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (83799456123/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (60958360281/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (60033734397/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (67262037943/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (39041639719/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (39966265603/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (16200543877/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation1 : Relation := .fan (1,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨7,0,1,3,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨7,2,3,8,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 0 3 1 2 4 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 3 2 5 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 0 3 4 5 7 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 4 0 2 3 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 1 4 0 3 5 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 4 0 1 3 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 7 8 0 1 4 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 7 8 1 2 4 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,3,4,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,2,3,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,4,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (2,3,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (2,4,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (2,5,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (3,7,8,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def terms33 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(7,8,9)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (0,2,3) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,4,7) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (0,5,7) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (1,4,7) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (3,8,9) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (4,8,9) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨4,1,2,7,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨7,0,2,4,5⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨7,0,4,8,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨7,1,2,8,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨8,0,4,7,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 0 7 1 2 4 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 0 7 1 2 4 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 1 4 0 2 7 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 1 4 0 7 8 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 1 7 0 3 8 9

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 2 7 0 3 4 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 3 7 0 1 2 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 7 8 0 1 2 4

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,3,4,7)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (1,2,4,7)

def clause60 : Clause := [(relation60.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   clause33_holds S hbox hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 16],⟨areaIndex (1,7,8),false,(5501/31250)⟩⟩, .regular ⟨.polynomial 0,[4, 28],⟨areaIndex (2,7,8),false,(5501/31250)⟩⟩,
   .regular ⟨.polynomial 1,[5, 31, 22],⟨areaIndex (1,2,8),false,(201941/500000)⟩⟩, .regular ⟨.polynomial 2,[48, 39, 45, 41, 12],⟨areaIndex (0,2,5),true,(54407/500000)⟩⟩,
   .regular ⟨.polynomial 3,[49, 32, 47, 37, 7],⟨areaIndex (0,1,9),true,(102603/1000000)⟩⟩, .regular ⟨.polynomial 4,[50, 27, 1, 39, 13],⟨areaIndex (1,2,5),true,(158873/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[14, 3, 51, 26, 40],⟨areaIndex (0,2,8),false,(237829/500000)⟩⟩, .regular ⟨.polynomial 6,[52, 26, 45, 40, 10],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 7,[42, 31, 41, 34, 12],⟨areaIndex (2,4,9),true,(108869/1000000)⟩⟩, .regular ⟨.polynomial 8,[43, 27, 3, 30, 9],⟨areaIndex (1,2,7),true,(47279/200000)⟩⟩,
   .regular ⟨.polynomial 9,[36, 28, 35, 31, 10],⟨areaIndex (2,3,7),true,(11069/100000)⟩⟩, .regular ⟨.polynomial 10,[54, 31, 49, 40, 14],⟨areaIndex (0,4,8),true,(442/3125)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(442/3125)⟩, ⟨areaIndex (2,3,7),true,(11069/100000)⟩, ⟨areaIndex (1,2,7),true,(47279/200000)⟩,
   ⟨areaIndex (2,4,9),true,(108869/1000000)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (0,2,8),false,(237829/500000)⟩,
   ⟨areaIndex (1,2,5),true,(158873/1000000)⟩, ⟨areaIndex (0,1,9),true,(102603/1000000)⟩, ⟨areaIndex (0,2,5),true,(54407/500000)⟩,
   ⟨areaIndex (1,2,8),false,(201941/500000)⟩, ⟨areaIndex (2,7,8),false,(5501/31250)⟩, ⟨areaIndex (1,7,8),false,(5501/31250)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[43, 33, 42, 34, 15],⟨areaIndex (4,5,7),true,(9261/31250)⟩⟩, .regular ⟨.polynomial 12,[44, 33, 42, 35, 16],⟨areaIndex (4,5,8),true,(8943/40000)⟩⟩,
   .regular ⟨.polynomial 13,[55, 26, 49, 46, 13],⟨areaIndex (0,3,7),true,(49133/500000)⟩⟩, .regular ⟨.polynomial 14,[4, 26, 33, 27, 13],⟨areaIndex (3,5,7),true,(102939/500000)⟩⟩,
   .regular ⟨.polynomial 15,[5, 26, 31, 28, 14],⟨areaIndex (3,7,9),true,(26903/250000)⟩⟩, .regular ⟨.polynomial 16,[54, 37, 5, 41, 10],⟨areaIndex (3,4,8),true,(17189/125000)⟩⟩,
   .regular ⟨.polynomial 17,[42, 29, 35, 30, 16],⟨areaIndex (3,5,8),true,(49133/250000)⟩⟩, .regular ⟨.polynomial 18,[53, 56, 39, 63, 48, 58, 16],⟨areaIndex (0,3,4),true,(92533/250000)⟩⟩,
   .regular ⟨.polynomial 19,[38, 57, 31, 59, 37, 5, 18],⟨areaIndex (0,3,5),true,(410461/1000000)⟩⟩, .regular ⟨.polynomial 20,[8, 58, 32, 1, 7, 6, 27],⟨areaIndex (4,7,8),true,(47693/500000)⟩⟩,
   .regular ⟨.polynomial 21,[61, 51, 46, 65, 59, 56, 24],⟨areaIndex (0,2,8),true,(241/1000)⟩⟩, .regular ⟨.polynomial 22,[2, 52, 4, 66, 60, 54, 25],⟨areaIndex (0,5,8),true,(34883/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(34883/200000)⟩, ⟨areaIndex (0,2,8),true,(241/1000)⟩, ⟨areaIndex (4,7,8),true,(47693/500000)⟩,
   ⟨areaIndex (0,3,5),true,(410461/1000000)⟩, ⟨areaIndex (0,3,4),true,(92533/250000)⟩, ⟨areaIndex (3,5,8),true,(49133/250000)⟩,
   ⟨areaIndex (3,4,8),true,(17189/125000)⟩, ⟨areaIndex (3,7,9),true,(26903/250000)⟩, ⟨areaIndex (3,5,7),true,(102939/500000)⟩,
   ⟨areaIndex (0,3,7),true,(49133/500000)⟩, ⟨areaIndex (4,5,8),true,(8943/40000)⟩, ⟨areaIndex (4,5,7),true,(9261/31250)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[68, 45, 56, 62, 65, 50, 27],⟨areaIndex (0,3,7),true,(58953/500000)⟩⟩, .regular ⟨.polynomial 24,[68, 35, 53, 60, 20, 3, 30],⟨areaIndex (1,7,8),true,(101569/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[60, 36, 17, 0, 59, 4, 27],⟨areaIndex (2,7,8),true,(63/625)⟩⟩, .regular ⟨.polynomial 26,[64, 15, 9],⟨areaIndex (0,3,4),true,(23247/62500)⟩⟩,
   .regular ⟨.polynomial 27,[18, 60, 17],⟨areaIndex (1,2,3),true,(88017/200000)⟩⟩, .regular ⟨.polynomial 28,[58, 3, 7],⟨areaIndex (1,4,7),true,(57991/200000)⟩⟩,
   .regular ⟨.polynomial 29,[19, 3, 42],⟨areaIndex (2,3,8),true,(30449/100000)⟩⟩, .regular ⟨.polynomial 30,[52, 4, 9],⟨areaIndex (2,4,8),true,(144593/500000)⟩⟩,
   .regular ⟨.polynomial 31,[49, 5, 43],⟨areaIndex (2,5,7),true,(717/2500)⟩⟩, .regular ⟨.polynomial 32,[45, 16, 43],⟨areaIndex (3,8,9),true,(73403/250000)⟩⟩,
   .regular ⟨.polynomial 33,[56],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 34,[6],⟨areaIndex (1,2,5),true,(88017/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(88017/200000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (3,8,9),true,(73403/250000)⟩,
   ⟨areaIndex (2,5,7),true,(717/2500)⟩, ⟨areaIndex (2,4,8),true,(144593/500000)⟩, ⟨areaIndex (2,3,8),true,(30449/100000)⟩,
   ⟨areaIndex (1,4,7),true,(57991/200000)⟩, ⟨areaIndex (1,2,3),true,(88017/200000)⟩, ⟨areaIndex (0,3,4),true,(23247/62500)⟩,
   ⟨areaIndex (2,7,8),true,(63/625)⟩, ⟨areaIndex (1,7,8),true,(101569/1000000)⟩, ⟨areaIndex (0,3,7),true,(58953/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[50],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 35,[62],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 36,[60],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[47, 7, 27, 16, 11, 65],⟨areaIndex (3,4,8),true,(35253/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[47, 0, 28, 77, 85, 11, 74],⟨areaIndex (1,2,8),true,(66969/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[48, 1, 29, 78, 82, 73, 11],⟨areaIndex (1,7,8),true,(12351/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[46, 31, 74, 32, 82, 19, 79],⟨areaIndex (0,7,8),true,(1763/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,4,5, false⟩,[46, 64, 13, 33, 74, 65],⟨areaIndex (4,5,7),true,(306151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,4,9, true⟩,[47, 65, 14, 34, 72, 35],⟨areaIndex (4,7,9),true,(12387/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,4, true⟩,[48, 13, 74, 4, 88, 83],⟨areaIndex (0,4,8),true,(143567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[49, 14, 75, 5, 41, 38, 51],⟨areaIndex (0,8,9),false,(49631/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,1,2, true⟩,[50, 15, 76, 6, 50],⟨areaIndex (1,2,8),false,(12303/31250)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(12303/31250)⟩, ⟨areaIndex (0,8,9),false,(49631/125000)⟩, ⟨areaIndex (0,4,8),true,(143567/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(12387/100000)⟩, ⟨areaIndex (4,5,7),true,(306151/1000000)⟩, ⟨areaIndex (0,7,8),true,(1763/15625)⟩,
   ⟨areaIndex (1,7,8),true,(12351/100000)⟩, ⟨areaIndex (1,2,8),true,(66969/250000)⟩, ⟨areaIndex (3,4,8),true,(35253/250000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,2,4, true⟩,[51, 16, 77, 7, 51],⟨areaIndex (2,4,8),false,(207503/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, false⟩,[52, 17, 78, 8, 50, 14],⟨areaIndex (4,8,9),false,(121227/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[13, 34, 17, 39, 95, 94, 92],⟨areaIndex (0,1,7),true,(117743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[14, 32, 68, 20, 96, 95, 93],⟨areaIndex (0,1,8),true,(101023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[52, 8, 19, 73, 60, 88],⟨areaIndex (0,4,7),false,(491967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,4, false⟩,[53, 9, 20, 74, 56, 84],⟨areaIndex (1,4,7),false,(25027/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[54, 10, 21, 75, 80, 79],⟨areaIndex (2,3,7),true,(55869/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[55, 11, 22, 76, 16, 17],⟨areaIndex (3,4,7),false,(206451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[56, 12, 23, 77, 56],⟨areaIndex (4,5,7),false,(501777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[8, 35, 30, 78, 80, 70, 23],⟨areaIndex (3,7,9),true,(27591/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[8, 68, 13, 36, 96, 35, 50],⟨areaIndex (0,2,7),true,(30851/125000)⟩⟩, .regular ⟨.polynomial 37,[16, 32],⟨areaIndex (0,2,4),true,(360241/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(360241/500000)⟩, ⟨areaIndex (0,2,7),true,(30851/125000)⟩, ⟨areaIndex (3,7,9),true,(27591/200000)⟩,
   ⟨areaIndex (4,5,7),false,(501777/1000000)⟩, ⟨areaIndex (3,4,7),false,(206451/1000000)⟩, ⟨areaIndex (2,3,7),true,(55869/500000)⟩,
   ⟨areaIndex (1,4,7),false,(25027/62500)⟩, ⟨areaIndex (0,4,7),false,(491967/1000000)⟩, ⟨areaIndex (0,1,8),true,(101023/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(117743/1000000)⟩, ⟨areaIndex (4,8,9),false,(121227/250000)⟩, ⟨areaIndex (2,4,8),false,(207503/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 0,[18, 33],⟨areaIndex (1,2,4),true,(18279/25000)⟩⟩, .regular ⟨.polynomial 0,[64, 34],⟨areaIndex (1,7,8),false,(21029/125000)⟩⟩,
   .regular ⟨.polynomial 0,[65, 20],⟨areaIndex (2,7,8),false,(72761/500000)⟩⟩, .regular ⟨.polynomial 38,[21, 73],⟨areaIndex (1,4,9),true,(4521/6250)⟩⟩,
   .regular ⟨.polynomial 39,[5, 39, 9],⟨areaIndex (0,2,3),true,(119113/250000)⟩⟩, .regular ⟨.polynomial 40,[19, 22, 43],⟨areaIndex (0,4,7),true,(70357/200000)⟩⟩,
   .regular ⟨.polynomial 41,[42, 23, 77],⟨areaIndex (0,5,7),true,(380247/1000000)⟩⟩, .regular ⟨.polynomial 42,[96, 25, 45],⟨areaIndex (1,4,7),true,(38987/125000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 97, 26],⟨areaIndex (4,7,8),false,(91961/500000)⟩⟩, .regular ⟨.polynomial 43,[81, 11, 79],⟨areaIndex (3,8,9),true,(64791/200000)⟩⟩,
   .regular ⟨.polynomial 44,[48, 25, 80],⟨areaIndex (4,8,9),true,(4879/15625)⟩⟩, .regular ⟨.polynomial 7,[10, 94, 104, 97, 75],⟨areaIndex (2,4,9),true,(113849/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(113849/1000000)⟩, ⟨areaIndex (4,8,9),true,(4879/15625)⟩, ⟨areaIndex (3,8,9),true,(64791/200000)⟩,
   ⟨areaIndex (4,7,8),false,(91961/500000)⟩, ⟨areaIndex (1,4,7),true,(38987/125000)⟩, ⟨areaIndex (0,5,7),true,(380247/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(70357/200000)⟩, ⟨areaIndex (0,2,3),true,(119113/250000)⟩, ⟨areaIndex (1,4,9),true,(4521/6250)⟩,
   ⟨areaIndex (2,7,8),false,(72761/500000)⟩, ⟨areaIndex (1,7,8),false,(21029/125000)⟩, ⟨areaIndex (1,2,4),true,(18279/25000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 8,[11, 39, 36, 93, 72],⟨areaIndex (1,2,7),true,(284291/1000000)⟩⟩, .regular ⟨.polynomial 10,[116, 41, 13, 102, 76],⟨areaIndex (0,4,8),true,(73371/500000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 2, 10, 95, 77],⟨areaIndex (4,7,9),true,(13247/100000)⟩⟩, .regular ⟨.polynomial 46,[9, 42, 8, 96, 18],⟨areaIndex (0,2,7),true,(33943/125000)⟩⟩,
   .regular ⟨.polynomial 47,[10, 86, 33, 1, 7],⟨areaIndex (0,7,9),true,(259147/1000000)⟩⟩, .regular ⟨.polynomial 48,[4, 87, 35, 92, 14],⟨areaIndex (1,7,9),true,(32577/125000)⟩⟩,
   .regular ⟨.polynomial 49,[115, 7, 4, 8, 31],⟨areaIndex (3,4,8),true,(192867/1000000)⟩⟩, .regular ⟨.polynomial 50,[5, 89, 36, 8, 32],⟨areaIndex (4,7,8),true,(123107/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[19, 117, 48, 124, 109, 15, 32],⟨areaIndex (0,3,4),true,(411057/1000000)⟩⟩, .regular ⟨.polynomial 51,[20, 38, 49, 30, 110, 5, 33],⟨areaIndex (0,4,7),true,(18009/50000)⟩⟩,
   .regular ⟨.polynomial 52,[21, 5, 10, 31, 115, 0, 83],⟨areaIndex (0,2,7),true,(282077/1000000)⟩⟩, .regular ⟨.polynomial 53,[0, 112, 56, 126, 40, 22, 29],⟨areaIndex (0,2,8),true,(78079/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(78079/250000)⟩, ⟨areaIndex (0,2,7),true,(282077/1000000)⟩, ⟨areaIndex (0,4,7),true,(18009/50000)⟩,
   ⟨areaIndex (0,3,4),true,(411057/1000000)⟩, ⟨areaIndex (4,7,8),true,(123107/1000000)⟩, ⟨areaIndex (3,4,8),true,(192867/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(32577/125000)⟩, ⟨areaIndex (0,7,9),true,(259147/1000000)⟩, ⟨areaIndex (0,2,7),true,(33943/125000)⟩,
   ⟨areaIndex (4,7,9),true,(13247/100000)⟩, ⟨areaIndex (0,4,8),true,(73371/500000)⟩, ⟨areaIndex (1,2,7),true,(284291/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 54,[41, 20, 94, 127, 7, 113, 30],⟨areaIndex (0,8,9),true,(301637/1000000)⟩⟩, .regular ⟨.polynomial 55,[122, 7, 15, 34, 0, 117, 23],⟨areaIndex (0,3,9),true,(537549/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[5, 101, 99, 3, 0, 107, 91],⟨areaIndex (2,3,7),true,(3251/25000)⟩⟩, .regular ⟨.polynomial 57,[132, 99, 3, 119, 35, 0, 39],⟨areaIndex (0,3,7),true,(129113/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[133, 8, 27, 45, 131, 61, 96],⟨areaIndex (1,7,8),true,(12509/100000)⟩⟩, .regular ⟨.polynomial 25,[28, 99, 17, 0, 122, 9, 90],⟨areaIndex (2,7,8),true,(559/5000)⟩⟩,
   .regular ⟨.polynomial 59,[2, 37, 34],⟨areaIndex (0,3,4),false,(113861/200000)⟩⟩, .regular ⟨.polynomial 60,[94, 18, 112],⟨areaIndex (1,4,7),false,(398591/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[121, 3, 12],⟨areaIndex (1,4,7),true,(341197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[2, 14, 19, 130, 42, 125, 0],⟨areaIndex (1,7,8),true,(141927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,1,2, true⟩,[97, 115, 1, 21, 97],⟨areaIndex (1,2,7),false,(68337/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,7, true⟩,[3, 15, 1, 124, 0, 116],⟨areaIndex (2,7,8),false,(6699/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(6699/62500)⟩, ⟨areaIndex (1,2,7),false,(68337/200000)⟩, ⟨areaIndex (1,7,8),true,(141927/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(341197/1000000)⟩, ⟨areaIndex (1,4,7),false,(398591/1000000)⟩, ⟨areaIndex (0,3,4),false,(113861/200000)⟩,
   ⟨areaIndex (2,7,8),true,(559/5000)⟩, ⟨areaIndex (1,7,8),true,(12509/100000)⟩, ⟨areaIndex (0,3,7),true,(129113/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(3251/25000)⟩, ⟨areaIndex (0,3,9),true,(537549/1000000)⟩, ⟨areaIndex (0,8,9),true,(301637/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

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
  exact false_of_endpoints (l := 6) (u := 0)
    (index := areaIndex (2,7,8)) (low := (559/5000))
    (high := (6699/62500)) hb8
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmpmStage0
