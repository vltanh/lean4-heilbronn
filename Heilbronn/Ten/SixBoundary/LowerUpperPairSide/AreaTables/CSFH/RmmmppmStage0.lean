module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmmmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmppmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((147761/250000),(881577/1000000)), ((645631/1000000),(907/1000)), ((147761/250000),(881577/1000000)), ((645631/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(788577/1000000)), ((119863/1000000),(28819/50000)), ((27347/200000),(36517/62500)), ((56049/200000),(189147/250000)), ((93453/125000),(1)), ((119863/1000000),(33337/62500))]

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
   Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(102239/250000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(236258227/250000000)⟩,
   ⟨areaIndex (1,4,9),false,(836129612813/1000000000000)⟩, ⟨areaIndex (1,3,4),false,(580948639781/1000000000000)⟩, ⟨areaIndex (1,2,9),false,(12932789117/31250000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,9),false,(39356525603/62500000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(1541688559/2000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(419051360219/1000000000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(645631/1000000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(347/500)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(163870387187/1000000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (102239/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (236258227/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (836129612813/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (580948639781/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (12932789117/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (39356525603/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (1541688559/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (419051360219/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (645631/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (163870387187/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation4 : Relation := .plucker ⟨0,2,3,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,2,3,4,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,1,4,5,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨7,1,2,5,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 9 2 3 7 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 4 0 2 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 4 2 5 7 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 3 9 0 2 4 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 7 8 0 2 4 5

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 1 2 4 5

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,2,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,8,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,2,3,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,3,4,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,3,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (2,4,5,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,4,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (4,5,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def terms31 : SignedPoly := [((1),[(1,2,4),(1,2,9)]), ((-105741/100000),[(1,2,4)]), ((-105741/100000),[(1,4,9)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 2 9 3 4 1 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms32 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (1,2,3) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (3,5,7) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 17],⟨areaIndex (1,7,8),false,(5501/31250)⟩⟩, .regular ⟨.polynomial 1,[7, 34, 21],⟨areaIndex (1,4,7),false,(294941/500000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 29, 21],⟨areaIndex (1,2,8),false,(201941/500000)⟩⟩, .regular ⟨.polynomial 2,[9, 35, 30],⟨areaIndex (2,4,8),false,(294941/500000)⟩⟩,
   .regular ⟨.polynomial 3,[50, 42, 48, 46, 14],⟨areaIndex (0,2,5),true,(94949/1000000)⟩⟩, .regular ⟨.polynomial 4,[48, 41, 46, 45, 12],⟨areaIndex (0,2,8),true,(114959/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[41, 33, 40, 35, 10],⟨areaIndex (1,2,8),true,(1947/12500)⟩⟩, .regular ⟨.polynomial 6,[53, 28, 2, 41, 16],⟨areaIndex (1,2,5),true,(73979/500000)⟩⟩,
   .regular ⟨.polynomial 7,[50, 25, 2, 28, 4],⟨areaIndex (0,2,7),true,(127539/1000000)⟩⟩, .regular ⟨.polynomial 8,[6, 10, 1, 28, 43],⟨areaIndex (2,5,8),false,(113391/250000)⟩⟩,
   .regular ⟨.polynomial 9,[44, 27, 3, 30, 6],⟨areaIndex (1,2,7),true,(33493/250000)⟩⟩, .regular ⟨.polynomial 10,[32, 28, 31, 29, 7],⟨areaIndex (2,5,7),true,(124077/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(124077/1000000)⟩, ⟨areaIndex (1,2,7),true,(33493/250000)⟩, ⟨areaIndex (2,5,8),false,(113391/250000)⟩,
   ⟨areaIndex (0,2,7),true,(127539/1000000)⟩, ⟨areaIndex (1,2,5),true,(73979/500000)⟩, ⟨areaIndex (1,2,8),true,(1947/12500)⟩,
   ⟨areaIndex (0,2,8),true,(114959/1000000)⟩, ⟨areaIndex (0,2,5),true,(94949/1000000)⟩, ⟨areaIndex (2,4,8),false,(294941/500000)⟩,
   ⟨areaIndex (1,2,8),false,(201941/500000)⟩, ⟨areaIndex (1,4,7),false,(294941/500000)⟩, ⟨areaIndex (1,7,8),false,(5501/31250)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[57, 31, 54, 39, 18],⟨areaIndex (0,4,8),true,(142111/1000000)⟩⟩, .regular ⟨.polynomial 12,[41, 32, 40, 34, 19],⟨areaIndex (4,5,8),true,(14617/62500)⟩⟩,
   .regular ⟨.polynomial 13,[6, 27, 45, 2, 16],⟨areaIndex (1,5,7),true,(2007/15625)⟩⟩, .regular ⟨.polynomial 14,[4, 27, 0, 32, 14],⟨areaIndex (2,5,7),true,(138639/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[45, 35, 43, 39, 13],⟨areaIndex (3,4,8),true,(16061/125000)⟩⟩, .regular ⟨.polynomial 16,[36, 29, 34, 3, 7],⟨areaIndex (4,7,8),true,(2629/25000)⟩⟩,
   .regular ⟨.polynomial 17,[42, 54, 35, 57, 41, 55, 26],⟨areaIndex (3,7,8),true,(19229/200000)⟩⟩, .regular ⟨.polynomial 18,[34, 64, 55, 53, 60, 46, 22],⟨areaIndex (0,2,8),true,(162903/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 47, 32, 54, 37, 48, 18],⟨areaIndex (2,5,8),true,(197339/1000000)⟩⟩, .regular ⟨.polynomial 20,[40, 60, 8, 43, 1, 35, 30],⟨areaIndex (3,8,9),true,(60237/500000)⟩⟩,
   .regular ⟨.polynomial 21,[64, 34, 60, 39, 17, 4, 23],⟨areaIndex (0,7,8),true,(23587/250000)⟩⟩, .regular ⟨.polynomial 22,[57, 35, 51, 40, 15, 5, 24],⟨areaIndex (1,7,8),true,(33767/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(33767/250000)⟩, ⟨areaIndex (0,7,8),true,(23587/250000)⟩, ⟨areaIndex (3,8,9),true,(60237/500000)⟩,
   ⟨areaIndex (2,5,8),true,(197339/1000000)⟩, ⟨areaIndex (0,2,8),true,(162903/1000000)⟩, ⟨areaIndex (3,7,8),true,(19229/200000)⟩,
   ⟨areaIndex (4,7,8),true,(2629/25000)⟩, ⟨areaIndex (3,4,8),true,(16061/125000)⟩, ⟨areaIndex (2,5,7),true,(138639/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(2007/15625)⟩, ⟨areaIndex (4,5,8),true,(14617/62500)⟩, ⟨areaIndex (0,4,8),true,(142111/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[25, 23, 58, 36, 52, 41, 6],⟨areaIndex (1,2,5),false,(245683/500000)⟩⟩, .regular ⟨.polynomial 23,[34, 16, 45],⟨areaIndex (0,4,7),false,(330519/500000)⟩⟩,
   .regular ⟨.polynomial 24,[66, 62, 4],⟨areaIndex (0,3,9),true,(153237/500000)⟩⟩, .regular ⟨.polynomial 25,[16, 57, 51],⟨areaIndex (1,2,3),true,(79993/250000)⟩⟩,
   .regular ⟨.polynomial 26,[57, 55, 11],⟨areaIndex (1,3,4),true,(39311/125000)⟩⟩, .regular ⟨.polynomial 27,[53, 46, 10],⟨areaIndex (2,3,8),true,(56429/200000)⟩⟩,
   .regular ⟨.polynomial 28,[49, 9, 16],⟨areaIndex (2,4,5),true,(710211/1000000)⟩⟩, .regular ⟨.polynomial 28,[32, 10, 17],⟨areaIndex (2,4,8),false,(225183/500000)⟩⟩,
   .regular ⟨.polynomial 29,[52, 49, 14],⟨areaIndex (2,4,8),true,(7279/25000)⟩⟩, .regular ⟨.polynomial 30,[19, 15, 45],⟨areaIndex (4,5,7),true,(13501/31250)⟩⟩,
   .support 31 ⟨areaIndex (1,2,4), areaIndex (1,2,9), areaIndex (1,4,9), (105741/100000)⟩ [68, 39] ⟨areaIndex (1,4,9),true,(211191/500000)⟩, .support 32 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [50, 3] ⟨areaIndex (2,4,9),true,(39043/250000)⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(39043/250000)⟩, ⟨areaIndex (1,4,9),true,(211191/500000)⟩, ⟨areaIndex (4,5,7),true,(13501/31250)⟩,
   ⟨areaIndex (2,4,8),true,(7279/25000)⟩, ⟨areaIndex (2,4,8),false,(225183/500000)⟩, ⟨areaIndex (2,4,5),true,(710211/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(56429/200000)⟩, ⟨areaIndex (1,3,4),true,(39311/125000)⟩, ⟨areaIndex (1,2,3),true,(79993/250000)⟩,
   ⟨areaIndex (0,3,9),true,(153237/500000)⟩, ⟨areaIndex (0,4,7),false,(330519/500000)⟩, ⟨areaIndex (1,2,5),false,(245683/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 33,[8],⟨areaIndex (1,2,5),true,(79993/250000)⟩⟩, .regular ⟨.polynomial 33,[12],⟨areaIndex (1,2,3),false,(245683/500000)⟩⟩,
   .regular ⟨.polynomial 34,[63],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 35,[8],⟨areaIndex (2,3,4),false,(289789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[49, 7, 27, 20, 13, 62, 54],⟨areaIndex (3,8,9),true,(10219/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[15, 23, 18, 28, 87, 75, 30],⟨areaIndex (1,2,8),true,(187587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[48, 9, 69, 0, 47, 42],⟨areaIndex (2,8,9),false,(363061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[49, 10, 70, 1, 14, 69],⟨areaIndex (3,4,8),true,(13221/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,3,5, false⟩,[50, 11, 71, 2, 75, 69, 5],⟨areaIndex (3,5,8),true,(6839/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,5, false⟩,[51, 12, 72, 3, 73, 14],⟨areaIndex (4,5,8),true,(242383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[52, 13, 73, 4, 11, 10],⟨areaIndex (4,8,9),true,(177223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, true⟩,[51, 3, 74, 76, 9, 7],⟨areaIndex (2,3,8),false,(190219/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(190219/500000)⟩, ⟨areaIndex (4,8,9),true,(177223/1000000)⟩, ⟨areaIndex (4,5,8),true,(242383/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(6839/40000)⟩, ⟨areaIndex (3,4,8),true,(13221/100000)⟩, ⟨areaIndex (2,8,9),false,(363061/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(187587/1000000)⟩, ⟨areaIndex (3,8,9),true,(10219/62500)⟩, ⟨areaIndex (2,3,4),false,(289789/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (1,2,3),false,(245683/500000)⟩, ⟨areaIndex (1,2,5),true,(79993/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[0, 29, 65, 72, 73, 27],⟨areaIndex (2,5,7),true,(54473/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[50, 15, 0, 69, 83, 12],⟨areaIndex (1,2,7),true,(51321/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[51, 16, 1, 70, 76, 75],⟨areaIndex (2,3,7),true,(102481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[52, 17, 2, 71, 52],⟨areaIndex (4,5,7),false,(114137/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,8, false⟩,[9, 63, 68, 69, 22, 11],⟨areaIndex (3,7,8),true,(22831/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,8, false⟩,[10, 64, 69, 70, 20, 6],⟨areaIndex (4,7,8),true,(59989/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 66, 0, 8, 88, 17, 4],⟨areaIndex (1,2,8),true,(309037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[3, 67, 1, 9, 24, 6],⟨areaIndex (2,5,8),true,(208281/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[32, 73],⟨areaIndex (1,2,4),true,(367459/500000)⟩⟩, .regular ⟨.polynomial 36,[19, 87, 6],⟨areaIndex (1,2,7),false,(59177/200000)⟩⟩,
   .regular ⟨.polynomial 2,[64, 3, 85],⟨areaIndex (2,4,8),false,(74769/200000)⟩⟩, .regular ⟨.polynomial 37,[14, 6, 71],⟨areaIndex (3,5,7),true,(37813/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(37813/100000)⟩, ⟨areaIndex (2,4,8),false,(74769/200000)⟩, ⟨areaIndex (1,2,7),false,(59177/200000)⟩,
   ⟨areaIndex (1,2,4),true,(367459/500000)⟩, ⟨areaIndex (2,5,8),true,(208281/1000000)⟩, ⟨areaIndex (1,2,8),true,(309037/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(59989/500000)⟩, ⟨areaIndex (3,7,8),true,(22831/200000)⟩, ⟨areaIndex (4,5,7),false,(114137/200000)⟩,
   ⟨areaIndex (2,3,7),true,(102481/1000000)⟩, ⟨areaIndex (1,2,7),true,(51321/250000)⟩, ⟨areaIndex (2,5,7),true,(54473/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[22, 61, 35, 20, 3],⟨areaIndex (2,3,5),false,(97897/125000)⟩⟩, .regular ⟨.polynomial 38,[4, 86, 36, 21, 23],⟨areaIndex (2,4,5),true,(748201/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 63, 25, 82, 5],⟨areaIndex (2,5,7),false,(314441/1000000)⟩⟩, .regular ⟨.polynomial 9,[6, 80, 8, 83, 4],⟨areaIndex (1,2,7),true,(2597/10000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 81, 84, 8, 5],⟨areaIndex (2,5,7),true,(11897/50000)⟩⟩, .regular ⟨.polynomial 13,[28, 5, 96, 0, 4],⟨areaIndex (1,5,7),true,(350639/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 78, 0, 83, 3],⟨areaIndex (1,7,8),true,(36103/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(36103/200000)⟩, ⟨areaIndex (1,5,7),true,(350639/1000000)⟩, ⟨areaIndex (2,5,7),true,(11897/50000)⟩,
   ⟨areaIndex (1,2,7),true,(2597/10000)⟩, ⟨areaIndex (2,5,7),false,(314441/1000000)⟩, ⟨areaIndex (2,4,5),true,(748201/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(97897/125000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 66)
    (index := areaIndex (1,7,8)) (low := (36103/200000))
    (high := (5501/31250)) hb6
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmppmStage0
