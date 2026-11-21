module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RppmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(837971/1000000)), ((21139/200000),(57397/100000)), ((53829/125000),(881577/1000000)), ((83193/200000),(907/1000)), ((53829/125000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21133/200000),(192827/250000)), ((119863/1000000),(667273/1000000)), ((21133/200000),(192827/250000)), ((35959/100000),(907/1000)), ((71/100),(1)), ((119863/1000000),(743661/1000000))]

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
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) true,
   Bracket.fact (0,4,7) true, Bracket.fact (3,5,8) false, Bracket.fact (5,7,9) false,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (1,4,7) true, Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (5,8,9) false, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,8,9),false,(81115694483/100000000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,2,8),false,(351862487/500000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,7,9),false,(54741/100000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(53829/125000)⟩,
   ⟨areaIndex (0,2,3),true,(15460874779/62500000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(144642923631/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (422535856427/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (81115694483/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (351862487/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,7,9) false false
      [((-1),[8, 13]), ((1),[0, 8]), ((1),[9, 12]), ((-1),[0, 12])] (54741/100000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (53829/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (15460874779/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (144642923631/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,4,5)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,4,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (4,5,9) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (4,5,9) 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,0,4,7,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨5,1,2,4,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨5,1,4,8,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨5,2,4,7,9⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨7,0,2,5,8⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 4 1 2 7 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 0 7 2 4 5 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 0 7 2 4 5 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 0 7 4 5 8 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 7 0 1 4 5

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 7 0 4 5 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 7 8 0 1 4 5

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,4,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,5,7,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (1,4,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (2,5,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,4,5,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def terms33 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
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

def relation35 : Relation := .fan (0,2,8) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (3,4,5) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨5,0,2,4,7⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨5,0,2,7,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨7,0,1,2,8⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨9,0,2,4,5⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 0 7 2 3 4 5

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 0 7 3 4 5 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 2 9 0 4 5 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 7 8 0 1 2 5

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 7 8 2 4 5 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 7 9 0 2 5 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 7 9 0 4 5 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (0,2,4,5)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,2,5,7)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (0,2,7,8)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (0,4,5,9)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (1,2,7,8)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (1,5,7,9)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (2,4,5,7)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (4,5,7,9)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (5,7,8,9)

def clause61 : Clause := [(relation61.index facts false).getD []]

def terms62 : SignedPoly := [((-1),[(1,2,5),(1,5,7)]), ((-1023/1000),[(1,2,5)]), ((1023/1000),[(1,2,7)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 7) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms63 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation64 : Relation := .fan (1,2,8) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (1,4,5) 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (2,5,8) 7

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .fan (5,8,9) 7

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨2,0,1,5,8⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨5,1,2,8,9⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨7,0,2,5,9⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨8,0,2,5,9⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨8,0,4,5,9⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨8,1,2,4,7⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .plucker ⟨9,0,2,4,7⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨9,0,2,4,8⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 0 2 1 4 5 9

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .six 0 8 2 5 7 9

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .six 2 8 0 5 7 9

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 5 7 0 2 4 9

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 5 8 2 3 4 9

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .six 7 8 0 2 4 9

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 7 9 0 2 4 5

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (0,4,5,8)

def clause88 : Clause := [(relation88.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   clause33_holds S hs,
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   clause62_holds S hs,
   clause63_holds S hs,
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 35],⟨areaIndex (5,7,8),false,(176059/1000000)⟩⟩, .regular ⟨.polynomial 1,[10, 38, 19],⟨areaIndex (0,5,7),false,(403909/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 38, 19],⟨areaIndex (0,5,8),false,(403909/1000000)⟩⟩, .regular ⟨.polynomial 3,[4, 27, 20],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 22, 17],⟨areaIndex (4,7,9),false,(29567/62500)⟩⟩, .regular ⟨.polynomial 5,[5, 22, 17],⟨areaIndex (4,8,9),false,(29567/62500)⟩⟩,
   .regular ⟨.polynomial 6,[40, 31, 38, 32, 12],⟨areaIndex (2,5,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 7,[52, 25, 44, 38, 16],⟨areaIndex (1,4,7),true,(16899/125000)⟩⟩,
   .regular ⟨.polynomial 8,[49, 30, 46, 37, 9],⟨areaIndex (0,3,4),true,(229511/1000000)⟩⟩, .regular ⟨.polynomial 9,[50, 27, 46, 35, 18],⟨areaIndex (2,4,7),true,(59507/250000)⟩⟩,
   .regular ⟨.polynomial 10,[51, 26, 48, 35, 11],⟨areaIndex (0,4,9),true,(51527/125000)⟩⟩, .regular ⟨.polynomial 11,[20, 5, 0, 28, 27],⟨areaIndex (0,4,8),false,(473667/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(473667/1000000)⟩, ⟨areaIndex (0,4,9),true,(51527/125000)⟩, ⟨areaIndex (2,4,7),true,(59507/250000)⟩,
   ⟨areaIndex (0,3,4),true,(229511/1000000)⟩, ⟨areaIndex (1,4,7),true,(16899/125000)⟩, ⟨areaIndex (2,5,9),true,(23583/250000)⟩,
   ⟨areaIndex (4,8,9),false,(29567/62500)⟩, ⟨areaIndex (4,7,9),false,(29567/62500)⟩, ⟨areaIndex (2,4,8),false,(509577/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(403909/1000000)⟩, ⟨areaIndex (0,5,7),false,(403909/1000000)⟩, ⟨areaIndex (5,7,8),false,(176059/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[56, 38, 50, 46, 15],⟨areaIndex (0,2,5),true,(146423/1000000)⟩⟩, .regular ⟨.polynomial 13,[0, 29, 51, 6, 14],⟨areaIndex (0,5,9),true,(23691/125000)⟩⟩,
   .regular ⟨.polynomial 14,[52, 27, 0, 32, 14],⟨areaIndex (0,5,7),true,(138947/1000000)⟩⟩, .regular ⟨.polynomial 15,[53, 27, 1, 32, 15],⟨areaIndex (0,5,8),true,(249981/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[50, 32, 47, 9, 17],⟨areaIndex (1,5,9),true,(9217/62500)⟩⟩, .regular ⟨.polynomial 17,[48, 29, 0, 34, 17],⟨areaIndex (1,5,8),true,(245353/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[44, 31, 11, 36, 18],⟨areaIndex (2,5,7),true,(53759/500000)⟩⟩, .regular ⟨.polynomial 19,[4, 42, 54, 0, 18],⟨areaIndex (0,2,7),true,(13019/100000)⟩⟩,
   .regular ⟨.polynomial 20,[59, 37, 56, 39, 17],⟨areaIndex (3,4,8),true,(128479/1000000)⟩⟩, .regular ⟨.polynomial 21,[44, 66, 51, 62, 54, 58, 9],⟨areaIndex (1,2,7),true,(10483/62500)⟩⟩,
   .regular ⟨.polynomial 22,[48, 57, 39, 2, 46, 59, 18],⟨areaIndex (0,5,7),true,(25167/125000)⟩⟩, .regular ⟨.polynomial 23,[39, 3, 16, 60, 48, 0, 24],⟨areaIndex (0,7,9),true,(133679/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(133679/1000000)⟩, ⟨areaIndex (0,5,7),true,(25167/125000)⟩, ⟨areaIndex (1,2,7),true,(10483/62500)⟩,
   ⟨areaIndex (3,4,8),true,(128479/1000000)⟩, ⟨areaIndex (0,2,7),true,(13019/100000)⟩, ⟨areaIndex (2,5,7),true,(53759/500000)⟩,
   ⟨areaIndex (1,5,8),true,(245353/1000000)⟩, ⟨areaIndex (1,5,9),true,(9217/62500)⟩, ⟨areaIndex (0,5,8),true,(249981/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(138947/1000000)⟩, ⟨areaIndex (0,5,9),true,(23691/125000)⟩, ⟨areaIndex (0,2,5),true,(146423/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[41, 0, 36, 61, 40, 59, 18],⟨areaIndex (0,5,7),true,(217559/1000000)⟩⟩, .regular ⟨.polynomial 25,[70, 6, 63, 3, 69, 15, 28],⟨areaIndex (0,2,7),true,(17479/100000)⟩⟩,
   .regular ⟨.polynomial 26,[64, 49, 43, 0, 62, 7, 23],⟨areaIndex (2,4,7),true,(137153/500000)⟩⟩, .regular ⟨.polynomial 27,[72, 41, 65, 57, 71, 42, 30],⟨areaIndex (0,7,8),true,(98281/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[65, 0, 43],⟨areaIndex (0,4,8),true,(284281/1000000)⟩⟩, .regular ⟨.polynomial 29,[27, 36, 42],⟨areaIndex (0,5,9),false,(858319/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[22, 60, 45],⟨areaIndex (1,4,8),true,(40149/125000)⟩⟩, .regular ⟨.polynomial 31,[12, 54, 45],⟨areaIndex (2,5,8),true,(146759/500000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 51, 49],⟨areaIndex (3,4,5),true,(314479/1000000)⟩⟩, .regular ⟨.polynomial 33,[71],⟨areaIndex (0,2,5),true,(347/500)⟩⟩,
   .regular ⟨.polynomial 34,[1],⟨areaIndex (2,3,5),false,(685521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 7,1,5, false⟩,[44, 53, 10, 72, 79, 38],⟨areaIndex (1,5,7),false,(17019/40000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(17019/40000)⟩, ⟨areaIndex (2,3,5),false,(685521/1000000)⟩, ⟨areaIndex (0,2,5),true,(347/500)⟩,
   ⟨areaIndex (3,4,5),true,(314479/1000000)⟩, ⟨areaIndex (2,5,8),true,(146759/500000)⟩, ⟨areaIndex (1,4,8),true,(40149/125000)⟩,
   ⟨areaIndex (0,5,9),false,(858319/1000000)⟩, ⟨areaIndex (0,4,8),true,(284281/1000000)⟩, ⟨areaIndex (0,7,8),true,(98281/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(137153/500000)⟩, ⟨areaIndex (0,2,7),true,(17479/100000)⟩, ⟨areaIndex (0,5,7),true,(217559/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 7,2,3, false⟩,[45, 54, 11, 73, 78, 65, 64],⟨areaIndex (2,3,7),true,(100227/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,5, false⟩,[46, 54, 21, 8, 46],⟨areaIndex (0,5,8),false,(99657/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[47, 55, 22, 9, 46, 8],⟨areaIndex (0,8,9),false,(766651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,4, false⟩,[48, 56, 23, 10, 80, 65],⟨areaIndex (2,4,8),true,(152943/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[49, 57, 24, 11, 6, 41],⟨areaIndex (2,5,8),false,(369733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[50, 58, 25, 12, 32, 8],⟨areaIndex (3,4,8),true,(142729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[51, 59, 26, 13, 31, 58],⟨areaIndex (4,8,9),true,(151839/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,9, true⟩,[47, 66, 73, 21, 86, 83, 4],⟨areaIndex (0,7,9),false,(539439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,1,9, true⟩,[48, 67, 74, 22, 76, 46],⟨areaIndex (1,7,9),false,(73059/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,1,2, true⟩,[48, 62, 27, 14, 51, 50],⟨areaIndex (1,2,8),false,(694033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 66, 27, 9, 93, 92, 90],⟨areaIndex (0,1,7),true,(102121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[48, 65, 28, 20, 88, 13],⟨areaIndex (0,2,7),true,(268461/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(268461/1000000)⟩, ⟨areaIndex (0,1,7),true,(102121/1000000)⟩, ⟨areaIndex (1,2,8),false,(694033/1000000)⟩,
   ⟨areaIndex (1,7,9),false,(73059/125000)⟩, ⟨areaIndex (0,7,9),false,(539439/1000000)⟩, ⟨areaIndex (4,8,9),true,(151839/500000)⟩,
   ⟨areaIndex (3,4,8),true,(142729/1000000)⟩, ⟨areaIndex (2,5,8),false,(369733/1000000)⟩, ⟨areaIndex (2,4,8),true,(152943/500000)⟩,
   ⟨areaIndex (0,8,9),false,(766651/1000000)⟩, ⟨areaIndex (0,5,8),false,(99657/250000)⟩, ⟨areaIndex (2,3,7),true,(100227/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,7, true⟩,[49, 65, 16, 8, 0, 85, 46],⟨areaIndex (0,7,8),false,(33507/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[8, 63, 72, 30, 74, 65, 6],⟨areaIndex (4,7,9),true,(76359/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[50, 63, 0, 68, 91, 16, 90],⟨areaIndex (0,2,7),true,(347377/1000000)⟩⟩, .regular ⟨.polynomial 0,[23, 65],⟨areaIndex (0,4,5),true,(698131/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[1, 24, 75],⟨areaIndex (0,2,8),true,(269329/500000)⟩⟩, .regular ⟨.polynomial 36,[11, 72, 70],⟨areaIndex (3,4,5),true,(328729/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[101, 47, 20, 86, 59],⟨areaIndex (0,2,9),true,(23623/250000)⟩⟩, .regular ⟨.polynomial 38,[21, 80, 0, 81, 66],⟨areaIndex (2,5,9),true,(73799/500000)⟩⟩,
   .regular ⟨.polynomial 39,[85, 0, 83, 82, 21],⟨areaIndex (2,4,9),true,(119647/1000000)⟩⟩, .regular ⟨.polynomial 40,[83, 78, 0, 3, 57],⟨areaIndex (2,3,4),true,(30729/250000)⟩⟩,
   .regular ⟨.polynomial 41,[24, 76, 6, 39, 59],⟨areaIndex (0,5,7),true,(15239/50000)⟩⟩, .regular ⟨.polynomial 42,[25, 76, 7, 27, 60],⟨areaIndex (0,5,8),true,(76413/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(76413/250000)⟩, ⟨areaIndex (0,5,7),true,(15239/50000)⟩, ⟨areaIndex (2,3,4),true,(30729/250000)⟩,
   ⟨areaIndex (2,4,9),true,(119647/1000000)⟩, ⟨areaIndex (2,5,9),true,(73799/500000)⟩, ⟨areaIndex (0,2,9),true,(23623/250000)⟩,
   ⟨areaIndex (3,4,5),true,(328729/1000000)⟩, ⟨areaIndex (0,2,8),true,(269329/500000)⟩, ⟨areaIndex (0,4,5),true,(698131/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(347377/1000000)⟩, ⟨areaIndex (4,7,9),true,(76359/250000)⟩, ⟨areaIndex (0,7,8),false,(33507/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 13,[26, 76, 8, 4, 61],⟨areaIndex (0,5,9),true,(663219/1000000)⟩⟩, .regular ⟨.polynomial 43,[27, 74, 2, 5, 31],⟨areaIndex (2,5,7),true,(63803/500000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 85, 11, 92, 13],⟨areaIndex (1,2,7),true,(249519/1000000)⟩⟩, .regular ⟨.polynomial 45,[8, 79, 2, 6, 71],⟨areaIndex (2,5,9),true,(164667/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[6, 5, 10, 13, 92, 101, 65],⟨areaIndex (0,3,7),true,(53977/250000)⟩⟩, .regular ⟨.polynomial 47,[11, 37, 82, 0, 84, 102, 63],⟨areaIndex (3,4,8),true,(151113/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 89, 83, 15, 37, 4, 28],⟨areaIndex (2,4,7),true,(334919/1000000)⟩⟩, .regular ⟨.polynomial 48,[85, 12, 8, 10, 104, 3, 76],⟨areaIndex (2,7,9),true,(12589/125000)⟩⟩,
   .regular ⟨.polynomial 49,[115, 82, 34, 98, 112, 91, 19],⟨areaIndex (1,2,5),true,(244247/500000)⟩⟩, .regular ⟨.polynomial 49,[116, 83, 35, 99, 113, 92, 74],⟨areaIndex (0,7,8),true,(105479/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[86, 93, 6, 85, 13, 84, 71],⟨areaIndex (7,8,9),true,(20641/200000)⟩⟩, .regular ⟨.polynomial 51,[37, 0, 11, 3, 18, 84, 30],⟨areaIndex (0,7,9),true,(82493/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(82493/200000)⟩, ⟨areaIndex (7,8,9),true,(20641/200000)⟩, ⟨areaIndex (0,7,8),true,(105479/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(244247/500000)⟩, ⟨areaIndex (2,7,9),true,(12589/125000)⟩, ⟨areaIndex (2,4,7),true,(334919/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(151113/1000000)⟩, ⟨areaIndex (0,3,7),true,(53977/250000)⟩, ⟨areaIndex (2,5,9),true,(164667/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(249519/1000000)⟩, ⟨areaIndex (2,5,7),true,(63803/500000)⟩, ⟨areaIndex (0,5,9),true,(663219/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 52,[20, 1, 89, 0, 43, 85, 34],⟨areaIndex (4,7,9),true,(343297/1000000)⟩⟩, .regular ⟨.polynomial 53,[39, 82, 99],⟨areaIndex (0,2,4),true,(612091/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[40, 72, 12],⟨areaIndex (0,2,7),true,(417697/1000000)⟩⟩, .regular ⟨.polynomial 55,[0, 5, 98],⟨areaIndex (0,2,8),true,(38511/62500)⟩⟩,
   .regular ⟨.polynomial 56,[85, 15, 92],⟨areaIndex (0,4,9),true,(58131/100000)⟩⟩, .regular ⟨.polynomial 28,[114, 7, 92],⟨areaIndex (0,4,8),true,(291479/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[76, 34, 91],⟨areaIndex (0,5,9),false,(212587/250000)⟩⟩, .regular ⟨.polynomial 57,[16, 109, 102],⟨areaIndex (1,2,8),true,(435519/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[44, 35, 93],⟨areaIndex (1,5,9),false,(916947/1000000)⟩⟩, .regular ⟨.polynomial 59,[14, 19, 99],⟨areaIndex (2,4,5),true,(29661/40000)⟩⟩,
   .regular ⟨.polynomial 31,[20, 105, 96],⟨areaIndex (2,5,8),true,(156803/500000)⟩⟩, .regular ⟨.polynomial 32,[17, 102, 100],⟨areaIndex (3,4,5),true,(337113/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(337113/1000000)⟩, ⟨areaIndex (2,5,8),true,(156803/500000)⟩, ⟨areaIndex (2,4,5),true,(29661/40000)⟩,
   ⟨areaIndex (1,5,9),false,(916947/1000000)⟩, ⟨areaIndex (1,2,8),true,(435519/1000000)⟩, ⟨areaIndex (0,5,9),false,(212587/250000)⟩,
   ⟨areaIndex (0,4,8),true,(291479/1000000)⟩, ⟨areaIndex (0,4,9),true,(58131/100000)⟩, ⟨areaIndex (0,2,8),true,(38511/62500)⟩,
   ⟨areaIndex (0,2,7),true,(417697/1000000)⟩, ⟨areaIndex (0,2,4),true,(612091/1000000)⟩, ⟨areaIndex (4,7,9),true,(343297/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 60,[102, 11, 97],⟨areaIndex (4,5,9),true,(715297/1000000)⟩⟩, .regular ⟨.polynomial 61,[99, 98, 14],⟨areaIndex (5,8,9),true,(57841/200000)⟩⟩,
   .support 62 ⟨areaIndex (1,2,5), areaIndex (1,5,7), areaIndex (1,2,7), (1023/1000)⟩ [17, 50] ⟨areaIndex (1,2,7),true,(71331/250000)⟩, .regular ⟨.polynomial 33,[35],⟨areaIndex (0,2,5),true,(698131/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[4],⟨areaIndex (2,3,5),false,(662887/1000000)⟩⟩, .regular ⟨.polynomial 63,[31],⟨areaIndex (2,4,5),false,(219271/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 7,2,9, false⟩,[99, 108, 31, 127, 35, 33, 26],⟨areaIndex (2,7,9),true,(7049/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[100, 108, 31, 13, 102, 101],⟨areaIndex (0,2,8),false,(736217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,5, false⟩,[101, 109, 32, 14, 101],⟨areaIndex (0,5,8),false,(39143/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[102, 110, 33, 15, 101, 14],⟨areaIndex (0,8,9),false,(381727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,4, false⟩,[103, 111, 34, 16, 20, 12],⟨areaIndex (2,4,8),true,(351927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[104, 112, 35, 17, 7, 5],⟨areaIndex (2,5,8),false,(358793/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(358793/1000000)⟩, ⟨areaIndex (2,4,8),true,(351927/1000000)⟩, ⟨areaIndex (0,8,9),false,(381727/500000)⟩,
   ⟨areaIndex (0,5,8),false,(39143/100000)⟩, ⟨areaIndex (0,2,8),false,(736217/1000000)⟩, ⟨areaIndex (2,7,9),true,(7049/62500)⟩,
   ⟨areaIndex (2,4,5),false,(219271/250000)⟩, ⟨areaIndex (2,3,5),false,(662887/1000000)⟩, ⟨areaIndex (0,2,5),true,(698131/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(71331/250000)⟩, ⟨areaIndex (5,8,9),true,(57841/200000)⟩, ⟨areaIndex (4,5,9),true,(715297/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[105, 113, 36, 18, 41, 39, 32],⟨areaIndex (2,8,9),true,(130763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[106, 114, 37, 19, 20, 12],⟨areaIndex (4,8,9),true,(67677/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,5,9, true⟩,[107, 115, 38, 20, 37, 98],⟨areaIndex (5,8,9),false,(86707/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[108, 116, 39, 21, 27, 94, 112],⟨areaIndex (7,8,9),false,(154281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,9, true⟩,[54, 123, 130, 13, 143, 45, 6],⟨areaIndex (0,7,9),false,(266863/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[11, 118, 18, 6, 13, 49],⟨areaIndex (0,5,8),true,(64729/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, true⟩,[12, 119, 19, 7, 108, 107],⟨areaIndex (1,2,8),false,(693613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[13, 120, 20, 8, 34, 134],⟨areaIndex (1,5,8),true,(299939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,5, false⟩,[8, 118, 127, 42, 8],⟨areaIndex (2,5,7),false,(172793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[9, 119, 128, 43, 48, 20, 7],⟨areaIndex (4,7,9),true,(70367/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,8,9, true⟩,[10, 120, 129, 44, 9, 20],⟨areaIndex (7,8,9),true,(13607/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,2,5, true⟩,[107, 120, 1, 125, 25, 43],⟨areaIndex (2,5,7),true,(135969/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(135969/1000000)⟩, ⟨areaIndex (7,8,9),true,(13607/125000)⟩, ⟨areaIndex (4,7,9),true,(70367/200000)⟩,
   ⟨areaIndex (2,5,7),false,(172793/1000000)⟩, ⟨areaIndex (1,5,8),true,(299939/1000000)⟩, ⟨areaIndex (1,2,8),false,(693613/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(64729/200000)⟩, ⟨areaIndex (0,7,9),false,(266863/500000)⟩, ⟨areaIndex (7,8,9),false,(154281/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(86707/250000)⟩, ⟨areaIndex (4,8,9),true,(67677/200000)⟩, ⟨areaIndex (2,8,9),true,(130763/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[9, 1, 121, 122, 20, 32, 53],⟨areaIndex (0,2,7),true,(423837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[10, 2, 122, 123, 40, 29, 141],⟨areaIndex (1,2,7),true,(154487/500000)⟩⟩,
   .regular ⟨.polynomial 35,[1, 40, 133],⟨areaIndex (0,2,8),true,(155579/250000)⟩⟩, .regular ⟨.polynomial 2,[33, 9, 128],⟨areaIndex (0,4,5),true,(177031/250000)⟩⟩,
   .regular ⟨.polynomial 64,[2, 142, 135],⟨areaIndex (1,2,8),true,(247487/500000)⟩⟩, .regular ⟨.polynomial 65,[82, 9, 130],⟨areaIndex (1,4,5),true,(714131/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[19, 31, 131],⟨areaIndex (2,4,5),true,(758533/1000000)⟩⟩, .regular ⟨.polynomial 66,[7, 138, 129],⟨areaIndex (2,5,8),true,(321969/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[134, 10, 129],⟨areaIndex (4,5,9),true,(144767/200000)⟩⟩, .regular ⟨.polynomial 67,[131, 130, 10],⟨areaIndex (5,8,9),true,(36857/125000)⟩⟩,
   .regular ⟨.polynomial 68,[165, 2, 30, 5, 26],⟨areaIndex (1,2,5),true,(510039/1000000)⟩⟩, .regular ⟨.polynomial 37,[166, 55, 31, 151, 124],⟨areaIndex (0,2,9),true,(51709/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(51709/500000)⟩, ⟨areaIndex (1,2,5),true,(510039/1000000)⟩, ⟨areaIndex (5,8,9),true,(36857/125000)⟩,
   ⟨areaIndex (4,5,9),true,(144767/200000)⟩, ⟨areaIndex (2,5,8),true,(321969/1000000)⟩, ⟨areaIndex (2,4,5),true,(758533/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(714131/1000000)⟩, ⟨areaIndex (1,2,8),true,(247487/500000)⟩, ⟨areaIndex (0,4,5),true,(177031/250000)⟩,
   ⟨areaIndex (0,2,8),true,(155579/250000)⟩, ⟨areaIndex (1,2,7),true,(154487/500000)⟩, ⟨areaIndex (0,2,7),true,(423837/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 38,[32, 63, 0, 5, 131],⟨areaIndex (2,5,9),true,(183733/1000000)⟩⟩, .regular ⟨.polynomial 39,[63, 0, 148, 6, 32],⟨areaIndex (2,4,9),true,(140487/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[34, 140, 10, 14, 32],⟨areaIndex (0,5,7),true,(331851/1000000)⟩⟩, .regular ⟨.polynomial 42,[35, 140, 11, 7, 33],⟨areaIndex (0,5,8),true,(33397/100000)⟩⟩,
   .regular ⟨.polynomial 43,[45, 19, 36, 137, 1],⟨areaIndex (2,5,9),false,(247123/1000000)⟩⟩, .regular ⟨.polynomial 69,[37, 7, 1, 4, 29],⟨areaIndex (0,5,9),true,(148949/200000)⟩⟩,
   .regular ⟨.polynomial 70,[7, 143, 12, 10, 36],⟨areaIndex (1,5,8),true,(316231/1000000)⟩⟩, .regular ⟨.polynomial 71,[8, 9, 0, 6, 31],⟨areaIndex (1,5,9),true,(581087/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[19, 141, 5, 37, 23],⟨areaIndex (0,7,9),true,(222359/500000)⟩⟩, .regular ⟨.polynomial 73,[62, 142, 38, 147, 24],⟨areaIndex (4,7,9),true,(72473/200000)⟩⟩,
   .regular ⟨.polynomial 74,[19, 147, 52, 14, 37],⟨areaIndex (2,4,8),true,(387611/1000000)⟩⟩, .regular ⟨.polynomial 75,[20, 13, 7, 34, 35],⟨areaIndex (0,8,9),true,(126627/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(126627/200000)⟩, ⟨areaIndex (2,4,8),true,(387611/1000000)⟩, ⟨areaIndex (4,7,9),true,(72473/200000)⟩,
   ⟨areaIndex (0,7,9),true,(222359/500000)⟩, ⟨areaIndex (1,5,9),true,(581087/1000000)⟩, ⟨areaIndex (1,5,8),true,(316231/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(148949/200000)⟩, ⟨areaIndex (2,5,9),false,(247123/1000000)⟩, ⟨areaIndex (0,5,8),true,(33397/100000)⟩,
   ⟨areaIndex (0,5,7),true,(331851/1000000)⟩, ⟨areaIndex (2,4,9),true,(140487/1000000)⟩, ⟨areaIndex (2,5,9),true,(183733/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 76,[54, 14, 0, 149, 39],⟨areaIndex (4,8,9),true,(369991/1000000)⟩⟩, .regular ⟨.polynomial 77,[102, 156, 163, 2, 30],⟨areaIndex (4,7,8),true,(23759/250000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 17, 8, 12, 142],⟨areaIndex (2,5,9),true,(203927/1000000)⟩⟩, .regular ⟨.polynomial 78,[15, 5, 6, 13, 143],⟨areaIndex (2,7,9),true,(28391/250000)⟩⟩,
   .regular ⟨.polynomial 79,[16, 3, 4, 14, 144],⟨areaIndex (2,8,9),true,(28907/200000)⟩⟩, .regular ⟨.polynomial 80,[169, 20, 9, 15, 12],⟨areaIndex (1,4,9),true,(602743/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[24, 18, 21, 185, 0, 50, 57],⟨areaIndex (0,2,4),true,(9576/15625)⟩⟩, .regular ⟨.polynomial 82,[152, 28, 3, 15, 4, 69, 45],⟨areaIndex (2,5,7),true,(7683/50000)⟩⟩,
   .regular ⟨.polynomial 83,[17, 3, 153, 29, 14, 163, 39],⟨areaIndex (2,5,8),true,(41009/125000)⟩⟩, .regular ⟨.polynomial 48,[159, 21, 18, 19, 178, 6, 150],⟨areaIndex (2,7,9),true,(60857/500000)⟩⟩,
   .regular ⟨.polynomial 84,[150, 37, 20, 19, 22, 160, 155],⟨areaIndex (0,2,4),false,(823733/1000000)⟩⟩, .regular ⟨.polynomial 84,[4, 156, 21, 20, 23, 161, 38],⟨areaIndex (0,4,9),true,(191661/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(191661/250000)⟩, ⟨areaIndex (0,2,4),false,(823733/1000000)⟩, ⟨areaIndex (2,7,9),true,(60857/500000)⟩,
   ⟨areaIndex (2,5,8),true,(41009/125000)⟩, ⟨areaIndex (2,5,7),true,(7683/50000)⟩, ⟨areaIndex (0,2,4),true,(9576/15625)⟩,
   ⟨areaIndex (1,4,9),true,(602743/1000000)⟩, ⟨areaIndex (2,8,9),true,(28907/200000)⟩, ⟨areaIndex (2,7,9),true,(28391/250000)⟩,
   ⟨areaIndex (2,5,9),true,(203927/1000000)⟩, ⟨areaIndex (4,7,8),true,(23759/250000)⟩, ⟨areaIndex (4,8,9),true,(369991/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 85,[165, 3, 22, 163, 171, 161, 45],⟨areaIndex (2,3,4),true,(75289/500000)⟩⟩, .regular ⟨.polynomial 49,[192, 159, 57, 175, 189, 168, 150],⟨areaIndex (0,7,8),true,(4239/40000)⟩⟩,
   .regular ⟨.polynomial 86,[24, 0, 2, 169, 26, 12, 46],⟨areaIndex (0,2,4),true,(311167/500000)⟩⟩, .regular ⟨.polynomial 86,[25, 1, 3, 170, 27, 13, 4],⟨areaIndex (7,8,9),true,(1457/12500)⟩⟩,
   .regular ⟨.polynomial 87,[58, 47, 1, 161, 36, 6, 60],⟨areaIndex (4,7,9),false,(232089/500000)⟩⟩, .regular ⟨.polynomial 51,[61, 1, 25, 7, 38, 162, 53],⟨areaIndex (0,7,9),true,(250699/500000)⟩⟩,
   .regular ⟨.polynomial 52,[38, 2, 167, 0, 72, 163, 1],⟨areaIndex (0,5,8),true,(336673/1000000)⟩⟩, .regular ⟨.polynomial 88,[73, 0, 168],⟨areaIndex (0,4,5),true,(11268/15625)⟩⟩,
   .regular ⟨.polynomial 28,[189, 6, 18],⟨areaIndex (0,4,8),true,(294011/1000000)⟩⟩, .regular ⟨.polynomial 31,[13, 176, 167],⟨areaIndex (2,5,8),true,(16983/50000)⟩⟩,
   .regular ⟨.polynomial 33,[2],⟨areaIndex (0,2,5),true,(11268/15625)⟩⟩, .regular ⟨.polynomial 63,[10],⟨areaIndex (2,4,5),false,(424711/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(424711/500000)⟩, ⟨areaIndex (0,2,5),true,(11268/15625)⟩, ⟨areaIndex (2,5,8),true,(16983/50000)⟩,
   ⟨areaIndex (0,4,8),true,(294011/1000000)⟩, ⟨areaIndex (0,4,5),true,(11268/15625)⟩, ⟨areaIndex (0,5,8),true,(336673/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(250699/500000)⟩, ⟨areaIndex (4,7,9),false,(232089/500000)⟩, ⟨areaIndex (7,8,9),true,(1457/12500)⟩,
   ⟨areaIndex (0,2,4),true,(311167/500000)⟩, ⟨areaIndex (0,7,8),true,(4239/40000)⟩, ⟨areaIndex (2,3,4),true,(75289/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[165, 173, 5, 3, 1, 0],⟨areaIndex (2,5,8),false,(339307/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(339307/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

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
  exact false_of_endpoints (l := 3) (u := 0)
    (index := areaIndex (2,5,8)) (low := (16983/50000))
    (high := (339307/1000000)) hb14
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RppmmStage0
