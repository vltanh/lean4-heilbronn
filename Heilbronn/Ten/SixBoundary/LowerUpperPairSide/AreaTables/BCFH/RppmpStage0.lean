module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RppmpStage0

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
   Bracket.fact (0,4,7) true, Bracket.fact (3,5,8) false, Bracket.fact (5,7,9) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (1,4,7) true, Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(119993903/125000000)⟩, ⟨areaIndex (2,3,4),false,(71171/125000)⟩, ⟨areaIndex (1,5,9),false,(194581249879/200000000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,3,4),true,(147030451/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(53829/125000)⟩,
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
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (119993903/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (71171/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (194581249879/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (147030451/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation4 : Relation := .plucker ⟨0,4,5,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨7,0,2,5,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 4 1 2 7 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 4 2 5 7 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 7 2 4 5 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 3 0 4 5 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 7 2 4 5 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 7 2 4 5 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 0 1 4 5

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,4,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (1,3,5,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,3,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (1,4,5,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,4,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (1,7,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (2,5,7,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,4,5,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def terms32 : SignedPoly := [((-1),[(1,8,9),(1,4,8)]), ((1023/1000),[(1,8,9)]), ((-1023/1000),[(1,4,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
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

def terms37 : SignedPoly := [((-1),[(0,2,5),(0,5,8)]), ((-48841/40000),[(0,2,5)]), ((48841/40000),[(0,2,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 2)
        (c := 3) (d := 8) (e := 5) (by decide +kernel)
      have he0 := box_seed hbox hs (0,2,3) true true
          [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (15460874779/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((497/1000) : ℝ)^2 ≤ sarea (W 0) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 8) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 8) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (497/1000)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation38 : Relation := .fan (1,3,8) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,5,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (3,4,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨3,2,4,7,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨5,0,2,4,7⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨5,0,3,4,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨5,0,3,7,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 2 5 0 3 4 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 2 5 0 3 7 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 2 9 0 4 5 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 4 8 2 3 5 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 4 9 0 2 3 5

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 5 8 0 2 3 4

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 5 8 2 3 4 9

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 7 8 0 1 2 5

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (0,2,4,5)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (0,2,5,7)

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (0,2,5,9)

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (0,2,7,8)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (0,3,5,7)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (0,3,7,8)

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (2,3,5,7)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (4,5,8,9)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .fan (0,3,5) 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (0,3,8) 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .fan (2,3,5) 7

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .fan (4,5,9) 8

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 0 4 1 5 7 8

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 0 4 2 3 5 9

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 0 7 2 3 4 5

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 0 7 2 3 5 9

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 2 7 0 4 5 8

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 3 7 0 2 5 9

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 5 9 0 4 7 8

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .affine (0,2,3,5)

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .affine (1,4,5,7)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (2,4,5,8)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (4,5,7,8)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .fan (0,5,9) 7

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .fan (1,4,5) 8

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨5,1,2,3,4⟩

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .plucker ⟨5,1,2,4,9⟩

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .plucker ⟨9,0,2,3,5⟩

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .six 0 2 1 3 5 9

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .six 0 7 3 4 5 9

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .six 2 5 0 3 4 9

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .six 2 5 0 4 7 9

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .six 2 9 0 3 5 7

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .six 3 4 0 5 7 9

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .six 3 5 0 2 4 7

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .six 3 5 2 4 7 9

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .six 4 7 0 2 5 9

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .six 4 7 2 3 5 9

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .six 4 8 0 2 3 5

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .six 5 8 2 4 7 9

def clause109 : Clause := [(relation109.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 15],⟨areaIndex (0,7,8),false,(176059/1000000)⟩⟩, .regular ⟨.polynomial 0,[11, 41],⟨areaIndex (5,7,8),false,(176059/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[12, 45, 21],⟨areaIndex (0,5,7),false,(403909/1000000)⟩⟩, .regular ⟨.polynomial 2,[13, 44, 21],⟨areaIndex (0,4,8),false,(589909/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[14, 46, 22],⟨areaIndex (0,5,8),false,(403909/1000000)⟩⟩, .regular ⟨.polynomial 3,[7, 32, 23],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[50, 46, 49, 47, 2],⟨areaIndex (0,5,7),true,(124071/1000000)⟩⟩, .regular ⟨.polynomial 5,[39, 33, 37, 36, 10],⟨areaIndex (2,4,9),true,(101653/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 31, 38, 32, 12],⟨areaIndex (3,5,9),true,(56757/500000)⟩⟩, .regular ⟨.polynomial 7,[60, 28, 52, 43, 19],⟨areaIndex (1,4,7),true,(16899/125000)⟩⟩,
   .regular ⟨.polynomial 8,[57, 34, 54, 42, 12],⟨areaIndex (0,3,4),true,(229511/1000000)⟩⟩, .regular ⟨.polynomial 9,[21, 5, 58, 29, 40],⟨areaIndex (0,4,8),false,(512013/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(512013/1000000)⟩, ⟨areaIndex (0,3,4),true,(229511/1000000)⟩, ⟨areaIndex (1,4,7),true,(16899/125000)⟩,
   ⟨areaIndex (3,5,9),true,(56757/500000)⟩, ⟨areaIndex (2,4,9),true,(101653/1000000)⟩, ⟨areaIndex (0,5,7),true,(124071/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(509577/1000000)⟩, ⟨areaIndex (0,5,8),false,(403909/1000000)⟩, ⟨areaIndex (0,4,8),false,(589909/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(403909/1000000)⟩, ⟨areaIndex (5,7,8),false,(176059/1000000)⟩, ⟨areaIndex (0,7,8),false,(176059/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[59, 29, 56, 4, 14],⟨areaIndex (0,4,9),true,(216309/1000000)⟩⟩, .regular ⟨.polynomial 11,[63, 42, 57, 52, 19],⟨areaIndex (0,2,5),true,(146423/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[0, 32, 58, 41, 16],⟨areaIndex (0,5,8),true,(117541/500000)⟩⟩, .regular ⟨.polynomial 13,[54, 33, 49, 42, 17],⟨areaIndex (1,5,8),true,(114723/500000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 41, 56, 44, 14],⟨areaIndex (0,2,7),true,(114663/1000000)⟩⟩, .regular ⟨.polynomial 15,[63, 35, 59, 38, 12],⟨areaIndex (3,4,8),true,(128479/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[43, 69, 51, 65, 56, 61, 6],⟨areaIndex (1,2,7),true,(155167/1000000)⟩⟩, .regular ⟨.polynomial 17,[47, 6, 33, 66, 45, 62, 29],⟨areaIndex (2,7,9),true,(55491/500000)⟩⟩,
   .regular ⟨.polynomial 18,[49, 60, 38, 3, 47, 63, 14],⟨areaIndex (0,5,7),true,(198503/1000000)⟩⟩, .regular ⟨.polynomial 19,[40, 73, 0, 57, 64, 56, 31],⟨areaIndex (1,3,7),true,(70913/500000)⟩⟩,
   .regular ⟨.polynomial 20,[51, 55, 40, 3, 49, 12, 16],⟨areaIndex (1,5,7),true,(57249/250000)⟩⟩, .regular ⟨.polynomial 21,[40, 4, 49, 13, 15, 0, 25],⟨areaIndex (1,7,9),true,(118297/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(118297/1000000)⟩, ⟨areaIndex (1,5,7),true,(57249/250000)⟩, ⟨areaIndex (1,3,7),true,(70913/500000)⟩,
   ⟨areaIndex (0,5,7),true,(198503/1000000)⟩, ⟨areaIndex (2,7,9),true,(55491/500000)⟩, ⟨areaIndex (1,2,7),true,(155167/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(128479/1000000)⟩, ⟨areaIndex (0,2,7),true,(114663/1000000)⟩, ⟨areaIndex (1,5,8),true,(114723/500000)⟩,
   ⟨areaIndex (0,5,8),true,(117541/500000)⟩, ⟨areaIndex (0,2,5),true,(146423/1000000)⟩, ⟨areaIndex (0,4,9),true,(216309/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[75, 39, 68, 57, 74, 40, 30],⟨areaIndex (0,7,8),true,(98281/1000000)⟩⟩, .regular ⟨.polynomial 23,[35, 10, 43],⟨areaIndex (0,4,8),false,(447827/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[69, 1, 42],⟨areaIndex (0,4,8),true,(284281/1000000)⟩⟩, .regular ⟨.polynomial 25,[5, 4, 49],⟨areaIndex (1,3,5),true,(231911/500000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 61, 48],⟨areaIndex (1,3,8),true,(163913/500000)⟩⟩, .regular ⟨.polynomial 27,[35, 13, 47],⟨areaIndex (1,4,8),false,(559131/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[20, 63, 46],⟨areaIndex (1,4,8),true,(40149/125000)⟩⟩, .regular ⟨.polynomial 29,[64, 7, 44],⟨areaIndex (1,8,9),true,(304297/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[60, 12, 46],⟨areaIndex (2,5,9),true,(148491/500000)⟩⟩, .regular ⟨.polynomial 31,[15, 54, 51],⟨areaIndex (3,4,5),true,(314479/1000000)⟩⟩,
   .support 32 ⟨areaIndex (1,8,9), areaIndex (1,4,8), areaIndex (1,4,9), (1023/1000)⟩ [2, 4] ⟨areaIndex (1,4,9),true,(6899/50000)⟩, .support 33 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [54, 36] ⟨areaIndex (3,5,7),true,(119717/1000000)⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(119717/1000000)⟩, ⟨areaIndex (1,4,9),true,(6899/50000)⟩, ⟨areaIndex (3,4,5),true,(314479/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(148491/500000)⟩, ⟨areaIndex (1,8,9),true,(304297/1000000)⟩, ⟨areaIndex (1,4,8),true,(40149/125000)⟩,
   ⟨areaIndex (1,4,8),false,(559131/1000000)⟩, ⟨areaIndex (1,3,8),true,(163913/500000)⟩, ⟨areaIndex (1,3,5),true,(231911/500000)⟩,
   ⟨areaIndex (0,4,8),true,(284281/1000000)⟩, ⟨areaIndex (0,4,8),false,(447827/1000000)⟩, ⟨areaIndex (0,7,8),true,(98281/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[80],⟨areaIndex (0,2,5),true,(347/500)⟩⟩, .regular ⟨.polynomial 35,[3],⟨areaIndex (2,3,5),false,(685521/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[67],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 7,1,3, false⟩,[49, 58, 18, 82, 91, 75, 11],⟨areaIndex (1,3,7),true,(37297/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 7,2,3, false⟩,[50, 59, 19, 83, 88, 72, 71],⟨areaIndex (2,3,7),true,(100227/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,5, false⟩,[51, 59, 26, 14, 51],⟨areaIndex (0,5,8),false,(99657/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,5, false⟩,[52, 60, 27, 15, 92, 48],⟨areaIndex (1,5,8),false,(441769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[53, 61, 28, 16, 6, 45],⟨areaIndex (2,5,8),false,(369733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[54, 62, 29, 17, 33, 10],⟨areaIndex (3,4,8),true,(142729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[55, 63, 30, 18, 90, 68, 36],⟨areaIndex (3,8,9),true,(25129/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,8), 7,1,9, false⟩,[20, 62, 21, 89, 95, 11, 14],⟨areaIndex (1,7,9),true,(146751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[54, 11, 24, 7, 84, 77, 14],⟨areaIndex (2,7,9),true,(131417/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(131417/1000000)⟩, ⟨areaIndex (1,7,9),true,(146751/1000000)⟩, ⟨areaIndex (3,8,9),true,(25129/250000)⟩,
   ⟨areaIndex (3,4,8),true,(142729/1000000)⟩, ⟨areaIndex (2,5,8),false,(369733/1000000)⟩, ⟨areaIndex (1,5,8),false,(441769/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(99657/250000)⟩, ⟨areaIndex (2,3,7),true,(100227/500000)⟩, ⟨areaIndex (1,3,7),true,(37297/200000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(685521/1000000)⟩, ⟨areaIndex (0,2,5),true,(347/500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[53, 62, 1, 25, 19, 69, 2],⟨areaIndex (3,7,8),true,(3663/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[5, 64, 74, 77, 81, 15, 4],⟨areaIndex (3,4,7),true,(173851/1000000)⟩⟩,
   .support 37 ⟨areaIndex (0,2,5), areaIndex (0,5,8), areaIndex (0,2,8), (48841/40000)⟩ [13, 8] ⟨areaIndex (0,2,8),true,(467429/1000000)⟩, .regular ⟨.polynomial 0,[26, 66],⟨areaIndex (0,4,5),true,(698131/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[12, 85, 3],⟨areaIndex (1,3,8),true,(396701/1000000)⟩⟩, .regular ⟨.polynomial 39,[81, 5, 67],⟨areaIndex (2,5,9),true,(317417/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 75, 72],⟨areaIndex (3,4,5),true,(328729/1000000)⟩⟩, .regular ⟨.polynomial 41,[108, 1, 18, 92, 63],⟨areaIndex (0,2,9),true,(7577/62500)⟩⟩,
   .regular ⟨.polynomial 5,[88, 2, 86, 85, 18],⟨areaIndex (2,4,9),true,(148983/1000000)⟩⟩, .regular ⟨.polynomial 42,[105, 80, 46, 87, 18],⟨areaIndex (0,3,9),true,(28987/200000)⟩⟩,
   .regular ⟨.polynomial 6,[89, 81, 88, 3, 19],⟨areaIndex (3,5,9),true,(28291/125000)⟩⟩, .regular ⟨.polynomial 43,[18, 82, 89, 9, 20],⟨areaIndex (3,7,9),true,(113759/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(113759/1000000)⟩, ⟨areaIndex (3,5,9),true,(28291/125000)⟩, ⟨areaIndex (0,3,9),true,(28987/200000)⟩,
   ⟨areaIndex (2,4,9),true,(148983/1000000)⟩, ⟨areaIndex (0,2,9),true,(7577/62500)⟩, ⟨areaIndex (3,4,5),true,(328729/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(317417/1000000)⟩, ⟨areaIndex (1,3,8),true,(396701/1000000)⟩, ⟨areaIndex (0,4,5),true,(698131/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(467429/1000000)⟩, ⟨areaIndex (3,4,7),true,(173851/1000000)⟩, ⟨areaIndex (3,7,8),true,(3663/31250)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 8,[107, 5, 8, 92, 62],⟨areaIndex (0,3,4),true,(254357/1000000)⟩⟩, .regular ⟨.polynomial 44,[90, 84, 4, 6, 61],⟨areaIndex (2,3,4),true,(16791/125000)⟩⟩,
   .regular ⟨.polynomial 44,[91, 85, 5, 7, 23],⟨areaIndex (4,5,9),true,(37097/100000)⟩⟩, .regular ⟨.polynomial 45,[26, 8, 11, 94, 65],⟨areaIndex (0,3,5),true,(588191/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[27, 83, 12, 92, 66],⟨areaIndex (0,5,7),true,(293283/1000000)⟩⟩, .regular ⟨.polynomial 12,[28, 83, 13, 92, 67],⟨areaIndex (0,5,8),true,(58831/200000)⟩⟩,
   .regular ⟨.polynomial 47,[29, 3, 14, 12, 68],⟨areaIndex (0,5,9),true,(543403/1000000)⟩⟩, .regular ⟨.polynomial 47,[76, 69, 15, 13, 30],⟨areaIndex (4,5,9),false,(399359/500000)⟩⟩,
   .regular ⟨.polynomial 48,[77, 24, 2, 14, 31],⟨areaIndex (5,8,9),false,(334361/1000000)⟩⟩, .regular ⟨.polynomial 49,[17, 10, 2, 14, 80],⟨areaIndex (4,5,9),true,(95621/250000)⟩⟩,
   .regular ⟨.polynomial 50,[6, 84, 5, 11, 79],⟨areaIndex (3,5,7),true,(137569/1000000)⟩⟩, .regular ⟨.polynomial 51,[20, 89, 44, 98, 29],⟨areaIndex (2,4,8),true,(308019/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(308019/1000000)⟩, ⟨areaIndex (3,5,7),true,(137569/1000000)⟩, ⟨areaIndex (4,5,9),true,(95621/250000)⟩,
   ⟨areaIndex (5,8,9),false,(334361/1000000)⟩, ⟨areaIndex (4,5,9),false,(399359/500000)⟩, ⟨areaIndex (0,5,9),true,(543403/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(58831/200000)⟩, ⟨areaIndex (0,5,7),true,(293283/1000000)⟩, ⟨areaIndex (0,3,5),true,(588191/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(37097/100000)⟩, ⟨areaIndex (2,3,4),true,(16791/125000)⟩, ⟨areaIndex (0,3,4),true,(254357/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 52,[19, 90, 41, 93, 29],⟨areaIndex (3,4,8),true,(18891/125000)⟩⟩, .regular ⟨.polynomial 53,[12, 101, 23, 36, 116, 104, 75],⟨areaIndex (0,3,7),true,(103787/500000)⟩⟩,
   .regular ⟨.polynomial 54,[0, 20, 14, 37, 16, 102, 36],⟨areaIndex (0,7,9),true,(230941/1000000)⟩⟩, .regular ⟨.polynomial 55,[94, 19, 10, 18, 118, 21, 85],⟨areaIndex (2,7,9),true,(137951/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[17, 4, 22, 3, 106, 94, 38],⟨areaIndex (4,8,9),true,(184287/1000000)⟩⟩, .regular ⟨.polynomial 57,[125, 7, 13, 20, 40, 100, 39],⟨areaIndex (0,4,9),true,(180001/500000)⟩⟩,
   .regular ⟨.polynomial 58,[126, 96, 16, 12, 125, 99, 34],⟨areaIndex (0,3,4),true,(27741/100000)⟩⟩, .regular ⟨.polynomial 59,[102, 106, 22, 100, 109, 97, 10],⟨areaIndex (2,3,4),true,(144907/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[103, 107, 23, 101, 110, 98, 41],⟨areaIndex (5,8,9),true,(158337/1000000)⟩⟩, .regular ⟨.polynomial 60,[134, 96, 44, 114, 131, 106, 80],⟨areaIndex (1,2,5),true,(116211/250000)⟩⟩,
   .regular ⟨.polynomial 60,[135, 97, 45, 115, 132, 107, 90],⟨areaIndex (0,7,8),true,(105479/1000000)⟩⟩, .regular ⟨.polynomial 61,[46, 93, 112],⟨areaIndex (0,2,4),true,(612091/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(612091/1000000)⟩, ⟨areaIndex (0,7,8),true,(105479/1000000)⟩, ⟨areaIndex (1,2,5),true,(116211/250000)⟩,
   ⟨areaIndex (5,8,9),true,(158337/1000000)⟩, ⟨areaIndex (2,3,4),true,(144907/1000000)⟩, ⟨areaIndex (0,3,4),true,(27741/100000)⟩,
   ⟨areaIndex (0,4,9),true,(180001/500000)⟩, ⟨areaIndex (4,8,9),true,(184287/1000000)⟩, ⟨areaIndex (2,7,9),true,(137951/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(230941/1000000)⟩, ⟨areaIndex (0,3,7),true,(103787/500000)⟩, ⟨areaIndex (3,4,8),true,(18891/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 62,[47, 81, 112],⟨areaIndex (0,2,7),true,(383091/1000000)⟩⟩, .regular ⟨.polynomial 63,[48, 94, 31],⟨areaIndex (0,2,9),true,(1641/12500)⟩⟩,
   .regular ⟨.polynomial 64,[1, 3, 111],⟨areaIndex (0,2,8),true,(58157/100000)⟩⟩, .regular ⟨.polynomial 65,[13, 22, 16],⟨areaIndex (0,3,5),true,(319213/500000)⟩⟩,
   .regular ⟨.polynomial 66,[14, 5, 39],⟨areaIndex (0,3,8),true,(430269/1000000)⟩⟩, .regular ⟨.polynomial 24,[132, 6, 105],⟨areaIndex (0,4,8),true,(291479/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[49, 118, 19],⟨areaIndex (2,3,5),true,(431023/1000000)⟩⟩, .regular ⟨.polynomial 30,[119, 15, 105],⟨areaIndex (2,5,9),true,(323951/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[19, 113, 110],⟨areaIndex (3,4,5),true,(42141/125000)⟩⟩, .regular ⟨.polynomial 68,[111, 16, 12],⟨areaIndex (4,5,9),true,(54453/125000)⟩⟩,
   .regular ⟨.polynomial 34,[42],⟨areaIndex (0,2,5),true,(698131/1000000)⟩⟩, .regular ⟨.polynomial 35,[2],⟨areaIndex (2,3,5),false,(82859/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(82859/125000)⟩, ⟨areaIndex (0,2,5),true,(698131/1000000)⟩, ⟨areaIndex (4,5,9),true,(54453/125000)⟩,
   ⟨areaIndex (3,4,5),true,(42141/125000)⟩, ⟨areaIndex (2,5,9),true,(323951/1000000)⟩, ⟨areaIndex (2,3,5),true,(431023/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(291479/1000000)⟩, ⟨areaIndex (0,3,8),true,(430269/1000000)⟩, ⟨areaIndex (0,3,5),true,(319213/500000)⟩,
   ⟨areaIndex (0,2,8),true,(58157/100000)⟩, ⟨areaIndex (0,2,9),true,(1641/12500)⟩, ⟨areaIndex (0,2,7),true,(383091/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 36,[16],⟨areaIndex (2,4,5),false,(855093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 7,2,3, false⟩,[107, 116, 32, 140, 145, 17, 6],⟨areaIndex (2,3,7),true,(43209/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 7,2,4, false⟩,[108, 117, 33, 141, 14, 127],⟨areaIndex (2,4,7),true,(303277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 7,2,9, false⟩,[109, 118, 34, 142, 13, 42, 7],⟨areaIndex (2,7,9),true,(20133/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,5, false⟩,[110, 118, 34, 10, 110],⟨areaIndex (0,5,8),false,(39143/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,4, false⟩,[111, 119, 35, 11, 17, 130],⟨areaIndex (2,4,8),true,(167037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[112, 120, 36, 12, 7, 5],⟨areaIndex (2,5,8),false,(347699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[113, 121, 37, 13, 24, 10],⟨areaIndex (3,4,8),true,(19987/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[114, 122, 38, 14, 46, 127, 45],⟨areaIndex (3,8,9),true,(149311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[115, 123, 39, 15, 27, 11],⟨areaIndex (4,8,9),true,(51699/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,5, false⟩,[115, 120, 31, 41, 18, 47],⟨areaIndex (3,5,7),true,(142877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[116, 121, 32, 42, 18, 128, 2],⟨areaIndex (3,7,8),true,(147401/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(147401/1000000)⟩, ⟨areaIndex (3,5,7),true,(142877/1000000)⟩, ⟨areaIndex (4,8,9),true,(51699/250000)⟩,
   ⟨areaIndex (3,8,9),true,(149311/1000000)⟩, ⟨areaIndex (3,4,8),true,(19987/125000)⟩, ⟨areaIndex (2,5,8),false,(347699/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(167037/500000)⟩, ⟨areaIndex (0,5,8),false,(39143/100000)⟩, ⟨areaIndex (2,7,9),true,(20133/125000)⟩,
   ⟨areaIndex (2,4,7),true,(303277/1000000)⟩, ⟨areaIndex (2,3,7),true,(43209/200000)⟩, ⟨areaIndex (2,4,5),false,(855093/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,5, true⟩,[11, 127, 136, 9, 13, 56],⟨areaIndex (0,5,7),true,(60743/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,4, true⟩,[12, 127, 136, 7, 25, 119],⟨areaIndex (0,4,8),false,(185893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,7, true⟩,[13, 128, 137, 8, 25, 153, 107],⟨areaIndex (0,7,8),false,(19523/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[14, 129, 138, 9, 29, 145],⟨areaIndex (1,5,8),true,(55399/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 127, 137, 140, 142, 53, 7],⟨areaIndex (3,7,9),true,(143723/1000000)⟩⟩, .regular ⟨.polynomial 0,[30, 128],⟨areaIndex (0,4,5),true,(705329/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[40, 5, 7],⟨areaIndex (0,3,5),true,(327083/500000)⟩⟩, .regular ⟨.polynomial 70,[41, 32, 7],⟨areaIndex (0,3,8),true,(230227/500000)⟩⟩,
   .regular ⟨.polynomial 71,[18, 144, 9],⟨areaIndex (2,3,5),true,(225961/500000)⟩⟩, .regular ⟨.polynomial 3,[15, 144, 135],⟨areaIndex (2,4,5),true,(353037/500000)⟩⟩,
   .regular ⟨.polynomial 39,[146, 18, 132],⟨areaIndex (2,5,9),true,(43383/125000)⟩⟩, .regular ⟨.polynomial 40,[15, 140, 137],⟨areaIndex (3,4,5),true,(43237/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(43237/125000)⟩, ⟨areaIndex (2,5,9),true,(43383/125000)⟩, ⟨areaIndex (2,4,5),true,(353037/500000)⟩,
   ⟨areaIndex (2,3,5),true,(225961/500000)⟩, ⟨areaIndex (0,3,8),true,(230227/500000)⟩, ⟨areaIndex (0,3,5),true,(327083/500000)⟩,
   ⟨areaIndex (0,4,5),true,(705329/1000000)⟩, ⟨areaIndex (3,7,9),true,(143723/1000000)⟩, ⟨areaIndex (1,5,8),true,(55399/200000)⟩,
   ⟨areaIndex (0,7,8),false,(19523/125000)⟩, ⟨areaIndex (0,4,8),false,(185893/500000)⟩, ⟨areaIndex (0,5,7),true,(60743/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 72,[138, 14, 39],⟨areaIndex (4,5,9),true,(458133/1000000)⟩⟩, .regular ⟨.polynomial 73,[174, 7, 171, 37, 133],⟨areaIndex (0,1,4),true,(31581/200000)⟩⟩,
   .regular ⟨.polynomial 5,[42, 3, 152, 4, 26],⟨areaIndex (2,4,9),true,(174931/1000000)⟩⟩, .regular ⟨.polynomial 74,[171, 64, 8, 153, 27],⟨areaIndex (0,3,9),true,(2203/12500)⟩⟩,
   .regular ⟨.polynomial 6,[7, 147, 154, 4, 85],⟨areaIndex (3,5,9),true,(121237/500000)⟩⟩, .regular ⟨.polynomial 7,[3, 144, 168, 159, 135],⟨areaIndex (1,4,7),true,(139961/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[42, 6, 12, 46, 29],⟨areaIndex (0,3,4),true,(183563/500000)⟩⟩, .regular ⟨.polynomial 44,[9, 150, 4, 7, 59],⟨areaIndex (2,3,4),true,(157969/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[33, 8, 14, 11, 31],⟨areaIndex (0,3,5),true,(655173/1000000)⟩⟩, .regular ⟨.polynomial 46,[34, 148, 15, 157, 32],⟨areaIndex (0,5,7),true,(152249/500000)⟩⟩,
   .regular ⟨.polynomial 12,[35, 148, 16, 157, 33],⟨areaIndex (0,5,8),true,(306063/1000000)⟩⟩, .regular ⟨.polynomial 47,[140, 34, 17, 12, 36],⟨areaIndex (4,5,9),false,(363689/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(363689/500000)⟩, ⟨areaIndex (0,5,8),true,(306063/1000000)⟩, ⟨areaIndex (0,5,7),true,(152249/500000)⟩,
   ⟨areaIndex (0,3,5),true,(655173/1000000)⟩, ⟨areaIndex (2,3,4),true,(157969/1000000)⟩, ⟨areaIndex (0,3,4),true,(183563/500000)⟩,
   ⟨areaIndex (1,4,7),true,(139961/1000000)⟩, ⟨areaIndex (3,5,9),true,(121237/500000)⟩, ⟨areaIndex (0,3,9),true,(2203/12500)⟩,
   ⟨areaIndex (2,4,9),true,(174931/1000000)⟩, ⟨areaIndex (0,1,4),true,(31581/200000)⟩, ⟨areaIndex (4,5,9),true,(458133/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 48,[141, 29, 1, 13, 37],⟨areaIndex (5,8,9),false,(17887/62500)⟩⟩, .regular ⟨.polynomial 50,[4, 147, 3, 8, 142],⟨areaIndex (3,5,7),true,(153117/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[47, 152, 44, 161, 33],⟨areaIndex (2,4,8),true,(345933/1000000)⟩⟩, .regular ⟨.polynomial 15,[19, 153, 45, 156, 34],⟨areaIndex (3,4,8),true,(44663/250000)⟩⟩,
   .regular ⟨.polynomial 75,[151, 14, 169, 22, 24, 179, 26],⟨areaIndex (1,5,7),true,(285221/1000000)⟩⟩, .regular ⟨.polynomial 76,[12, 53, 18, 10, 167, 23, 41],⟨areaIndex (0,4,9),true,(515073/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[166, 0, 152, 54, 19, 181, 148],⟨areaIndex (2,7,9),true,(1767/10000)⟩⟩, .regular ⟨.polynomial 77,[11, 9, 19, 54, 22, 182, 42],⟨areaIndex (0,3,7),true,(16273/62500)⟩⟩,
   .regular ⟨.polynomial 78,[15, 55, 21, 0, 170, 10, 44],⟨areaIndex (0,7,9),true,(12767/40000)⟩⟩, .regular ⟨.polynomial 79,[27, 166, 159, 56, 51, 169, 40],⟨areaIndex (2,4,7),true,(6557/20000)⟩⟩,
   .regular ⟨.polynomial 80,[47, 29, 23, 2, 56, 8, 151],⟨areaIndex (2,3,7),true,(239511/1000000)⟩⟩, .regular ⟨.polynomial 58,[191, 161, 15, 12, 59, 164, 40],⟨areaIndex (0,3,4),true,(46117/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(46117/125000)⟩, ⟨areaIndex (2,3,7),true,(239511/1000000)⟩, ⟨areaIndex (2,4,7),true,(6557/20000)⟩,
   ⟨areaIndex (0,7,9),true,(12767/40000)⟩, ⟨areaIndex (0,3,7),true,(16273/62500)⟩, ⟨areaIndex (2,7,9),true,(1767/10000)⟩,
   ⟨areaIndex (0,4,9),true,(515073/1000000)⟩, ⟨areaIndex (1,5,7),true,(285221/1000000)⟩, ⟨areaIndex (3,4,8),true,(44663/250000)⟩,
   ⟨areaIndex (2,4,8),true,(345933/1000000)⟩, ⟨areaIndex (3,5,7),true,(153117/1000000)⟩, ⟨areaIndex (5,8,9),false,(17887/62500)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 59,[167, 171, 21, 165, 174, 162, 11],⟨areaIndex (2,3,4),true,(2777/15625)⟩⟩, .regular ⟨.polynomial 59,[168, 172, 22, 166, 175, 163, 106],⟨areaIndex (5,8,9),true,(10389/62500)⟩⟩,
   .regular ⟨.polynomial 81,[189, 0, 63, 25, 56, 160, 155],⟨areaIndex (4,7,8),true,(103267/1000000)⟩⟩, .regular ⟨.polynomial 60,[200, 162, 52, 180, 197, 172, 36],⟨areaIndex (1,2,5),true,(526457/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[201, 163, 53, 181, 198, 173, 156],⟨areaIndex (0,7,8),true,(4239/40000)⟩⟩, .regular ⟨.polynomial 82,[54, 160, 32],⟨areaIndex (0,2,3),true,(67479/250000)⟩⟩,
   .regular ⟨.polynomial 61,[55, 160, 32],⟨areaIndex (0,2,4),true,(78537/125000)⟩⟩, .regular ⟨.polynomial 62,[56, 148, 179],⟨areaIndex (0,2,7),true,(193611/500000)⟩⟩,
   .regular ⟨.polynomial 63,[57, 161, 33],⟨areaIndex (0,2,9),true,(82529/500000)⟩⟩, .regular ⟨.polynomial 65,[13, 23, 19],⟨areaIndex (0,3,5),true,(717983/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[14, 5, 46],⟨areaIndex (0,3,8),true,(32109/62500)⟩⟩, .regular ⟨.polynomial 24,[198, 6, 8],⟨areaIndex (0,4,8),true,(151121/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(151121/500000)⟩, ⟨areaIndex (0,3,8),true,(32109/62500)⟩, ⟨areaIndex (0,3,5),true,(717983/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(82529/500000)⟩, ⟨areaIndex (0,2,7),true,(193611/500000)⟩, ⟨areaIndex (0,2,4),true,(78537/125000)⟩,
   ⟨areaIndex (0,2,3),true,(67479/250000)⟩, ⟨areaIndex (0,7,8),true,(4239/40000)⟩, ⟨areaIndex (1,2,5),true,(526457/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(103267/1000000)⟩, ⟨areaIndex (5,8,9),true,(10389/62500)⟩, ⟨areaIndex (2,3,4),true,(2777/15625)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 83,[30, 19, 175],⟨areaIndex (1,4,5),true,(352091/500000)⟩⟩, .regular ⟨.polynomial 28,[31, 190, 10],⟨areaIndex (1,4,8),true,(84057/250000)⟩⟩,
   .regular ⟨.polynomial 67,[15, 186, 24],⟨areaIndex (2,3,5),true,(121407/250000)⟩⟩, .regular ⟨.polynomial 84,[24, 186, 177],⟨areaIndex (2,4,5),true,(717933/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[188, 21, 174],⟨areaIndex (2,5,9),true,(3627/10000)⟩⟩, .regular ⟨.polynomial 31,[25, 182, 179],⟨areaIndex (3,4,5),true,(91163/250000)⟩⟩,
   .regular ⟨.polynomial 85,[180, 15, 177],⟨areaIndex (4,5,7),true,(289267/1000000)⟩⟩, .regular ⟨.polynomial 34,[49],⟨areaIndex (0,2,5),true,(705329/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[2],⟨areaIndex (2,3,5),false,(158837/250000)⟩⟩, .regular ⟨.polynomial 36,[20],⟨areaIndex (2,4,5),false,(12848/15625)⟩⟩,
   .regular ⟨.polynomial 36,[6],⟨areaIndex (2,3,4),false,(282067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 7,2,3, false⟩,[177, 4, 37, 210, 17, 22, 8],⟨areaIndex (2,3,7),true,(249001/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(249001/1000000)⟩, ⟨areaIndex (2,3,4),false,(282067/1000000)⟩, ⟨areaIndex (2,4,5),false,(12848/15625)⟩,
   ⟨areaIndex (2,3,5),false,(158837/250000)⟩, ⟨areaIndex (0,2,5),true,(705329/1000000)⟩, ⟨areaIndex (4,5,7),true,(289267/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(91163/250000)⟩, ⟨areaIndex (2,5,9),true,(3627/10000)⟩, ⟨areaIndex (2,4,5),true,(717933/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(121407/250000)⟩, ⟨areaIndex (1,4,8),true,(84057/250000)⟩, ⟨areaIndex (1,4,5),true,(352091/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 7,2,9, false⟩,[178, 5, 38, 211, 15, 45, 7],⟨areaIndex (2,7,9),true,(192621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,5, false⟩,[179, 187, 38, 13, 179],⟨areaIndex (0,5,8),false,(380667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,4, false⟩,[180, 188, 39, 14, 19, 10],⟨areaIndex (2,4,8),true,(70993/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[181, 189, 40, 15, 7, 5],⟨areaIndex (2,5,8),false,(318873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[182, 190, 41, 16, 28, 10],⟨areaIndex (3,4,8),true,(23283/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[183, 191, 42, 17, 49, 196, 48],⟨areaIndex (3,8,9),true,(80601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,5, false⟩,[183, 188, 33, 44, 20, 49],⟨areaIndex (3,5,7),true,(159753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[184, 189, 34, 45, 20, 196, 1],⟨areaIndex (3,7,8),true,(161053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, true⟩,[10, 13, 204, 34, 12, 62],⟨areaIndex (0,5,7),true,(327901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[11, 195, 204, 6, 13, 63],⟨areaIndex (0,5,8),true,(159547/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[12, 196, 205, 7, 30, 21],⟨areaIndex (1,5,8),true,(149237/500000)⟩⟩, .regular ⟨.polynomial 70,[39, 30, 3],⟨areaIndex (0,3,8),true,(131849/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(131849/250000)⟩, ⟨areaIndex (1,5,8),true,(149237/500000)⟩, ⟨areaIndex (0,5,8),true,(159547/500000)⟩,
   ⟨areaIndex (0,5,7),true,(327901/1000000)⟩, ⟨areaIndex (3,7,8),true,(161053/1000000)⟩, ⟨areaIndex (3,5,7),true,(159753/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(80601/500000)⟩, ⟨areaIndex (3,4,8),true,(23283/125000)⟩, ⟨areaIndex (2,5,8),false,(318873/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(70993/200000)⟩, ⟨areaIndex (0,5,8),false,(380667/1000000)⟩, ⟨areaIndex (2,7,9),true,(192621/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 2,[24, 2, 198],⟨areaIndex (0,4,5),true,(22323/31250)⟩⟩, .regular ⟨.polynomial 86,[190, 4, 195],⟨areaIndex (0,7,9),false,(114809/250000)⟩⟩,
   .regular ⟨.polynomial 87,[24, 3, 200],⟨areaIndex (1,4,5),true,(363851/500000)⟩⟩, .regular ⟨.polynomial 71,[15, 211, 8],⟨areaIndex (2,3,5),true,(250877/500000)⟩⟩,
   .regular ⟨.polynomial 3,[13, 211, 202],⟨areaIndex (2,4,5),true,(145393/200000)⟩⟩, .regular ⟨.polynomial 39,[213, 16, 199],⟨areaIndex (2,5,9),true,(378621/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 207, 204],⟨areaIndex (3,4,5),true,(46533/125000)⟩⟩, .regular ⟨.polynomial 5,[42, 1, 217, 2, 22],⟨areaIndex (2,4,9),true,(212323/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 211, 218, 1, 21],⟨areaIndex (3,5,9),true,(288171/1000000)⟩⟩, .regular ⟨.polynomial 8,[38, 2, 8, 44, 23],⟨areaIndex (0,3,4),true,(109711/250000)⟩⟩,
   .regular ⟨.polynomial 44,[5, 213, 2, 3, 58],⟨areaIndex (2,3,4),true,(201611/1000000)⟩⟩, .regular ⟨.polynomial 44,[6, 214, 3, 4, 24],⟨areaIndex (4,5,9),true,(16247/31250)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(16247/31250)⟩, ⟨areaIndex (2,3,4),true,(201611/1000000)⟩, ⟨areaIndex (0,3,4),true,(109711/250000)⟩,
   ⟨areaIndex (3,5,9),true,(288171/1000000)⟩, ⟨areaIndex (2,4,9),true,(212323/1000000)⟩, ⟨areaIndex (3,4,5),true,(46533/125000)⟩,
   ⟨areaIndex (2,5,9),true,(378621/1000000)⟩, ⟨areaIndex (2,4,5),true,(145393/200000)⟩, ⟨areaIndex (2,3,5),true,(250877/500000)⟩,
   ⟨areaIndex (1,4,5),true,(363851/500000)⟩, ⟨areaIndex (0,7,9),false,(114809/250000)⟩, ⟨areaIndex (0,4,5),true,(22323/31250)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 45,[28, 5, 11, 8, 26],⟨areaIndex (0,3,5),true,(755211/1000000)⟩⟩, .regular ⟨.polynomial 88,[29, 4, 0, 7, 202],⟨areaIndex (2,3,5),true,(111163/200000)⟩⟩,
   .regular ⟨.polynomial 88,[203, 29, 30, 5, 1],⟨areaIndex (2,5,9),false,(47131/100000)⟩⟩, .regular ⟨.polynomial 46,[31, 32, 14, 223, 29],⟨areaIndex (0,5,7),true,(328919/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[32, 214, 15, 223, 30],⟨areaIndex (0,5,8),true,(6443/20000)⟩⟩, .regular ⟨.polynomial 47,[33, 5, 16, 11, 31],⟨areaIndex (0,5,9),true,(193721/250000)⟩⟩,
   .regular ⟨.polynomial 47,[207, 32, 17, 12, 34],⟨areaIndex (4,5,9),false,(40163/62500)⟩⟩, .regular ⟨.polynomial 48,[208, 27, 2, 13, 35],⟨areaIndex (5,8,9),false,(56243/250000)⟩⟩,
   .regular ⟨.polynomial 49,[19, 11, 2, 13, 1],⟨areaIndex (0,3,5),true,(192307/250000)⟩⟩, .regular ⟨.polynomial 49,[20, 12, 3, 14, 212],⟨areaIndex (4,5,9),true,(561631/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[1, 216, 6, 13, 211],⟨areaIndex (3,5,7),true,(94487/500000)⟩⟩, .regular ⟨.polynomial 89,[6, 14, 5, 224, 214],⟨areaIndex (5,8,9),true,(37471/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(37471/200000)⟩, ⟨areaIndex (3,5,7),true,(94487/500000)⟩, ⟨areaIndex (4,5,9),true,(561631/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(192307/250000)⟩, ⟨areaIndex (5,8,9),false,(56243/250000)⟩, ⟨areaIndex (4,5,9),false,(40163/62500)⟩,
   ⟨areaIndex (0,5,9),true,(193721/250000)⟩, ⟨areaIndex (0,5,8),true,(6443/20000)⟩, ⟨areaIndex (0,5,7),true,(328919/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(47131/100000)⟩, ⟨areaIndex (2,3,5),true,(111163/200000)⟩, ⟨areaIndex (0,3,5),true,(755211/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 90,[8, 0, 7, 218, 213],⟨areaIndex (5,7,8),true,(104057/1000000)⟩⟩, .regular ⟨.polynomial 91,[57, 18, 22, 11, 39],⟨areaIndex (1,3,5),true,(730231/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[58, 4, 23, 20, 40],⟨areaIndex (1,5,9),true,(347329/500000)⟩⟩, .regular ⟨.polynomial 93,[13, 225, 22, 228, 35],⟨areaIndex (3,4,5),true,(2993/8000)⟩⟩,
   .regular ⟨.polynomial 94,[43, 9, 22, 0, 23],⟨areaIndex (3,5,9),false,(366769/1000000)⟩⟩, .regular ⟨.polynomial 15,[29, 227, 53, 230, 39],⟨areaIndex (3,4,8),true,(202687/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[57, 21, 12, 240, 15],⟨areaIndex (0,3,9),true,(126911/500000)⟩⟩, .regular ⟨.polynomial 96,[248, 22, 4, 241, 16],⟨areaIndex (1,3,9),true,(96967/500000)⟩⟩,
   .regular ⟨.polynomial 97,[242, 10, 26, 235, 3],⟨areaIndex (2,4,9),true,(47683/200000)⟩⟩, .regular ⟨.polynomial 98,[7, 60, 24, 266, 1, 49, 218],⟨areaIndex (0,2,3),true,(292029/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[23, 18, 6, 62, 20, 257, 48],⟨areaIndex (0,3,7),true,(79923/250000)⟩⟩, .regular ⟨.polynomial 78,[26, 63, 29, 0, 245, 19, 33],⟨areaIndex (2,3,5),true,(143291/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(143291/250000)⟩, ⟨areaIndex (0,3,7),true,(79923/250000)⟩, ⟨areaIndex (0,2,3),true,(292029/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(47683/200000)⟩, ⟨areaIndex (1,3,9),true,(96967/500000)⟩, ⟨areaIndex (0,3,9),true,(126911/500000)⟩,
   ⟨areaIndex (3,4,8),true,(202687/1000000)⟩, ⟨areaIndex (3,5,9),false,(366769/1000000)⟩, ⟨areaIndex (3,4,5),true,(2993/8000)⟩,
   ⟨areaIndex (1,5,9),true,(347329/500000)⟩, ⟨areaIndex (1,3,5),true,(730231/1000000)⟩, ⟨areaIndex (5,7,8),true,(104057/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 78,[27, 64, 30, 1, 246, 20, 51],⟨areaIndex (0,7,9),true,(414289/1000000)⟩⟩, .regular ⟨.polynomial 99,[9, 0, 28, 260, 240, 21, 18],⟨areaIndex (0,3,7),true,(66101/200000)⟩⟩,
   .regular ⟨.polynomial 100,[28, 32, 241, 54, 7, 33, 53],⟨areaIndex (0,4,9),true,(131037/200000)⟩⟩, .regular ⟨.polynomial 101,[37, 53, 262, 33, 0, 247, 55],⟨areaIndex (4,7,9),false,(399067/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[17, 67, 24, 250, 2, 34, 231],⟨areaIndex (2,7,9),true,(53093/250000)⟩⟩, .regular ⟨.polynomial 103,[25, 244, 235, 31, 4, 13, 230],⟨areaIndex (3,4,7),true,(25723/100000)⟩⟩,
   .regular ⟨.polynomial 104,[71, 19, 265, 6, 70, 14, 233],⟨areaIndex (2,4,7),true,(360063/1000000)⟩⟩, .regular ⟨.polynomial 105,[0, 34, 2, 15, 10, 20, 58],⟨areaIndex (4,7,9),true,(359279/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[60, 0, 38, 267, 71, 61, 233],⟨areaIndex (2,4,7),true,(11943/31250)⟩⟩, .regular ⟨.polynomial 107,[36, 0, 39, 3, 255, 62, 5],⟨areaIndex (2,3,5),true,(146859/250000)⟩⟩,
   .regular ⟨.polynomial 108,[12, 244, 0, 70, 62, 16, 237],⟨areaIndex (2,4,8),true,(79003/200000)⟩⟩, .regular ⟨.polynomial 59,[250, 254, 14, 248, 257, 245, 27],⟨areaIndex (2,3,4),true,(15771/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(15771/62500)⟩, ⟨areaIndex (2,4,8),true,(79003/200000)⟩, ⟨areaIndex (2,3,5),true,(146859/250000)⟩,
   ⟨areaIndex (2,4,7),true,(11943/31250)⟩, ⟨areaIndex (4,7,9),true,(359279/1000000)⟩, ⟨areaIndex (2,4,7),true,(360063/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(25723/100000)⟩, ⟨areaIndex (2,7,9),true,(53093/250000)⟩, ⟨areaIndex (4,7,9),false,(399067/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(131037/200000)⟩, ⟨areaIndex (0,3,7),true,(66101/200000)⟩, ⟨areaIndex (0,7,9),true,(414289/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 59,[251, 255, 15, 249, 258, 246, 61],⟨areaIndex (5,8,9),true,(201259/1000000)⟩⟩, .regular ⟨.polynomial 109,[4, 0, 8, 247, 16, 24, 9],⟨areaIndex (2,5,8),true,(304399/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[3, 0, 248],⟨areaIndex (2,4,5),true,(396207/500000)⟩⟩, .regular ⟨.polynomial 36,[3],⟨areaIndex (2,4,5),false,(46729/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(46729/62500)⟩, ⟨areaIndex (2,4,5),true,(396207/500000)⟩, ⟨areaIndex (2,5,8),true,(304399/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(201259/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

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
  have hb15 := replay_sound hs hx hr hb14 steps14_checked
  have hb16 := replay_sound hs hx hr hb15 steps15_checked
  have hb17 := replay_sound hs hx hr hb16 steps16_checked
  have hb18 := replay_sound hs hx hr hb17 steps17_checked
  have hb19 := replay_sound hs hx hr hb18 steps18_checked
  have hb20 := replay_sound hs hx hr hb19 steps19_checked
  exact false_of_endpoints (l := 1) (u := 0)
    (index := areaIndex (2,4,5)) (low := (396207/500000))
    (high := (46729/62500)) hb20
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RppmpStage0
