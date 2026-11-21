module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmmmpStage0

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
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false, Bracket.fact (0,7,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,7,9) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(898825378733/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(831735745397/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(87759157513/100000000000)⟩, ⟨areaIndex (0,1,2),false,(325083307711/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(147030451/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(101174621267/1000000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (898825378733/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (831735745397/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (87759157513/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (325083307711/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (101174621267/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,3,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (0,3,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,2,3,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨8,0,1,3,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 3 1 2 4 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 3 2 4 5 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 3 2 4 7 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 3 4 7 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 9 1 3 4 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 9 1 3 4 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 9 2 3 4 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 9 2 3 7 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 0 9 2 4 7 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 1 3 0 2 7 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 3 2 5 7 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 1 4 0 3 8 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 2 4 0 3 5 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 4 0 3 7 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 3 7 1 2 4 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 5 8 0 1 2 4

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 7 8 0 2 4 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 7 8 2 3 4 5

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,1,3,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,2,4,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,2,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,3,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (0,7,8,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (1,2,3,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,3,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,5,7,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (3,5,7,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def terms40 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation46 : Relation := .fan (0,1,3) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (0,1,4) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (0,2,8) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (0,3,7) 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (0,4,7) 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (1,2,4) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (1,2,8) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨7,2,4,8,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 0 2 1 3 4 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 2 5 0 1 4 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 2 5 1 3 4 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 2 5 1 3 4 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 3 8 0 2 4 5

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 4 7 0 2 3 9

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 7 8 0 2 3 9

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 7 9 0 1 2 4

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (0,2,4,8)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (0,4,7,8)

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (1,2,4,7)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (2,4,5,7)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (4,5,7,8)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .fan (0,2,3) 8

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨8,0,3,4,7⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 11],⟨areaIndex (3,7,8),false,(187287/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 47, 25],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 45, 16],⟨areaIndex (0,3,7),false,(601137/1000000)⟩⟩, .regular ⟨.polynomial 3,[8, 52, 16],⟨areaIndex (0,8,9),false,(601137/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[9, 53, 46],⟨areaIndex (3,8,9),false,(415137/1000000)⟩⟩, .regular ⟨.polynomial 4,[65, 50, 63, 58, 11],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 5,[62, 49, 59, 56, 11],⟨areaIndex (0,2,7),true,(114959/1000000)⟩⟩, .regular ⟨.polynomial 6,[59, 49, 56, 52, 12],⟨areaIndex (0,4,8),true,(117857/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[68, 34, 64, 46, 11],⟨areaIndex (0,2,9),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 8,[64, 30, 2, 33, 7],⟨areaIndex (2,4,7),true,(108159/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 42, 55, 43, 18],⟨areaIndex (4,8,9),true,(117133/1000000)⟩⟩, .regular ⟨.polynomial 10,[60, 40, 53, 45, 6],⟨areaIndex (0,1,8),true,(31251/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(31251/250000)⟩, ⟨areaIndex (4,8,9),true,(117133/1000000)⟩, ⟨areaIndex (2,4,7),true,(108159/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(52731/500000)⟩, ⟨areaIndex (0,4,8),true,(117857/1000000)⟩, ⟨areaIndex (0,2,7),true,(114959/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(25661/250000)⟩, ⟨areaIndex (3,8,9),false,(415137/1000000)⟩, ⟨areaIndex (0,8,9),false,(601137/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(601137/1000000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩, ⟨areaIndex (3,7,8),false,(187287/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[3, 28, 57, 38, 17],⟨areaIndex (2,4,9),true,(11807/125000)⟩⟩, .regular ⟨.polynomial 12,[58, 24, 56, 2, 9],⟨areaIndex (4,7,9),true,(125487/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[55, 63, 47, 70, 53, 66, 23],⟨areaIndex (2,4,8),true,(5411/40000)⟩⟩, .regular ⟨.polynomial 14,[40, 64, 37, 67, 0, 66, 22],⟨areaIndex (4,5,8),true,(14651/125000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 65, 28, 72, 37, 68, 13],⟨areaIndex (2,4,8),true,(139751/1000000)⟩⟩, .regular ⟨.polynomial 16,[29, 65, 28, 69, 3, 66, 14],⟨areaIndex (4,8,9),true,(4451/31250)⟩⟩,
   .regular ⟨.polynomial 17,[55, 61, 36, 12, 53, 63, 23],⟨areaIndex (1,4,7),true,(55747/500000)⟩⟩, .regular ⟨.polynomial 18,[56, 61, 36, 13, 52, 67, 23],⟨areaIndex (1,3,8),true,(26157/200000)⟩⟩,
   .regular ⟨.polynomial 19,[48, 62, 37, 11, 3, 68, 24],⟨areaIndex (2,3,8),true,(79439/500000)⟩⟩, .regular ⟨.polynomial 20,[36, 12, 42, 69, 0, 64, 17],⟨areaIndex (2,3,7),true,(148261/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[34, 13, 43, 67, 5, 65, 18],⟨areaIndex (2,4,7),true,(72651/500000)⟩⟩, .regular ⟨.polynomial 22,[16, 3, 44, 82, 77, 58, 26],⟨areaIndex (0,7,8),true,(96439/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(96439/1000000)⟩, ⟨areaIndex (2,4,7),true,(72651/500000)⟩, ⟨areaIndex (2,3,7),true,(148261/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(79439/500000)⟩, ⟨areaIndex (1,3,8),true,(26157/200000)⟩, ⟨areaIndex (1,4,7),true,(55747/500000)⟩,
   ⟨areaIndex (4,8,9),true,(4451/31250)⟩, ⟨areaIndex (2,4,8),true,(139751/1000000)⟩, ⟨areaIndex (4,5,8),true,(14651/125000)⟩,
   ⟨areaIndex (2,4,8),true,(5411/40000)⟩, ⟨areaIndex (4,7,9),true,(125487/1000000)⟩, ⟨areaIndex (2,4,9),true,(11807/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[47, 4, 45, 60, 46, 59, 27],⟨areaIndex (5,7,8),true,(22131/200000)⟩⟩, .regular ⟨.polynomial 24,[74, 57, 67, 62, 73, 58, 20],⟨areaIndex (0,1,4),true,(79197/250000)⟩⟩,
   .regular ⟨.polynomial 25,[77, 9, 70, 54, 75, 51, 32],⟨areaIndex (3,5,8),true,(100447/1000000)⟩⟩, .regular ⟨.polynomial 26,[77, 14, 70, 55, 75, 4, 33],⟨areaIndex (3,7,9),true,(156771/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 63, 61, 6, 67, 46, 27],⟨areaIndex (1,2,4),true,(281557/1000000)⟩⟩, .regular ⟨.polynomial 28,[89, 13, 0, 73, 3, 51, 35],⟨areaIndex (1,5,8),true,(142323/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[17, 6, 75, 51, 21, 42, 36],⟨areaIndex (7,8,9),true,(9467/100000)⟩⟩, .regular ⟨.polynomial 30,[59, 6, 50, 52, 58, 43, 31],⟨areaIndex (3,7,8),true,(97887/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[20, 81, 12],⟨areaIndex (0,1,3),true,(348789/1000000)⟩⟩, .regular ⟨.polynomial 32,[39, 26, 10],⟨areaIndex (0,4,7),false,(155329/250000)⟩⟩,
   .regular ⟨.polynomial 33,[27, 10, 55],⟨areaIndex (0,2,8),true,(152199/500000)⟩⟩, .regular ⟨.polynomial 34,[84, 11, 3],⟨areaIndex (0,3,7),true,(143663/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(143663/500000)⟩, ⟨areaIndex (0,2,8),true,(152199/500000)⟩, ⟨areaIndex (0,4,7),false,(155329/250000)⟩,
   ⟨areaIndex (0,1,3),true,(348789/1000000)⟩, ⟨areaIndex (3,7,8),true,(97887/1000000)⟩, ⟨areaIndex (7,8,9),true,(9467/100000)⟩,
   ⟨areaIndex (1,5,8),true,(142323/1000000)⟩, ⟨areaIndex (1,2,4),true,(281557/1000000)⟩, ⟨areaIndex (3,7,9),true,(156771/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(100447/1000000)⟩, ⟨areaIndex (0,1,4),true,(79197/250000)⟩, ⟨areaIndex (5,7,8),true,(22131/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[12, 79, 5],⟨areaIndex (0,8,9),true,(284109/1000000)⟩⟩, .regular ⟨.polynomial 36,[77, 72, 15],⟨areaIndex (1,2,3),true,(334261/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[73, 68, 10],⟨areaIndex (1,3,9),true,(342771/1000000)⟩⟩, .regular ⟨.polynomial 38,[62, 60, 14],⟨areaIndex (2,5,8),true,(59331/200000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 8, 15],⟨areaIndex (3,5,7),true,(308989/1000000)⟩⟩, .regular ⟨.polynomial 40,[3],⟨areaIndex (1,2,5),true,(334261/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[61],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[51, 76, 35, 31, 99, 5, 71],⟨areaIndex (2,3,8),true,(42673/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[52, 77, 36, 32, 92, 5, 60],⟨areaIndex (3,8,9),true,(24449/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[52, 1, 94, 10, 52],⟨areaIndex (0,2,8),false,(592461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,1,2, true⟩,[53, 2, 95, 11, 56, 49],⟨areaIndex (1,2,8),false,(152947/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[54, 3, 96, 12, 94, 72, 66],⟨areaIndex (4,5,8),true,(9699/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(9699/62500)⟩, ⟨areaIndex (1,2,8),false,(152947/250000)⟩, ⟨areaIndex (0,2,8),false,(592461/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(24449/125000)⟩, ⟨areaIndex (2,3,8),true,(42673/200000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(334261/1000000)⟩, ⟨areaIndex (3,5,7),true,(308989/1000000)⟩, ⟨areaIndex (2,5,8),true,(59331/200000)⟩,
   ⟨areaIndex (1,3,9),true,(342771/1000000)⟩, ⟨areaIndex (1,2,3),true,(334261/1000000)⟩, ⟨areaIndex (0,8,9),true,(284109/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[2, 69, 24, 41, 96, 74, 3],⟨areaIndex (3,7,9),true,(103623/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[3, 70, 25, 42, 94, 36, 31],⟨areaIndex (4,7,9),true,(49469/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[55, 1, 93, 14, 106, 41],⟨areaIndex (0,2,7),true,(30123/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[56, 2, 94, 15, 56],⟨areaIndex (0,3,7),false,(486891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[57, 7, 15, 101, 104, 97],⟨areaIndex (0,4,8),true,(118513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[58, 8, 16, 102, 58],⟨areaIndex (0,8,9),false,(99709/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[20, 66, 30, 1, 102, 70, 5],⟨areaIndex (3,8,9),true,(819/4000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[1, 24, 98, 31, 115, 94, 93],⟨areaIndex (1,2,7),true,(7981/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[9, 77, 87, 0, 93, 84, 73],⟨areaIndex (3,4,7),true,(105077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[59, 8, 87, 92, 90, 74, 39],⟨areaIndex (4,7,8),true,(9953/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[59, 10, 28, 91, 20, 86, 85],⟨areaIndex (2,3,8),true,(13571/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[60, 11, 29, 92, 94, 2, 18],⟨areaIndex (3,7,8),true,(23547/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(23547/200000)⟩, ⟨areaIndex (2,3,8),true,(13571/62500)⟩, ⟨areaIndex (4,7,8),true,(9953/100000)⟩,
   ⟨areaIndex (3,4,7),true,(105077/1000000)⟩, ⟨areaIndex (1,2,7),true,(7981/62500)⟩, ⟨areaIndex (3,8,9),true,(819/4000)⟩,
   ⟨areaIndex (0,8,9),false,(99709/200000)⟩, ⟨areaIndex (0,4,8),true,(118513/1000000)⟩, ⟨areaIndex (0,3,7),false,(486891/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(30123/250000)⟩, ⟨areaIndex (4,7,9),true,(49469/250000)⟩, ⟨areaIndex (3,7,9),true,(103623/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[17, 33, 20, 1, 120, 27, 117],⟨areaIndex (0,1,8),true,(176661/1000000)⟩⟩, .regular ⟨.polynomial 42,[82, 1],⟨areaIndex (0,2,3),true,(143517/200000)⟩⟩,
   .regular ⟨.polynomial 0,[2, 31],⟨areaIndex (0,3,9),true,(143851/200000)⟩⟩, .regular ⟨.polynomial 0,[68, 3],⟨areaIndex (7,8,9),false,(20319/125000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 33],⟨areaIndex (0,4,9),true,(14021/20000)⟩⟩, .regular ⟨.polynomial 44,[86, 5],⟨areaIndex (2,3,5),true,(143517/200000)⟩⟩,
   .regular ⟨.polynomial 45,[87, 8],⟨areaIndex (2,4,5),true,(34969/50000)⟩⟩, .regular ⟨.polynomial 46,[6, 116, 47],⟨areaIndex (0,1,3),true,(200223/500000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 15, 101],⟨areaIndex (0,1,4),true,(194087/500000)⟩⟩, .regular ⟨.polynomial 48,[18, 45, 90],⟨areaIndex (0,2,8),true,(309931/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[119, 46, 10],⟨areaIndex (0,3,7),true,(153587/500000)⟩⟩, .regular ⟨.polynomial 3,[76, 120, 16],⟨areaIndex (0,8,9),false,(489387/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(489387/1000000)⟩, ⟨areaIndex (0,3,7),true,(153587/500000)⟩, ⟨areaIndex (0,2,8),true,(309931/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(194087/500000)⟩, ⟨areaIndex (0,1,3),true,(200223/500000)⟩, ⟨areaIndex (2,4,5),true,(34969/50000)⟩,
   ⟨areaIndex (2,3,5),true,(143517/200000)⟩, ⟨areaIndex (0,4,9),true,(14021/20000)⟩, ⟨areaIndex (7,8,9),false,(20319/125000)⟩,
   ⟨areaIndex (0,3,9),true,(143851/200000)⟩, ⟨areaIndex (0,2,3),true,(143517/200000)⟩, ⟨areaIndex (0,1,8),true,(176661/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 50,[19, 48, 14],⟨areaIndex (0,4,7),true,(157241/500000)⟩⟩, .regular ⟨.polynomial 51,[17, 54, 50],⟨areaIndex (1,2,4),true,(96123/250000)⟩⟩,
   .regular ⟨.polynomial 52,[18, 105, 95],⟨areaIndex (1,2,8),true,(9803/31250)⟩⟩, .regular ⟨.polynomial 53,[135, 12, 7, 66, 82],⟨areaIndex (0,1,9),true,(24281/200000)⟩⟩,
   .regular ⟨.polynomial 5,[14, 119, 67, 5, 81],⟨areaIndex (0,2,7),true,(62969/500000)⟩⟩, .regular ⟨.polynomial 6,[129, 40, 126, 12, 82],⟨areaIndex (0,4,8),true,(59673/500000)⟩⟩,
   .regular ⟨.polynomial 54,[135, 11, 125, 36, 79],⟨areaIndex (0,2,5),true,(109041/1000000)⟩⟩, .regular ⟨.polynomial 55,[100, 29, 99, 21, 15],⟨areaIndex (2,4,7),true,(170153/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[4, 106, 17, 118, 82],⟨areaIndex (0,2,9),true,(55531/500000)⟩⟩, .regular ⟨.polynomial 11,[0, 97, 16, 107, 86],⟨areaIndex (2,4,9),true,(1919/20000)⟩⟩,
   .regular ⟨.polynomial 57,[119, 12, 99, 142, 115, 20, 88],⟨areaIndex (1,3,8),true,(137201/1000000)⟩⟩, .regular ⟨.polynomial 15,[3, 132, 25, 21, 104, 135, 31],⟨areaIndex (2,4,8),true,(99257/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(99257/500000)⟩, ⟨areaIndex (1,3,8),true,(137201/1000000)⟩, ⟨areaIndex (2,4,9),true,(1919/20000)⟩,
   ⟨areaIndex (0,2,9),true,(55531/500000)⟩, ⟨areaIndex (2,4,7),true,(170153/1000000)⟩, ⟨areaIndex (0,2,5),true,(109041/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(59673/500000)⟩, ⟨areaIndex (0,2,7),true,(62969/500000)⟩, ⟨areaIndex (0,1,9),true,(24281/200000)⟩,
   ⟨areaIndex (1,2,8),true,(9803/31250)⟩, ⟨areaIndex (1,2,4),true,(96123/250000)⟩, ⟨areaIndex (0,4,7),true,(157241/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 16,[26, 21, 53, 136, 34, 133, 32],⟨areaIndex (4,8,9),true,(204497/1000000)⟩⟩, .regular ⟨.polynomial 20,[25, 4, 106, 22, 26, 128, 13],⟨areaIndex (2,3,7),true,(25583/125000)⟩⟩,
   .regular ⟨.polynomial 21,[28, 5, 107, 21, 2, 129, 14],⟨areaIndex (2,4,7),true,(96767/500000)⟩⟩, .regular ⟨.polynomial 22,[10, 4, 108, 19, 17, 122, 90],⟨areaIndex (0,7,8),true,(30023/250000)⟩⟩,
   .regular ⟨.polynomial 23,[111, 5, 109, 124, 48, 123, 91],⟨areaIndex (5,7,8),true,(2847/25000)⟩⟩, .regular ⟨.polynomial 58,[20, 49, 122, 10, 11, 47, 89],⟨areaIndex (0,1,8),true,(187377/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[127, 113, 33, 48, 125, 23, 47],⟨areaIndex (1,4,7),true,(125511/1000000)⟩⟩, .regular ⟨.polynomial 60,[128, 51, 108, 49, 124, 25, 91],⟨areaIndex (1,3,8),true,(80219/500000)⟩⟩,
   .regular ⟨.polynomial 61,[25, 141, 139, 33, 13, 109, 98],⟨areaIndex (3,5,8),true,(27047/250000)⟩⟩, .regular ⟨.polynomial 62,[119, 20, 30, 6, 12, 36, 100],⟨areaIndex (4,7,9),true,(200391/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[120, 6, 31, 115, 13, 34, 101],⟨areaIndex (7,8,9),true,(101393/1000000)⟩⟩, .regular ⟨.polynomial 64,[155, 1, 21, 138, 26, 115, 101],⟨areaIndex (1,7,9),true,(2053/20000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(2053/20000)⟩, ⟨areaIndex (7,8,9),true,(101393/1000000)⟩, ⟨areaIndex (4,7,9),true,(200391/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(27047/250000)⟩, ⟨areaIndex (1,3,8),true,(80219/500000)⟩, ⟨areaIndex (1,4,7),true,(125511/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(187377/1000000)⟩, ⟨areaIndex (5,7,8),true,(2847/25000)⟩, ⟨areaIndex (0,7,8),true,(30023/250000)⟩,
   ⟨areaIndex (2,4,7),true,(96767/500000)⟩, ⟨areaIndex (2,3,7),true,(25583/125000)⟩, ⟨areaIndex (4,8,9),true,(204497/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 31,[6, 145, 4],⟨areaIndex (0,1,3),true,(88163/200000)⟩⟩, .regular ⟨.polynomial 32,[103, 20, 10],⟨areaIndex (0,4,7),false,(112421/200000)⟩⟩,
   .regular ⟨.polynomial 65,[104, 20, 14],⟨areaIndex (0,2,8),false,(563717/1000000)⟩⟩, .regular ⟨.polynomial 33,[22, 11, 120],⟨areaIndex (0,2,8),true,(33903/100000)⟩⟩,
   .regular ⟨.polynomial 34,[149, 12, 40],⟨areaIndex (0,3,7),true,(330827/1000000)⟩⟩, .regular ⟨.polynomial 66,[23, 13, 43],⟨areaIndex (0,4,7),true,(42371/125000)⟩⟩,
   .regular ⟨.polynomial 35,[14, 145, 7],⟨areaIndex (0,8,9),true,(62897/200000)⟩⟩, .regular ⟨.polynomial 36,[47, 138, 17],⟨areaIndex (1,2,3),true,(5317/12500)⟩⟩,
   .regular ⟨.polynomial 67,[48, 13, 17],⟨areaIndex (1,2,4),true,(446741/1000000)⟩⟩, .regular ⟨.polynomial 68,[105, 18, 128],⟨areaIndex (4,5,7),false,(595043/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[129, 127, 17],⟨areaIndex (2,5,8),true,(7497/25000)⟩⟩, .regular ⟨.polynomial 69,[59, 49, 18],⟨areaIndex (4,5,7),true,(184297/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(184297/500000)⟩, ⟨areaIndex (2,5,8),true,(7497/25000)⟩, ⟨areaIndex (4,5,7),false,(595043/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(446741/1000000)⟩, ⟨areaIndex (1,2,3),true,(5317/12500)⟩, ⟨areaIndex (0,8,9),true,(62897/200000)⟩,
   ⟨areaIndex (0,4,7),true,(42371/125000)⟩, ⟨areaIndex (0,3,7),true,(330827/1000000)⟩, ⟨areaIndex (0,2,8),true,(33903/100000)⟩,
   ⟨areaIndex (0,2,8),false,(563717/1000000)⟩, ⟨areaIndex (0,4,7),false,(112421/200000)⟩, ⟨areaIndex (0,1,3),true,(88163/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 40,[4],⟨areaIndex (1,2,5),true,(5317/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[117, 142, 31, 19, 47, 5, 137],⟨areaIndex (2,3,8),true,(11473/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[118, 143, 32, 20, 9, 145, 53],⟨areaIndex (3,7,8),true,(122313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,1,2, true⟩,[118, 1, 160, 11, 121, 114],⟨areaIndex (1,2,8),false,(611003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[119, 2, 161, 12, 159, 45, 131],⟨areaIndex (4,5,8),true,(155741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[119, 26, 11, 36, 50, 139, 129],⟨areaIndex (3,7,9),true,(115241/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[120, 30, 36, 14, 51, 140, 130],⟨areaIndex (3,8,9),true,(11701/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[16, 136, 27, 38, 50, 33, 30],⟨areaIndex (4,7,9),true,(220027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[121, 2, 159, 15, 54, 35],⟨areaIndex (0,2,7),true,(6573/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[122, 3, 160, 16, 122],⟨areaIndex (0,3,7),false,(92731/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[123, 3, 15, 167, 170, 53],⟨areaIndex (0,4,8),true,(123251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[124, 4, 16, 168, 124],⟨areaIndex (0,8,9),false,(460117/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(460117/1000000)⟩, ⟨areaIndex (0,4,8),true,(123251/1000000)⟩, ⟨areaIndex (0,3,7),false,(92731/200000)⟩,
   ⟨areaIndex (0,2,7),true,(6573/50000)⟩, ⟨areaIndex (4,7,9),true,(220027/1000000)⟩, ⟨areaIndex (3,8,9),true,(11701/50000)⟩,
   ⟨areaIndex (3,7,9),true,(115241/500000)⟩, ⟨areaIndex (4,5,8),true,(155741/1000000)⟩, ⟨areaIndex (1,2,8),false,(611003/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(122313/1000000)⟩, ⟨areaIndex (2,3,8),true,(11473/50000)⟩, ⟨areaIndex (1,2,5),true,(5317/12500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[125, 5, 17, 169, 125],⟨areaIndex (3,8,9),false,(94913/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[23, 63, 33, 2, 59, 149, 35],⟨areaIndex (2,3,8),true,(7607/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[24, 64, 34, 3, 59, 138, 8],⟨areaIndex (3,8,9),true,(117017/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[3, 28, 166, 35, 183, 48, 161],⟨areaIndex (1,2,7),true,(137607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[12, 145, 155, 0, 161, 152, 141],⟨areaIndex (3,4,7),true,(105093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[127, 11, 29, 160, 158, 142, 40],⟨areaIndex (4,7,8),true,(10773/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[83, 33, 19, 4, 186, 29, 183],⟨areaIndex (0,1,8),true,(207997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[127, 19, 150, 40, 22, 18],⟨areaIndex (1,2,7),true,(140507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[22, 39, 2, 15, 156, 62, 42],⟨areaIndex (2,3,8),true,(24947/100000)⟩⟩, .regular ⟨.polynomial 42,[150, 18],⟨areaIndex (0,2,3),true,(722163/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[19, 35],⟨areaIndex (0,3,9),true,(182639/250000)⟩⟩, .regular ⟨.polynomial 43,[5, 36],⟨areaIndex (0,4,9),true,(715973/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(715973/1000000)⟩, ⟨areaIndex (0,3,9),true,(182639/250000)⟩, ⟨areaIndex (0,2,3),true,(722163/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(24947/100000)⟩, ⟨areaIndex (1,2,7),true,(140507/1000000)⟩, ⟨areaIndex (0,1,8),true,(207997/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(10773/100000)⟩, ⟨areaIndex (3,4,7),true,(105093/1000000)⟩, ⟨areaIndex (1,2,7),true,(137607/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(117017/500000)⟩, ⟨areaIndex (2,3,8),true,(7607/31250)⟩, ⟨areaIndex (3,8,9),false,(94913/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 45,[153, 6],⟨areaIndex (2,4,5),true,(35379/50000)⟩⟩, .regular ⟨.polynomial 46,[6, 182, 41],⟨areaIndex (0,1,3),true,(92287/200000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 15, 167],⟨areaIndex (0,1,4),true,(53031/125000)⟩⟩, .regular ⟨.polynomial 48,[18, 47, 156],⟨areaIndex (0,2,8),true,(43069/125000)⟩⟩,
   .regular ⟨.polynomial 49,[185, 48, 25],⟨areaIndex (0,3,7),true,(67081/200000)⟩⟩, .regular ⟨.polynomial 2,[142, 0, 180],⟨areaIndex (3,7,9),false,(89683/250000)⟩⟩,
   .regular ⟨.polynomial 3,[143, 187, 15],⟨areaIndex (0,8,9),false,(460103/1000000)⟩⟩, .regular ⟨.polynomial 50,[20, 51, 13],⟨areaIndex (0,4,7),true,(351073/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[12, 49, 53],⟨areaIndex (1,2,4),true,(14361/31250)⟩⟩, .regular ⟨.polynomial 53,[201, 10, 7, 60, 148],⟨areaIndex (0,1,9),true,(26521/200000)⟩⟩,
   .regular ⟨.polynomial 54,[199, 9, 189, 33, 143],⟨areaIndex (0,2,5),true,(29879/250000)⟩⟩, .regular ⟨.polynomial 70,[6, 163, 186, 57, 5],⟨areaIndex (0,2,7),true,(14001/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(14001/100000)⟩, ⟨areaIndex (0,2,5),true,(29879/250000)⟩, ⟨areaIndex (0,1,9),true,(26521/200000)⟩,
   ⟨areaIndex (1,2,4),true,(14361/31250)⟩, ⟨areaIndex (0,4,7),true,(351073/1000000)⟩, ⟨areaIndex (0,8,9),false,(460103/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(89683/250000)⟩, ⟨areaIndex (0,3,7),true,(67081/200000)⟩, ⟨areaIndex (0,2,8),true,(43069/125000)⟩,
   ⟨areaIndex (0,1,4),true,(53031/125000)⟩, ⟨areaIndex (0,1,3),true,(92287/200000)⟩, ⟨areaIndex (2,4,5),true,(35379/50000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 71,[193, 59, 41, 161, 23],⟨areaIndex (0,4,8),true,(12713/100000)⟩⟩, .regular ⟨.polynomial 56,[3, 171, 14, 183, 147],⟨areaIndex (0,2,9),true,(22807/200000)⟩⟩,
   .regular ⟨.polynomial 11,[0, 162, 14, 172, 151],⟨areaIndex (2,4,9),true,(19613/200000)⟩⟩, .regular ⟨.polynomial 15,[60, 196, 21, 17, 168, 199, 29],⟨areaIndex (2,4,8),true,(113453/500000)⟩⟩,
   .regular ⟨.polynomial 16,[22, 17, 53, 200, 32, 197, 30],⟨areaIndex (4,8,9),true,(118001/500000)⟩⟩, .regular ⟨.polynomial 20,[38, 3, 170, 18, 20, 192, 10],⟨areaIndex (2,3,7),true,(114203/500000)⟩⟩,
   .regular ⟨.polynomial 21,[24, 4, 171, 18, 2, 193, 11],⟨areaIndex (2,4,7),true,(217283/1000000)⟩⟩, .regular ⟨.polynomial 22,[7, 59, 172, 17, 15, 186, 154],⟨areaIndex (0,7,8),true,(70187/500000)⟩⟩,
   .regular ⟨.polynomial 58,[17, 45, 185, 9, 7, 43, 152],⟨areaIndex (0,1,8),true,(218261/1000000)⟩⟩, .regular ⟨.polynomial 62,[179, 13, 22, 2, 7, 28, 160],⟨areaIndex (4,7,9),true,(226263/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[180, 2, 23, 175, 8, 43, 161],⟨areaIndex (7,8,9),true,(105631/1000000)⟩⟩, .regular ⟨.polynomial 64,[215, 1, 14, 198, 20, 175, 161],⟨areaIndex (1,7,9),true,(117103/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(117103/1000000)⟩, ⟨areaIndex (7,8,9),true,(105631/1000000)⟩, ⟨areaIndex (4,7,9),true,(226263/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(218261/1000000)⟩, ⟨areaIndex (0,7,8),true,(70187/500000)⟩, ⟨areaIndex (2,4,7),true,(217283/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(114203/500000)⟩, ⟨areaIndex (4,8,9),true,(118001/500000)⟩, ⟨areaIndex (2,4,8),true,(113453/500000)⟩,
   ⟨areaIndex (2,4,9),true,(19613/200000)⟩, ⟨areaIndex (0,2,9),true,(22807/200000)⟩, ⟨areaIndex (0,4,8),true,(12713/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 32,[162, 12, 5],⟨areaIndex (0,4,7),false,(131071/250000)⟩⟩, .regular ⟨.polynomial 33,[13, 5, 178],⟨areaIndex (0,2,8),true,(46673/125000)⟩⟩,
   .regular ⟨.polynomial 34,[207, 6, 47],⟨areaIndex (0,3,7),true,(355687/1000000)⟩⟩, .regular ⟨.polynomial 66,[14, 7, 33],⟨areaIndex (0,4,7),true,(187617/500000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 203, 5],⟨areaIndex (0,8,9),true,(67801/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[169, 194, 16, 8, 2, 196, 36],⟨areaIndex (3,7,8),true,(25109/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[168, 11, 2, 18, 31, 188, 178],⟨areaIndex (3,7,9),true,(125069/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[169, 15, 18, 5, 32, 189, 179],⟨areaIndex (3,8,9),true,(128549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[169, 1, 207, 5, 169],⟨areaIndex (0,3,7),false,(443999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,2,4, true⟩,[170, 2, 208, 6, 171, 193, 18],⟨areaIndex (2,4,7),false,(320753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[171, 2, 5, 215, 218, 34],⟨areaIndex (0,4,8),true,(25633/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,7, false⟩,[172, 3, 6, 216, 2, 4],⟨areaIndex (3,7,8),false,(34153/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(34153/200000)⟩, ⟨areaIndex (0,4,8),true,(25633/200000)⟩, ⟨areaIndex (2,4,7),false,(320753/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(443999/1000000)⟩, ⟨areaIndex (3,8,9),true,(128549/500000)⟩, ⟨areaIndex (3,7,9),true,(125069/500000)⟩,
   ⟨areaIndex (3,7,8),true,(25109/200000)⟩, ⟨areaIndex (0,8,9),true,(67801/200000)⟩, ⟨areaIndex (0,4,7),true,(187617/500000)⟩,
   ⟨areaIndex (0,3,7),true,(355687/1000000)⟩, ⟨areaIndex (0,2,8),true,(46673/125000)⟩, ⟨areaIndex (0,4,7),false,(131071/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[11, 42, 16, 1, 38, 196, 18],⟨areaIndex (2,3,8),true,(53873/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[171, 6, 13, 204, 202, 186, 20],⟨areaIndex (4,7,8),true,(27973/250000)⟩⟩,
   .regular ⟨.polynomial 72,[12, 219, 1],⟨areaIndex (0,2,3),true,(735749/1000000)⟩⟩, .regular ⟨.polynomial 49,[220, 19, 9],⟨areaIndex (0,3,7),true,(358919/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[7, 221, 10],⟨areaIndex (0,7,8),false,(112727/500000)⟩⟩, .regular ⟨.polynomial 2,[178, 1, 216],⟨areaIndex (3,7,9),false,(167609/500000)⟩⟩,
   .regular ⟨.polynomial 50,[7, 22, 4],⟨areaIndex (0,4,7),true,(380431/1000000)⟩⟩, .regular ⟨.polynomial 70,[3, 195, 218, 25, 1],⟨areaIndex (0,2,7),true,(81471/500000)⟩⟩,
   .regular ⟨.polynomial 73,[0, 6, 1, 197, 10],⟨areaIndex (0,7,8),true,(20893/125000)⟩⟩, .regular ⟨.polynomial 73,[1, 7, 2, 198, 4],⟨areaIndex (2,4,7),true,(47559/200000)⟩⟩,
   .regular ⟨.polynomial 74,[227, 8, 1, 195, 10],⟨areaIndex (0,4,8),true,(30393/200000)⟩⟩, .regular ⟨.polynomial 15,[1, 228, 9, 8, 200, 231, 14],⟨areaIndex (2,4,8),true,(8013/31250)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(8013/31250)⟩, ⟨areaIndex (0,4,8),true,(30393/200000)⟩, ⟨areaIndex (2,4,7),true,(47559/200000)⟩,
   ⟨areaIndex (0,7,8),true,(20893/125000)⟩, ⟨areaIndex (0,2,7),true,(81471/500000)⟩, ⟨areaIndex (0,4,7),true,(380431/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(167609/500000)⟩, ⟨areaIndex (0,7,8),false,(112727/500000)⟩, ⟨areaIndex (0,3,7),true,(358919/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(735749/1000000)⟩, ⟨areaIndex (4,7,8),true,(27973/250000)⟩, ⟨areaIndex (2,3,8),true,(53873/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 65,[186, 1, 0],⟨areaIndex (0,2,8),false,(118299/250000)⟩⟩, .regular ⟨.polynomial 33,[5, 4, 202],⟨areaIndex (0,2,8),true,(211543/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,4, true⟩,[188, 2, 3, 0, 188],⟨areaIndex (2,4,8),false,(153263/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,8, true⟩,[2, 204, 6, 7, 4, 0],⟨areaIndex (4,7,8),false,(55433/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(55433/500000)⟩, ⟨areaIndex (2,4,8),false,(153263/500000)⟩, ⟨areaIndex (0,2,8),true,(211543/500000)⟩,
   ⟨areaIndex (0,2,8),false,(118299/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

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
  exact false_of_endpoints (l := 14) (u := 0)
    (index := areaIndex (4,7,8)) (low := (27973/250000))
    (high := (55433/500000)) hb16
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmmmpStage0
