module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmpmmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpmmmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(205603/250000)), ((21139/200000),(261841/500000)), ((46359/100000),(881577/1000000)), ((83193/200000),(907/1000)), ((53829/125000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((133931/500000),(371077/500000)), ((212863/1000000),(667273/1000000)), ((21133/200000),(738827/1000000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(269887/500000))]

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,4,8) true, Bracket.fact (5,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,4,9),false,(855357076369/1000000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,9),false,(79253857659/100000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (855357076369/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (79253857659/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (4,5,9) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (4,5,9) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,2,4,7,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨4,2,5,7,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨4,5,7,8,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 4 2 5 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 9 2 4 7 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 4 0 5 7 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 8 0 4 7 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 3 5 0 1 4 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 4 9 0 3 5 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 4 9 0 3 5 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 9 0 2 4 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 5 9 2 4 7 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 7 8 1 2 3 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 7 8 2 4 5 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 7 9 0 2 4 5

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,1,4,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,2,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,3,4,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,3,7,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,2,4,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,4,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (3,5,7,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (5,7,8,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def terms35 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-1023/1000),[(1,3,5)]), ((-1023/1000),[(1,5,9)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms41 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .fan (0,1,4) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (0,2,8) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (0,4,7) 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (1,2,4) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (1,3,4) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (2,5,8) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (3,5,9) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (4,5,7) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨5,2,4,7,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨9,0,3,4,5⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 1 7 2 3 4 9

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 5 8 0 1 2 4

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 7 8 0 2 4 9

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (1,4,5,8)

def clause64 : Clause := [(relation64.index facts true).getD []]

def terms65 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause65 : Clause := [(terms65.index facts).getD []]

theorem clause65_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause65).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms65 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms65,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms66 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause66 : Clause := [(terms66.index facts).getD []]

theorem clause66_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause66).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms66 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms66,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation67 : Relation := .fan (1,2,8) 7

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 0 4 1 2 5 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 7 9 1 2 4 5

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (0,2,4,8)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (0,7,8,9)

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (3,4,5,8)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (4,5,7,8)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .fan (1,4,5) 8

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .fan (3,4,5) 8

def clause77 : Clause := [(relation77.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   clause35_holds S hbox hs,
   clause36_holds S hbox hs,
   clause37_holds S hbox hs,
   clause38_holds S hbox hs,
   clause39_holds S hbox hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   clause65_holds S hbox hs,
   clause66_holds S hs,
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 13],⟨areaIndex (7,8,9),false,(122611/500000)⟩⟩, .regular ⟨.polynomial 1,[8, 51, 28],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 52, 13],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 15, 12],⟨areaIndex (4,5,7),false,(10298/15625)⟩⟩,
   .regular ⟨.polynomial 4,[4, 19, 15],⟨areaIndex (5,8,9),false,(10298/15625)⟩⟩, .regular ⟨.polynomial 5,[67, 54, 65, 60, 12],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 6,[63, 50, 61, 57, 11],⟨areaIndex (0,2,7),true,(25703/250000)⟩⟩, .regular ⟨.polynomial 7,[69, 35, 63, 50, 14],⟨areaIndex (1,2,5),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 8,[70, 34, 65, 48, 12],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 9,[66, 34, 2, 36, 7],⟨areaIndex (2,4,7),true,(21307/200000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 36, 50, 38, 14],⟨areaIndex (2,5,9),true,(1492/15625)⟩⟩, .regular ⟨.polynomial 11,[62, 37, 60, 1, 18],⟨areaIndex (4,7,9),true,(113299/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(113299/1000000)⟩, ⟨areaIndex (2,5,9),true,(1492/15625)⟩, ⟨areaIndex (2,4,7),true,(21307/200000)⟩,
   ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (1,2,5),true,(25661/250000)⟩, ⟨areaIndex (0,2,7),true,(25703/250000)⟩,
   ⟨areaIndex (0,1,9),true,(25661/250000)⟩, ⟨areaIndex (5,8,9),false,(10298/15625)⟩, ⟨areaIndex (4,5,7),false,(10298/15625)⟩,
   ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩, ⟨areaIndex (7,8,9),false,(122611/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[40, 25, 2, 27, 8],⟨areaIndex (2,4,8),true,(112961/1000000)⟩⟩, .regular ⟨.polynomial 13,[28, 1, 27, 26, 9],⟨areaIndex (4,8,9),true,(22783/200000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 34, 63, 43, 20],⟨areaIndex (2,4,9),true,(93141/1000000)⟩⟩, .regular ⟨.polynomial 15,[24, 72, 39, 67, 4, 66, 20],⟨areaIndex (2,5,7),true,(113427/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[29, 7, 41, 65, 3, 60, 13],⟨areaIndex (2,4,7),true,(60377/500000)⟩⟩, .regular ⟨.polynomial 17,[65, 2, 26, 74, 63, 0, 19],⟨areaIndex (0,7,9),true,(2993/31250)⟩⟩,
   .regular ⟨.polynomial 18,[69, 41, 0, 5, 67, 43, 16],⟨areaIndex (4,7,9),true,(29129/200000)⟩⟩, .regular ⟨.polynomial 19,[79, 38, 53, 73, 69, 57, 20],⟨areaIndex (0,1,8),true,(125473/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[74, 1, 68, 40, 73, 34, 25],⟨areaIndex (3,5,7),true,(24637/250000)⟩⟩, .regular ⟨.polynomial 21,[75, 7, 40, 70, 68, 41, 21],⟨areaIndex (0,3,8),true,(19829/200000)⟩⟩,
   .regular ⟨.polynomial 22,[79, 31, 5, 68, 73, 11, 22],⟨areaIndex (0,2,7),true,(30297/250000)⟩⟩, .regular ⟨.polynomial 23,[36, 12, 48, 37, 10, 32, 18],⟨areaIndex (2,4,7),true,(63671/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(63671/500000)⟩, ⟨areaIndex (0,2,7),true,(30297/250000)⟩, ⟨areaIndex (0,3,8),true,(19829/200000)⟩,
   ⟨areaIndex (3,5,7),true,(24637/250000)⟩, ⟨areaIndex (0,1,8),true,(125473/1000000)⟩, ⟨areaIndex (4,7,9),true,(29129/200000)⟩,
   ⟨areaIndex (0,7,9),true,(2993/31250)⟩, ⟨areaIndex (2,4,7),true,(60377/500000)⟩, ⟨areaIndex (2,5,7),true,(113427/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(93141/1000000)⟩, ⟨areaIndex (4,8,9),true,(22783/200000)⟩, ⟨areaIndex (2,4,8),true,(112961/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[53, 57, 60, 49, 64, 42, 23],⟨areaIndex (1,2,3),true,(10581/100000)⟩⟩, .regular ⟨.polynomial 25,[39, 50, 14, 38, 10, 35, 27],⟨areaIndex (7,8,9),true,(9311/100000)⟩⟩,
   .regular ⟨.polynomial 26,[83, 35, 78, 50, 82, 7, 28],⟨areaIndex (0,7,9),true,(98387/1000000)⟩⟩, .regular ⟨.polynomial 27,[7, 77, 61],⟨areaIndex (0,1,4),true,(311473/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 73, 53],⟨areaIndex (0,2,8),true,(76797/250000)⟩⟩, .regular ⟨.polynomial 29,[7, 79, 50],⟨areaIndex (0,3,4),true,(57029/200000)⟩⟩,
   .regular ⟨.polynomial 30,[83, 3, 47],⟨areaIndex (0,3,9),true,(284387/1000000)⟩⟩, .regular ⟨.polynomial 31,[73, 66, 7],⟨areaIndex (1,2,4),true,(156671/500000)⟩⟩,
   .regular ⟨.polynomial 32,[67, 64, 13],⟨areaIndex (1,4,9),true,(66329/200000)⟩⟩, .regular ⟨.polynomial 33,[12, 50, 42],⟨areaIndex (3,5,9),true,(71137/250000)⟩⟩,
   .regular ⟨.polynomial 34,[44, 43, 8],⟨areaIndex (5,8,9),true,(27911/100000)⟩⟩, .regular ⟨.polynomial 35,[5],⟨areaIndex (0,1,3),false,(142971/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(142971/200000)⟩, ⟨areaIndex (5,8,9),true,(27911/100000)⟩, ⟨areaIndex (3,5,9),true,(71137/250000)⟩,
   ⟨areaIndex (1,4,9),true,(66329/200000)⟩, ⟨areaIndex (1,2,4),true,(156671/500000)⟩, ⟨areaIndex (0,3,9),true,(284387/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(57029/200000)⟩, ⟨areaIndex (0,2,8),true,(76797/250000)⟩, ⟨areaIndex (0,1,4),true,(311473/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(98387/1000000)⟩, ⟨areaIndex (7,8,9),true,(9311/100000)⟩, ⟨areaIndex (1,2,3),true,(10581/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[97],⟨areaIndex (0,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 36,[76],⟨areaIndex (0,1,4),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 37,[52],⟨areaIndex (2,5,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 38,[59],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[62],⟨areaIndex (3,5,9),false,(601137/1000000)⟩⟩, .support 40 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [79, 0] ⟨areaIndex (1,5,9),true,(85767/500000)⟩,
   .regular ⟨.polynomial 41,[17],⟨areaIndex (1,2,5),true,(10581/100000)⟩⟩, .regular ⟨.polynomial 42,[65],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 43,[72],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[9, 82, 98, 103, 7, 8],⟨areaIndex (0,4,7),false,(627201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[8, 80, 96, 26, 108, 53],⟨areaIndex (0,2,8),false,(642157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[9, 81, 97, 27, 104, 15],⟨areaIndex (2,4,8),true,(64967/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(64967/500000)⟩, ⟨areaIndex (0,2,8),false,(642157/1000000)⟩, ⟨areaIndex (0,4,7),false,(627201/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (1,2,5),true,(10581/100000)⟩,
   ⟨areaIndex (1,5,9),true,(85767/500000)⟩, ⟨areaIndex (3,5,9),false,(601137/1000000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(153/500)⟩, ⟨areaIndex (0,1,4),false,(721/1000)⟩, ⟨areaIndex (0,3,4),false,(721/1000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[10, 82, 98, 28, 104, 5, 50],⟨areaIndex (2,5,8),false,(628509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[11, 83, 99, 29, 98, 16],⟨areaIndex (4,8,9),true,(26459/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,5,9, true⟩,[12, 84, 100, 30, 96, 8, 10],⟨areaIndex (5,8,9),false,(274977/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[58, 3, 101, 22, 20, 80, 71],⟨areaIndex (3,8,9),true,(15151/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[5, 77, 97, 29, 21, 81, 0],⟨areaIndex (3,7,9),true,(3151/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[59, 0, 26, 106, 100, 72, 18],⟨areaIndex (5,7,8),true,(28747/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[8, 67, 99, 104, 23, 74, 1],⟨areaIndex (3,8,9),true,(126277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[6, 1, 80, 39, 86, 77, 76],⟨areaIndex (3,4,7),true,(125173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[7, 2, 81, 40, 85, 22, 1],⟨areaIndex (3,7,9),true,(31837/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[8, 3, 82, 41, 42, 71, 7],⟨areaIndex (4,7,9),true,(37823/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[59, 73, 77, 79, 111, 109, 106],⟨areaIndex (0,7,8),true,(61309/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[18, 68, 2, 38, 60, 19],⟨areaIndex (4,5,7),false,(117793/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(117793/200000)⟩, ⟨areaIndex (0,7,8),true,(61309/500000)⟩, ⟨areaIndex (4,7,9),true,(37823/200000)⟩,
   ⟨areaIndex (3,7,9),true,(31837/250000)⟩, ⟨areaIndex (3,4,7),true,(125173/1000000)⟩, ⟨areaIndex (3,8,9),true,(126277/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(28747/250000)⟩, ⟨areaIndex (3,7,9),true,(3151/25000)⟩, ⟨areaIndex (3,8,9),true,(15151/125000)⟩,
   ⟨areaIndex (5,8,9),false,(274977/500000)⟩, ⟨areaIndex (4,8,9),true,(26459/200000)⟩, ⟨areaIndex (2,5,8),false,(628509/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[0, 6, 73, 75, 74, 2],⟨areaIndex (4,8,9),true,(139447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[21, 70, 3, 77, 118, 117, 52],⟨areaIndex (0,2,7),true,(514/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,5, true⟩,[22, 71, 4, 78, 90, 51],⟨areaIndex (2,5,7),true,(115841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[23, 72, 5, 79, 23],⟨areaIndex (4,5,7),false,(252511/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[24, 29, 3, 79, 36, 123, 58],⟨areaIndex (0,1,8),true,(171607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[14, 39, 74, 11, 22, 106, 105],⟨areaIndex (1,2,7),true,(63311/500000)⟩⟩,
   .regular ⟨.polynomial 0,[26, 79],⟨areaIndex (7,8,9),false,(187287/1000000)⟩⟩, .regular ⟨.polynomial 44,[2, 117, 101],⟨areaIndex (0,1,4),true,(357607/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 9, 93],⟨areaIndex (0,2,8),true,(190049/500000)⟩⟩, .regular ⟨.polynomial 46,[119, 10, 82],⟨areaIndex (0,4,7),true,(154309/500000)⟩⟩,
   .regular ⟨.polynomial 47,[4, 105, 46],⟨areaIndex (1,2,4),true,(86741/250000)⟩⟩, .regular ⟨.polynomial 48,[108, 106, 15],⟨areaIndex (1,3,4),true,(311173/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(311173/1000000)⟩, ⟨areaIndex (1,2,4),true,(86741/250000)⟩, ⟨areaIndex (0,4,7),true,(154309/500000)⟩,
   ⟨areaIndex (0,2,8),true,(190049/500000)⟩, ⟨areaIndex (0,1,4),true,(357607/1000000)⟩, ⟨areaIndex (7,8,9),false,(187287/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(63311/500000)⟩, ⟨areaIndex (0,1,8),true,(171607/1000000)⟩, ⟨areaIndex (4,5,7),false,(252511/500000)⟩,
   ⟨areaIndex (2,5,7),true,(115841/1000000)⟩, ⟨areaIndex (0,2,7),true,(514/3125)⟩, ⟨areaIndex (4,8,9),true,(139447/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 49,[9, 97, 18],⟨areaIndex (2,5,8),true,(323829/1000000)⟩⟩, .regular ⟨.polynomial 50,[52, 16, 82],⟨areaIndex (3,5,9),true,(19931/62500)⟩⟩,
   .regular ⟨.polynomial 51,[89, 87, 20],⟨areaIndex (4,5,7),true,(75247/250000)⟩⟩, .regular ⟨.polynomial 52,[137, 127, 134, 132, 37],⟨areaIndex (0,2,5),true,(101513/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[138, 125, 8, 67, 83],⟨areaIndex (0,1,9),true,(111477/1000000)⟩⟩, .regular ⟨.polynomial 53,[136, 126, 0, 129, 39],⟨areaIndex (0,5,9),true,(12987/125000)⟩⟩,
   .regular ⟨.polynomial 7,[140, 106, 2, 7, 85],⟨areaIndex (1,2,5),true,(28291/250000)⟩⟩, .regular ⟨.polynomial 8,[141, 64, 136, 119, 83],⟨areaIndex (0,2,9),true,(94349/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[137, 105, 18, 32, 33],⟨areaIndex (2,4,7),true,(133789/1000000)⟩⟩, .regular ⟨.polynomial 10,[2, 66, 121, 109, 85],⟨areaIndex (2,5,9),true,(9677/100000)⟩⟩,
   .regular ⟨.polynomial 54,[113, 0, 111, 110, 38],⟨areaIndex (2,4,9),true,(105411/1000000)⟩⟩, .regular ⟨.polynomial 55,[111, 103, 0, 105, 43],⟨areaIndex (2,3,4),true,(59679/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(59679/500000)⟩, ⟨areaIndex (2,4,9),true,(105411/1000000)⟩, ⟨areaIndex (2,5,9),true,(9677/100000)⟩,
   ⟨areaIndex (2,4,7),true,(133789/1000000)⟩, ⟨areaIndex (0,2,9),true,(94349/1000000)⟩, ⟨areaIndex (1,2,5),true,(28291/250000)⟩,
   ⟨areaIndex (0,5,9),true,(12987/125000)⟩, ⟨areaIndex (0,1,9),true,(111477/1000000)⟩, ⟨areaIndex (0,2,5),true,(101513/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(75247/250000)⟩, ⟨areaIndex (3,5,9),true,(19931/62500)⟩, ⟨areaIndex (2,5,8),true,(323829/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 12,[112, 97, 3, 99, 20],⟨areaIndex (2,4,8),true,(152437/1000000)⟩⟩, .regular ⟨.polynomial 13,[100, 27, 99, 98, 21],⟨areaIndex (4,8,9),true,(1301/8000)⟩⟩,
   .regular ⟨.polynomial 56,[114, 95, 4, 11, 46],⟨areaIndex (2,5,7),true,(118999/1000000)⟩⟩, .regular ⟨.polynomial 57,[92, 46, 9, 107, 101],⟨areaIndex (0,3,9),false,(149689/200000)⟩⟩,
   .regular ⟨.polynomial 58,[137, 97, 10, 30, 48],⟨areaIndex (0,7,9),true,(106957/1000000)⟩⟩, .regular ⟨.polynomial 59,[129, 15, 47, 118, 50],⟨areaIndex (1,3,9),true,(37263/250000)⟩⟩,
   .regular ⟨.polynomial 60,[119, 104, 8, 110, 49],⟨areaIndex (2,4,9),true,(122337/1000000)⟩⟩, .regular ⟨.polynomial 61,[111, 25, 0, 128, 120, 126, 46],⟨areaIndex (1,7,9),true,(12991/125000)⟩⟩,
   .regular ⟨.polynomial 20,[146, 34, 140, 112, 145, 106, 97],⟨areaIndex (3,5,7),true,(103141/1000000)⟩⟩, .regular ⟨.polynomial 21,[147, 7, 112, 142, 140, 113, 53],⟨areaIndex (0,3,8),true,(112197/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[156, 109, 23, 141, 26, 21, 101],⟨areaIndex (1,5,8),true,(44443/250000)⟩⟩, .regular ⟨.polynomial 23,[108, 13, 120, 109, 10, 104, 44],⟨areaIndex (2,4,7),true,(159501/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(159501/1000000)⟩, ⟨areaIndex (1,5,8),true,(44443/250000)⟩, ⟨areaIndex (0,3,8),true,(112197/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(103141/1000000)⟩, ⟨areaIndex (1,7,9),true,(12991/125000)⟩, ⟨areaIndex (2,4,9),true,(122337/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(37263/250000)⟩, ⟨areaIndex (0,7,9),true,(106957/1000000)⟩, ⟨areaIndex (0,3,9),false,(149689/200000)⟩,
   ⟨areaIndex (2,5,7),true,(118999/1000000)⟩, ⟨areaIndex (4,8,9),true,(1301/8000)⟩, ⟨areaIndex (2,4,8),true,(152437/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 63,[5, 37, 145, 121, 16, 109, 103],⟨areaIndex (7,8,9),true,(5009/50000)⟩⟩, .regular ⟨.polynomial 24,[126, 130, 7, 122, 137, 115, 30],⟨areaIndex (1,2,3),true,(83187/500000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 148, 119],⟨areaIndex (0,3,4),true,(298197/1000000)⟩⟩, .regular ⟨.polynomial 30,[152, 10, 42],⟨areaIndex (0,3,9),true,(65461/200000)⟩⟩,
   .regular ⟨.polynomial 31,[34, 135, 4],⟨areaIndex (1,2,4),true,(379123/1000000)⟩⟩, .regular ⟨.polynomial 64,[135, 6, 116],⟨areaIndex (1,4,5),true,(90943/250000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 45, 111],⟨areaIndex (3,5,9),true,(323489/1000000)⟩⟩, .regular ⟨.polynomial 34,[49, 112, 6],⟨areaIndex (5,8,9),true,(38521/125000)⟩⟩,
   .regular ⟨.polynomial 36,[32],⟨areaIndex (0,1,4),false,(688827/1000000)⟩⟩, .regular ⟨.polynomial 36,[37],⟨areaIndex (1,3,4),false,(642393/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[15],⟨areaIndex (2,4,5),false,(877663/1000000)⟩⟩, .regular ⟨.polynomial 39,[4],⟨areaIndex (3,4,5),false,(69581/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(69581/125000)⟩, ⟨areaIndex (2,4,5),false,(877663/1000000)⟩, ⟨areaIndex (1,3,4),false,(642393/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(688827/1000000)⟩, ⟨areaIndex (5,8,9),true,(38521/125000)⟩, ⟨areaIndex (3,5,9),true,(323489/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(90943/250000)⟩, ⟨areaIndex (1,2,4),true,(379123/1000000)⟩, ⟨areaIndex (0,3,9),true,(65461/200000)⟩,
   ⟨areaIndex (0,3,4),true,(298197/1000000)⟩, ⟨areaIndex (1,2,3),true,(83187/500000)⟩, ⟨areaIndex (7,8,9),true,(5009/50000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 41,[10],⟨areaIndex (1,2,5),true,(83187/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[4, 143, 159, 44, 171, 116],⟨areaIndex (0,2,8),false,(315487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[5, 144, 160, 45, 118, 113],⟨areaIndex (1,8,9),false,(731393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[6, 145, 161, 46, 35, 2, 4],⟨areaIndex (2,5,8),false,(120901/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[119, 27, 162, 43, 12, 141, 132],⟨areaIndex (3,8,9),true,(66757/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[3, 138, 54, 51, 14, 29, 134],⟨areaIndex (3,4,7),true,(64183/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 139, 55, 52, 14, 143, 1],⟨areaIndex (3,7,9),true,(27619/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[27, 0, 26, 168, 162, 134, 11],⟨areaIndex (5,7,8),true,(14967/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[10, 2, 151, 153, 156, 145, 25],⟨areaIndex (2,7,9),true,(97247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[6, 20, 25, 150, 176, 164, 39],⟨areaIndex (0,5,7),true,(18877/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[6, 2, 143, 31, 27, 132, 32],⟨areaIndex (4,7,9),true,(43643/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[11, 134, 138, 140, 172, 49, 1],⟨areaIndex (0,7,8),true,(25851/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(25851/200000)⟩, ⟨areaIndex (4,7,9),true,(43643/200000)⟩, ⟨areaIndex (0,5,7),true,(18877/200000)⟩,
   ⟨areaIndex (2,7,9),true,(97247/1000000)⟩, ⟨areaIndex (5,7,8),true,(14967/125000)⟩, ⟨areaIndex (3,7,9),true,(27619/200000)⟩,
   ⟨areaIndex (3,4,7),true,(64183/500000)⟩, ⟨areaIndex (3,8,9),true,(66757/500000)⟩, ⟨areaIndex (2,5,8),false,(120901/200000)⟩,
   ⟨areaIndex (1,8,9),false,(731393/1000000)⟩, ⟨areaIndex (0,2,8),false,(315487/500000)⟩, ⟨areaIndex (1,2,5),true,(83187/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[56, 4, 133, 135, 140, 17, 5],⟨areaIndex (3,8,9),true,(35937/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[57, 5, 134, 136, 135, 2],⟨areaIndex (4,8,9),true,(10499/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[82, 131, 3, 47, 179, 46, 42],⟨areaIndex (0,2,7),true,(167183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[83, 132, 4, 48, 22, 14, 163],⟨areaIndex (1,2,7),true,(73573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[84, 133, 5, 49, 84],⟨areaIndex (4,5,7),false,(237961/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[85, 21, 3, 140, 57, 184, 48],⟨areaIndex (0,1,8),true,(198777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[86, 22, 4, 141, 86],⟨areaIndex (5,8,9),false,(526153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,3,4, false⟩,[0, 30, 136, 11, 149, 148, 147],⟨areaIndex (3,4,7),true,(64207/500000)⟩⟩,
   .regular ⟨.polynomial 66,[141, 31],⟨areaIndex (0,4,9),true,(70003/100000)⟩⟩, .regular ⟨.polynomial 0,[142, 32],⟨areaIndex (4,5,9),true,(70003/100000)⟩⟩,
   .regular ⟨.polynomial 44,[4, 180, 164],⟨areaIndex (0,1,4),true,(384777/1000000)⟩⟩, .regular ⟨.polynomial 45,[8, 11, 156],⟨areaIndex (0,2,8),true,(194719/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(194719/500000)⟩, ⟨areaIndex (0,1,4),true,(384777/1000000)⟩, ⟨areaIndex (4,5,9),true,(70003/100000)⟩,
   ⟨areaIndex (0,4,9),true,(70003/100000)⟩, ⟨areaIndex (3,4,7),true,(64207/500000)⟩, ⟨areaIndex (5,8,9),false,(526153/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(198777/1000000)⟩, ⟨areaIndex (4,5,7),false,(237961/500000)⟩, ⟨areaIndex (1,2,7),true,(73573/500000)⟩,
   ⟨areaIndex (0,2,7),true,(167183/1000000)⟩, ⟨areaIndex (4,8,9),true,(10499/62500)⟩, ⟨areaIndex (3,8,9),true,(35937/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 46,[182, 12, 145],⟨areaIndex (0,4,7),true,(63051/200000)⟩⟩, .regular ⟨.polynomial 47,[9, 168, 37],⟨areaIndex (1,2,4),true,(399647/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[10, 167, 159],⟨areaIndex (1,2,8),true,(166573/500000)⟩⟩, .regular ⟨.polynomial 48,[172, 170, 7],⟨areaIndex (1,3,4),true,(157207/500000)⟩⟩,
   .regular ⟨.polynomial 49,[49, 161, 20],⟨areaIndex (2,5,8),true,(66347/200000)⟩⟩, .regular ⟨.polynomial 51,[152, 150, 21],⟨areaIndex (4,5,7),true,(38217/125000)⟩⟩,
   .regular ⟨.polynomial 52,[200, 190, 197, 195, 33],⟨areaIndex (0,2,5),true,(53127/500000)⟩⟩, .regular ⟨.polynomial 5,[201, 10, 8, 59, 146],⟨areaIndex (0,1,9),true,(28757/250000)⟩⟩,
   .regular ⟨.polynomial 53,[199, 11, 0, 192, 35],⟨areaIndex (0,5,9),true,(55021/500000)⟩⟩, .regular ⟨.polynomial 8,[203, 50, 198, 181, 145],⟨areaIndex (0,2,9),true,(97849/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[33, 171, 182, 172, 103],⟨areaIndex (1,2,3),true,(35397/200000)⟩⟩, .regular ⟨.polynomial 10,[34, 52, 183, 171, 147],⟨areaIndex (2,5,9),true,(54709/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(54709/500000)⟩, ⟨areaIndex (1,2,3),true,(35397/200000)⟩, ⟨areaIndex (0,2,9),true,(97849/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(55021/500000)⟩, ⟨areaIndex (0,1,9),true,(28757/250000)⟩, ⟨areaIndex (0,2,5),true,(53127/500000)⟩,
   ⟨areaIndex (4,5,7),true,(38217/125000)⟩, ⟨areaIndex (2,5,8),true,(66347/200000)⟩, ⟨areaIndex (1,3,4),true,(157207/500000)⟩,
   ⟨areaIndex (1,2,8),true,(166573/500000)⟩, ⟨areaIndex (1,2,4),true,(399647/1000000)⟩, ⟨areaIndex (0,4,7),true,(63051/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 55,[172, 164, 53, 166, 104],⟨areaIndex (2,3,4),true,(62679/500000)⟩⟩, .regular ⟨.polynomial 12,[173, 158, 49, 160, 20],⟨areaIndex (2,4,8),true,(83391/500000)⟩⟩,
   .regular ⟨.polynomial 13,[161, 27, 16, 159, 21],⟨areaIndex (4,8,9),true,(89717/500000)⟩⟩, .regular ⟨.polynomial 56,[175, 156, 3, 9, 107],⟨areaIndex (2,5,7),true,(24899/200000)⟩⟩,
   .regular ⟨.polynomial 57,[153, 107, 7, 168, 18],⟨areaIndex (0,3,9),false,(370591/500000)⟩⟩, .regular ⟨.polynomial 58,[20, 158, 8, 30, 109],⟨areaIndex (0,7,9),true,(56607/500000)⟩⟩,
   .regular ⟨.polynomial 60,[179, 20, 6, 170, 109],⟨areaIndex (2,4,9),true,(125227/1000000)⟩⟩, .regular ⟨.polynomial 69,[42, 201, 14, 20, 16, 203, 158],⟨areaIndex (1,5,8),true,(98743/500000)⟩⟩,
   .regular ⟨.polynomial 20,[206, 33, 34, 172, 205, 22, 157],⟨areaIndex (3,5,7),true,(106999/1000000)⟩⟩, .regular ⟨.polynomial 21,[207, 6, 172, 24, 200, 173, 113],⟨areaIndex (0,3,8),true,(7181/62500)⟩⟩,
   .regular ⟨.polynomial 23,[167, 10, 179, 24, 8, 163, 27],⟨areaIndex (2,4,7),true,(172553/1000000)⟩⟩, .regular ⟨.polynomial 25,[25, 180, 11, 168, 4, 39, 48],⟨areaIndex (7,8,9),true,(20571/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(20571/200000)⟩, ⟨areaIndex (2,4,7),true,(172553/1000000)⟩, ⟨areaIndex (0,3,8),true,(7181/62500)⟩,
   ⟨areaIndex (3,5,7),true,(106999/1000000)⟩, ⟨areaIndex (1,5,8),true,(98743/500000)⟩, ⟨areaIndex (2,4,9),true,(125227/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(56607/500000)⟩, ⟨areaIndex (0,3,9),false,(370591/500000)⟩, ⟨areaIndex (2,5,7),true,(24899/200000)⟩,
   ⟨areaIndex (4,8,9),true,(89717/500000)⟩, ⟨areaIndex (2,4,8),true,(83391/500000)⟩, ⟨areaIndex (2,3,4),true,(62679/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 70,[22, 165, 54, 39, 47, 37, 49],⟨areaIndex (1,7,9),true,(6201/50000)⟩⟩, .regular ⟨.polynomial 71,[164, 207, 11],⟨areaIndex (0,2,8),false,(124359/200000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 208, 179],⟨areaIndex (0,3,4),true,(9403/31250)⟩⟩, .regular ⟨.polynomial 30,[212, 9, 44],⟨areaIndex (0,3,9),true,(344309/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[36, 195, 5],⟨areaIndex (1,2,4),true,(412699/1000000)⟩⟩, .regular ⟨.polynomial 64,[195, 9, 176],⟨areaIndex (1,4,5),true,(191743/500000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 47, 171],⟨areaIndex (3,5,9),true,(169047/500000)⟩⟩, .regular ⟨.polynomial 34,[47, 172, 7],⟨areaIndex (5,8,9),true,(315591/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[28],⟨areaIndex (0,1,4),false,(342793/500000)⟩⟩, .regular ⟨.polynomial 36,[34],⟨areaIndex (1,3,4),false,(615223/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[36],⟨areaIndex (2,5,9),false,(29997/100000)⟩⟩, .regular ⟨.polynomial 39,[4],⟨areaIndex (3,4,5),false,(542043/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(542043/1000000)⟩, ⟨areaIndex (2,5,9),false,(29997/100000)⟩, ⟨areaIndex (1,3,4),false,(615223/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(342793/500000)⟩, ⟨areaIndex (5,8,9),true,(315591/1000000)⟩, ⟨areaIndex (3,5,9),true,(169047/500000)⟩,
   ⟨areaIndex (1,4,5),true,(191743/500000)⟩, ⟨areaIndex (1,2,4),true,(412699/1000000)⟩, ⟨areaIndex (0,3,9),true,(344309/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(9403/31250)⟩, ⟨areaIndex (0,2,8),false,(124359/200000)⟩, ⟨areaIndex (1,7,9),true,(6201/50000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 41,[25],⟨areaIndex (1,2,5),true,(35397/200000)⟩⟩, .regular ⟨.polynomial 43,[24],⟨areaIndex (2,4,5),false,(437321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[5, 204, 220, 44, 178, 173],⟨areaIndex (1,8,9),false,(730807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[178, 25, 221, 39, 32, 1],⟨areaIndex (2,5,8),false,(298401/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[14, 197, 52, 49, 13, 27, 193],⟨areaIndex (3,4,7),true,(6541/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[15, 198, 53, 50, 13, 202, 52],⟨areaIndex (3,7,9),true,(18029/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[25, 0, 24, 227, 221, 193, 10],⟨areaIndex (5,7,8),true,(120929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[9, 2, 210, 212, 215, 204, 24],⟨areaIndex (2,7,9),true,(97871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[5, 20, 19, 209, 235, 223, 35],⟨areaIndex (0,5,7),true,(1487/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[5, 2, 202, 29, 26, 47, 30],⟨areaIndex (4,7,9),true,(113053/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[10, 193, 197, 199, 231, 45, 1],⟨areaIndex (0,7,8),true,(8219/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[54, 4, 192, 194, 199, 16, 5],⟨areaIndex (3,8,9),true,(30181/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(30181/200000)⟩, ⟨areaIndex (0,7,8),true,(8219/62500)⟩, ⟨areaIndex (4,7,9),true,(113053/500000)⟩,
   ⟨areaIndex (0,5,7),true,(1487/15625)⟩, ⟨areaIndex (2,7,9),true,(97871/1000000)⟩, ⟨areaIndex (5,7,8),true,(120929/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(18029/125000)⟩, ⟨areaIndex (3,4,7),true,(6541/50000)⟩, ⟨areaIndex (2,5,8),false,(298401/500000)⟩,
   ⟨areaIndex (1,8,9),false,(730807/1000000)⟩, ⟨areaIndex (2,4,5),false,(437321/500000)⟩, ⟨areaIndex (1,2,5),true,(35397/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[55, 5, 193, 195, 50, 2],⟨areaIndex (4,8,9),true,(11311/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[141, 190, 3, 43, 238, 42, 39],⟨areaIndex (0,2,7),true,(85349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[142, 191, 4, 44, 21, 13, 222],⟨areaIndex (1,2,7),true,(154897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[143, 192, 5, 45, 143],⟨areaIndex (4,5,7),false,(468031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[144, 20, 3, 199, 53, 243, 44],⟨areaIndex (0,1,8),true,(106293/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[145, 21, 4, 200, 145],⟨areaIndex (5,8,9),false,(513161/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[199, 30],⟨areaIndex (0,4,9),true,(140541/200000)⟩⟩, .regular ⟨.polynomial 0,[200, 31],⟨areaIndex (4,5,9),true,(140541/200000)⟩⟩,
   .regular ⟨.polynomial 44,[3, 238, 222],⟨areaIndex (0,1,4),true,(199293/500000)⟩⟩, .regular ⟨.polynomial 45,[7, 10, 214],⟨areaIndex (0,2,8),true,(197601/500000)⟩⟩,
   .regular ⟨.polynomial 46,[240, 11, 203],⟨areaIndex (0,4,7),true,(4961/15625)⟩⟩, .regular ⟨.polynomial 47,[8, 226, 36],⟨areaIndex (1,2,4),true,(8409/20000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(8409/20000)⟩, ⟨areaIndex (0,4,7),true,(4961/15625)⟩, ⟨areaIndex (0,2,8),true,(197601/500000)⟩,
   ⟨areaIndex (0,1,4),true,(199293/500000)⟩, ⟨areaIndex (4,5,9),true,(140541/200000)⟩, ⟨areaIndex (0,4,9),true,(140541/200000)⟩,
   ⟨areaIndex (5,8,9),false,(513161/1000000)⟩, ⟨areaIndex (0,1,8),true,(106293/500000)⟩, ⟨areaIndex (4,5,7),false,(468031/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(154897/1000000)⟩, ⟨areaIndex (0,2,7),true,(85349/500000)⟩, ⟨areaIndex (4,8,9),true,(11311/62500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 67,[9, 225, 217],⟨areaIndex (1,2,8),true,(340897/1000000)⟩⟩, .regular ⟨.polynomial 48,[230, 228, 20],⟨areaIndex (1,3,4),true,(15841/50000)⟩⟩,
   .regular ⟨.polynomial 49,[46, 219, 19],⟨areaIndex (2,5,8),true,(42303/125000)⟩⟩, .regular ⟨.polynomial 51,[210, 208, 20],⟨areaIndex (4,5,7),true,(306929/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[258, 248, 255, 253, 31],⟨areaIndex (0,2,5),true,(26689/250000)⟩⟩, .regular ⟨.polynomial 5,[259, 10, 8, 55, 204],⟨areaIndex (0,1,9),true,(11837/100000)⟩⟩,
   .regular ⟨.polynomial 53,[257, 11, 0, 250, 33],⟨areaIndex (0,5,9),true,(111379/1000000)⟩⟩, .regular ⟨.polynomial 8,[261, 48, 256, 239, 203],⟨areaIndex (0,2,9),true,(19639/200000)⟩⟩,
   .regular ⟨.polynomial 68,[31, 229, 240, 230, 33],⟨areaIndex (1,2,3),true,(22979/125000)⟩⟩, .regular ⟨.polynomial 10,[32, 50, 241, 229, 205],⟨areaIndex (2,5,9),true,(447/4000)⟩⟩,
   .regular ⟨.polynomial 72,[254, 21, 252, 14, 207],⟨areaIndex (4,5,8),true,(46687/500000)⟩⟩, .regular ⟨.polynomial 55,[231, 223, 52, 225, 163],⟨areaIndex (2,3,4),true,(63191/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(63191/500000)⟩, ⟨areaIndex (4,5,8),true,(46687/500000)⟩, ⟨areaIndex (2,5,9),true,(447/4000)⟩,
   ⟨areaIndex (1,2,3),true,(22979/125000)⟩, ⟨areaIndex (0,2,9),true,(19639/200000)⟩, ⟨areaIndex (0,5,9),true,(111379/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(11837/100000)⟩, ⟨areaIndex (0,2,5),true,(26689/250000)⟩, ⟨areaIndex (4,5,7),true,(306929/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(42303/125000)⟩, ⟨areaIndex (1,3,4),true,(15841/50000)⟩, ⟨areaIndex (1,2,8),true,(340897/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 12,[232, 217, 49, 1, 20],⟨areaIndex (2,4,8),true,(86163/500000)⟩⟩, .regular ⟨.polynomial 13,[2, 27, 17, 218, 21],⟨areaIndex (4,8,9),true,(184739/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[234, 215, 4, 10, 166],⟨areaIndex (2,5,7),true,(12557/100000)⟩⟩, .regular ⟨.polynomial 57,[212, 166, 8, 227, 19],⟨areaIndex (0,3,9),false,(738183/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[21, 217, 9, 30, 168],⟨areaIndex (0,7,9),true,(57509/500000)⟩⟩, .regular ⟨.polynomial 60,[238, 21, 7, 229, 168],⟨areaIndex (2,4,9),true,(126001/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[41, 260, 15, 21, 17, 262, 217],⟨areaIndex (1,5,8),true,(207643/1000000)⟩⟩, .regular ⟨.polynomial 20,[265, 33, 34, 231, 264, 23, 216],⟨areaIndex (3,5,7),true,(108199/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[266, 6, 231, 25, 259, 232, 172],⟨areaIndex (0,3,8),true,(115839/1000000)⟩⟩, .regular ⟨.polynomial 23,[226, 11, 238, 25, 8, 222, 27],⟨areaIndex (2,4,7),true,(178833/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[26, 239, 12, 227, 4, 39, 44],⟨areaIndex (7,8,9),true,(104021/1000000)⟩⟩, .regular ⟨.polynomial 70,[23, 224, 53, 39, 46, 37, 45],⟨areaIndex (1,7,9),true,(13337/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(13337/100000)⟩, ⟨areaIndex (7,8,9),true,(104021/1000000)⟩, ⟨areaIndex (2,4,7),true,(178833/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(115839/1000000)⟩, ⟨areaIndex (3,5,7),true,(108199/1000000)⟩, ⟨areaIndex (1,5,8),true,(207643/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(126001/1000000)⟩, ⟨areaIndex (0,7,9),true,(57509/500000)⟩, ⟨areaIndex (0,3,9),false,(738183/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(12557/100000)⟩, ⟨areaIndex (4,8,9),true,(184739/1000000)⟩, ⟨areaIndex (2,4,8),true,(86163/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 71,[223, 266, 11],⟨areaIndex (0,2,8),false,(616251/1000000)⟩⟩, .regular ⟨.polynomial 29,[4, 267, 238],⟨areaIndex (0,3,4),true,(301839/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[271, 9, 44],⟨areaIndex (0,3,9),true,(1409/4000)⟩⟩, .regular ⟨.polynomial 73,[40, 10, 4],⟨areaIndex (0,8,9),true,(350543/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[37, 255, 6],⟨areaIndex (1,2,4),true,(42673/100000)⟩⟩, .regular ⟨.polynomial 74,[242, 240, 18],⟨areaIndex (3,4,5),true,(139687/500000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 48, 231],⟨areaIndex (3,5,9),true,(345431/1000000)⟩⟩, .regular ⟨.polynomial 75,[20, 236, 48],⟨areaIndex (4,5,7),true,(307303/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[49, 233, 9],⟨areaIndex (5,8,9),true,(6359/20000)⟩⟩, .regular ⟨.polynomial 36,[31],⟨areaIndex (0,1,4),false,(34159/50000)⟩⟩,
   .regular ⟨.polynomial 36,[37],⟨areaIndex (1,3,4),false,(300707/500000)⟩⟩, .regular ⟨.polynomial 37,[39],⟨areaIndex (2,5,9),false,(59459/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(59459/200000)⟩, ⟨areaIndex (1,3,4),false,(300707/500000)⟩, ⟨areaIndex (0,1,4),false,(34159/50000)⟩,
   ⟨areaIndex (5,8,9),true,(6359/20000)⟩, ⟨areaIndex (4,5,7),true,(307303/1000000)⟩, ⟨areaIndex (3,5,9),true,(345431/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(139687/500000)⟩, ⟨areaIndex (1,2,4),true,(42673/100000)⟩, ⟨areaIndex (0,8,9),true,(350543/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(1409/4000)⟩, ⟨areaIndex (0,3,4),true,(301839/1000000)⟩, ⟨areaIndex (0,2,8),false,(616251/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 39,[6],⟨areaIndex (3,5,9),false,(600763/1000000)⟩⟩, .regular ⟨.polynomial 39,[6],⟨areaIndex (3,4,5),false,(267353/500000)⟩⟩,
   .regular ⟨.polynomial 41,[29],⟨areaIndex (1,2,5),true,(22979/125000)⟩⟩, .regular ⟨.polynomial 43,[27],⟨areaIndex (2,4,5),false,(436809/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[6, 266, 282, 47, 240, 235],⟨areaIndex (1,8,9),false,(11412/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[240, 28, 283, 43, 36, 1],⟨areaIndex (2,5,8),false,(29491/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[17, 259, 55, 52, 16, 30, 255],⟨areaIndex (3,4,7),true,(131639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[18, 260, 56, 53, 16, 264, 55],⟨areaIndex (3,7,9),true,(148163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[28, 0, 27, 289, 283, 255, 11],⟨areaIndex (5,7,8),true,(6067/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,4,5, false⟩,[242, 31, 17, 287, 289, 49],⟨areaIndex (4,5,8),true,(23443/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 3, 273, 275, 278, 267, 28],⟨areaIndex (2,7,9),true,(98103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[6, 24, 23, 272, 298, 286, 40],⟨areaIndex (0,5,7),true,(4767/50000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(4767/50000)⟩, ⟨areaIndex (2,7,9),true,(98103/1000000)⟩, ⟨areaIndex (4,5,8),true,(23443/250000)⟩,
   ⟨areaIndex (5,7,8),true,(6067/50000)⟩, ⟨areaIndex (3,7,9),true,(148163/1000000)⟩, ⟨areaIndex (3,4,7),true,(131639/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(29491/50000)⟩, ⟨areaIndex (1,8,9),false,(11412/15625)⟩, ⟨areaIndex (2,4,5),false,(436809/500000)⟩,
   ⟨areaIndex (1,2,5),true,(22979/125000)⟩, ⟨areaIndex (3,4,5),false,(267353/500000)⟩, ⟨areaIndex (3,5,9),false,(600763/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[6, 3, 265, 33, 30, 52, 34],⟨areaIndex (4,7,9),true,(229437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[11, 3, 260, 262, 294, 50, 1],⟨areaIndex (0,7,8),true,(66227/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[58, 5, 255, 4, 262, 19, 6],⟨areaIndex (3,8,9),true,(154211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[59, 6, 256, 5, 55, 2],⟨areaIndex (4,8,9),true,(185599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[204, 253, 3, 20, 301, 47, 44],⟨areaIndex (0,2,7),true,(42771/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[205, 254, 4, 21, 24, 14, 285],⟨areaIndex (1,2,7),true,(79453/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,5, true⟩,[206, 255, 5, 22, 274, 44],⟨areaIndex (2,5,7),true,(125623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[207, 256, 6, 23, 207],⟨areaIndex (4,5,7),false,(4647/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[208, 23, 4, 10, 59, 307, 50],⟨areaIndex (0,1,8),true,(109729/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[209, 24, 5, 11, 209],⟨areaIndex (5,8,9),false,(253883/500000)⟩⟩,
   .regular ⟨.polynomial 66,[263, 35],⟨areaIndex (0,4,9),true,(703871/1000000)⟩⟩, .regular ⟨.polynomial 0,[264, 36],⟨areaIndex (4,5,9),true,(703871/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(703871/1000000)⟩, ⟨areaIndex (0,4,9),true,(703871/1000000)⟩, ⟨areaIndex (5,8,9),false,(253883/500000)⟩,
   ⟨areaIndex (0,1,8),true,(109729/500000)⟩, ⟨areaIndex (4,5,7),false,(4647/10000)⟩, ⟨areaIndex (2,5,7),true,(125623/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(79453/500000)⟩, ⟨areaIndex (0,2,7),true,(42771/250000)⟩, ⟨areaIndex (4,8,9),true,(185599/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(154211/1000000)⟩, ⟨areaIndex (0,7,8),true,(66227/500000)⟩, ⟨areaIndex (4,7,9),true,(229437/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 44,[3, 302, 286],⟨areaIndex (0,1,4),true,(202729/500000)⟩⟩, .regular ⟨.polynomial 45,[8, 11, 278],⟨areaIndex (0,2,8),true,(198269/500000)⟩⟩,
   .regular ⟨.polynomial 46,[304, 12, 267],⟨areaIndex (0,4,7),true,(159227/500000)⟩⟩, .regular ⟨.polynomial 47,[9, 290, 41],⟨areaIndex (1,2,4),true,(430739/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[10, 289, 281],⟨areaIndex (1,2,8),true,(172453/500000)⟩⟩, .regular ⟨.polynomial 48,[294, 292, 22],⟨areaIndex (1,3,4),true,(317639/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[292, 47, 20],⟨areaIndex (1,4,5),true,(78883/200000)⟩⟩, .regular ⟨.polynomial 49,[12, 284, 22],⟨areaIndex (2,5,8),true,(339963/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[281, 279, 22],⟨areaIndex (3,4,5),true,(69943/250000)⟩⟩, .regular ⟨.polynomial 51,[23, 274, 24],⟨areaIndex (4,5,7),true,(19257/62500)⟩⟩,
   .regular ⟨.polynomial 52,[324, 314, 321, 319, 36],⟨areaIndex (0,2,5),true,(26783/250000)⟩⟩, .regular ⟨.polynomial 5,[325, 12, 10, 63, 270],⟨areaIndex (0,1,9),true,(23883/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(23883/200000)⟩, ⟨areaIndex (0,2,5),true,(26783/250000)⟩, ⟨areaIndex (4,5,7),true,(19257/62500)⟩,
   ⟨areaIndex (3,4,5),true,(69943/250000)⟩, ⟨areaIndex (2,5,8),true,(339963/1000000)⟩, ⟨areaIndex (1,4,5),true,(78883/200000)⟩,
   ⟨areaIndex (1,3,4),true,(317639/1000000)⟩, ⟨areaIndex (1,2,8),true,(172453/500000)⟩, ⟨areaIndex (1,2,4),true,(430739/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(159227/500000)⟩, ⟨areaIndex (0,2,8),true,(198269/500000)⟩, ⟨areaIndex (0,1,4),true,(202729/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 53,[323, 13, 0, 316, 38],⟨areaIndex (0,5,9),true,(14009/125000)⟩⟩, .regular ⟨.polynomial 8,[327, 55, 322, 305, 269],⟨areaIndex (0,2,9),true,(6143/62500)⟩⟩,
   .regular ⟨.polynomial 68,[35, 295, 306, 296, 38],⟨areaIndex (1,2,3),true,(46907/250000)⟩⟩, .regular ⟨.polynomial 10,[36, 57, 307, 295, 271],⟨areaIndex (2,5,9),true,(113039/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[320, 24, 318, 16, 273],⟨areaIndex (4,5,8),true,(46993/500000)⟩⟩, .regular ⟨.polynomial 55,[297, 289, 59, 8, 229],⟨areaIndex (2,3,4),true,(6339/50000)⟩⟩,
   .regular ⟨.polynomial 12,[298, 283, 56, 1, 22],⟨areaIndex (2,4,8),true,(87529/500000)⟩⟩, .regular ⟨.polynomial 13,[2, 30, 19, 284, 23],⟨areaIndex (4,8,9),true,(46817/250000)⟩⟩,
   .regular ⟨.polynomial 56,[300, 281, 4, 10, 232],⟨areaIndex (2,5,7),true,(126243/1000000)⟩⟩, .regular ⟨.polynomial 57,[278, 44, 8, 293, 21],⟨areaIndex (0,3,9),false,(736401/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[23, 283, 9, 33, 234],⟨areaIndex (0,7,9),true,(115829/1000000)⟩⟩, .regular ⟨.polynomial 60,[304, 23, 7, 295, 46],⟨areaIndex (2,4,9),true,(6323/50000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(6323/50000)⟩, ⟨areaIndex (0,7,9),true,(115829/1000000)⟩, ⟨areaIndex (0,3,9),false,(736401/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(126243/1000000)⟩, ⟨areaIndex (4,8,9),true,(46817/250000)⟩, ⟨areaIndex (2,4,8),true,(87529/500000)⟩,
   ⟨areaIndex (2,3,4),true,(6339/50000)⟩, ⟨areaIndex (4,5,8),true,(46993/500000)⟩, ⟨areaIndex (2,5,9),true,(113039/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(46907/250000)⟩, ⟨areaIndex (0,2,9),true,(6143/62500)⟩, ⟨areaIndex (0,5,9),true,(14009/125000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 69,[45, 326, 16, 23, 19, 328, 283],⟨areaIndex (1,5,8),true,(42427/200000)⟩⟩, .regular ⟨.polynomial 20,[331, 36, 37, 297, 330, 25, 282],⟨areaIndex (3,5,7),true,(27173/250000)⟩⟩,
   .regular ⟨.polynomial 21,[332, 6, 297, 27, 325, 298, 238],⟨areaIndex (0,3,8),true,(4651/40000)⟩⟩, .regular ⟨.polynomial 23,[292, 11, 304, 27, 8, 288, 29],⟨areaIndex (2,4,7),true,(45421/250000)⟩⟩,
   .regular ⟨.polynomial 25,[28, 305, 12, 293, 4, 43, 48],⟨areaIndex (7,8,9),true,(104527/1000000)⟩⟩, .regular ⟨.polynomial 70,[25, 290, 22, 42, 50, 40, 49],⟨areaIndex (1,7,9),true,(17303/125000)⟩⟩,
   .regular ⟨.polynomial 71,[289, 332, 11],⟨areaIndex (0,2,8),false,(613519/1000000)⟩⟩, .regular ⟨.polynomial 29,[4, 333, 304],⟨areaIndex (0,3,4),true,(12091/40000)⟩⟩,
   .regular ⟨.polynomial 30,[337, 9, 48],⟨areaIndex (0,3,9),true,(5578/15625)⟩⟩, .regular ⟨.polynomial 73,[43, 10, 4],⟨areaIndex (0,8,9),true,(35281/100000)⟩⟩,
   .regular ⟨.polynomial 31,[40, 321, 6],⟨areaIndex (1,2,4),true,(43359/100000)⟩⟩, .regular ⟨.polynomial 74,[308, 306, 18],⟨areaIndex (3,4,5),true,(139993/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(139993/500000)⟩, ⟨areaIndex (1,2,4),true,(43359/100000)⟩, ⟨areaIndex (0,8,9),true,(35281/100000)⟩,
   ⟨areaIndex (0,3,9),true,(5578/15625)⟩, ⟨areaIndex (0,3,4),true,(12091/40000)⟩, ⟨areaIndex (0,2,8),false,(613519/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(17303/125000)⟩, ⟨areaIndex (7,8,9),true,(104527/1000000)⟩, ⟨areaIndex (2,4,7),true,(45421/250000)⟩,
   ⟨areaIndex (0,3,8),true,(4651/40000)⟩, ⟨areaIndex (3,5,7),true,(27173/250000)⟩, ⟨areaIndex (1,5,8),true,(42427/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 33,[10, 52, 297],⟨areaIndex (3,5,9),true,(69971/200000)⟩⟩, .regular ⟨.polynomial 75,[20, 302, 52],⟨areaIndex (4,5,7),true,(154163/500000)⟩⟩,
   .regular ⟨.polynomial 34,[53, 299, 9],⟨areaIndex (5,8,9),true,(318867/1000000)⟩⟩, .regular ⟨.polynomial 36,[33],⟨areaIndex (0,1,4),false,(682361/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[39],⟨areaIndex (1,3,4),false,(297271/500000)⟩⟩, .regular ⟨.polynomial 37,[41],⟨areaIndex (2,5,9),false,(296129/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[6],⟨areaIndex (3,5,9),false,(600151/1000000)⟩⟩, .regular ⟨.polynomial 39,[6],⟨areaIndex (3,4,5),false,(265141/500000)⟩⟩,
   .regular ⟨.polynomial 41,[29],⟨areaIndex (1,2,5),true,(46907/250000)⟩⟩, .regular ⟨.polynomial 43,[27],⟨areaIndex (2,4,5),false,(43661/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[6, 332, 348, 49, 306, 301],⟨areaIndex (1,8,9),false,(365109/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[306, 28, 349, 45, 36, 1],⟨areaIndex (2,5,8),false,(58643/100000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(58643/100000)⟩, ⟨areaIndex (1,8,9),false,(365109/500000)⟩, ⟨areaIndex (2,4,5),false,(43661/50000)⟩,
   ⟨areaIndex (1,2,5),true,(46907/250000)⟩, ⟨areaIndex (3,4,5),false,(265141/500000)⟩, ⟨areaIndex (3,5,9),false,(600151/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(296129/1000000)⟩, ⟨areaIndex (1,3,4),false,(297271/500000)⟩, ⟨areaIndex (0,1,4),false,(682361/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(318867/1000000)⟩, ⟨areaIndex (4,5,7),true,(154163/500000)⟩, ⟨areaIndex (3,5,9),true,(69971/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[17, 325, 58, 55, 16, 30, 321],⟨areaIndex (3,4,7),true,(26403/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[18, 326, 59, 56, 16, 330, 58],⟨areaIndex (3,7,9),true,(75043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[28, 0, 27, 355, 349, 321, 11],⟨areaIndex (5,7,8),true,(30381/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,4,5, false⟩,[308, 31, 17, 353, 355, 51],⟨areaIndex (4,5,8),true,(47081/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 3, 339, 341, 344, 333, 28],⟨areaIndex (2,7,9),true,(98233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[6, 24, 23, 338, 364, 352, 40],⟨areaIndex (0,5,7),true,(23857/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[6, 3, 331, 33, 30, 54, 34],⟨areaIndex (4,7,9),true,(2889/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[11, 3, 326, 328, 360, 52, 1],⟨areaIndex (0,7,8),true,(26593/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[60, 5, 321, 4, 328, 19, 6],⟨areaIndex (3,8,9),true,(155971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[61, 6, 322, 5, 57, 2],⟨areaIndex (4,8,9),true,(11731/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[270, 319, 3, 20, 367, 47, 44],⟨areaIndex (0,2,7),true,(171267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[271, 320, 4, 21, 24, 14, 351],⟨areaIndex (1,2,7),true,(6441/40000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(6441/40000)⟩, ⟨areaIndex (0,2,7),true,(171267/1000000)⟩, ⟨areaIndex (4,8,9),true,(11731/62500)⟩,
   ⟨areaIndex (3,8,9),true,(155971/1000000)⟩, ⟨areaIndex (0,7,8),true,(26593/200000)⟩, ⟨areaIndex (4,7,9),true,(2889/12500)⟩,
   ⟨areaIndex (0,5,7),true,(23857/250000)⟩, ⟨areaIndex (2,7,9),true,(98233/1000000)⟩, ⟨areaIndex (4,5,8),true,(47081/500000)⟩,
   ⟨areaIndex (5,7,8),true,(30381/250000)⟩, ⟨areaIndex (3,7,9),true,(75043/500000)⟩, ⟨areaIndex (3,4,7),true,(26403/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,2,5, true⟩,[272, 321, 5, 22, 340, 44],⟨areaIndex (2,5,7),true,(126273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[273, 322, 6, 23, 273],⟨areaIndex (4,5,7),false,(463017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[274, 23, 4, 10, 61, 373, 50],⟨areaIndex (0,1,8),true,(44547/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[275, 24, 5, 11, 275],⟨areaIndex (5,8,9),false,(505279/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[329, 35],⟨areaIndex (0,4,9),true,(704377/1000000)⟩⟩, .regular ⟨.polynomial 0,[330, 36],⟨areaIndex (4,5,9),true,(704377/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[3, 368, 352],⟨areaIndex (0,1,4),true,(81747/200000)⟩⟩, .regular ⟨.polynomial 45,[8, 11, 344],⟨areaIndex (0,2,8),true,(24827/62500)⟩⟩,
   .regular ⟨.polynomial 46,[370, 12, 333],⟨areaIndex (0,4,7),true,(63793/200000)⟩⟩, .regular ⟨.polynomial 47,[9, 356, 41],⟨areaIndex (1,2,4),true,(435709/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[10, 355, 347],⟨areaIndex (1,2,8),true,(13881/40000)⟩⟩, .regular ⟨.polynomial 48,[360, 358, 22],⟨areaIndex (1,3,4),true,(63603/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(63603/200000)⟩, ⟨areaIndex (1,2,8),true,(13881/40000)⟩, ⟨areaIndex (1,2,4),true,(435709/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(63793/200000)⟩, ⟨areaIndex (0,2,8),true,(24827/62500)⟩, ⟨areaIndex (0,1,4),true,(81747/200000)⟩,
   ⟨areaIndex (4,5,9),true,(704377/1000000)⟩, ⟨areaIndex (0,4,9),true,(704377/1000000)⟩, ⟨areaIndex (5,8,9),false,(505279/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(44547/200000)⟩, ⟨areaIndex (4,5,7),false,(463017/1000000)⟩, ⟨areaIndex (2,5,7),true,(126273/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 76,[358, 47, 20],⟨areaIndex (1,4,5),true,(399297/1000000)⟩⟩, .regular ⟨.polynomial 49,[12, 350, 22],⟨areaIndex (2,5,8),true,(340797/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[347, 345, 22],⟨areaIndex (3,4,5),true,(140081/500000)⟩⟩, .regular ⟨.polynomial 51,[23, 340, 24],⟨areaIndex (4,5,7),true,(154343/500000)⟩⟩,
   .regular ⟨.polynomial 52,[390, 380, 387, 385, 36],⟨areaIndex (0,2,5),true,(107261/1000000)⟩⟩, .regular ⟨.polynomial 5,[391, 12, 10, 63, 336],⟨areaIndex (0,1,9),true,(119877/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[389, 13, 0, 382, 38],⟨areaIndex (0,5,9),true,(56169/500000)⟩⟩, .regular ⟨.polynomial 8,[393, 55, 388, 371, 335],⟨areaIndex (0,2,9),true,(98343/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[35, 361, 372, 362, 38],⟨areaIndex (1,2,3),true,(189559/1000000)⟩⟩, .regular ⟨.polynomial 10,[36, 57, 373, 361, 337],⟨areaIndex (2,5,9),true,(56883/500000)⟩⟩,
   .regular ⟨.polynomial 72,[386, 24, 384, 16, 339],⟨areaIndex (4,5,8),true,(94261/1000000)⟩⟩, .regular ⟨.polynomial 55,[363, 355, 59, 8, 295],⟨areaIndex (2,3,4),true,(63503/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(63503/500000)⟩, ⟨areaIndex (4,5,8),true,(94261/1000000)⟩, ⟨areaIndex (2,5,9),true,(56883/500000)⟩,
   ⟨areaIndex (1,2,3),true,(189559/1000000)⟩, ⟨areaIndex (0,2,9),true,(98343/1000000)⟩, ⟨areaIndex (0,5,9),true,(56169/500000)⟩,
   ⟨areaIndex (0,1,9),true,(119877/1000000)⟩, ⟨areaIndex (0,2,5),true,(107261/1000000)⟩, ⟨areaIndex (4,5,7),true,(154343/500000)⟩,
   ⟨areaIndex (3,4,5),true,(140081/500000)⟩, ⟨areaIndex (2,5,8),true,(340797/1000000)⟩, ⟨areaIndex (1,4,5),true,(399297/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 12,[364, 349, 56, 1, 22],⟨areaIndex (2,4,8),true,(176381/1000000)⟩⟩, .regular ⟨.polynomial 13,[2, 30, 19, 350, 23],⟨areaIndex (4,8,9),true,(18853/100000)⟩⟩,
   .regular ⟨.polynomial 56,[366, 347, 4, 10, 298],⟨areaIndex (2,5,7),true,(12661/100000)⟩⟩, .regular ⟨.polynomial 57,[344, 44, 8, 359, 21],⟨areaIndex (0,3,9),false,(22971/31250)⟩⟩,
   .regular ⟨.polynomial 58,[23, 349, 9, 33, 300],⟨areaIndex (0,7,9),true,(58103/500000)⟩⟩, .regular ⟨.polynomial 60,[370, 23, 7, 361, 46],⟨areaIndex (2,4,9),true,(6339/50000)⟩⟩,
   .regular ⟨.polynomial 69,[45, 392, 16, 23, 19, 394, 349],⟨areaIndex (1,5,8),true,(214409/1000000)⟩⟩, .regular ⟨.polynomial 20,[397, 36, 37, 363, 396, 25, 348],⟨areaIndex (3,5,7),true,(108933/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[398, 6, 363, 27, 391, 364, 304],⟨areaIndex (0,3,8),true,(29121/250000)⟩⟩, .regular ⟨.polynomial 23,[358, 11, 370, 27, 8, 354, 29],⟨areaIndex (2,4,7),true,(22881/125000)⟩⟩,
   .regular ⟨.polynomial 25,[28, 371, 12, 359, 4, 43, 48],⟨areaIndex (7,8,9),true,(104777/1000000)⟩⟩, .regular ⟨.polynomial 70,[25, 356, 22, 42, 50, 40, 49],⟨areaIndex (1,7,9),true,(140983/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(140983/1000000)⟩, ⟨areaIndex (7,8,9),true,(104777/1000000)⟩, ⟨areaIndex (2,4,7),true,(22881/125000)⟩,
   ⟨areaIndex (0,3,8),true,(29121/250000)⟩, ⟨areaIndex (3,5,7),true,(108933/1000000)⟩, ⟨areaIndex (1,5,8),true,(214409/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(6339/50000)⟩, ⟨areaIndex (0,7,9),true,(58103/500000)⟩, ⟨areaIndex (0,3,9),false,(22971/31250)⟩,
   ⟨areaIndex (2,5,7),true,(12661/100000)⟩, ⟨areaIndex (4,8,9),true,(18853/100000)⟩, ⟨areaIndex (2,4,8),true,(176381/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 71,[355, 398, 11],⟨areaIndex (0,2,8),false,(153049/250000)⟩⟩, .regular ⟨.polynomial 29,[4, 399, 370],⟨areaIndex (0,3,4),true,(75621/250000)⟩⟩,
   .regular ⟨.polynomial 30,[403, 9, 48],⟨areaIndex (0,3,9),true,(89823/250000)⟩⟩, .regular ⟨.polynomial 73,[43, 10, 4],⟨areaIndex (0,8,9),true,(88487/250000)⟩⟩,
   .regular ⟨.polynomial 31,[40, 387, 6],⟨areaIndex (1,2,4),true,(437073/1000000)⟩⟩, .regular ⟨.polynomial 74,[374, 372, 18],⟨areaIndex (3,4,5),true,(280261/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 52, 363],⟨areaIndex (3,5,9),true,(352019/1000000)⟩⟩, .regular ⟨.polynomial 75,[20, 368, 52],⟨areaIndex (4,5,7),true,(61757/200000)⟩⟩,
   .regular ⟨.polynomial 34,[53, 365, 9],⟨areaIndex (5,8,9),true,(319301/1000000)⟩⟩, .regular ⟨.polynomial 36,[33],⟨areaIndex (0,1,4),false,(136397/200000)⟩⟩,
   .regular ⟨.polynomial 36,[39],⟨areaIndex (1,3,4),false,(118253/200000)⟩⟩, .regular ⟨.polynomial 37,[41],⟨areaIndex (2,5,9),false,(295623/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(295623/1000000)⟩, ⟨areaIndex (1,3,4),false,(118253/200000)⟩, ⟨areaIndex (0,1,4),false,(136397/200000)⟩,
   ⟨areaIndex (5,8,9),true,(319301/1000000)⟩, ⟨areaIndex (4,5,7),true,(61757/200000)⟩, ⟨areaIndex (3,5,9),true,(352019/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(280261/1000000)⟩, ⟨areaIndex (1,2,4),true,(437073/1000000)⟩, ⟨areaIndex (0,8,9),true,(88487/250000)⟩,
   ⟨areaIndex (0,3,9),true,(89823/250000)⟩, ⟨areaIndex (0,3,4),true,(75621/250000)⟩, ⟨areaIndex (0,2,8),false,(153049/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 39,[6],⟨areaIndex (3,5,9),false,(149969/250000)⟩⟩, .regular ⟨.polynomial 39,[6],⟨areaIndex (3,4,5),false,(264059/500000)⟩⟩,
   .regular ⟨.polynomial 41,[29],⟨areaIndex (1,2,5),true,(189559/1000000)⟩⟩, .regular ⟨.polynomial 43,[27],⟨areaIndex (2,4,5),false,(436497/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[6, 398, 414, 49, 372, 367],⟨areaIndex (1,8,9),false,(730149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[372, 28, 415, 45, 36, 1],⟨areaIndex (2,5,8),false,(73097/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[17, 391, 58, 55, 16, 30, 387],⟨areaIndex (3,4,7),true,(132209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[18, 392, 59, 56, 16, 396, 58],⟨areaIndex (3,7,9),true,(151069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[28, 0, 27, 421, 415, 387, 11],⟨areaIndex (5,7,8),true,(121631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,4,5, false⟩,[374, 31, 17, 419, 421, 51],⟨areaIndex (4,5,8),true,(94349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 3, 405, 407, 410, 399, 28],⟨areaIndex (2,7,9),true,(98313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[6, 24, 23, 404, 430, 418, 40],⟨areaIndex (0,5,7),true,(95463/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(95463/1000000)⟩, ⟨areaIndex (2,7,9),true,(98313/1000000)⟩, ⟨areaIndex (4,5,8),true,(94349/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(121631/1000000)⟩, ⟨areaIndex (3,7,9),true,(151069/1000000)⟩, ⟨areaIndex (3,4,7),true,(132209/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(73097/125000)⟩, ⟨areaIndex (1,8,9),false,(730149/1000000)⟩, ⟨areaIndex (2,4,5),false,(436497/500000)⟩,
   ⟨areaIndex (1,2,5),true,(189559/1000000)⟩, ⟨areaIndex (3,4,5),false,(264059/500000)⟩, ⟨areaIndex (3,5,9),false,(149969/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[6, 3, 397, 33, 30, 54, 34],⟨areaIndex (4,7,9),true,(232007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[11, 3, 392, 394, 426, 52, 1],⟨areaIndex (0,7,8),true,(5329/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[60, 5, 387, 4, 394, 19, 6],⟨areaIndex (3,8,9),true,(78429/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[61, 6, 388, 5, 57, 2],⟨areaIndex (4,8,9),true,(94377/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[336, 385, 3, 20, 433, 47, 44],⟨areaIndex (0,2,7),true,(42837/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[337, 386, 4, 21, 24, 14, 417],⟨areaIndex (1,2,7),true,(2533/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,5, true⟩,[338, 387, 5, 22, 406, 44],⟨areaIndex (2,5,7),true,(1013/8000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[339, 388, 6, 23, 339],⟨areaIndex (4,5,7),false,(46213/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[340, 23, 4, 10, 61, 439, 50],⟨areaIndex (0,1,8),true,(224299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[341, 24, 5, 11, 341],⟨areaIndex (5,8,9),false,(252017/500000)⟩⟩,
   .regular ⟨.polynomial 66,[395, 35],⟨areaIndex (0,4,9),true,(704627/1000000)⟩⟩, .regular ⟨.polynomial 0,[396, 36],⟨areaIndex (4,5,9),true,(704627/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(704627/1000000)⟩, ⟨areaIndex (0,4,9),true,(704627/1000000)⟩, ⟨areaIndex (5,8,9),false,(252017/500000)⟩,
   ⟨areaIndex (0,1,8),true,(224299/1000000)⟩, ⟨areaIndex (4,5,7),false,(46213/100000)⟩, ⟨areaIndex (2,5,7),true,(1013/8000)⟩,
   ⟨areaIndex (1,2,7),true,(2533/15625)⟩, ⟨areaIndex (0,2,7),true,(42837/250000)⟩, ⟨areaIndex (4,8,9),true,(94377/500000)⟩,
   ⟨areaIndex (3,8,9),true,(78429/500000)⟩, ⟨areaIndex (0,7,8),true,(5329/40000)⟩, ⟨areaIndex (4,7,9),true,(232007/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 44,[3, 434, 418],⟨areaIndex (0,1,4),true,(410299/1000000)⟩⟩, .regular ⟨.polynomial 45,[8, 11, 410],⟨areaIndex (0,2,8),true,(397573/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[436, 12, 399],⟨areaIndex (0,4,7),true,(12769/40000)⟩⟩, .regular ⟨.polynomial 47,[9, 422, 41],⟨areaIndex (1,2,4),true,(5477/12500)⟩⟩,
   .regular ⟨.polynomial 67,[10, 421, 413],⟨areaIndex (1,2,8),true,(21757/62500)⟩⟩, .regular ⟨.polynomial 48,[426, 424, 22],⟨areaIndex (1,3,4),true,(318209/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[424, 47, 20],⟨areaIndex (1,4,5),true,(200879/500000)⟩⟩, .regular ⟨.polynomial 49,[12, 416, 22],⟨areaIndex (2,5,8),true,(42657/125000)⟩⟩,
   .regular ⟨.polynomial 77,[413, 411, 22],⟨areaIndex (3,4,5),true,(280349/1000000)⟩⟩, .regular ⟨.polynomial 51,[23, 406, 24],⟨areaIndex (4,5,7),true,(15449/50000)⟩⟩,
   .regular ⟨.polynomial 52,[456, 446, 453, 451, 36],⟨areaIndex (0,2,5),true,(2683/25000)⟩⟩, .regular ⟨.polynomial 5,[457, 12, 10, 63, 402],⟨areaIndex (0,1,9),true,(120103/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(120103/1000000)⟩, ⟨areaIndex (0,2,5),true,(2683/25000)⟩, ⟨areaIndex (4,5,7),true,(15449/50000)⟩,
   ⟨areaIndex (3,4,5),true,(280349/1000000)⟩, ⟨areaIndex (2,5,8),true,(42657/125000)⟩, ⟨areaIndex (1,4,5),true,(200879/500000)⟩,
   ⟨areaIndex (1,3,4),true,(318209/1000000)⟩, ⟨areaIndex (1,2,8),true,(21757/62500)⟩, ⟨areaIndex (1,2,4),true,(5477/12500)⟩,
   ⟨areaIndex (0,4,7),true,(12769/40000)⟩, ⟨areaIndex (0,2,8),true,(397573/1000000)⟩, ⟨areaIndex (0,1,4),true,(410299/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 53,[455, 13, 0, 448, 38],⟨areaIndex (0,5,9),true,(22493/200000)⟩⟩, .regular ⟨.polynomial 8,[459, 55, 454, 437, 401],⟨areaIndex (0,2,9),true,(98381/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[35, 427, 438, 428, 38],⟨areaIndex (1,2,3),true,(190491/1000000)⟩⟩, .regular ⟨.polynomial 10,[36, 57, 439, 427, 403],⟨areaIndex (2,5,9),true,(114159/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[452, 24, 450, 16, 405],⟨areaIndex (4,5,8),true,(94399/1000000)⟩⟩, .regular ⟨.polynomial 55,[429, 421, 59, 8, 361],⟨areaIndex (2,3,4),true,(2543/20000)⟩⟩,
   .regular ⟨.polynomial 12,[430, 415, 56, 1, 22],⟨areaIndex (2,4,8),true,(177053/1000000)⟩⟩, .regular ⟨.polynomial 13,[2, 30, 19, 416, 23],⟨areaIndex (4,8,9),true,(23649/125000)⟩⟩,
   .regular ⟨.polynomial 56,[432, 413, 4, 10, 364],⟨areaIndex (2,5,7),true,(126807/1000000)⟩⟩, .regular ⟨.polynomial 57,[410, 44, 8, 425, 21],⟨areaIndex (0,3,9),false,(734451/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[23, 415, 9, 33, 366],⟨areaIndex (0,7,9),true,(291/2500)⟩⟩, .regular ⟨.polynomial 60,[436, 23, 7, 427, 46],⟨areaIndex (2,4,9),true,(63469/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(63469/500000)⟩, ⟨areaIndex (0,7,9),true,(291/2500)⟩, ⟨areaIndex (0,3,9),false,(734451/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(126807/1000000)⟩, ⟨areaIndex (4,8,9),true,(23649/125000)⟩, ⟨areaIndex (2,4,8),true,(177053/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(2543/20000)⟩, ⟨areaIndex (4,5,8),true,(94399/1000000)⟩, ⟨areaIndex (2,5,9),true,(114159/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(190491/1000000)⟩, ⟨areaIndex (0,2,9),true,(98381/1000000)⟩, ⟨areaIndex (0,5,9),true,(22493/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 69,[45, 458, 16, 23, 19, 460, 415],⟨areaIndex (1,5,8),true,(107773/500000)⟩⟩, .regular ⟨.polynomial 20,[463, 36, 37, 429, 462, 25, 414],⟨areaIndex (3,5,7),true,(1704/15625)⟩⟩,
   .regular ⟨.polynomial 21,[464, 6, 429, 27, 457, 430, 370],⟨areaIndex (0,3,8),true,(7287/62500)⟩⟩, .regular ⟨.polynomial 23,[424, 11, 436, 27, 8, 420, 29],⟨areaIndex (2,4,7),true,(183743/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[28, 437, 12, 425, 4, 43, 48],⟨areaIndex (7,8,9),true,(104911/1000000)⟩⟩, .regular ⟨.polynomial 70,[25, 422, 22, 42, 50, 40, 49],⟨areaIndex (1,7,9),true,(71149/500000)⟩⟩,
   .regular ⟨.polynomial 71,[421, 464, 11],⟨areaIndex (0,2,8),false,(152881/250000)⟩⟩, .regular ⟨.polynomial 29,[4, 465, 436],⟨areaIndex (0,3,4),true,(4728/15625)⟩⟩,
   .regular ⟨.polynomial 30,[469, 9, 48],⟨areaIndex (0,3,9),true,(360469/1000000)⟩⟩, .regular ⟨.polynomial 73,[43, 10, 4],⟨areaIndex (0,8,9),true,(44317/125000)⟩⟩,
   .regular ⟨.polynomial 31,[40, 453, 6],⟨areaIndex (1,2,4),true,(87771/200000)⟩⟩, .regular ⟨.polynomial 74,[440, 438, 18],⟨areaIndex (3,4,5),true,(280399/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(280399/1000000)⟩, ⟨areaIndex (1,2,4),true,(87771/200000)⟩, ⟨areaIndex (0,8,9),true,(44317/125000)⟩,
   ⟨areaIndex (0,3,9),true,(360469/1000000)⟩, ⟨areaIndex (0,3,4),true,(4728/15625)⟩, ⟨areaIndex (0,2,8),false,(152881/250000)⟩,
   ⟨areaIndex (1,7,9),true,(71149/500000)⟩, ⟨areaIndex (7,8,9),true,(104911/1000000)⟩, ⟨areaIndex (2,4,7),true,(183743/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(7287/62500)⟩, ⟨areaIndex (3,5,7),true,(1704/15625)⟩, ⟨areaIndex (1,5,8),true,(107773/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 33,[10, 52, 429],⟨areaIndex (3,5,9),true,(113/320)⟩⟩, .regular ⟨.polynomial 75,[20, 434, 52],⟨areaIndex (4,5,7),true,(30903/100000)⟩⟩,
   .regular ⟨.polynomial 34,[53, 431, 9],⟨areaIndex (5,8,9),true,(159771/500000)⟩⟩, .regular ⟨.polynomial 36,[33],⟨areaIndex (0,1,4),false,(681791/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[39],⟨areaIndex (1,3,4),false,(589701/1000000)⟩⟩, .regular ⟨.polynomial 37,[41],⟨areaIndex (2,5,9),false,(295373/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[6],⟨areaIndex (3,5,9),false,(299869/500000)⟩⟩, .regular ⟨.polynomial 39,[6],⟨areaIndex (3,4,5),false,(131753/250000)⟩⟩,
   .regular ⟨.polynomial 41,[29],⟨areaIndex (1,2,5),true,(190491/1000000)⟩⟩, .regular ⟨.polynomial 43,[27],⟨areaIndex (2,4,5),false,(17457/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[6, 464, 480, 49, 438, 433],⟨areaIndex (1,8,9),false,(730113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[438, 28, 481, 45, 36, 1],⟨areaIndex (2,5,8),false,(583917/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(583917/1000000)⟩, ⟨areaIndex (1,8,9),false,(730113/1000000)⟩, ⟨areaIndex (2,4,5),false,(17457/20000)⟩,
   ⟨areaIndex (1,2,5),true,(190491/1000000)⟩, ⟨areaIndex (3,4,5),false,(131753/250000)⟩, ⟨areaIndex (3,5,9),false,(299869/500000)⟩,
   ⟨areaIndex (2,5,9),false,(295373/1000000)⟩, ⟨areaIndex (1,3,4),false,(589701/1000000)⟩, ⟨areaIndex (0,1,4),false,(681791/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(159771/500000)⟩, ⟨areaIndex (4,5,7),true,(30903/100000)⟩, ⟨areaIndex (3,5,9),true,(113/320)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[17, 457, 58, 55, 16, 30, 453],⟨areaIndex (3,4,7),true,(66157/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[18, 458, 59, 56, 16, 462, 58],⟨areaIndex (3,7,9),true,(151569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[28, 0, 27, 487, 481, 453, 11],⟨areaIndex (5,7,8),true,(24337/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,4,5, false⟩,[440, 31, 17, 485, 487, 51],⟨areaIndex (4,5,8),true,(18889/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 3, 471, 473, 476, 465, 28],⟨areaIndex (2,7,9),true,(6147/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[6, 24, 23, 470, 496, 484, 40],⟨areaIndex (0,5,7),true,(95479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[6, 3, 463, 33, 30, 54, 34],⟨areaIndex (4,7,9),true,(46493/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[11, 3, 458, 460, 492, 52, 1],⟨areaIndex (0,7,8),true,(66679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[60, 5, 453, 4, 460, 19, 6],⟨areaIndex (3,8,9),true,(157317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[61, 6, 454, 5, 57, 2],⟨areaIndex (4,8,9),true,(189309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[402, 451, 3, 20, 499, 47, 44],⟨areaIndex (0,2,7),true,(171393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[403, 452, 4, 21, 24, 14, 483],⟨areaIndex (1,2,7),true,(81327/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(81327/500000)⟩, ⟨areaIndex (0,2,7),true,(171393/1000000)⟩, ⟨areaIndex (4,8,9),true,(189309/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(157317/1000000)⟩, ⟨areaIndex (0,7,8),true,(66679/500000)⟩, ⟨areaIndex (4,7,9),true,(46493/200000)⟩,
   ⟨areaIndex (0,5,7),true,(95479/1000000)⟩, ⟨areaIndex (2,7,9),true,(6147/62500)⟩, ⟨areaIndex (4,5,8),true,(18889/200000)⟩,
   ⟨areaIndex (5,7,8),true,(24337/200000)⟩, ⟨areaIndex (3,7,9),true,(151569/1000000)⟩, ⟨areaIndex (3,4,7),true,(66157/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,2,5, true⟩,[404, 453, 5, 22, 472, 44],⟨areaIndex (2,5,7),true,(63407/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[405, 454, 6, 23, 405],⟨areaIndex (4,5,7),false,(57709/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[406, 23, 4, 10, 61, 505, 50],⟨areaIndex (0,1,8),true,(225061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[407, 24, 5, 11, 407],⟨areaIndex (5,8,9),false,(503383/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[461, 35],⟨areaIndex (0,4,9),true,(704761/1000000)⟩⟩, .regular ⟨.polynomial 0,[462, 36],⟨areaIndex (4,5,9),true,(704761/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[3, 500, 484],⟨areaIndex (0,1,4),true,(411061/1000000)⟩⟩, .regular ⟨.polynomial 45,[8, 11, 476],⟨areaIndex (0,2,8),true,(397751/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[502, 12, 465],⟨areaIndex (0,4,7),true,(159679/500000)⟩⟩, .regular ⟨.polynomial 47,[9, 488, 41],⟨areaIndex (1,2,4),true,(439397/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[10, 487, 479],⟨areaIndex (1,2,8),true,(174327/500000)⟩⟩, .regular ⟨.polynomial 48,[492, 490, 22],⟨areaIndex (1,3,4),true,(159157/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(159157/500000)⟩, ⟨areaIndex (1,2,8),true,(174327/500000)⟩, ⟨areaIndex (1,2,4),true,(439397/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(159679/500000)⟩, ⟨areaIndex (0,2,8),true,(397751/1000000)⟩, ⟨areaIndex (0,1,4),true,(411061/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(704761/1000000)⟩, ⟨areaIndex (0,4,9),true,(704761/1000000)⟩, ⟨areaIndex (5,8,9),false,(503383/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(225061/1000000)⟩, ⟨areaIndex (4,5,7),false,(57709/125000)⟩, ⟨areaIndex (2,5,7),true,(63407/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 76,[490, 47, 20],⟨areaIndex (1,4,5),true,(402991/1000000)⟩⟩, .regular ⟨.polynomial 49,[12, 482, 22],⟨areaIndex (2,5,8),true,(341499/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[479, 477, 22],⟨areaIndex (3,4,5),true,(56089/200000)⟩⟩, .regular ⟨.polynomial 51,[23, 472, 24],⟨areaIndex (4,5,7),true,(30913/100000)⟩⟩,
   .regular ⟨.polynomial 52,[522, 512, 519, 517, 36],⟨areaIndex (0,2,5),true,(107351/1000000)⟩⟩, .regular ⟨.polynomial 5,[523, 12, 10, 63, 468],⟨areaIndex (0,1,9),true,(6011/50000)⟩⟩,
   .regular ⟨.polynomial 53,[521, 13, 0, 514, 38],⟨areaIndex (0,5,9),true,(112531/1000000)⟩⟩, .regular ⟨.polynomial 8,[525, 55, 520, 503, 467],⟨areaIndex (0,2,9),true,(123/1250)⟩⟩,
   .regular ⟨.polynomial 68,[35, 493, 504, 494, 38],⟨areaIndex (1,2,3),true,(95473/500000)⟩⟩, .regular ⟨.polynomial 10,[36, 57, 505, 493, 469],⟨areaIndex (2,5,9),true,(2287/20000)⟩⟩,
   .regular ⟨.polynomial 72,[518, 24, 516, 16, 471],⟨areaIndex (4,5,8),true,(11809/125000)⟩⟩, .regular ⟨.polynomial 55,[495, 487, 59, 8, 427],⟨areaIndex (2,3,4),true,(127221/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(127221/1000000)⟩, ⟨areaIndex (4,5,8),true,(11809/125000)⟩, ⟨areaIndex (2,5,9),true,(2287/20000)⟩,
   ⟨areaIndex (1,2,3),true,(95473/500000)⟩, ⟨areaIndex (0,2,9),true,(123/1250)⟩, ⟨areaIndex (0,5,9),true,(112531/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(6011/50000)⟩, ⟨areaIndex (0,2,5),true,(107351/1000000)⟩, ⟨areaIndex (4,5,7),true,(30913/100000)⟩,
   ⟨areaIndex (3,4,5),true,(56089/200000)⟩, ⟨areaIndex (2,5,8),true,(341499/1000000)⟩, ⟨areaIndex (1,4,5),true,(402991/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 12,[496, 481, 56, 1, 22],⟨areaIndex (2,4,8),true,(177399/1000000)⟩⟩, .regular ⟨.polynomial 13,[2, 30, 19, 482, 23],⟨areaIndex (4,8,9),true,(189537/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[498, 479, 4, 10, 430],⟨areaIndex (2,5,7),true,(15863/125000)⟩⟩, .regular ⟨.polynomial 57,[476, 44, 8, 491, 21],⟨areaIndex (0,3,9),false,(734131/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[23, 481, 9, 33, 432],⟨areaIndex (0,7,9),true,(116501/1000000)⟩⟩, .regular ⟨.polynomial 60,[502, 23, 7, 493, 46],⟨areaIndex (2,4,9),true,(127017/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[45, 524, 16, 23, 19, 526, 481],⟨areaIndex (1,5,8),true,(216109/1000000)⟩⟩, .regular ⟨.polynomial 20,[529, 36, 37, 495, 528, 25, 480],⟨areaIndex (3,5,7),true,(109121/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[530, 6, 495, 27, 523, 496, 436],⟨areaIndex (0,3,8),true,(14581/125000)⟩⟩, .regular ⟨.polynomial 23,[490, 11, 502, 27, 8, 486, 29],⟨areaIndex (2,4,7),true,(36821/200000)⟩⟩,
   .regular ⟨.polynomial 25,[28, 503, 12, 491, 4, 43, 48],⟨areaIndex (7,8,9),true,(104981/1000000)⟩⟩, .regular ⟨.polynomial 70,[25, 488, 22, 42, 50, 40, 49],⟨areaIndex (1,7,9),true,(71479/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(71479/500000)⟩, ⟨areaIndex (7,8,9),true,(104981/1000000)⟩, ⟨areaIndex (2,4,7),true,(36821/200000)⟩,
   ⟨areaIndex (0,3,8),true,(14581/125000)⟩, ⟨areaIndex (3,5,7),true,(109121/1000000)⟩, ⟨areaIndex (1,5,8),true,(216109/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(127017/1000000)⟩, ⟨areaIndex (0,7,9),true,(116501/1000000)⟩, ⟨areaIndex (0,3,9),false,(734131/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(15863/125000)⟩, ⟨areaIndex (4,8,9),true,(189537/1000000)⟩, ⟨areaIndex (2,4,8),true,(177399/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 71,[487, 530, 11],⟨areaIndex (0,2,8),false,(305589/500000)⟩⟩, .regular ⟨.polynomial 29,[4, 531, 502],⟨areaIndex (0,3,4),true,(37831/125000)⟩⟩,
   .regular ⟨.polynomial 30,[535, 9, 48],⟨areaIndex (0,3,9),true,(36107/100000)⟩⟩, .regular ⟨.polynomial 73,[43, 10, 4],⟨areaIndex (0,8,9),true,(8871/25000)⟩⟩,
   .regular ⟨.polynomial 31,[40, 519, 6],⟨areaIndex (1,2,4),true,(439759/1000000)⟩⟩, .regular ⟨.polynomial 74,[506, 504, 18],⟨areaIndex (3,4,5),true,(35059/125000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 52, 495],⟨areaIndex (3,5,9),true,(35369/100000)⟩⟩, .regular ⟨.polynomial 75,[20, 500, 52],⟨areaIndex (4,5,7),true,(309157/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[53, 497, 9],⟨areaIndex (5,8,9),true,(159833/500000)⟩⟩, .regular ⟨.polynomial 36,[33],⟨areaIndex (0,1,4),false,(340843/500000)⟩⟩,
   .regular ⟨.polynomial 36,[39],⟨areaIndex (1,3,4),false,(588939/1000000)⟩⟩, .regular ⟨.polynomial 37,[41],⟨areaIndex (2,5,9),false,(295239/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(295239/1000000)⟩, ⟨areaIndex (1,3,4),false,(588939/1000000)⟩, ⟨areaIndex (0,1,4),false,(340843/500000)⟩,
   ⟨areaIndex (5,8,9),true,(159833/500000)⟩, ⟨areaIndex (4,5,7),true,(309157/1000000)⟩, ⟨areaIndex (3,5,9),true,(35369/100000)⟩,
   ⟨areaIndex (3,4,5),true,(35059/125000)⟩, ⟨areaIndex (1,2,4),true,(439759/1000000)⟩, ⟨areaIndex (0,8,9),true,(8871/25000)⟩,
   ⟨areaIndex (0,3,9),true,(36107/100000)⟩, ⟨areaIndex (0,3,4),true,(37831/125000)⟩, ⟨areaIndex (0,2,8),false,(305589/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 39,[6],⟨areaIndex (3,5,9),false,(119933/200000)⟩⟩, .regular ⟨.polynomial 39,[6],⟨areaIndex (3,4,5),false,(526447/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[29],⟨areaIndex (1,2,5),true,(95473/500000)⟩⟩, .regular ⟨.polynomial 43,[27],⟨areaIndex (2,4,5),false,(872779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[6, 530, 546, 49, 504, 499],⟨areaIndex (1,8,9),false,(365047/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[504, 28, 547, 45, 36, 1],⟨areaIndex (2,5,8),false,(583477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[17, 523, 58, 55, 16, 30, 519],⟨areaIndex (3,4,7),true,(8273/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[18, 524, 59, 56, 16, 528, 58],⟨areaIndex (3,7,9),true,(151827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[28, 0, 27, 553, 547, 519, 11],⟨areaIndex (5,7,8),true,(60857/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,4,5, false⟩,[506, 31, 17, 551, 553, 51],⟨areaIndex (4,5,8),true,(2953/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 3, 537, 539, 542, 531, 28],⟨areaIndex (2,7,9),true,(98371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[6, 24, 23, 536, 562, 550, 40],⟨areaIndex (0,5,7),true,(95487/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(95487/1000000)⟩, ⟨areaIndex (2,7,9),true,(98371/1000000)⟩, ⟨areaIndex (4,5,8),true,(2953/31250)⟩,
   ⟨areaIndex (5,7,8),true,(60857/500000)⟩, ⟨areaIndex (3,7,9),true,(151827/1000000)⟩, ⟨areaIndex (3,4,7),true,(8273/62500)⟩,
   ⟨areaIndex (2,5,8),false,(583477/1000000)⟩, ⟨areaIndex (1,8,9),false,(365047/500000)⟩, ⟨areaIndex (2,4,5),false,(872779/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(95473/500000)⟩, ⟨areaIndex (3,4,5),false,(526447/1000000)⟩, ⟨areaIndex (3,5,9),false,(119933/200000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[6, 3, 529, 33, 30, 54, 34],⟨areaIndex (4,7,9),true,(232701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[11, 3, 524, 526, 558, 52, 1],⟨areaIndex (0,7,8),true,(66713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[60, 5, 519, 4, 526, 19, 6],⟨areaIndex (3,8,9),true,(78777/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[61, 6, 520, 5, 57, 2],⟨areaIndex (4,8,9),true,(189597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[468, 517, 3, 20, 565, 47, 44],⟨areaIndex (0,2,7),true,(21427/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[469, 518, 4, 21, 24, 14, 549],⟨areaIndex (1,2,7),true,(6517/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[470, 519, 5, 22, 470],⟨areaIndex (4,5,7),false,(115359/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[471, 22, 3, 9, 60, 570, 49],⟨areaIndex (0,1,8),true,(56359/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[472, 23, 4, 10, 472],⟨areaIndex (5,8,9),false,(125761/250000)⟩⟩, .regular ⟨.polynomial 66,[526, 34],⟨areaIndex (0,4,9),true,(704831/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[527, 35],⟨areaIndex (4,5,9),true,(704831/1000000)⟩⟩, .regular ⟨.polynomial 44,[3, 565, 549],⟨areaIndex (0,1,4),true,(102859/250000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(102859/250000)⟩, ⟨areaIndex (4,5,9),true,(704831/1000000)⟩, ⟨areaIndex (0,4,9),true,(704831/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(125761/250000)⟩, ⟨areaIndex (0,1,8),true,(56359/250000)⟩, ⟨areaIndex (4,5,7),false,(115359/250000)⟩,
   ⟨areaIndex (1,2,7),true,(6517/40000)⟩, ⟨areaIndex (0,2,7),true,(21427/125000)⟩, ⟨areaIndex (4,8,9),true,(189597/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(78777/500000)⟩, ⟨areaIndex (0,7,8),true,(66713/500000)⟩, ⟨areaIndex (4,7,9),true,(232701/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 45,[7, 10, 541],⟨areaIndex (0,2,8),true,(198921/500000)⟩⟩, .regular ⟨.polynomial 46,[567, 11, 530],⟨areaIndex (0,4,7),true,(159713/500000)⟩⟩,
   .regular ⟨.polynomial 47,[8, 553, 40],⟨areaIndex (1,2,4),true,(44003/100000)⟩⟩, .regular ⟨.polynomial 48,[556, 554, 20],⟨areaIndex (1,3,4),true,(9949/31250)⟩⟩,
   .regular ⟨.polynomial 76,[554, 45, 18],⟨areaIndex (1,4,5),true,(80721/200000)⟩⟩, .regular ⟨.polynomial 77,[542, 540, 19],⟨areaIndex (3,4,5),true,(17531/62500)⟩⟩,
   .regular ⟨.polynomial 51,[20, 535, 21],⟨areaIndex (4,5,7),true,(30921/100000)⟩⟩, .regular ⟨.polynomial 52,[585, 575, 582, 580, 33],⟨areaIndex (0,2,5),true,(107367/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[586, 10, 8, 60, 531],⟨areaIndex (0,1,9),true,(60139/500000)⟩⟩, .regular ⟨.polynomial 53,[584, 11, 0, 577, 35],⟨areaIndex (0,5,9),true,(56283/500000)⟩⟩,
   .regular ⟨.polynomial 8,[588, 52, 583, 566, 530],⟨areaIndex (0,2,9),true,(9841/100000)⟩⟩, .regular ⟨.polynomial 68,[32, 556, 567, 557, 35],⟨areaIndex (1,2,3),true,(23897/125000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(23897/125000)⟩, ⟨areaIndex (0,2,9),true,(9841/100000)⟩, ⟨areaIndex (0,5,9),true,(56283/500000)⟩,
   ⟨areaIndex (0,1,9),true,(60139/500000)⟩, ⟨areaIndex (0,2,5),true,(107367/1000000)⟩, ⟨areaIndex (4,5,7),true,(30921/100000)⟩,
   ⟨areaIndex (3,4,5),true,(17531/62500)⟩, ⟨areaIndex (1,4,5),true,(80721/200000)⟩, ⟨areaIndex (1,3,4),true,(9949/31250)⟩,
   ⟨areaIndex (1,2,4),true,(44003/100000)⟩, ⟨areaIndex (0,4,7),true,(159713/500000)⟩, ⟨areaIndex (0,2,8),true,(198921/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 10,[33, 54, 568, 556, 532],⟨areaIndex (2,5,9),true,(28611/250000)⟩⟩, .regular ⟨.polynomial 72,[581, 21, 579, 14, 534],⟨areaIndex (4,5,8),true,(9451/100000)⟩⟩,
   .regular ⟨.polynomial 55,[558, 550, 56, 8, 490],⟨areaIndex (2,3,4),true,(63629/500000)⟩⟩, .regular ⟨.polynomial 12,[559, 544, 53, 1, 20],⟨areaIndex (2,4,8),true,(177579/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[2, 27, 17, 545, 21],⟨areaIndex (4,8,9),true,(47429/250000)⟩⟩, .regular ⟨.polynomial 56,[561, 542, 4, 10, 493],⟨areaIndex (2,5,7),true,(15869/125000)⟩⟩,
   .regular ⟨.polynomial 57,[539, 41, 8, 554, 19],⟨areaIndex (0,3,9),false,(366981/500000)⟩⟩, .regular ⟨.polynomial 58,[21, 544, 9, 30, 495],⟨areaIndex (0,7,9),true,(116553/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[565, 21, 7, 556, 43],⟨areaIndex (2,4,9),true,(63529/500000)⟩⟩, .regular ⟨.polynomial 20,[591, 32, 33, 557, 590, 22, 542],⟨areaIndex (3,5,7),true,(54577/500000)⟩⟩,
   .regular ⟨.polynomial 23,[551, 9, 563, 23, 6, 547, 25],⟨areaIndex (2,4,7),true,(46073/250000)⟩⟩, .regular ⟨.polynomial 25,[24, 564, 10, 552, 2, 38, 43],⟨areaIndex (7,8,9),true,(105017/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(105017/1000000)⟩, ⟨areaIndex (2,4,7),true,(46073/250000)⟩, ⟨areaIndex (3,5,7),true,(54577/500000)⟩,
   ⟨areaIndex (2,4,9),true,(63529/500000)⟩, ⟨areaIndex (0,7,9),true,(116553/1000000)⟩, ⟨areaIndex (0,3,9),false,(366981/500000)⟩,
   ⟨areaIndex (2,5,7),true,(15869/125000)⟩, ⟨areaIndex (4,8,9),true,(47429/250000)⟩, ⟨areaIndex (2,4,8),true,(177579/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(63629/500000)⟩, ⟨areaIndex (4,5,8),true,(9451/100000)⟩, ⟨areaIndex (2,5,9),true,(28611/250000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 70,[21, 549, 19, 37, 45, 35, 44],⟨areaIndex (1,7,9),true,(17911/125000)⟩⟩, .regular ⟨.polynomial 71,[548, 591, 9],⟨areaIndex (0,2,8),false,(305499/500000)⟩⟩,
   .regular ⟨.polynomial 30,[595, 6, 42],⟨areaIndex (0,3,9),true,(18069/50000)⟩⟩, .regular ⟨.polynomial 73,[37, 7, 3],⟨areaIndex (0,8,9),true,(88749/250000)⟩⟩,
   .regular ⟨.polynomial 31,[34, 579, 5],⟨areaIndex (1,2,4),true,(440217/1000000)⟩⟩, .regular ⟨.polynomial 74,[566, 564, 15],⟨areaIndex (3,4,5),true,(28051/100000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 46, 555],⟨areaIndex (3,5,9),true,(353981/1000000)⟩⟩, .regular ⟨.polynomial 75,[17, 560, 46],⟨areaIndex (4,5,7),true,(38653/125000)⟩⟩,
   .regular ⟨.polynomial 34,[47, 557, 8],⟨areaIndex (5,8,9),true,(319731/1000000)⟩⟩, .regular ⟨.polynomial 36,[29],⟨areaIndex (0,1,4),false,(21301/31250)⟩⟩,
   .regular ⟨.polynomial 39,[4],⟨areaIndex (3,5,9),false,(599627/1000000)⟩⟩, .regular ⟨.polynomial 39,[4],⟨areaIndex (3,4,5),false,(131539/250000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(131539/250000)⟩, ⟨areaIndex (3,5,9),false,(599627/1000000)⟩, ⟨areaIndex (0,1,4),false,(21301/31250)⟩,
   ⟨areaIndex (5,8,9),true,(319731/1000000)⟩, ⟨areaIndex (4,5,7),true,(38653/125000)⟩, ⟨areaIndex (3,5,9),true,(353981/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(28051/100000)⟩, ⟨areaIndex (1,2,4),true,(440217/1000000)⟩, ⟨areaIndex (0,8,9),true,(88749/250000)⟩,
   ⟨areaIndex (0,3,9),true,(18069/50000)⟩, ⟨areaIndex (0,2,8),false,(305499/500000)⟩, ⟨areaIndex (1,7,9),true,(17911/125000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 41,[24],⟨areaIndex (1,2,5),true,(23897/125000)⟩⟩, .regular ⟨.polynomial 43,[22],⟨areaIndex (2,4,5),false,(436371/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[4, 588, 604, 42, 562, 557],⟨areaIndex (1,8,9),false,(182521/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[562, 23, 605, 38, 31, 1],⟨areaIndex (2,5,8),false,(36453/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[14, 581, 50, 47, 13, 585, 49],⟨areaIndex (3,7,9),true,(3799/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[22, 0, 21, 610, 604, 576, 8],⟨areaIndex (5,7,8),true,(1902/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,4,5, false⟩,[563, 25, 14, 608, 610, 43],⟨areaIndex (4,5,8),true,(47261/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[4, 19, 18, 592, 618, 606, 33],⟨areaIndex (0,5,7),true,(23873/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[4, 2, 585, 26, 23, 45, 27],⟨areaIndex (4,7,9),true,(232823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[9, 2, 580, 582, 614, 43, 1],⟨areaIndex (0,7,8),true,(66731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[51, 4, 575, 3, 582, 15, 5],⟨areaIndex (3,8,9),true,(39419/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[52, 5, 576, 4, 48, 2],⟨areaIndex (4,8,9),true,(189747/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(189747/1000000)⟩, ⟨areaIndex (3,8,9),true,(39419/250000)⟩, ⟨areaIndex (0,7,8),true,(66731/500000)⟩,
   ⟨areaIndex (4,7,9),true,(232823/1000000)⟩, ⟨areaIndex (0,5,7),true,(23873/250000)⟩, ⟨areaIndex (4,5,8),true,(47261/500000)⟩,
   ⟨areaIndex (5,7,8),true,(1902/15625)⟩, ⟨areaIndex (3,7,9),true,(3799/25000)⟩, ⟨areaIndex (2,5,8),false,(36453/62500)⟩,
   ⟨areaIndex (1,8,9),false,(182521/250000)⟩, ⟨areaIndex (2,4,5),false,(436371/500000)⟩, ⟨areaIndex (1,2,5),true,(23897/125000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[524, 573, 3, 16, 621, 40, 37],⟨areaIndex (0,2,7),true,(42857/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[525, 574, 4, 17, 20, 12, 605],⟨areaIndex (1,2,7),true,(81531/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[526, 575, 5, 18, 526],⟨areaIndex (4,5,7),false,(230657/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[527, 18, 3, 8, 51, 626, 42],⟨areaIndex (0,1,8),true,(112811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[528, 19, 4, 9, 528],⟨areaIndex (5,8,9),false,(125717/250000)⟩⟩, .regular ⟨.polynomial 66,[582, 29],⟨areaIndex (0,4,9),true,(704867/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[583, 30],⟨areaIndex (4,5,9),true,(704867/1000000)⟩⟩, .regular ⟨.polynomial 44,[3, 621, 605],⟨areaIndex (0,1,4),true,(205811/500000)⟩⟩,
   .regular ⟨.polynomial 45,[7, 10, 597],⟨areaIndex (0,2,8),true,(39789/100000)⟩⟩, .regular ⟨.polynomial 77,[594, 592, 14],⟨areaIndex (3,4,5),true,(140261/500000)⟩⟩,
   .regular ⟨.polynomial 51,[15, 587, 16],⟨areaIndex (4,5,7),true,(1237/4000)⟩⟩, .regular ⟨.polynomial 52,[637, 627, 634, 632, 25],⟨areaIndex (0,2,5),true,(6711/62500)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(6711/62500)⟩, ⟨areaIndex (4,5,7),true,(1237/4000)⟩, ⟨areaIndex (3,4,5),true,(140261/500000)⟩,
   ⟨areaIndex (0,2,8),true,(39789/100000)⟩, ⟨areaIndex (0,1,4),true,(205811/500000)⟩, ⟨areaIndex (4,5,9),true,(704867/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(704867/1000000)⟩, ⟨areaIndex (5,8,9),false,(125717/250000)⟩, ⟨areaIndex (0,1,8),true,(112811/500000)⟩,
   ⟨areaIndex (4,5,7),false,(230657/500000)⟩, ⟨areaIndex (1,2,7),true,(81531/500000)⟩, ⟨areaIndex (0,2,7),true,(42857/250000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 5,[638, 6, 4, 49, 583],⟨areaIndex (0,1,9),true,(120307/1000000)⟩⟩, .regular ⟨.polynomial 53,[636, 7, 0, 629, 27],⟨areaIndex (0,5,9),true,(14073/125000)⟩⟩,
   .regular ⟨.polynomial 10,[25, 41, 618, 606, 582],⟨areaIndex (2,5,9),true,(28623/250000)⟩⟩, .regular ⟨.polynomial 72,[631, 15, 629, 8, 584],⟨areaIndex (4,5,8),true,(94529/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[608, 600, 43, 6, 540],⟨areaIndex (2,3,4),true,(127277/1000000)⟩⟩, .regular ⟨.polynomial 12,[609, 594, 42, 1, 14],⟨areaIndex (2,4,8),true,(22209/125000)⟩⟩,
   .regular ⟨.polynomial 13,[2, 21, 11, 595, 15],⟨areaIndex (4,8,9),true,(11863/62500)⟩⟩, .regular ⟨.polynomial 56,[611, 592, 4, 8, 543],⟨areaIndex (2,5,7),true,(126977/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[589, 33, 6, 604, 13],⟨areaIndex (0,3,9),false,(5871/8000)⟩⟩, .regular ⟨.polynomial 58,[15, 594, 7, 24, 545],⟨areaIndex (0,7,9),true,(5829/50000)⟩⟩,
   .regular ⟨.polynomial 60,[615, 15, 7, 606, 35],⟨areaIndex (2,4,9),true,(127079/1000000)⟩⟩, .regular ⟨.polynomial 23,[600, 8, 612, 16, 5, 596, 18],⟨areaIndex (2,4,7),true,(18439/100000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(18439/100000)⟩, ⟨areaIndex (2,4,9),true,(127079/1000000)⟩, ⟨areaIndex (0,7,9),true,(5829/50000)⟩,
   ⟨areaIndex (0,3,9),false,(5871/8000)⟩, ⟨areaIndex (2,5,7),true,(126977/1000000)⟩, ⟨areaIndex (4,8,9),true,(11863/62500)⟩,
   ⟨areaIndex (2,4,8),true,(22209/125000)⟩, ⟨areaIndex (2,3,4),true,(127277/1000000)⟩, ⟨areaIndex (4,5,8),true,(94529/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(28623/250000)⟩, ⟨areaIndex (0,5,9),true,(14073/125000)⟩, ⟨areaIndex (0,1,9),true,(120307/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 25,[17, 613, 9, 601, 1, 30, 34],⟨areaIndex (7,8,9),true,(26259/250000)⟩⟩, .regular ⟨.polynomial 71,[596, 639, 7],⟨areaIndex (0,2,8),false,(122181/200000)⟩⟩,
   .regular ⟨.polynomial 30,[643, 4, 33],⟨areaIndex (0,3,9),true,(18077/50000)⟩⟩, .regular ⟨.polynomial 73,[29, 5, 2],⟨areaIndex (0,8,9),true,(177539/500000)⟩⟩,
   .regular ⟨.polynomial 31,[26, 627, 4],⟨areaIndex (1,2,4),true,(110113/250000)⟩⟩, .regular ⟨.polynomial 75,[13, 606, 35],⟨areaIndex (4,5,7),true,(309257/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[36, 603, 5],⟨areaIndex (5,8,9),true,(79941/250000)⟩⟩, .regular ⟨.polynomial 43,[14],⟨areaIndex (2,4,5),false,(872723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[603, 14, 646, 23, 20, 0],⟨areaIndex (2,5,8),false,(58313/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[7, 622, 35, 32, 6, 626, 34],⟨areaIndex (3,7,9),true,(152029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[13, 0, 12, 651, 645, 617, 3],⟨areaIndex (5,7,8),true,(15217/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,4,5, false⟩,[604, 16, 7, 649, 651, 28],⟨areaIndex (4,5,8),true,(11817/125000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(11817/125000)⟩, ⟨areaIndex (5,7,8),true,(15217/125000)⟩, ⟨areaIndex (3,7,9),true,(152029/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(58313/100000)⟩, ⟨areaIndex (2,4,5),false,(872723/1000000)⟩, ⟨areaIndex (5,8,9),true,(79941/250000)⟩,
   ⟨areaIndex (4,5,7),true,(309257/1000000)⟩, ⟨areaIndex (1,2,4),true,(110113/250000)⟩, ⟨areaIndex (0,8,9),true,(177539/500000)⟩,
   ⟨areaIndex (0,3,9),true,(18077/50000)⟩, ⟨areaIndex (0,2,8),false,(122181/200000)⟩, ⟨areaIndex (7,8,9),true,(26259/250000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[3, 1, 625, 16, 13, 29, 17],⟨areaIndex (4,7,9),true,(116443/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[34, 2, 614, 1, 629, 13],⟨areaIndex (2,4,8),true,(35539/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,9, false⟩,[562, 611, 1, 8, 32, 24],⟨areaIndex (0,7,9),true,(116589/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(116589/1000000)⟩, ⟨areaIndex (2,4,8),true,(35539/200000)⟩, ⟨areaIndex (4,7,9),true,(116443/500000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(704867/1000000)⟩, ⟨areaIndex (0,7,9),true,(116589/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(110113/250000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(18439/100000)⟩,
   ⟨areaIndex (2,4,8),true,(35539/200000)⟩, ⟨areaIndex (4,5,7),true,(309257/1000000)⟩, ⟨areaIndex (4,5,9),true,(704867/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(79941/250000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hb21 := replay_sound hs hx hr hb20 steps20_checked
  have hb22 := replay_sound hs hx hr hb21 steps21_checked
  have hb23 := replay_sound hs hx hr hb22 steps22_checked
  have hb24 := replay_sound hs hx hr hb23 steps23_checked
  have hb25 := replay_sound hs hx hr hb24 steps24_checked
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hsub : exported.all (state50.contains) = true := by decide +kernel
  intro e he
  exact hb51 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpmmmpmStage0
