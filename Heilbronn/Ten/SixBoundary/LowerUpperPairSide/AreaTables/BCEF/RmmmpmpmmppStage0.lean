module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmmmpmpmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmpmpmmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((28387/200000),(7689/10000)), ((108377/1000000),(201211/500000)), ((58071/125000),(881577/1000000)), ((151971/250000),(907/1000)), ((108377/1000000),(834863/1000000)), ((151971/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((5143/15625),(391483/500000)), ((120279/1000000),(557771/1000000)), ((27321/100000),(443229/500000)), ((180419/500000),(798329/1000000)), ((802377/1000000),(1)), ((120279/1000000),(556159/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (0,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false, Bracket.fact (4,8,9) true,
   Bracket.fact (5,8,9) true, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (4,7,9) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,7,9),false,(11686289663/31250000000)⟩, ⟨areaIndex (2,5,9),false,(99225709289/125000000000)⟩, ⟨areaIndex (2,3,5),false,(119599397/125000000)⟩,
   ⟨areaIndex (1,5,9),false,(951897843943/1000000000000)⟩, ⟨areaIndex (1,4,9),false,(891623/1000000)⟩, ⟨areaIndex (1,2,9),false,(1075055347/2500000000)⟩,
   ⟨areaIndex (1,2,4),false,(1933/2500)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩,
   ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (0,1,2),false,(14862837/25000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(151971/250000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(1158054197/10000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (11686289663/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (99225709289/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (119599397/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (951897843943/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (891623/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (1075055347/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (1933/2500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8906457837/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (4122372391/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (14862837/25000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (151971/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (1158054197/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(2,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,5,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,5,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,5,8,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,5,7,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨7,1,2,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨7,1,4,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨8,0,2,5,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨8,1,4,7,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨9,1,2,5,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,1,3,4,5⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,1,4,5,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 1 2 5 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 3 2 4 5 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 3 2 5 7 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 4 1 3 7 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 7 1 3 5 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 7 1 5 8 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 5 9 2 3 7 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,1,3,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,5,8,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,2,3,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,2,5,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (1,3,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,3,4,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,4,5,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,4,8,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,5,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (4,7,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (5,7,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def terms33 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (0,1,3) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,5,9) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (1,3,4) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,3,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (2,3,4) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,4,5) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (3,4,7) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨5,1,2,8,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 1 3 0 2 7 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 2 5 0 1 3 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 2 5 0 3 4 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 2 5 1 3 4 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 5 9 1 4 7 8

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 7 8 2 3 5 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (0,3,7,8)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (1,2,7,8)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (1,7,8,9)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (3,5,7,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def terms61 : SignedPoly := [((-1),[(3,4,7),(0,3,7)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(0,3,4)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 0) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation62 : Relation := .fan (0,2,4) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (1,2,8) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (2,4,9) 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 1 3 2 7 8 9

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 2 4 0 3 7 8

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 2 4 3 5 8 9

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (0,2,7,8)

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .fan (0,2,8) 7

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .fan (1,2,4) 7

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 2 4 1 5 8 9

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 2 4 0 5 8 9

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 8 9 2 3 4 5

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .fan (0,1,9) 7

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (1,2,4,7)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (1,3,4,8)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (1,4,5,9)

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .affine (1,5,8,9)

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .affine (2,5,8,9)

def clause83 : Clause := [(relation83.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   clause33_holds S hbox hs,
   clause34_holds S hbox hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   clause61_holds S hs,
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 25],⟨areaIndex (7,8,9),false,(48489/250000)⟩⟩, .regular ⟨.polynomial 1,[4, 38, 13],⟨areaIndex (1,5,8),false,(289949/500000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 30, 26],⟨areaIndex (5,7,9),false,(303903/500000)⟩⟩, .regular ⟨.polynomial 3,[4, 26, 15],⟨areaIndex (2,5,8),false,(303903/500000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 31, 16],⟨areaIndex (2,8,9),false,(210903/500000)⟩⟩, .regular ⟨.polynomial 4,[39, 31, 38, 32, 7],⟨areaIndex (2,8,9),true,(3783/40000)⟩⟩,
   .regular ⟨.polynomial 5,[34, 0, 32, 31, 2],⟨areaIndex (2,7,9),true,(120659/1000000)⟩⟩, .regular ⟨.polynomial 6,[39, 25, 33, 29, 9],⟨areaIndex (4,5,9),true,(3783/40000)⟩⟩,
   .regular ⟨.polynomial 7,[43, 20, 35, 26, 9],⟨areaIndex (3,5,8),true,(113993/1000000)⟩⟩, .regular ⟨.polynomial 8,[48, 2, 47, 34, 8],⟨areaIndex (1,2,7),true,(102447/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[49, 24, 48, 25, 9],⟨areaIndex (1,4,7),true,(17837/100000)⟩⟩, .regular ⟨.polynomial 10,[66, 23, 59, 38, 6],⟨areaIndex (0,5,8),true,(30757/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(30757/250000)⟩, ⟨areaIndex (1,4,7),true,(17837/100000)⟩, ⟨areaIndex (1,2,7),true,(102447/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(113993/1000000)⟩, ⟨areaIndex (4,5,9),true,(3783/40000)⟩, ⟨areaIndex (2,7,9),true,(120659/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(3783/40000)⟩, ⟨areaIndex (2,8,9),false,(210903/500000)⟩, ⟨areaIndex (2,5,8),false,(303903/500000)⟩,
   ⟨areaIndex (5,7,9),false,(303903/500000)⟩, ⟨areaIndex (1,5,8),false,(289949/500000)⟩, ⟨areaIndex (7,8,9),false,(48489/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[51, 25, 49, 27, 11],⟨areaIndex (1,4,8),true,(17837/100000)⟩⟩, .regular ⟨.polynomial 12,[60, 25, 50, 39, 16],⟨areaIndex (2,8,9),true,(13281/62500)⟩⟩,
   .regular ⟨.polynomial 13,[56, 6, 54, 33, 18],⟨areaIndex (3,5,9),true,(5099/50000)⟩⟩, .regular ⟨.polynomial 14,[56, 27, 52, 7, 18],⟨areaIndex (4,8,9),true,(95523/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[43, 74, 28, 76, 2, 75, 17],⟨areaIndex (0,1,8),true,(133851/1000000)⟩⟩, .regular ⟨.polynomial 16,[49, 61, 45, 63, 48, 62, 24],⟨areaIndex (4,5,7),true,(31247/200000)⟩⟩,
   .regular ⟨.polynomial 17,[46, 61, 43, 63, 45, 62, 25],⟨areaIndex (5,7,8),true,(13131/100000)⟩⟩, .regular ⟨.polynomial 18,[63, 48, 57, 55, 61, 50, 25],⟨areaIndex (3,7,9),true,(100673/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[65, 45, 11, 10, 63, 48, 18],⟨areaIndex (2,3,7),true,(132541/1000000)⟩⟩, .regular ⟨.polynomial 20,[33, 11, 58, 49, 61, 46, 21],⟨areaIndex (1,5,8),true,(267451/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 34, 39, 48, 47, 7, 19],⟨areaIndex (2,3,8),true,(17759/125000)⟩⟩, .regular ⟨.polynomial 22,[6, 74, 66],⟨areaIndex (0,1,3),true,(319851/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(319851/1000000)⟩, ⟨areaIndex (2,3,8),true,(17759/125000)⟩, ⟨areaIndex (1,5,8),true,(267451/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(132541/1000000)⟩, ⟨areaIndex (3,7,9),true,(100673/1000000)⟩, ⟨areaIndex (5,7,8),true,(13131/100000)⟩,
   ⟨areaIndex (4,5,7),true,(31247/200000)⟩, ⟨areaIndex (0,1,8),true,(133851/1000000)⟩, ⟨areaIndex (4,8,9),true,(95523/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(5099/50000)⟩, ⟨areaIndex (2,8,9),true,(13281/62500)⟩, ⟨areaIndex (1,4,8),true,(17837/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[12, 72, 36],⟨areaIndex (0,5,9),true,(77257/250000)⟩⟩, .regular ⟨.polynomial 24,[15, 69, 4],⟨areaIndex (1,2,3),true,(81997/250000)⟩⟩,
   .regular ⟨.polynomial 25,[31, 29, 52],⟨areaIndex (1,2,5),false,(8599/12500)⟩⟩, .regular ⟨.polynomial 26,[71, 65, 7],⟨areaIndex (1,3,9),true,(286673/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 58, 48],⟨areaIndex (2,3,4),true,(41009/125000)⟩⟩, .regular ⟨.polynomial 28,[60, 57, 11],⟨areaIndex (2,4,5),true,(68447/200000)⟩⟩,
   .regular ⟨.polynomial 29,[60, 16, 14],⟨areaIndex (2,4,9),true,(401019/1000000)⟩⟩, .regular ⟨.polynomial 30,[59, 56, 12],⟨areaIndex (2,5,8),true,(31731/100000)⟩⟩,
   .regular ⟨.polynomial 31,[47, 16, 43],⟨areaIndex (4,7,9),true,(281523/1000000)⟩⟩, .regular ⟨.polynomial 32,[14, 45, 44],⟨areaIndex (5,7,9),true,(31731/100000)⟩⟩,
   .regular ⟨.polynomial 33,[4],⟨areaIndex (2,4,9),false,(131553/200000)⟩⟩, .regular ⟨.polynomial 33,[4],⟨areaIndex (2,4,5),false,(598981/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(598981/1000000)⟩, ⟨areaIndex (2,4,9),false,(131553/200000)⟩, ⟨areaIndex (5,7,9),true,(31731/100000)⟩,
   ⟨areaIndex (4,7,9),true,(281523/1000000)⟩, ⟨areaIndex (2,5,8),true,(31731/100000)⟩, ⟨areaIndex (2,4,9),true,(401019/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(68447/200000)⟩, ⟨areaIndex (2,3,4),true,(41009/125000)⟩, ⟨areaIndex (1,3,9),true,(286673/1000000)⟩,
   ⟨areaIndex (1,2,5),false,(8599/12500)⟩, ⟨areaIndex (1,2,3),true,(81997/250000)⟩, ⟨areaIndex (0,5,9),true,(77257/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[62],⟨areaIndex (4,5,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 35,[11],⟨areaIndex (1,2,5),true,(81997/250000)⟩⟩,
   .regular ⟨.polynomial 35,[11],⟨areaIndex (1,2,3),false,(8599/12500)⟩⟩, .regular ⟨.polynomial 36,[61],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 36,[75],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 37,[11],⟨areaIndex (2,3,4),false,(131553/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[51, 85, 93, 25, 52, 3],⟨areaIndex (1,2,8),false,(149947/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[51, 22, 95, 99, 93, 13, 65],⟨areaIndex (4,5,7),true,(85537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[1, 69, 83, 34, 16, 77, 60],⟨areaIndex (3,7,9),true,(123029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[49, 12, 83, 34, 104, 95, 20],⟨areaIndex (0,5,7),true,(17027/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[49, 58, 83, 24, 8, 47],⟨areaIndex (2,5,8),false,(56443/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[7, 38, 15, 24, 107, 23, 106],⟨areaIndex (0,1,8),true,(86181/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(86181/500000)⟩, ⟨areaIndex (2,5,8),false,(56443/125000)⟩, ⟨areaIndex (0,5,7),true,(17027/125000)⟩,
   ⟨areaIndex (3,7,9),true,(123029/1000000)⟩, ⟨areaIndex (4,5,7),true,(85537/500000)⟩, ⟨areaIndex (1,2,8),false,(149947/250000)⟩,
   ⟨areaIndex (2,3,4),false,(131553/200000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,3),false,(8599/12500)⟩, ⟨areaIndex (1,2,5),true,(81997/250000)⟩, ⟨areaIndex (4,5,9),false,(153/500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[12, 4, 76, 79, 56, 102, 101],⟨areaIndex (0,3,7),false,(72707/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 5, 77, 80, 7, 8],⟨areaIndex (3,4,7),false,(250511/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[3, 31, 75, 78, 85, 27],⟨areaIndex (2,3,7),true,(172197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[4, 32, 76, 79, 77, 37],⟨areaIndex (2,7,9),true,(186701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,9, false⟩,[53, 18, 0, 80, 17, 15],⟨areaIndex (4,7,9),false,(497969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,5,9, false⟩,[54, 19, 1, 81, 54],⟨areaIndex (5,7,9),false,(102821/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,2, true⟩,[55, 66, 40, 22, 27, 59],⟨areaIndex (1,2,8),false,(126059/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[56, 67, 41, 23, 26, 77, 74],⟨areaIndex (3,4,8),true,(6027/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,3, false⟩,[6, 71, 73, 0, 110, 7],⟨areaIndex (0,3,8),false,(172113/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[4, 68, 41, 72, 107, 11, 32],⟨areaIndex (0,5,8),true,(28327/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,3,4, false⟩,[4, 69, 70, 39, 80, 79, 77],⟨areaIndex (3,4,8),true,(63323/500000)⟩⟩, .regular ⟨.polynomial 38,[98, 40],⟨areaIndex (1,5,9),true,(18279/25000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(18279/25000)⟩, ⟨areaIndex (3,4,8),true,(63323/500000)⟩, ⟨areaIndex (0,5,8),true,(28327/200000)⟩,
   ⟨areaIndex (0,3,8),false,(172113/500000)⟩, ⟨areaIndex (3,4,8),true,(6027/50000)⟩, ⟨areaIndex (1,2,8),false,(126059/250000)⟩,
   ⟨areaIndex (5,7,9),false,(102821/200000)⟩, ⟨areaIndex (4,7,9),false,(497969/1000000)⟩, ⟨areaIndex (2,7,9),true,(186701/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(172197/1000000)⟩, ⟨areaIndex (3,4,7),false,(250511/500000)⟩, ⟨areaIndex (0,3,7),false,(72707/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[12, 111, 103],⟨areaIndex (0,1,3),true,(179181/500000)⟩⟩, .regular ⟨.polynomial 40,[3, 109, 73],⟨areaIndex (0,5,9),true,(65527/200000)⟩⟩,
   .regular ⟨.polynomial 41,[105, 49, 3],⟨areaIndex (1,3,4),true,(6219/15625)⟩⟩, .regular ⟨.polynomial 42,[107, 101, 18],⟨areaIndex (1,3,9),true,(309029/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[41, 94, 5],⟨areaIndex (2,3,4),true,(180859/500000)⟩⟩, .regular ⟨.polynomial 44,[96, 93, 21],⟨areaIndex (2,4,5),true,(178537/500000)⟩⟩,
   .regular ⟨.polynomial 45,[7, 83, 81],⟨areaIndex (3,4,7),true,(156323/500000)⟩⟩, .regular ⟨.polynomial 46,[102, 86, 100, 89, 25],⟨areaIndex (3,5,9),true,(13909/125000)⟩⟩,
   .regular ⟨.polynomial 47,[127, 94, 6, 30, 71],⟨areaIndex (0,2,5),true,(90347/500000)⟩⟩, .regular ⟨.polynomial 48,[0, 91, 119, 104, 33],⟨areaIndex (0,3,5),true,(2122/15625)⟩⟩,
   .regular ⟨.polynomial 49,[1, 82, 8, 38, 71],⟨areaIndex (0,5,8),true,(30427/200000)⟩⟩, .regular ⟨.polynomial 50,[33, 83, 11, 39, 72],⟨areaIndex (1,5,8),true,(165347/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(165347/500000)⟩, ⟨areaIndex (0,5,8),true,(30427/200000)⟩, ⟨areaIndex (0,3,5),true,(2122/15625)⟩,
   ⟨areaIndex (0,2,5),true,(90347/500000)⟩, ⟨areaIndex (3,5,9),true,(13909/125000)⟩, ⟨areaIndex (3,4,7),true,(156323/500000)⟩,
   ⟨areaIndex (2,4,5),true,(178537/500000)⟩, ⟨areaIndex (2,3,4),true,(180859/500000)⟩, ⟨areaIndex (1,3,9),true,(309029/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(6219/15625)⟩, ⟨areaIndex (0,5,9),true,(65527/200000)⟩, ⟨areaIndex (0,1,3),true,(179181/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 6,[6, 4, 98, 94, 32],⟨areaIndex (4,5,9),true,(57483/500000)⟩⟩, .regular ⟨.polynomial 7,[108, 85, 41, 5, 74],⟨areaIndex (3,5,8),true,(62893/500000)⟩⟩,
   .regular ⟨.polynomial 8,[113, 22, 112, 99, 73],⟨areaIndex (1,2,7),true,(134113/1000000)⟩⟩, .regular ⟨.polynomial 13,[11, 2, 15, 94, 79],⟨areaIndex (3,5,9),true,(116109/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[117, 88, 113, 3, 79],⟨areaIndex (4,8,9),true,(101499/1000000)⟩⟩, .regular ⟨.polynomial 51,[133, 120, 102, 16, 132, 121, 38],⟨areaIndex (0,7,8),true,(98737/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 122, 106, 15, 109, 123, 39],⟨areaIndex (4,5,7),true,(9213/50000)⟩⟩, .regular ⟨.polynomial 17,[107, 122, 104, 124, 47, 123, 40],⟨areaIndex (5,7,8),true,(137649/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[124, 49, 118, 15, 16, 111, 86],⟨areaIndex (3,7,9),true,(128911/1000000)⟩⟩, .regular ⟨.polynomial 52,[20, 49, 124, 12, 132, 43, 41],⟨areaIndex (0,1,8),true,(177529/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[136, 110, 15, 13, 134, 16, 42],⟨areaIndex (0,4,7),true,(91999/500000)⟩⟩, .regular ⟨.polynomial 54,[20, 111, 16, 45, 127, 17, 43],⟨areaIndex (1,4,7),true,(95241/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(95241/500000)⟩, ⟨areaIndex (0,4,7),true,(91999/500000)⟩, ⟨areaIndex (0,1,8),true,(177529/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(128911/1000000)⟩, ⟨areaIndex (5,7,8),true,(137649/1000000)⟩, ⟨areaIndex (4,5,7),true,(9213/50000)⟩,
   ⟨areaIndex (0,7,8),true,(98737/1000000)⟩, ⟨areaIndex (4,8,9),true,(101499/1000000)⟩, ⟨areaIndex (3,5,9),true,(116109/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(134113/1000000)⟩, ⟨areaIndex (3,5,8),true,(62893/500000)⟩, ⟨areaIndex (4,5,9),true,(57483/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 55,[0, 96, 99, 24, 123, 11, 30],⟨areaIndex (1,4,8),true,(187519/1000000)⟩⟩, .regular ⟨.polynomial 21,[34, 97, 102, 111, 110, 9, 31],⟨areaIndex (2,3,8),true,(5553/31250)⟩⟩,
   .regular ⟨.polynomial 56,[10, 111, 112, 103, 119, 6, 46],⟨areaIndex (7,8,9),true,(97179/1000000)⟩⟩, .regular ⟨.polynomial 22,[5, 138, 130],⟨areaIndex (0,1,3),true,(363529/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[139, 10, 105],⟨areaIndex (0,3,7),true,(284737/1000000)⟩⟩, .regular ⟨.polynomial 23,[18, 137, 101],⟨areaIndex (0,5,9),true,(67627/200000)⟩⟩,
   .regular ⟨.polynomial 24,[15, 134, 39],⟨areaIndex (1,2,3),true,(39931/100000)⟩⟩, .regular ⟨.polynomial 58,[16, 130, 116],⟨areaIndex (1,2,8),true,(320113/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[136, 130, 11],⟨areaIndex (1,3,9),true,(314911/1000000)⟩⟩, .regular ⟨.polynomial 59,[132, 131, 6],⟨areaIndex (1,8,9),true,(283179/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 124, 35],⟨areaIndex (2,3,4),true,(198671/500000)⟩⟩, .regular ⟨.polynomial 28,[126, 123, 16],⟨areaIndex (2,4,5),true,(18513/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(18513/50000)⟩, ⟨areaIndex (2,3,4),true,(198671/500000)⟩, ⟨areaIndex (1,8,9),true,(283179/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(314911/1000000)⟩, ⟨areaIndex (1,2,8),true,(320113/1000000)⟩, ⟨areaIndex (1,2,3),true,(39931/100000)⟩,
   ⟨areaIndex (0,5,9),true,(67627/200000)⟩, ⟨areaIndex (0,3,7),true,(284737/1000000)⟩, ⟨areaIndex (0,1,3),true,(363529/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(97179/1000000)⟩, ⟨areaIndex (2,3,8),true,(5553/31250)⟩, ⟨areaIndex (1,4,8),true,(187519/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 29,[126, 82, 19],⟨areaIndex (2,4,9),true,(81399/200000)⟩⟩, .regular ⟨.polynomial 30,[125, 122, 17],⟨areaIndex (2,5,8),true,(323649/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[24, 115, 18],⟨areaIndex (3,5,7),true,(71287/200000)⟩⟩, .regular ⟨.polynomial 32,[19, 111, 12],⟨areaIndex (5,7,9),true,(81957/250000)⟩⟩,
   .regular ⟨.polynomial 33,[4],⟨areaIndex (2,4,9),false,(31487/50000)⟩⟩, .regular ⟨.polynomial 33,[4],⟨areaIndex (2,4,5),false,(118601/200000)⟩⟩,
   .support 61 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [35, 53] ⟨areaIndex (0,3,4),true,(67441/500000)⟩, .regular ⟨.polynomial 35,[12],⟨areaIndex (1,2,5),true,(39931/100000)⟩⟩,
   .regular ⟨.polynomial 37,[8],⟨areaIndex (2,3,4),false,(31487/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[50, 130, 144, 30, 12, 138, 121],⟨areaIndex (3,7,9),true,(16741/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[109, 118, 12, 34, 2, 107],⟨areaIndex (2,5,8),false,(441091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,2,9, false⟩,[110, 119, 13, 35, 154, 133],⟨areaIndex (2,8,9),true,(215543/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(215543/1000000)⟩, ⟨areaIndex (2,5,8),false,(441091/1000000)⟩, ⟨areaIndex (3,7,9),true,(16741/125000)⟩,
   ⟨areaIndex (2,3,4),false,(31487/50000)⟩, ⟨areaIndex (1,2,5),true,(39931/100000)⟩, ⟨areaIndex (0,3,4),true,(67441/500000)⟩,
   ⟨areaIndex (2,4,5),false,(118601/200000)⟩, ⟨areaIndex (2,4,9),false,(31487/50000)⟩, ⟨areaIndex (5,7,9),true,(81957/250000)⟩,
   ⟨areaIndex (3,5,7),true,(71287/200000)⟩, ⟨areaIndex (2,5,8),true,(323649/1000000)⟩, ⟨areaIndex (2,4,9),true,(81399/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,4,9, true⟩,[111, 120, 14, 36, 149, 35],⟨areaIndex (4,8,9),true,(25501/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[69, 10, 137, 58, 166, 40],⟨areaIndex (0,2,7),true,(21093/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[70, 36, 12, 24, 170, 22, 169],⟨areaIndex (0,1,8),true,(94767/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 32, 139, 142, 6, 70],⟨areaIndex (3,4,7),false,(30013/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,3, false⟩,[5, 32, 137, 140, 120, 42, 55],⟨areaIndex (0,3,7),false,(27951/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[6, 33, 138, 141, 9, 21],⟨areaIndex (1,2,7),true,(151683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[7, 34, 139, 142, 149, 28],⟨areaIndex (2,3,7),true,(183789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[8, 35, 140, 143, 141, 7],⟨areaIndex (2,7,9),true,(23971/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,5,9, false⟩,[117, 16, 0, 144, 117],⟨areaIndex (5,7,9),false,(254519/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[118, 129, 9, 19, 48, 27],⟨areaIndex (0,5,8),true,(159033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[119, 130, 10, 20, 23, 140, 137],⟨areaIndex (3,4,8),true,(25731/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,3, false⟩,[7, 134, 136, 0, 16, 6],⟨areaIndex (0,3,8),false,(79093/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(79093/250000)⟩, ⟨areaIndex (3,4,8),true,(25731/200000)⟩, ⟨areaIndex (0,5,8),true,(159033/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(254519/500000)⟩, ⟨areaIndex (2,7,9),true,(23971/125000)⟩, ⟨areaIndex (2,3,7),true,(183789/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(151683/1000000)⟩, ⟨areaIndex (0,3,7),false,(27951/50000)⟩, ⟨areaIndex (3,4,7),false,(30013/62500)⟩,
   ⟨areaIndex (0,1,8),true,(94767/500000)⟩, ⟨areaIndex (0,2,7),true,(21093/200000)⟩, ⟨areaIndex (4,8,9),true,(25501/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,3,4, false⟩,[3, 33, 132, 40, 142, 53, 139],⟨areaIndex (3,4,8),true,(16641/125000)⟩⟩, .regular ⟨.polynomial 38,[160, 41],⟨areaIndex (1,5,9),true,(737499/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[147, 35],⟨areaIndex (2,5,9),true,(697029/1000000)⟩⟩, .regular ⟨.polynomial 39,[12, 174, 166],⟨areaIndex (0,1,3),true,(187767/500000)⟩⟩,
   .regular ⟨.polynomial 62,[14, 41, 155],⟨areaIndex (0,2,4),true,(382463/1000000)⟩⟩, .regular ⟨.polynomial 40,[7, 173, 137],⟨areaIndex (0,5,9),true,(345033/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[12, 165, 151],⟨areaIndex (1,2,8),true,(337683/1000000)⟩⟩, .regular ⟨.polynomial 41,[170, 42, 6],⟨areaIndex (1,3,4),true,(413647/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[172, 166, 22],⟨areaIndex (1,3,9),true,(39991/125000)⟩⟩, .regular ⟨.polynomial 43,[43, 159, 8],⟨areaIndex (2,3,4),true,(25239/62500)⟩⟩,
   .regular ⟨.polynomial 64,[160, 22, 21],⟨areaIndex (2,4,9),true,(410547/1000000)⟩⟩, .regular ⟨.polynomial 45,[10, 148, 146],⟨areaIndex (3,4,7),true,(39891/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(39891/125000)⟩, ⟨areaIndex (2,4,9),true,(410547/1000000)⟩, ⟨areaIndex (2,3,4),true,(25239/62500)⟩,
   ⟨areaIndex (1,3,9),true,(39991/125000)⟩, ⟨areaIndex (1,3,4),true,(413647/1000000)⟩, ⟨areaIndex (1,2,8),true,(337683/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(345033/1000000)⟩, ⟨areaIndex (0,2,4),true,(382463/1000000)⟩, ⟨areaIndex (0,1,3),true,(187767/500000)⟩,
   ⟨areaIndex (2,5,9),true,(697029/1000000)⟩, ⟨areaIndex (1,5,9),true,(737499/1000000)⟩, ⟨areaIndex (3,4,8),true,(16641/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 65,[28, 157, 5, 160, 25],⟨areaIndex (1,2,7),true,(38847/250000)⟩⟩, .regular ⟨.polynomial 5,[161, 25, 10, 158, 26],⟨areaIndex (2,7,9),true,(192407/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[169, 153, 167, 156, 29],⟨areaIndex (3,5,9),true,(1816/15625)⟩⟩, .regular ⟨.polynomial 47,[194, 12, 9, 31, 138],⟨areaIndex (0,2,5),true,(53209/250000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 158, 186, 171, 34],⟨areaIndex (0,3,5),true,(142217/1000000)⟩⟩, .regular ⟨.polynomial 49,[1, 149, 11, 39, 138],⟨areaIndex (0,5,8),true,(165611/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[34, 150, 16, 40, 139],⟨areaIndex (1,5,8),true,(347473/1000000)⟩⟩, .regular ⟨.polynomial 6,[43, 4, 16, 161, 99],⟨areaIndex (4,5,9),true,(23783/200000)⟩⟩,
   .regular ⟨.polynomial 12,[187, 152, 46, 17, 143],⟨areaIndex (2,8,9),true,(54111/250000)⟩⟩, .regular ⟨.polynomial 14,[182, 153, 47, 1, 144],⟨areaIndex (4,8,9),true,(103179/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[175, 2, 19, 161, 41],⟨areaIndex (3,5,9),true,(60249/500000)⟩⟩, .regular ⟨.polynomial 16,[47, 187, 171, 15, 174, 188, 104],⟨areaIndex (4,5,7),true,(47039/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(47039/250000)⟩, ⟨areaIndex (3,5,9),true,(60249/500000)⟩, ⟨areaIndex (4,8,9),true,(103179/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(54111/250000)⟩, ⟨areaIndex (4,5,9),true,(23783/200000)⟩, ⟨areaIndex (1,5,8),true,(347473/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(165611/1000000)⟩, ⟨areaIndex (0,3,5),true,(142217/1000000)⟩, ⟨areaIndex (0,2,5),true,(53209/250000)⟩,
   ⟨areaIndex (3,5,9),true,(1816/15625)⟩, ⟨areaIndex (2,7,9),true,(192407/1000000)⟩, ⟨areaIndex (1,2,7),true,(38847/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 17,[172, 187, 169, 189, 46, 188, 105],⟨areaIndex (5,7,8),true,(69253/500000)⟩⟩, .regular ⟨.polynomial 67,[170, 16, 4, 189, 11, 188, 106],⟨areaIndex (7,8,9),true,(98523/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[57, 176, 163, 21, 197, 177, 41],⟨areaIndex (0,7,8),true,(56133/500000)⟩⟩, .regular ⟨.polynomial 18,[191, 16, 185, 17, 18, 178, 153],⟨areaIndex (3,7,9),true,(8527/62500)⟩⟩,
   .regular ⟨.polynomial 69,[160, 18, 164, 52, 5, 178, 47],⟨areaIndex (3,5,8),true,(132111/1000000)⟩⟩, .regular ⟨.polynomial 52,[25, 51, 192, 13, 200, 45, 109],⟨areaIndex (0,1,8),true,(19677/100000)⟩⟩,
   .regular ⟨.polynomial 53,[47, 178, 18, 14, 61, 54, 110],⟨areaIndex (0,4,7),true,(204953/1000000)⟩⟩, .regular ⟨.polynomial 54,[23, 179, 19, 47, 195, 55, 111],⟨areaIndex (1,4,7),true,(1767/8000)⟩⟩,
   .regular ⟨.polynomial 55,[0, 164, 167, 30, 191, 12, 35],⟨areaIndex (1,4,8),true,(98409/500000)⟩⟩, .regular ⟨.polynomial 21,[38, 165, 170, 30, 178, 10, 36],⟨areaIndex (2,3,8),true,(182937/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 205, 197],⟨areaIndex (0,1,3),true,(38277/100000)⟩⟩, .regular ⟨.polynomial 57,[206, 8, 172],⟨areaIndex (0,3,7),true,(149133/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(149133/500000)⟩, ⟨areaIndex (0,1,3),true,(38277/100000)⟩, ⟨areaIndex (2,3,8),true,(182937/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(98409/500000)⟩, ⟨areaIndex (1,4,7),true,(1767/8000)⟩, ⟨areaIndex (0,4,7),true,(204953/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(19677/100000)⟩, ⟨areaIndex (3,5,8),true,(132111/1000000)⟩, ⟨areaIndex (3,7,9),true,(8527/62500)⟩,
   ⟨areaIndex (0,7,8),true,(56133/500000)⟩, ⟨areaIndex (7,8,9),true,(98523/1000000)⟩, ⟨areaIndex (5,7,8),true,(69253/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 23,[18, 204, 168],⟨areaIndex (0,5,9),true,(351611/1000000)⟩⟩, .regular ⟨.polynomial 24,[24, 201, 42],⟨areaIndex (1,2,3),true,(432177/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[163, 161, 35],⟨areaIndex (1,2,5),false,(684891/1000000)⟩⟩, .regular ⟨.polynomial 25,[55, 162, 36],⟨areaIndex (1,2,9),true,(144441/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[27, 199, 185],⟨areaIndex (1,2,8),true,(85347/250000)⟩⟩, .regular ⟨.polynomial 26,[205, 199, 13],⟨areaIndex (1,3,9),true,(5038/15625)⟩⟩,
   .regular ⟨.polynomial 59,[201, 200, 16],⟨areaIndex (1,8,9),true,(284523/1000000)⟩⟩, .regular ⟨.polynomial 28,[194, 191, 19],⟨areaIndex (2,4,5),true,(93539/250000)⟩⟩,
   .regular ⟨.polynomial 29,[194, 23, 22],⟨areaIndex (2,4,9),true,(412623/1000000)⟩⟩, .regular ⟨.polynomial 30,[193, 190, 20],⟨areaIndex (2,5,8),true,(162253/500000)⟩⟩,
   .regular ⟨.polynomial 60,[17, 183, 21],⟨areaIndex (3,5,7),true,(363617/1000000)⟩⟩, .regular ⟨.polynomial 32,[22, 179, 21],⟨areaIndex (5,7,9),true,(330029/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(330029/1000000)⟩, ⟨areaIndex (3,5,7),true,(363617/1000000)⟩, ⟨areaIndex (2,5,8),true,(162253/500000)⟩,
   ⟨areaIndex (2,4,9),true,(412623/1000000)⟩, ⟨areaIndex (2,4,5),true,(93539/250000)⟩, ⟨areaIndex (1,8,9),true,(284523/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(5038/15625)⟩, ⟨areaIndex (1,2,8),true,(85347/250000)⟩, ⟨areaIndex (1,2,9),true,(144441/1000000)⟩,
   ⟨areaIndex (1,2,5),false,(684891/1000000)⟩, ⟨areaIndex (1,2,3),true,(432177/1000000)⟩, ⟨areaIndex (0,5,9),true,(351611/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 33,[4],⟨areaIndex (2,4,9),false,(156461/250000)⟩⟩, .regular ⟨.polynomial 33,[4],⟨areaIndex (2,4,5),false,(587377/1000000)⟩⟩,
   .support 61 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [38, 57] ⟨areaIndex (0,3,4),true,(144739/1000000)⟩, .regular ⟨.polynomial 35,[13],⟨areaIndex (1,2,5),true,(432177/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[13],⟨areaIndex (1,2,3),false,(684891/1000000)⟩⟩, .regular ⟨.polynomial 37,[9],⟨areaIndex (2,3,4),false,(156461/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[177, 186, 11, 35, 2, 175],⟨areaIndex (2,5,8),false,(436759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,2,9, false⟩,[178, 187, 12, 36, 15, 52],⟨areaIndex (2,8,9),true,(111227/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,9, true⟩,[179, 188, 13, 37, 217, 36],⟨areaIndex (4,8,9),true,(103347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[137, 10, 205, 62, 234, 41],⟨areaIndex (0,2,7),true,(114287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[8, 34, 206, 209, 4, 137],⟨areaIndex (3,4,7),false,(476113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,3, false⟩,[4, 34, 204, 207, 187, 42, 59],⟨areaIndex (0,3,7),false,(109687/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(109687/200000)⟩, ⟨areaIndex (3,4,7),false,(476113/1000000)⟩, ⟨areaIndex (0,2,7),true,(114287/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(103347/1000000)⟩, ⟨areaIndex (2,8,9),true,(111227/500000)⟩, ⟨areaIndex (2,5,8),false,(436759/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(156461/250000)⟩, ⟨areaIndex (1,2,3),false,(684891/1000000)⟩, ⟨areaIndex (1,2,5),true,(432177/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(144739/1000000)⟩, ⟨areaIndex (2,4,5),false,(587377/1000000)⟩, ⟨areaIndex (2,4,9),false,(156461/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 35, 205, 208, 8, 19],⟨areaIndex (1,2,7),true,(41179/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 36, 206, 209, 216, 27],⟨areaIndex (2,3,7),true,(23341/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[7, 37, 207, 210, 59, 6],⟨areaIndex (2,7,9),true,(195787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,5,9, false⟩,[184, 15, 0, 211, 184],⟨areaIndex (5,7,9),false,(505019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[185, 196, 8, 18, 48, 27],⟨areaIndex (0,5,8),true,(168673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,3, false⟩,[6, 200, 202, 64, 14, 5],⟨areaIndex (0,3,8),false,(30591/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,3,4, false⟩,[2, 40, 198, 41, 208, 54, 205],⟨areaIndex (3,4,8),true,(134641/1000000)⟩⟩, .regular ⟨.polynomial 38,[226, 42],⟨areaIndex (1,5,9),true,(184589/250000)⟩⟩,
   .regular ⟨.polynomial 0,[213, 42],⟨areaIndex (2,5,9),true,(698373/1000000)⟩⟩, .regular ⟨.polynomial 62,[11, 38, 220],⟨areaIndex (0,2,4),true,(5153/12500)⟩⟩,
   .regular ⟨.polynomial 40,[5, 238, 202],⟨areaIndex (0,5,9),true,(354673/1000000)⟩⟩, .regular ⟨.polynomial 63,[10, 230, 216],⟨areaIndex (1,2,8),true,(87679/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(87679/250000)⟩, ⟨areaIndex (0,5,9),true,(354673/1000000)⟩, ⟨areaIndex (0,2,4),true,(5153/12500)⟩,
   ⟨areaIndex (2,5,9),true,(698373/1000000)⟩, ⟨areaIndex (1,5,9),true,(184589/250000)⟩, ⟨areaIndex (3,4,8),true,(134641/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(30591/100000)⟩, ⟨areaIndex (0,5,8),true,(168673/1000000)⟩, ⟨areaIndex (5,7,9),false,(505019/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(195787/1000000)⟩, ⟨areaIndex (2,3,7),true,(23341/125000)⟩, ⟨areaIndex (1,2,7),true,(41179/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 41,[235, 39, 5],⟨areaIndex (1,3,4),true,(424459/1000000)⟩⟩, .regular ⟨.polynomial 43,[39, 223, 6],⟨areaIndex (2,3,4),true,(205289/500000)⟩⟩,
   .regular ⟨.polynomial 64,[224, 18, 17],⟨areaIndex (2,4,9),true,(418801/1000000)⟩⟩, .regular ⟨.polynomial 45,[8, 212, 210],⟨areaIndex (3,4,7),true,(320641/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[253, 224, 60, 14, 156],⟨areaIndex (0,2,7),true,(114977/1000000)⟩⟩, .regular ⟨.polynomial 65,[25, 222, 5, 225, 22],⟨areaIndex (1,2,7),true,(166703/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[226, 22, 9, 223, 23],⟨areaIndex (2,7,9),true,(196073/1000000)⟩⟩, .regular ⟨.polynomial 47,[258, 10, 8, 27, 202],⟨areaIndex (0,2,5),true,(114629/500000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 222, 250, 235, 30],⟨areaIndex (0,3,5),true,(7309/50000)⟩⟩, .regular ⟨.polynomial 49,[1, 213, 10, 35, 202],⟨areaIndex (0,5,8),true,(21481/125000)⟩⟩,
   .regular ⟨.polynomial 50,[30, 214, 14, 36, 203],⟨areaIndex (1,5,8),true,(35247/100000)⟩⟩, .regular ⟨.polynomial 6,[39, 60, 14, 225, 163],⟨areaIndex (4,5,9),true,(30329/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(30329/250000)⟩, ⟨areaIndex (1,5,8),true,(35247/100000)⟩, ⟨areaIndex (0,5,8),true,(21481/125000)⟩,
   ⟨areaIndex (0,3,5),true,(7309/50000)⟩, ⟨areaIndex (0,2,5),true,(114629/500000)⟩, ⟨areaIndex (2,7,9),true,(196073/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(166703/1000000)⟩, ⟨areaIndex (0,2,7),true,(114977/1000000)⟩, ⟨areaIndex (3,4,7),true,(320641/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(418801/1000000)⟩, ⟨areaIndex (2,3,4),true,(205289/500000)⟩, ⟨areaIndex (1,3,4),true,(424459/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 12,[44, 216, 41, 15, 207],⟨areaIndex (2,8,9),true,(27857/125000)⟩⟩, .regular ⟨.polynomial 14,[246, 217, 42, 1, 208],⟨areaIndex (4,8,9),true,(1626/15625)⟩⟩,
   .regular ⟨.polynomial 66,[239, 2, 17, 225, 37],⟨areaIndex (3,5,9),true,(24361/200000)⟩⟩, .regular ⟨.polynomial 16,[43, 251, 235, 14, 238, 252, 34],⟨areaIndex (4,5,7),true,(38197/200000)⟩⟩,
   .regular ⟨.polynomial 17,[236, 251, 233, 253, 42, 252, 35],⟨areaIndex (5,7,8),true,(27847/200000)⟩⟩, .regular ⟨.polynomial 67,[234, 47, 4, 253, 10, 252, 36],⟨areaIndex (7,8,9),true,(100667/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[54, 240, 227, 20, 261, 241, 36],⟨areaIndex (0,7,8),true,(597/5000)⟩⟩, .regular ⟨.polynomial 18,[255, 16, 249, 17, 49, 242, 217],⟨areaIndex (3,7,9),true,(138539/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[57, 46, 255, 12, 263, 40, 172],⟨areaIndex (0,1,8),true,(6399/31250)⟩⟩, .regular ⟨.polynomial 53,[42, 241, 17, 13, 57, 49, 173],⟨areaIndex (0,4,7),true,(13683/62500)⟩⟩,
   .regular ⟨.polynomial 54,[21, 242, 18, 42, 258, 50, 174],⟨areaIndex (1,4,7),true,(234669/1000000)⟩⟩, .regular ⟨.polynomial 55,[0, 227, 230, 27, 254, 11, 31],⟨areaIndex (1,4,8),true,(50381/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(50381/250000)⟩, ⟨areaIndex (1,4,7),true,(234669/1000000)⟩, ⟨areaIndex (0,4,7),true,(13683/62500)⟩,
   ⟨areaIndex (0,1,8),true,(6399/31250)⟩, ⟨areaIndex (3,7,9),true,(138539/1000000)⟩, ⟨areaIndex (0,7,8),true,(597/5000)⟩,
   ⟨areaIndex (7,8,9),true,(100667/1000000)⟩, ⟨areaIndex (5,7,8),true,(27847/200000)⟩, ⟨areaIndex (4,5,7),true,(38197/200000)⟩,
   ⟨areaIndex (3,5,9),true,(24361/200000)⟩, ⟨areaIndex (4,8,9),true,(1626/15625)⟩, ⟨areaIndex (2,8,9),true,(27857/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 21,[34, 228, 233, 27, 241, 9, 32],⟨areaIndex (2,3,8),true,(185423/1000000)⟩⟩, .regular ⟨.polynomial 22,[4, 268, 260],⟨areaIndex (0,1,3),true,(24423/62500)⟩⟩,
   .regular ⟨.polynomial 71,[21, 7, 243],⟨areaIndex (0,2,8),true,(327377/1000000)⟩⟩, .regular ⟨.polynomial 57,[270, 8, 236],⟨areaIndex (0,3,7),true,(1527/5000)⟩⟩,
   .regular ⟨.polynomial 23,[18, 268, 232],⟨areaIndex (0,5,9),true,(44731/125000)⟩⟩, .regular ⟨.polynomial 24,[23, 265, 39],⟨areaIndex (1,2,3),true,(446431/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[227, 225, 33],⟨areaIndex (1,2,5),false,(683547/1000000)⟩⟩, .regular ⟨.polynomial 25,[51, 226, 34],⟨areaIndex (1,2,9),true,(44663/250000)⟩⟩,
   .regular ⟨.polynomial 58,[26, 263, 249],⟨areaIndex (1,2,8),true,(352703/1000000)⟩⟩, .regular ⟨.polynomial 26,[269, 263, 13],⟨areaIndex (1,3,9),true,(324539/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[265, 264, 16],⟨areaIndex (1,8,9),true,(286667/1000000)⟩⟩, .regular ⟨.polynomial 28,[258, 255, 19],⟨areaIndex (2,4,5),true,(75397/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(75397/200000)⟩, ⟨areaIndex (1,8,9),true,(286667/1000000)⟩, ⟨areaIndex (1,3,9),true,(324539/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(352703/1000000)⟩, ⟨areaIndex (1,2,9),true,(44663/250000)⟩, ⟨areaIndex (1,2,5),false,(683547/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(446431/1000000)⟩, ⟨areaIndex (0,5,9),true,(44731/125000)⟩, ⟨areaIndex (0,3,7),true,(1527/5000)⟩,
   ⟨areaIndex (0,2,8),true,(327377/1000000)⟩, ⟨areaIndex (0,1,3),true,(24423/62500)⟩, ⟨areaIndex (2,3,8),true,(185423/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 29,[258, 23, 22],⟨areaIndex (2,4,9),true,(5249/12500)⟩⟩, .regular ⟨.polynomial 30,[257, 254, 20],⟨areaIndex (2,5,8),true,(65047/200000)⟩⟩,
   .regular ⟨.polynomial 32,[21, 242, 20],⟨areaIndex (5,7,9),true,(166451/500000)⟩⟩, .regular ⟨.polynomial 33,[3],⟨areaIndex (2,4,9),false,(124603/200000)⟩⟩,
   .regular ⟨.polynomial 33,[3],⟨areaIndex (2,4,5),false,(7251/12500)⟩⟩, .support 61 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [37, 53] ⟨areaIndex (0,3,4),true,(148743/1000000)⟩,
   .regular ⟨.polynomial 35,[12],⟨areaIndex (1,2,5),true,(446431/1000000)⟩⟩, .regular ⟨.polynomial 35,[12],⟨areaIndex (1,2,3),false,(683547/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[8],⟨areaIndex (2,3,4),false,(124603/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[240, 249, 10, 34, 2, 238],⟨areaIndex (2,5,8),false,(433579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,2,9, false⟩,[241, 250, 11, 35, 14, 49],⟨areaIndex (2,8,9),true,(227771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,9, true⟩,[242, 251, 12, 36, 280, 35],⟨areaIndex (4,8,9),true,(52169/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(52169/500000)⟩, ⟨areaIndex (2,8,9),true,(227771/1000000)⟩, ⟨areaIndex (2,5,8),false,(433579/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(124603/200000)⟩, ⟨areaIndex (1,2,3),false,(683547/1000000)⟩, ⟨areaIndex (1,2,5),true,(446431/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(148743/1000000)⟩, ⟨areaIndex (2,4,5),false,(7251/12500)⟩, ⟨areaIndex (2,4,9),false,(124603/200000)⟩,
   ⟨areaIndex (5,7,9),true,(166451/500000)⟩, ⟨areaIndex (2,5,8),true,(65047/200000)⟩, ⟨areaIndex (2,4,9),true,(5249/12500)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[7, 32, 268, 271, 3, 199],⟨areaIndex (3,4,7),false,(472307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[3, 32, 266, 269, 41, 22],⟨areaIndex (0,2,7),true,(59697/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,3, false⟩,[4, 33, 267, 270, 250, 41, 56],⟨areaIndex (0,3,7),false,(542831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 34, 268, 271, 8, 18],⟨areaIndex (1,2,7),true,(171409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 35, 269, 272, 279, 27],⟨areaIndex (2,3,7),true,(18863/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[7, 36, 270, 273, 56, 6],⟨areaIndex (2,7,9),true,(49663/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,5,9, false⟩,[247, 15, 0, 274, 247],⟨areaIndex (5,7,9),false,(251077/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[248, 259, 8, 17, 47, 26],⟨areaIndex (0,5,8),true,(6939/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,3, false⟩,[7, 263, 265, 61, 14, 5],⟨areaIndex (0,3,8),false,(29977/100000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,3,4, false⟩,[2, 39, 261, 40, 271, 53, 268],⟨areaIndex (3,4,8),true,(135159/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[289, 41],⟨areaIndex (1,5,9),true,(147817/200000)⟩⟩, .regular ⟨.polynomial 0,[276, 41],⟨areaIndex (2,5,9),true,(700517/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(700517/1000000)⟩, ⟨areaIndex (1,5,9),true,(147817/200000)⟩, ⟨areaIndex (3,4,8),true,(135159/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(29977/100000)⟩, ⟨areaIndex (0,5,8),true,(6939/40000)⟩, ⟨areaIndex (5,7,9),false,(251077/500000)⟩,
   ⟨areaIndex (2,7,9),true,(49663/250000)⟩, ⟨areaIndex (2,3,7),true,(18863/100000)⟩, ⟨areaIndex (1,2,7),true,(171409/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(542831/1000000)⟩, ⟨areaIndex (0,2,7),true,(59697/500000)⟩, ⟨areaIndex (3,4,7),false,(472307/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 62,[10, 38, 283],⟨areaIndex (0,2,4),true,(215661/500000)⟩⟩, .regular ⟨.polynomial 72,[11, 42, 278],⟨areaIndex (0,2,8),true,(165897/500000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 302, 266],⟨areaIndex (0,5,9),true,(14379/40000)⟩⟩, .regular ⟨.polynomial 73,[11, 40, 286],⟨areaIndex (1,2,4),true,(249539/500000)⟩⟩,
   .regular ⟨.polynomial 63,[12, 295, 281],⟨areaIndex (1,2,8),true,(357409/1000000)⟩⟩, .regular ⟨.polynomial 41,[300, 41, 7],⟨areaIndex (1,3,4),true,(429683/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[41, 288, 8],⟨areaIndex (2,3,4),true,(206791/500000)⟩⟩, .regular ⟨.polynomial 64,[289, 20, 19],⟨areaIndex (2,4,9),true,(425109/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 277, 275],⟨areaIndex (3,4,7),true,(321159/1000000)⟩⟩, .regular ⟨.polynomial 74,[61, 286, 7, 289, 23],⟨areaIndex (0,2,7),true,(60171/500000)⟩⟩,
   .regular ⟨.polynomial 65,[27, 287, 5, 290, 24],⟨areaIndex (1,2,7),true,(86209/500000)⟩⟩, .regular ⟨.polynomial 5,[291, 24, 11, 288, 25],⟨areaIndex (2,7,9),true,(24889/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(24889/125000)⟩, ⟨areaIndex (1,2,7),true,(86209/500000)⟩, ⟨areaIndex (0,2,7),true,(60171/500000)⟩,
   ⟨areaIndex (3,4,7),true,(321159/1000000)⟩, ⟨areaIndex (2,4,9),true,(425109/1000000)⟩, ⟨areaIndex (2,3,4),true,(206791/500000)⟩,
   ⟨areaIndex (1,3,4),true,(429683/1000000)⟩, ⟨areaIndex (1,2,8),true,(357409/1000000)⟩, ⟨areaIndex (1,2,4),true,(249539/500000)⟩,
   ⟨areaIndex (0,5,9),true,(14379/40000)⟩, ⟨areaIndex (0,2,8),true,(165897/500000)⟩, ⟨areaIndex (0,2,4),true,(215661/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 47,[323, 12, 9, 29, 267],⟨areaIndex (0,2,5),true,(23703/100000)⟩⟩, .regular ⟨.polynomial 48,[0, 287, 315, 300, 32],⟨areaIndex (0,3,5),true,(29853/200000)⟩⟩,
   .regular ⟨.polynomial 49,[1, 278, 11, 36, 267],⟨areaIndex (0,5,8),true,(43763/250000)⟩⟩, .regular ⟨.polynomial 6,[39, 60, 15, 289, 227],⟨areaIndex (4,5,9),true,(24491/200000)⟩⟩,
   .regular ⟨.polynomial 12,[44, 280, 41, 16, 271],⟨areaIndex (2,8,9),true,(228417/1000000)⟩⟩, .regular ⟨.polynomial 14,[310, 281, 42, 1, 272],⟨areaIndex (4,8,9),true,(104681/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[303, 2, 18, 289, 38],⟨areaIndex (3,5,9),true,(3839/31250)⟩⟩, .regular ⟨.polynomial 16,[43, 315, 299, 13, 302, 316, 35],⟨areaIndex (4,5,7),true,(24057/125000)⟩⟩,
   .regular ⟨.polynomial 17,[300, 315, 297, 317, 42, 316, 36],⟨areaIndex (5,7,8),true,(17451/125000)⟩⟩, .regular ⟨.polynomial 67,[298, 47, 4, 317, 9, 316, 37],⟨areaIndex (7,8,9),true,(51161/500000)⟩⟩,
   .regular ⟨.polynomial 68,[54, 304, 291, 21, 325, 305, 37],⟨areaIndex (0,7,8),true,(7741/62500)⟩⟩, .regular ⟨.polynomial 18,[319, 15, 313, 16, 49, 306, 281],⟨areaIndex (3,7,9),true,(17489/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(17489/125000)⟩, ⟨areaIndex (0,7,8),true,(7741/62500)⟩, ⟨areaIndex (7,8,9),true,(51161/500000)⟩,
   ⟨areaIndex (5,7,8),true,(17451/125000)⟩, ⟨areaIndex (4,5,7),true,(24057/125000)⟩, ⟨areaIndex (3,5,9),true,(3839/31250)⟩,
   ⟨areaIndex (4,8,9),true,(104681/1000000)⟩, ⟨areaIndex (2,8,9),true,(228417/1000000)⟩, ⟨areaIndex (4,5,9),true,(24491/200000)⟩,
   ⟨areaIndex (0,5,8),true,(43763/250000)⟩, ⟨areaIndex (0,3,5),true,(29853/200000)⟩, ⟨areaIndex (0,2,5),true,(23703/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 75,[288, 20, 49, 48, 25, 306, 44],⟨areaIndex (1,5,8),true,(358287/1000000)⟩⟩, .regular ⟨.polynomial 52,[59, 47, 320, 12, 328, 42, 237],⟨areaIndex (0,1,8),true,(105101/500000)⟩⟩,
   .regular ⟨.polynomial 53,[44, 306, 17, 13, 58, 50, 238],⟨areaIndex (0,4,7),true,(226117/1000000)⟩⟩, .regular ⟨.polynomial 54,[21, 307, 18, 44, 323, 51, 239],⟨areaIndex (1,4,7),true,(60197/250000)⟩⟩,
   .regular ⟨.polynomial 55,[0, 292, 295, 29, 319, 12, 33],⟨areaIndex (1,4,8),true,(204153/1000000)⟩⟩, .regular ⟨.polynomial 21,[36, 293, 298, 29, 306, 10, 34],⟨areaIndex (2,3,8),true,(187423/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 333, 325],⟨areaIndex (0,1,3),true,(198101/500000)⟩⟩, .regular ⟨.polynomial 71,[21, 8, 308],⟨areaIndex (0,2,8),true,(168599/500000)⟩⟩,
   .regular ⟨.polynomial 57,[335, 9, 301],⟨areaIndex (0,3,7),true,(9683/31250)⟩⟩, .regular ⟨.polynomial 23,[18, 333, 297],⟨areaIndex (0,5,9),true,(90263/250000)⟩⟩,
   .regular ⟨.polynomial 24,[23, 330, 41],⟨areaIndex (1,2,3),true,(14189/31250)⟩⟩, .regular ⟨.polynomial 25,[292, 290, 35],⟨areaIndex (1,2,5),false,(681403/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,5),false,(681403/1000000)⟩, ⟨areaIndex (1,2,3),true,(14189/31250)⟩, ⟨areaIndex (0,5,9),true,(90263/250000)⟩,
   ⟨areaIndex (0,3,7),true,(9683/31250)⟩, ⟨areaIndex (0,2,8),true,(168599/500000)⟩, ⟨areaIndex (0,1,3),true,(198101/500000)⟩,
   ⟨areaIndex (2,3,8),true,(187423/1000000)⟩, ⟨areaIndex (1,4,8),true,(204153/1000000)⟩, ⟨areaIndex (1,4,7),true,(60197/250000)⟩,
   ⟨areaIndex (0,4,7),true,(226117/1000000)⟩, ⟨areaIndex (0,1,8),true,(105101/500000)⟩, ⟨areaIndex (1,5,8),true,(358287/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 25,[53, 291, 36],⟨areaIndex (1,2,9),true,(3901/20000)⟩⟩, .regular ⟨.polynomial 58,[26, 328, 314],⟨areaIndex (1,2,8),true,(179209/500000)⟩⟩,
   .regular ⟨.polynomial 26,[334, 328, 14],⟨areaIndex (1,3,9),true,(40739/125000)⟩⟩, .regular ⟨.polynomial 59,[330, 329, 17],⟨areaIndex (1,8,9),true,(144161/500000)⟩⟩,
   .regular ⟨.polynomial 28,[323, 320, 20],⟨areaIndex (2,4,5),true,(47307/125000)⟩⟩, .regular ⟨.polynomial 29,[323, 24, 23],⟨areaIndex (2,4,9),true,(213049/500000)⟩⟩,
   .regular ⟨.polynomial 30,[322, 319, 21],⟨areaIndex (2,5,8),true,(40701/125000)⟩⟩, .regular ⟨.polynomial 32,[22, 307, 21],⟨areaIndex (5,7,9),true,(33493/100000)⟩⟩,
   .regular ⟨.polynomial 33,[3],⟨areaIndex (2,4,9),false,(77693/125000)⟩⟩, .regular ⟨.polynomial 33,[3],⟨areaIndex (2,4,5),false,(286951/500000)⟩⟩,
   .support 61 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [37, 55] ⟨areaIndex (0,3,4),true,(150743/1000000)⟩, .regular ⟨.polynomial 35,[12],⟨areaIndex (1,2,5),true,(14189/31250)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(14189/31250)⟩, ⟨areaIndex (0,3,4),true,(150743/1000000)⟩, ⟨areaIndex (2,4,5),false,(286951/500000)⟩,
   ⟨areaIndex (2,4,9),false,(77693/125000)⟩, ⟨areaIndex (5,7,9),true,(33493/100000)⟩, ⟨areaIndex (2,5,8),true,(40701/125000)⟩,
   ⟨areaIndex (2,4,9),true,(213049/500000)⟩, ⟨areaIndex (2,4,5),true,(47307/125000)⟩, ⟨areaIndex (1,8,9),true,(144161/500000)⟩,
   ⟨areaIndex (1,3,9),true,(40739/125000)⟩, ⟨areaIndex (1,2,8),true,(179209/500000)⟩, ⟨areaIndex (1,2,9),true,(3901/20000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 35,[12],⟨areaIndex (1,2,3),false,(681403/1000000)⟩⟩, .regular ⟨.polynomial 37,[8],⟨areaIndex (2,3,4),false,(77693/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[305, 314, 10, 25, 2, 303],⟨areaIndex (2,5,8),false,(215727/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,2,9, false⟩,[306, 315, 11, 26, 14, 51],⟨areaIndex (2,8,9),true,(231237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,9, true⟩,[307, 316, 12, 27, 345, 36],⟨areaIndex (4,8,9),true,(52447/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[7, 33, 333, 336, 3, 264],⟨areaIndex (3,4,7),false,(469691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[3, 33, 331, 334, 41, 22],⟨areaIndex (0,2,7),true,(61887/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,3, false⟩,[4, 34, 332, 335, 315, 41, 58],⟨areaIndex (0,3,7),false,(53913/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 35, 333, 336, 8, 18],⟨areaIndex (1,2,7),true,(175127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 36, 334, 337, 344, 27],⟨areaIndex (2,3,7),true,(18999/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[7, 37, 335, 338, 58, 6],⟨areaIndex (2,7,9),true,(200839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,5,9, false⟩,[312, 15, 0, 339, 312],⟨areaIndex (5,7,9),false,(499967/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(499967/1000000)⟩, ⟨areaIndex (2,7,9),true,(200839/1000000)⟩, ⟨areaIndex (2,3,7),true,(18999/100000)⟩,
   ⟨areaIndex (1,2,7),true,(175127/1000000)⟩, ⟨areaIndex (0,3,7),false,(53913/100000)⟩, ⟨areaIndex (0,2,7),true,(61887/500000)⟩,
   ⟨areaIndex (3,4,7),false,(469691/1000000)⟩, ⟨areaIndex (4,8,9),true,(52447/500000)⟩, ⟨areaIndex (2,8,9),true,(231237/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(215727/500000)⟩, ⟨areaIndex (2,3,4),false,(77693/125000)⟩, ⟨areaIndex (1,2,3),false,(681403/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[313, 324, 8, 17, 47, 26],⟨areaIndex (0,5,8),true,(43967/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,3, false⟩,[7, 328, 330, 63, 14, 5],⟨areaIndex (0,3,8),false,(59157/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,3,4, false⟩,[2, 40, 326, 41, 336, 53, 333],⟨areaIndex (3,4,8),true,(1693/12500)⟩⟩, .regular ⟨.polynomial 0,[340, 41],⟨areaIndex (2,5,9),true,(175543/250000)⟩⟩,
   .regular ⟨.polynomial 62,[9, 37, 347],⟨areaIndex (0,2,4),true,(442891/1000000)⟩⟩, .regular ⟨.polynomial 72,[10, 42, 342],⟨areaIndex (0,2,8),true,(34063/100000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 366, 330],⟨areaIndex (0,5,9),true,(90467/250000)⟩⟩, .regular ⟨.polynomial 73,[10, 39, 350],⟨areaIndex (1,2,4),true,(101783/200000)⟩⟩,
   .regular ⟨.polynomial 63,[11, 359, 345],⟨areaIndex (1,2,8),true,(361127/1000000)⟩⟩, .regular ⟨.polynomial 41,[364, 40, 6],⟨areaIndex (1,3,4),true,(432593/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[45, 30, 334],⟨areaIndex (1,5,9),true,(739609/1000000)⟩⟩, .regular ⟨.polynomial 43,[41, 353, 8],⟨areaIndex (2,3,4),true,(415863/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(415863/1000000)⟩, ⟨areaIndex (1,5,9),true,(739609/1000000)⟩, ⟨areaIndex (1,3,4),true,(432593/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(361127/1000000)⟩, ⟨areaIndex (1,2,4),true,(101783/200000)⟩, ⟨areaIndex (0,5,9),true,(90467/250000)⟩,
   ⟨areaIndex (0,2,8),true,(34063/100000)⟩, ⟨areaIndex (0,2,4),true,(442891/1000000)⟩, ⟨areaIndex (2,5,9),true,(175543/250000)⟩,
   ⟨areaIndex (3,4,8),true,(1693/12500)⟩, ⟨areaIndex (0,3,8),false,(59157/200000)⟩, ⟨areaIndex (0,5,8),true,(43967/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 64,[354, 20, 19],⟨areaIndex (2,4,9),true,(429131/1000000)⟩⟩, .regular ⟨.polynomial 45,[10, 342, 340],⟨areaIndex (3,4,7),true,(2009/6250)⟩⟩,
   .regular ⟨.polynomial 74,[61, 351, 8, 354, 23],⟨areaIndex (0,2,7),true,(62257/500000)⟩⟩, .regular ⟨.polynomial 65,[27, 352, 6, 355, 24],⟨areaIndex (1,2,7),true,(175711/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[356, 24, 12, 353, 25],⟨areaIndex (2,7,9),true,(50299/250000)⟩⟩, .regular ⟨.polynomial 47,[388, 13, 10, 29, 332],⟨areaIndex (0,2,5),true,(24121/100000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 352, 380, 365, 32],⟨areaIndex (0,3,5),true,(151549/1000000)⟩⟩, .regular ⟨.polynomial 6,[38, 60, 15, 353, 291],⟨areaIndex (4,5,9),true,(123257/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[43, 344, 40, 16, 335],⟨areaIndex (2,8,9),true,(115869/500000)⟩⟩, .regular ⟨.polynomial 66,[366, 1, 17, 352, 36],⟨areaIndex (3,5,9),true,(61753/500000)⟩⟩,
   .regular ⟨.polynomial 16,[41, 378, 362, 12, 365, 379, 33],⟨areaIndex (4,5,7),true,(9683/50000)⟩⟩, .regular ⟨.polynomial 17,[363, 378, 360, 380, 40, 379, 34],⟨areaIndex (5,7,8),true,(70049/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(70049/500000)⟩, ⟨areaIndex (4,5,7),true,(9683/50000)⟩, ⟨areaIndex (3,5,9),true,(61753/500000)⟩,
   ⟨areaIndex (2,8,9),true,(115869/500000)⟩, ⟨areaIndex (4,5,9),true,(123257/1000000)⟩, ⟨areaIndex (0,3,5),true,(151549/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(24121/100000)⟩, ⟨areaIndex (2,7,9),true,(50299/250000)⟩, ⟨areaIndex (1,2,7),true,(175711/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(62257/500000)⟩, ⟨areaIndex (3,4,7),true,(2009/6250)⟩, ⟨areaIndex (2,4,9),true,(429131/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 67,[361, 45, 3, 380, 7, 379, 35],⟨areaIndex (7,8,9),true,(103569/1000000)⟩⟩, .regular ⟨.polynomial 68,[52, 367, 354, 20, 388, 368, 35],⟨areaIndex (0,7,8),true,(63273/500000)⟩⟩,
   .regular ⟨.polynomial 76,[350, 21, 386, 45, 19, 368, 41],⟨areaIndex (0,5,8),true,(177041/1000000)⟩⟩, .regular ⟨.polynomial 18,[383, 14, 377, 15, 48, 370, 345],⟨areaIndex (3,7,9),true,(28167/200000)⟩⟩,
   .regular ⟨.polynomial 75,[352, 20, 48, 47, 17, 370, 43],⟨areaIndex (1,5,8),true,(362371/1000000)⟩⟩, .regular ⟨.polynomial 52,[58, 46, 384, 11, 392, 41, 301],⟨areaIndex (0,1,8),true,(213523/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[43, 370, 16, 12, 57, 49, 302],⟨areaIndex (0,4,7),true,(28779/125000)⟩⟩, .regular ⟨.polynomial 54,[21, 371, 17, 43, 387, 50, 303],⟨areaIndex (1,4,7),true,(9763/40000)⟩⟩,
   .regular ⟨.polynomial 55,[0, 356, 359, 21, 383, 12, 32],⟨areaIndex (1,4,8),true,(12869/62500)⟩⟩, .regular ⟨.polynomial 21,[35, 357, 362, 29, 370, 11, 33],⟨areaIndex (2,3,8),true,(94463/500000)⟩⟩,
   .regular ⟨.polynomial 77,[22, 358, 368, 13, 53, 362, 306],⟨areaIndex (4,8,9),true,(105207/1000000)⟩⟩, .regular ⟨.polynomial 22,[5, 398, 390],⟨areaIndex (0,1,3),true,(399523/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(399523/1000000)⟩, ⟨areaIndex (4,8,9),true,(105207/1000000)⟩, ⟨areaIndex (2,3,8),true,(94463/500000)⟩,
   ⟨areaIndex (1,4,8),true,(12869/62500)⟩, ⟨areaIndex (1,4,7),true,(9763/40000)⟩, ⟨areaIndex (0,4,7),true,(28779/125000)⟩,
   ⟨areaIndex (0,1,8),true,(213523/1000000)⟩, ⟨areaIndex (1,5,8),true,(362371/1000000)⟩, ⟨areaIndex (3,7,9),true,(28167/200000)⟩,
   ⟨areaIndex (0,5,8),true,(177041/1000000)⟩, ⟨areaIndex (0,7,8),true,(63273/500000)⟩, ⟨areaIndex (7,8,9),true,(103569/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 71,[21, 10, 373],⟨areaIndex (0,2,8),true,(17203/50000)⟩⟩, .regular ⟨.polynomial 57,[400, 11, 366],⟨areaIndex (0,3,7),true,(156273/500000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 398, 362],⟨areaIndex (0,5,9),true,(363041/1000000)⟩⟩, .regular ⟨.polynomial 24,[23, 395, 41],⟨areaIndex (1,2,3),true,(458701/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[357, 355, 36],⟨areaIndex (1,2,5),false,(169937/250000)⟩⟩, .regular ⟨.polynomial 25,[53, 356, 37],⟨areaIndex (1,2,9),true,(102161/500000)⟩⟩,
   .regular ⟨.polynomial 58,[26, 393, 379],⟨areaIndex (1,2,8),true,(361711/1000000)⟩⟩, .regular ⟨.polynomial 26,[399, 393, 15],⟨areaIndex (1,3,9),true,(65367/200000)⟩⟩,
   .regular ⟨.polynomial 59,[395, 394, 19],⟨areaIndex (1,8,9),true,(289569/1000000)⟩⟩, .regular ⟨.polynomial 28,[388, 385, 22],⟨areaIndex (2,4,5),true,(18983/50000)⟩⟩,
   .regular ⟨.polynomial 29,[388, 25, 11],⟨areaIndex (2,4,9),true,(85989/200000)⟩⟩, .regular ⟨.polynomial 30,[387, 384, 23],⟨areaIndex (2,5,8),true,(163049/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(163049/500000)⟩, ⟨areaIndex (2,4,9),true,(85989/200000)⟩, ⟨areaIndex (2,4,5),true,(18983/50000)⟩,
   ⟨areaIndex (1,8,9),true,(289569/1000000)⟩, ⟨areaIndex (1,3,9),true,(65367/200000)⟩, ⟨areaIndex (1,2,8),true,(361711/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(102161/500000)⟩, ⟨areaIndex (1,2,5),false,(169937/250000)⟩, ⟨areaIndex (1,2,3),true,(458701/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(363041/1000000)⟩, ⟨areaIndex (0,3,7),true,(156273/500000)⟩, ⟨areaIndex (0,2,8),true,(17203/50000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 32,[24, 372, 23],⟨areaIndex (5,7,9),true,(336667/1000000)⟩⟩, .regular ⟨.polynomial 33,[3],⟨areaIndex (2,4,9),false,(31017/50000)⟩⟩,
   .regular ⟨.polynomial 33,[3],⟨areaIndex (2,4,5),false,(114011/200000)⟩⟩, .support 61 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [37, 55] ⟨areaIndex (0,3,4),true,(76019/500000)⟩,
   .regular ⟨.polynomial 35,[12],⟨areaIndex (1,2,5),true,(458701/1000000)⟩⟩, .regular ⟨.polynomial 35,[12],⟨areaIndex (1,2,3),false,(169937/250000)⟩⟩,
   .regular ⟨.polynomial 37,[8],⟨areaIndex (2,3,4),false,(31017/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[370, 379, 10, 26, 2, 368],⟨areaIndex (2,5,8),false,(10749/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,2,9, false⟩,[371, 380, 11, 27, 14, 52],⟨areaIndex (2,8,9),true,(58391/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,9, true⟩,[372, 381, 12, 28, 410, 37],⟨areaIndex (4,8,9),true,(52649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[7, 35, 398, 401, 3, 329],⟨areaIndex (3,4,7),false,(93571/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[3, 35, 396, 399, 41, 22],⟨areaIndex (0,2,7),true,(126593/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(126593/1000000)⟩, ⟨areaIndex (3,4,7),false,(93571/200000)⟩, ⟨areaIndex (4,8,9),true,(52649/500000)⟩,
   ⟨areaIndex (2,8,9),true,(58391/250000)⟩, ⟨areaIndex (2,5,8),false,(10749/25000)⟩, ⟨areaIndex (2,3,4),false,(31017/50000)⟩,
   ⟨areaIndex (1,2,3),false,(169937/250000)⟩, ⟨areaIndex (1,2,5),true,(458701/1000000)⟩, ⟨areaIndex (0,3,4),true,(76019/500000)⟩,
   ⟨areaIndex (2,4,5),false,(114011/200000)⟩, ⟨areaIndex (2,4,9),false,(31017/50000)⟩, ⟨areaIndex (5,7,9),true,(336667/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,3, false⟩,[4, 36, 397, 400, 380, 41, 58],⟨areaIndex (0,3,7),false,(67069/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 37, 398, 401, 8, 18],⟨areaIndex (1,2,7),true,(88727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 38, 399, 402, 409, 28],⟨areaIndex (2,3,7),true,(2984/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[7, 39, 400, 403, 59, 6],⟨areaIndex (2,7,9),true,(101199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,5,9, false⟩,[377, 15, 0, 404, 377],⟨areaIndex (5,7,9),false,(62301/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[378, 389, 8, 17, 47, 26],⟨areaIndex (0,5,8),true,(177397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,3, false⟩,[7, 393, 395, 63, 14, 5],⟨areaIndex (0,3,8),false,(293019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,3,4, false⟩,[2, 42, 391, 43, 401, 53, 398],⟨areaIndex (3,4,8),true,(217/1600)⟩⟩,
   .regular ⟨.polynomial 0,[405, 43],⟨areaIndex (2,5,9),true,(703419/1000000)⟩⟩, .regular ⟨.polynomial 62,[9, 38, 412],⟨areaIndex (0,2,4),true,(17993/40000)⟩⟩,
   .regular ⟨.polynomial 72,[10, 44, 407],⟨areaIndex (0,2,8),true,(346139/1000000)⟩⟩, .regular ⟨.polynomial 40,[5, 431, 395],⟨areaIndex (0,5,9),true,(363397/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(363397/1000000)⟩, ⟨areaIndex (0,2,8),true,(346139/1000000)⟩, ⟨areaIndex (0,2,4),true,(17993/40000)⟩,
   ⟨areaIndex (2,5,9),true,(703419/1000000)⟩, ⟨areaIndex (3,4,8),true,(217/1600)⟩, ⟨areaIndex (0,3,8),false,(293019/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(177397/1000000)⟩, ⟨areaIndex (5,7,9),false,(62301/125000)⟩, ⟨areaIndex (2,7,9),true,(101199/500000)⟩,
   ⟨areaIndex (2,3,7),true,(2984/15625)⟩, ⟨areaIndex (1,2,7),true,(88727/500000)⟩, ⟨areaIndex (0,3,7),false,(67069/125000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 73,[10, 40, 415],⟨areaIndex (1,2,4),true,(514529/1000000)⟩⟩, .regular ⟨.polynomial 63,[11, 424, 410],⟨areaIndex (1,2,8),true,(181727/500000)⟩⟩,
   .regular ⟨.polynomial 41,[429, 41, 6],⟨areaIndex (1,3,4),true,(434529/1000000)⟩⟩, .regular ⟨.polynomial 1,[46, 30, 399],⟨areaIndex (1,5,9),true,(37247/50000)⟩⟩,
   .regular ⟨.polynomial 43,[42, 418, 8],⟨areaIndex (2,3,4),true,(417551/1000000)⟩⟩, .regular ⟨.polynomial 64,[419, 20, 19],⟨areaIndex (2,4,9),true,(215931/500000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 407, 405],⟨areaIndex (3,4,7),true,(2573/8000)⟩⟩, .regular ⟨.polynomial 74,[61, 416, 8, 419, 23],⟨areaIndex (0,2,7),true,(127043/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[27, 417, 6, 420, 24],⟨areaIndex (1,2,7),true,(177831/1000000)⟩⟩, .regular ⟨.polynomial 5,[421, 24, 12, 418, 25],⟨areaIndex (2,7,9),true,(50667/250000)⟩⟩,
   .regular ⟨.polynomial 47,[453, 13, 10, 29, 397],⟨areaIndex (0,2,5),true,(243837/1000000)⟩⟩, .regular ⟨.polynomial 48,[0, 417, 445, 430, 32],⟨areaIndex (0,3,5),true,(153/1000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(153/1000)⟩, ⟨areaIndex (0,2,5),true,(243837/1000000)⟩, ⟨areaIndex (2,7,9),true,(50667/250000)⟩,
   ⟨areaIndex (1,2,7),true,(177831/1000000)⟩, ⟨areaIndex (0,2,7),true,(127043/1000000)⟩, ⟨areaIndex (3,4,7),true,(2573/8000)⟩,
   ⟨areaIndex (2,4,9),true,(215931/500000)⟩, ⟨areaIndex (2,3,4),true,(417551/1000000)⟩, ⟨areaIndex (1,5,9),true,(37247/50000)⟩,
   ⟨areaIndex (1,3,4),true,(434529/1000000)⟩, ⟨areaIndex (1,2,8),true,(181727/500000)⟩, ⟨areaIndex (1,2,4),true,(514529/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 6,[38, 62, 15, 418, 356],⟨areaIndex (4,5,9),true,(123823/1000000)⟩⟩, .regular ⟨.polynomial 12,[43, 409, 40, 16, 400],⟨areaIndex (2,8,9),true,(233943/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[431, 1, 17, 417, 36],⟨areaIndex (3,5,9),true,(62009/500000)⟩⟩, .regular ⟨.polynomial 16,[41, 443, 427, 12, 430, 444, 33],⟨areaIndex (4,5,7),true,(194561/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[428, 443, 425, 445, 40, 444, 34],⟨areaIndex (5,7,8),true,(70253/500000)⟩⟩, .regular ⟨.polynomial 67,[426, 45, 3, 445, 7, 444, 35],⟨areaIndex (7,8,9),true,(104451/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[52, 432, 419, 20, 453, 433, 35],⟨areaIndex (0,7,8),true,(25647/200000)⟩⟩, .regular ⟨.polynomial 76,[415, 21, 451, 45, 19, 433, 41],⟨areaIndex (0,5,8),true,(89417/500000)⟩⟩,
   .regular ⟨.polynomial 18,[448, 14, 442, 15, 48, 435, 410],⟨areaIndex (3,7,9),true,(70739/500000)⟩⟩, .regular ⟨.polynomial 75,[417, 20, 48, 47, 17, 435, 43],⟨areaIndex (1,5,8),true,(183019/500000)⟩⟩,
   .regular ⟨.polynomial 52,[58, 46, 449, 11, 457, 41, 366],⟨areaIndex (0,1,8),true,(215677/1000000)⟩⟩, .regular ⟨.polynomial 53,[43, 435, 16, 12, 57, 49, 367],⟨areaIndex (0,4,7),true,(116441/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(116441/500000)⟩, ⟨areaIndex (0,1,8),true,(215677/1000000)⟩, ⟨areaIndex (1,5,8),true,(183019/500000)⟩,
   ⟨areaIndex (3,7,9),true,(70739/500000)⟩, ⟨areaIndex (0,5,8),true,(89417/500000)⟩, ⟨areaIndex (0,7,8),true,(25647/200000)⟩,
   ⟨areaIndex (7,8,9),true,(104451/1000000)⟩, ⟨areaIndex (5,7,8),true,(70253/500000)⟩, ⟨areaIndex (4,5,7),true,(194561/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(62009/500000)⟩, ⟨areaIndex (2,8,9),true,(233943/1000000)⟩, ⟨areaIndex (4,5,9),true,(123823/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 54,[21, 436, 17, 43, 452, 50, 368],⟨areaIndex (1,4,7),true,(12307/50000)⟩⟩, .regular ⟨.polynomial 55,[0, 421, 424, 21, 448, 12, 32],⟨areaIndex (1,4,8),true,(104017/500000)⟩⟩,
   .regular ⟨.polynomial 21,[35, 422, 427, 29, 435, 11, 33],⟨areaIndex (2,3,8),true,(190029/1000000)⟩⟩, .regular ⟨.polynomial 77,[22, 423, 433, 13, 53, 427, 371],⟨areaIndex (4,8,9),true,(10573/100000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 463, 455],⟨areaIndex (0,1,3),true,(401677/1000000)⟩⟩, .regular ⟨.polynomial 71,[21, 10, 438],⟨areaIndex (0,2,8),true,(174139/500000)⟩⟩,
   .regular ⟨.polynomial 57,[465, 11, 431],⟨areaIndex (0,3,7),true,(62847/200000)⟩⟩, .regular ⟨.polynomial 23,[11, 463, 427],⟨areaIndex (0,5,9),true,(182417/500000)⟩⟩,
   .regular ⟨.polynomial 24,[23, 460, 41],⟨areaIndex (1,2,3),true,(461807/1000000)⟩⟩, .regular ⟨.polynomial 25,[422, 420, 36],⟨areaIndex (1,2,5),false,(678501/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[53, 421, 37],⟨areaIndex (1,2,9),true,(105111/500000)⟩⟩, .regular ⟨.polynomial 58,[26, 458, 444],⟨areaIndex (1,2,8),true,(363831/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(363831/1000000)⟩, ⟨areaIndex (1,2,9),true,(105111/500000)⟩, ⟨areaIndex (1,2,5),false,(678501/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(461807/1000000)⟩, ⟨areaIndex (0,5,9),true,(182417/500000)⟩, ⟨areaIndex (0,3,7),true,(62847/200000)⟩,
   ⟨areaIndex (0,2,8),true,(174139/500000)⟩, ⟨areaIndex (0,1,3),true,(401677/1000000)⟩, ⟨areaIndex (4,8,9),true,(10573/100000)⟩,
   ⟨areaIndex (2,3,8),true,(190029/1000000)⟩, ⟨areaIndex (1,4,8),true,(104017/500000)⟩, ⟨areaIndex (1,4,7),true,(12307/50000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 26,[464, 458, 15],⟨areaIndex (1,3,9),true,(163739/500000)⟩⟩, .regular ⟨.polynomial 59,[460, 459, 19],⟨areaIndex (1,8,9),true,(290451/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[453, 450, 22],⟨areaIndex (2,4,5),true,(380561/1000000)⟩⟩, .regular ⟨.polynomial 30,[451, 448, 22],⟨areaIndex (2,5,8),true,(163253/500000)⟩⟩,
   .regular ⟨.polynomial 32,[23, 436, 22],⟨areaIndex (5,7,9),true,(337957/1000000)⟩⟩, .regular ⟨.polynomial 33,[2],⟨areaIndex (2,4,9),false,(619439/1000000)⟩⟩,
   .support 61 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [35, 53] ⟨areaIndex (0,3,4),true,(19117/125000)⟩, .regular ⟨.polynomial 35,[10],⟨areaIndex (1,2,5),true,(461807/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[10],⟨areaIndex (1,2,3),false,(678501/1000000)⟩⟩, .regular ⟨.polynomial 37,[6],⟨areaIndex (2,3,4),false,(619439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[433, 442, 8, 24, 2, 431],⟨areaIndex (2,5,8),false,(428921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,2,9, false⟩,[434, 443, 9, 25, 12, 50],⟨areaIndex (2,8,9),true,(235171/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(235171/1000000)⟩, ⟨areaIndex (2,5,8),false,(428921/1000000)⟩, ⟨areaIndex (2,3,4),false,(619439/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(678501/1000000)⟩, ⟨areaIndex (1,2,5),true,(461807/1000000)⟩, ⟨areaIndex (0,3,4),true,(19117/125000)⟩,
   ⟨areaIndex (2,4,9),false,(619439/1000000)⟩, ⟨areaIndex (5,7,9),true,(337957/1000000)⟩, ⟨areaIndex (2,5,8),true,(163253/500000)⟩,
   ⟨areaIndex (2,4,5),true,(380561/1000000)⟩, ⟨areaIndex (1,8,9),true,(290451/1000000)⟩, ⟨areaIndex (1,3,9),true,(163739/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[1, 31, 457, 460, 37, 18],⟨areaIndex (0,2,7),true,(2006/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,3, false⟩,[2, 32, 458, 461, 441, 37, 54],⟨areaIndex (0,3,7),false,(26739/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[3, 33, 459, 462, 6, 14],⟨areaIndex (1,2,7),true,(179017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[4, 34, 460, 463, 470, 24],⟨areaIndex (2,3,7),true,(191677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[5, 35, 461, 464, 55, 4],⟨areaIndex (2,7,9),true,(50877/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,5,9, false⟩,[438, 12, 0, 465, 438],⟨areaIndex (5,7,9),false,(248649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,3,4, false⟩,[0, 36, 450, 37, 460, 47, 457],⟨areaIndex (3,4,8),true,(27151/200000)⟩⟩, .regular ⟨.polynomial 0,[464, 37],⟨areaIndex (2,5,9),true,(704301/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[7, 32, 471],⟨areaIndex (0,2,4),true,(227133/500000)⟩⟩, .regular ⟨.polynomial 72,[8, 38, 466],⟨areaIndex (0,2,8),true,(349619/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[7, 33, 473],⟨areaIndex (1,2,4),true,(518157/1000000)⟩⟩, .regular ⟨.polynomial 63,[8, 482, 468],⟨areaIndex (1,2,8),true,(365017/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(365017/1000000)⟩, ⟨areaIndex (1,2,4),true,(518157/1000000)⟩, ⟨areaIndex (0,2,8),true,(349619/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(227133/500000)⟩, ⟨areaIndex (2,5,9),true,(704301/1000000)⟩, ⟨areaIndex (3,4,8),true,(27151/200000)⟩,
   ⟨areaIndex (5,7,9),false,(248649/500000)⟩, ⟨areaIndex (2,7,9),true,(50877/250000)⟩, ⟨areaIndex (2,3,7),true,(191677/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(179017/1000000)⟩, ⟨areaIndex (0,3,7),false,(26739/50000)⟩, ⟨areaIndex (0,2,7),true,(2006/15625)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 41,[487, 34, 5],⟨areaIndex (1,3,4),true,(436789/1000000)⟩⟩, .regular ⟨.polynomial 1,[39, 23, 457],⟨areaIndex (1,5,9),true,(749489/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[35, 476, 7],⟨areaIndex (2,3,4),true,(13087/31250)⟩⟩, .regular ⟨.polynomial 64,[477, 15, 35],⟨areaIndex (2,4,9),true,(433901/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 465, 463],⟨areaIndex (3,4,7),true,(64351/200000)⟩⟩, .regular ⟨.polynomial 74,[54, 474, 7, 477, 18],⟨areaIndex (0,2,7),true,(64337/500000)⟩⟩,
   .regular ⟨.polynomial 65,[22, 475, 6, 478, 19],⟨areaIndex (1,2,7),true,(89637/500000)⟩⟩, .regular ⟨.polynomial 5,[479, 19, 11, 476, 20],⟨areaIndex (2,7,9),true,(203699/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[511, 12, 36, 24, 455],⟨areaIndex (0,2,5),true,(122903/500000)⟩⟩, .regular ⟨.polynomial 6,[30, 54, 13, 475, 413],⟨areaIndex (4,5,9),true,(124251/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[35, 466, 32, 14, 457],⟨areaIndex (2,8,9),true,(2943/12500)⟩⟩, .regular ⟨.polynomial 66,[488, 1, 15, 474, 29],⟨areaIndex (3,5,9),true,(24879/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(24879/200000)⟩, ⟨areaIndex (2,8,9),true,(2943/12500)⟩, ⟨areaIndex (4,5,9),true,(124251/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(122903/500000)⟩, ⟨areaIndex (2,7,9),true,(203699/1000000)⟩, ⟨areaIndex (1,2,7),true,(89637/500000)⟩,
   ⟨areaIndex (0,2,7),true,(64337/500000)⟩, ⟨areaIndex (3,4,7),true,(64351/200000)⟩, ⟨areaIndex (2,4,9),true,(433901/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(13087/31250)⟩, ⟨areaIndex (1,5,9),true,(749489/1000000)⟩, ⟨areaIndex (1,3,4),true,(436789/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 16,[33, 500, 484, 11, 487, 501, 27],⟨areaIndex (4,5,7),true,(24419/125000)⟩⟩, .regular ⟨.polynomial 17,[485, 500, 482, 502, 33, 501, 28],⟨areaIndex (5,7,8),true,(140821/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[483, 37, 3, 502, 6, 501, 29],⟨areaIndex (7,8,9),true,(105077/1000000)⟩⟩, .regular ⟨.polynomial 68,[44, 489, 476, 18, 510, 490, 29],⟨areaIndex (0,7,8),true,(64671/500000)⟩⟩,
   .regular ⟨.polynomial 76,[472, 19, 508, 37, 44, 490, 34],⟨areaIndex (0,5,8),true,(11257/62500)⟩⟩, .regular ⟨.polynomial 18,[505, 13, 499, 14, 40, 492, 467],⟨areaIndex (3,7,9),true,(141949/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[474, 19, 40, 39, 16, 492, 36],⟨areaIndex (1,5,8),true,(368761/1000000)⟩⟩, .regular ⟨.polynomial 52,[50, 39, 506, 10, 514, 35, 423],⟨areaIndex (0,1,8),true,(217153/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[37, 492, 15, 11, 49, 41, 424],⟨areaIndex (0,4,7),true,(234727/1000000)⟩⟩, .regular ⟨.polynomial 54,[20, 493, 16, 37, 509, 42, 425],⟨areaIndex (1,4,7),true,(15477/62500)⟩⟩,
   .regular ⟨.polynomial 55,[0, 478, 481, 20, 505, 12, 28],⟨areaIndex (1,4,8),true,(52427/250000)⟩⟩, .regular ⟨.polynomial 21,[31, 479, 484, 27, 492, 11, 29],⟨areaIndex (2,3,8),true,(9541/50000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(9541/50000)⟩, ⟨areaIndex (1,4,8),true,(52427/250000)⟩, ⟨areaIndex (1,4,7),true,(15477/62500)⟩,
   ⟨areaIndex (0,4,7),true,(234727/1000000)⟩, ⟨areaIndex (0,1,8),true,(217153/1000000)⟩, ⟨areaIndex (1,5,8),true,(368761/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(141949/1000000)⟩, ⟨areaIndex (0,5,8),true,(11257/62500)⟩, ⟨areaIndex (0,7,8),true,(64671/500000)⟩,
   ⟨areaIndex (7,8,9),true,(105077/1000000)⟩, ⟨areaIndex (5,7,8),true,(140821/1000000)⟩, ⟨areaIndex (4,5,7),true,(24419/125000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 77,[21, 480, 490, 13, 45, 484, 428],⟨areaIndex (4,8,9),true,(53051/500000)⟩⟩, .regular ⟨.polynomial 22,[5, 520, 512],⟨areaIndex (0,1,3),true,(403153/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[20, 10, 495],⟨areaIndex (0,2,8),true,(43877/125000)⟩⟩, .regular ⟨.polynomial 57,[522, 11, 488],⟨areaIndex (0,3,7),true,(157671/500000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 520, 484],⟨areaIndex (0,5,9),true,(11441/31250)⟩⟩, .regular ⟨.polynomial 24,[22, 517, 37],⟨areaIndex (1,2,3),true,(463951/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[479, 477, 34],⟨areaIndex (1,2,5),false,(677619/1000000)⟩⟩, .regular ⟨.polynomial 25,[47, 478, 35],⟨areaIndex (1,2,9),true,(21421/100000)⟩⟩,
   .regular ⟨.polynomial 58,[25, 515, 501],⟨areaIndex (1,2,8),true,(182637/500000)⟩⟩, .regular ⟨.polynomial 26,[521, 515, 15],⟨areaIndex (1,3,9),true,(327949/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[517, 516, 19],⟨areaIndex (1,8,9),true,(291077/1000000)⟩⟩, .regular ⟨.polynomial 28,[510, 507, 22],⟨areaIndex (2,4,5),true,(47669/125000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(47669/125000)⟩, ⟨areaIndex (1,8,9),true,(291077/1000000)⟩, ⟨areaIndex (1,3,9),true,(327949/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(182637/500000)⟩, ⟨areaIndex (1,2,9),true,(21421/100000)⟩, ⟨areaIndex (1,2,5),false,(677619/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(463951/1000000)⟩, ⟨areaIndex (0,5,9),true,(11441/31250)⟩, ⟨areaIndex (0,3,7),true,(157671/500000)⟩,
   ⟨areaIndex (0,2,8),true,(43877/125000)⟩, ⟨areaIndex (0,1,3),true,(403153/1000000)⟩, ⟨areaIndex (4,8,9),true,(53051/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 30,[508, 505, 22],⟨areaIndex (2,5,8),true,(326821/1000000)⟩⟩, .regular ⟨.polynomial 32,[23, 493, 22],⟨areaIndex (5,7,9),true,(169449/500000)⟩⟩,
   .regular ⟨.polynomial 33,[2],⟨areaIndex (2,4,9),false,(77331/125000)⟩⟩, .support 61 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [34, 49] ⟨areaIndex (0,3,4),true,(30711/200000)⟩,
   .regular ⟨.polynomial 35,[10],⟨areaIndex (1,2,5),true,(463951/1000000)⟩⟩, .regular ⟨.polynomial 35,[10],⟨areaIndex (1,2,3),false,(677619/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[6],⟨areaIndex (2,3,4),false,(77331/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[490, 499, 8, 24, 2, 488],⟨areaIndex (2,5,8),false,(428189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,2,9, false⟩,[491, 500, 9, 25, 12, 48],⟨areaIndex (2,8,9),true,(236293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[1, 31, 514, 517, 36, 18],⟨areaIndex (0,2,7),true,(64813/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[2, 32, 515, 518, 5, 13],⟨areaIndex (1,2,7),true,(90051/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[3, 33, 516, 519, 526, 23],⟨areaIndex (2,3,7),true,(192177/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(192177/1000000)⟩, ⟨areaIndex (1,2,7),true,(90051/500000)⟩, ⟨areaIndex (0,2,7),true,(64813/500000)⟩,
   ⟨areaIndex (2,8,9),true,(236293/1000000)⟩, ⟨areaIndex (2,5,8),false,(428189/1000000)⟩, ⟨areaIndex (2,3,4),false,(77331/125000)⟩,
   ⟨areaIndex (1,2,3),false,(677619/1000000)⟩, ⟨areaIndex (1,2,5),true,(463951/1000000)⟩, ⟨areaIndex (0,3,4),true,(30711/200000)⟩,
   ⟨areaIndex (2,4,9),false,(77331/125000)⟩, ⟨areaIndex (5,7,9),true,(169449/500000)⟩, ⟨areaIndex (2,5,8),true,(326821/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[4, 34, 517, 520, 52, 3],⟨areaIndex (2,7,9),true,(204291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,5,9, false⟩,[494, 11, 0, 521, 494],⟨areaIndex (5,7,9),false,(99303/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,3,4, false⟩,[0, 35, 506, 36, 516, 45, 513],⟨areaIndex (3,4,8),true,(135847/1000000)⟩⟩, .regular ⟨.polynomial 0,[520, 36],⟨areaIndex (2,5,9),true,(704927/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[6, 31, 527],⟨areaIndex (0,2,4),true,(457353/1000000)⟩⟩, .regular ⟨.polynomial 72,[7, 37, 522],⟨areaIndex (0,2,8),true,(10999/31250)⟩⟩,
   .regular ⟨.polynomial 73,[7, 32, 529],⟨areaIndex (1,2,4),true,(260367/500000)⟩⟩, .regular ⟨.polynomial 63,[8, 538, 524],⟨areaIndex (1,2,8),true,(183051/500000)⟩⟩,
   .regular ⟨.polynomial 41,[543, 33, 5],⟨areaIndex (1,3,4),true,(87711/200000)⟩⟩, .regular ⟨.polynomial 1,[38, 22, 513],⟨areaIndex (1,5,9),true,(376419/500000)⟩⟩,
   .regular ⟨.polynomial 43,[34, 532, 7],⟨areaIndex (2,3,4),true,(419667/1000000)⟩⟩, .regular ⟨.polynomial 64,[533, 14, 34],⟨areaIndex (2,4,9),true,(87079/200000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(87079/200000)⟩, ⟨areaIndex (2,3,4),true,(419667/1000000)⟩, ⟨areaIndex (1,5,9),true,(376419/500000)⟩,
   ⟨areaIndex (1,3,4),true,(87711/200000)⟩, ⟨areaIndex (1,2,8),true,(183051/500000)⟩, ⟨areaIndex (1,2,4),true,(260367/500000)⟩,
   ⟨areaIndex (0,2,8),true,(10999/31250)⟩, ⟨areaIndex (0,2,4),true,(457353/1000000)⟩, ⟨areaIndex (2,5,9),true,(704927/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(135847/1000000)⟩, ⟨areaIndex (5,7,9),false,(99303/200000)⟩, ⟨areaIndex (2,7,9),true,(204291/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 45,[9, 521, 519],⟨areaIndex (3,4,7),true,(321847/1000000)⟩⟩, .regular ⟨.polynomial 74,[52, 530, 7, 533, 17],⟨areaIndex (0,2,7),true,(16229/125000)⟩⟩,
   .regular ⟨.polynomial 65,[21, 531, 6, 534, 18],⟨areaIndex (1,2,7),true,(90141/500000)⟩⟩, .regular ⟨.polynomial 5,[535, 18, 11, 532, 19],⟨areaIndex (2,7,9),true,(204427/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[567, 12, 35, 23, 511],⟨areaIndex (0,2,5),true,(15457/62500)⟩⟩, .regular ⟨.polynomial 6,[29, 53, 13, 531, 469],⟨areaIndex (4,5,9),true,(62291/500000)⟩⟩,
   .regular ⟨.polynomial 12,[34, 522, 31, 14, 513],⟨areaIndex (2,8,9),true,(47297/200000)⟩⟩, .regular ⟨.polynomial 66,[544, 1, 15, 530, 28],⟨areaIndex (3,5,9),true,(62349/500000)⟩⟩,
   .regular ⟨.polynomial 16,[32, 556, 540, 11, 543, 557, 26],⟨areaIndex (4,5,7),true,(195957/1000000)⟩⟩, .regular ⟨.polynomial 17,[541, 556, 538, 558, 32, 557, 27],⟨areaIndex (5,7,8),true,(141047/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[539, 36, 3, 558, 6, 557, 28],⟨areaIndex (7,8,9),true,(52761/500000)⟩⟩, .regular ⟨.polynomial 68,[43, 545, 532, 18, 566, 546, 28],⟨areaIndex (0,7,8),true,(65069/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(65069/500000)⟩, ⟨areaIndex (7,8,9),true,(52761/500000)⟩, ⟨areaIndex (5,7,8),true,(141047/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(195957/1000000)⟩, ⟨areaIndex (3,5,9),true,(62349/500000)⟩, ⟨areaIndex (2,8,9),true,(47297/200000)⟩,
   ⟨areaIndex (4,5,9),true,(62291/500000)⟩, ⟨areaIndex (0,2,5),true,(15457/62500)⟩, ⟨areaIndex (2,7,9),true,(204427/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(90141/500000)⟩, ⟨areaIndex (0,2,7),true,(16229/125000)⟩, ⟨areaIndex (3,4,7),true,(321847/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 76,[528, 19, 564, 36, 43, 546, 33],⟨areaIndex (0,5,8),true,(181117/1000000)⟩⟩, .regular ⟨.polynomial 18,[561, 13, 555, 14, 39, 548, 523],⟨areaIndex (3,7,9),true,(142291/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[530, 19, 39, 38, 16, 548, 35],⟨areaIndex (1,5,8),true,(370881/1000000)⟩⟩, .regular ⟨.polynomial 69,[531, 16, 535, 39, 7, 549, 36],⟨areaIndex (3,5,8),true,(139161/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[50, 39, 563, 11, 571, 35, 480],⟨areaIndex (0,1,8),true,(109099/500000)⟩⟩, .regular ⟨.polynomial 53,[37, 549, 16, 12, 49, 41, 481],⟨areaIndex (0,4,7),true,(236089/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[21, 550, 17, 37, 566, 42, 482],⟨areaIndex (1,4,7),true,(248701/1000000)⟩⟩, .regular ⟨.polynomial 55,[0, 535, 538, 21, 562, 13, 29],⟨areaIndex (1,4,8),true,(13183/62500)⟩⟩,
   .regular ⟨.polynomial 21,[32, 536, 541, 28, 549, 12, 30],⟨areaIndex (2,3,8),true,(191389/1000000)⟩⟩, .regular ⟨.polynomial 77,[22, 537, 547, 14, 45, 541, 485],⟨areaIndex (4,8,9),true,(106381/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 577, 569],⟨areaIndex (0,1,3),true,(202099/500000)⟩⟩, .regular ⟨.polynomial 71,[21, 11, 552],⟨areaIndex (0,2,8),true,(35297/100000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(35297/100000)⟩, ⟨areaIndex (0,1,3),true,(202099/500000)⟩, ⟨areaIndex (4,8,9),true,(106381/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(191389/1000000)⟩, ⟨areaIndex (1,4,8),true,(13183/62500)⟩, ⟨areaIndex (1,4,7),true,(248701/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(236089/1000000)⟩, ⟨areaIndex (0,1,8),true,(109099/500000)⟩, ⟨areaIndex (3,5,8),true,(139161/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(370881/1000000)⟩, ⟨areaIndex (3,7,9),true,(142291/1000000)⟩, ⟨areaIndex (0,5,8),true,(181117/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 57,[579, 12, 545],⟨areaIndex (0,3,7),true,(158069/500000)⟩⟩, .regular ⟨.polynomial 23,[12, 577, 541],⟨areaIndex (0,5,9),true,(367117/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[23, 574, 38],⟨areaIndex (1,2,3),true,(465459/1000000)⟩⟩, .regular ⟨.polynomial 25,[536, 534, 35],⟨areaIndex (1,2,5),false,(676993/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[47, 535, 36],⟨areaIndex (1,2,9),true,(10849/50000)⟩⟩, .regular ⟨.polynomial 58,[26, 572, 558],⟨areaIndex (1,2,8),true,(183141/500000)⟩⟩,
   .regular ⟨.polynomial 26,[578, 572, 16],⟨areaIndex (1,3,9),true,(328291/1000000)⟩⟩, .regular ⟨.polynomial 59,[574, 573, 20],⟨areaIndex (1,8,9),true,(145761/500000)⟩⟩,
   .regular ⟨.polynomial 28,[567, 564, 23],⟨areaIndex (2,4,5),true,(381957/1000000)⟩⟩, .regular ⟨.polynomial 30,[565, 562, 23],⟨areaIndex (2,5,8),true,(327047/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[18, 555, 24],⟨areaIndex (3,5,7),true,(46651/125000)⟩⟩, .regular ⟨.polynomial 32,[25, 551, 24],⟨areaIndex (5,7,9),true,(339569/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(339569/1000000)⟩, ⟨areaIndex (3,5,7),true,(46651/125000)⟩, ⟨areaIndex (2,5,8),true,(327047/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(381957/1000000)⟩, ⟨areaIndex (1,8,9),true,(145761/500000)⟩, ⟨areaIndex (1,3,9),true,(328291/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(183141/500000)⟩, ⟨areaIndex (1,2,9),true,(10849/50000)⟩, ⟨areaIndex (1,2,5),false,(676993/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(465459/1000000)⟩, ⟨areaIndex (0,5,9),true,(367117/1000000)⟩, ⟨areaIndex (0,3,7),true,(158069/500000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 33,[3],⟨areaIndex (2,4,9),false,(618043/1000000)⟩⟩, .regular ⟨.polynomial 34,[45],⟨areaIndex (4,5,9),false,(295073/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[11],⟨areaIndex (1,2,5),true,(465459/1000000)⟩⟩, .regular ⟨.polynomial 35,[11],⟨areaIndex (1,2,3),false,(676993/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[7],⟨areaIndex (2,3,4),false,(618043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[548, 557, 9, 26, 2, 546],⟨areaIndex (2,5,8),false,(427671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,2,9, false⟩,[549, 558, 10, 27, 13, 50],⟨areaIndex (2,8,9),true,(47417/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[507, 8, 575, 55, 607, 20, 606],⟨areaIndex (0,1,7),true,(31227/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[2, 34, 573, 576, 39, 20],⟨areaIndex (0,2,7),true,(26107/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[3, 35, 574, 577, 6, 15],⟨areaIndex (1,2,7),true,(180867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[4, 36, 575, 578, 585, 25],⟨areaIndex (2,3,7),true,(192533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[5, 37, 576, 579, 55, 4],⟨areaIndex (2,7,9),true,(102423/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(102423/500000)⟩, ⟨areaIndex (2,3,7),true,(192533/1000000)⟩, ⟨areaIndex (1,2,7),true,(180867/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(26107/200000)⟩, ⟨areaIndex (0,1,7),true,(31227/250000)⟩, ⟨areaIndex (2,8,9),true,(47417/200000)⟩,
   ⟨areaIndex (2,5,8),false,(427671/1000000)⟩, ⟨areaIndex (2,3,4),false,(618043/1000000)⟩, ⟨areaIndex (1,2,3),false,(676993/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(465459/1000000)⟩, ⟨areaIndex (4,5,9),false,(295073/1000000)⟩, ⟨areaIndex (2,4,9),false,(618043/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,5,9, false⟩,[553, 12, 0, 580, 553],⟨areaIndex (5,7,9),false,(12399/25000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,3,4, false⟩,[0, 38, 565, 39, 575, 48, 572],⟨areaIndex (3,4,8),true,(16989/125000)⟩⟩,
   .regular ⟨.polynomial 0,[579, 39],⟨areaIndex (2,5,9),true,(176343/250000)⟩⟩, .regular ⟨.polynomial 78,[7, 604, 593],⟨areaIndex (0,1,9),true,(77727/250000)⟩⟩,
   .regular ⟨.polynomial 62,[7, 34, 587],⟨areaIndex (0,2,4),true,(57453/125000)⟩⟩, .regular ⟨.polynomial 72,[8, 41, 582],⟨areaIndex (0,2,8),true,(353673/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[8, 35, 589],⟨areaIndex (1,2,4),true,(65321/125000)⟩⟩, .regular ⟨.polynomial 63,[9, 598, 584],⟨areaIndex (1,2,8),true,(366867/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[603, 36, 6],⟨areaIndex (1,3,4),true,(2749/6250)⟩⟩, .regular ⟨.polynomial 1,[42, 25, 573],⟨areaIndex (1,5,9),true,(755403/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[37, 592, 8],⟨areaIndex (2,3,4),true,(420301/1000000)⟩⟩, .regular ⟨.polynomial 64,[593, 16, 37],⟨areaIndex (2,4,9),true,(218233/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(218233/500000)⟩, ⟨areaIndex (2,3,4),true,(420301/1000000)⟩, ⟨areaIndex (1,5,9),true,(755403/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(2749/6250)⟩, ⟨areaIndex (1,2,8),true,(366867/1000000)⟩, ⟨areaIndex (1,2,4),true,(65321/125000)⟩,
   ⟨areaIndex (0,2,8),true,(353673/1000000)⟩, ⟨areaIndex (0,2,4),true,(57453/125000)⟩, ⟨areaIndex (0,1,9),true,(77727/250000)⟩,
   ⟨areaIndex (2,5,9),true,(176343/250000)⟩, ⟨areaIndex (3,4,8),true,(16989/125000)⟩, ⟨areaIndex (5,7,9),false,(12399/25000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 45,[10, 581, 579],⟨areaIndex (3,4,7),true,(40239/125000)⟩⟩, .regular ⟨.polynomial 74,[56, 590, 7, 593, 19],⟨areaIndex (0,2,7),true,(2042/15625)⟩⟩,
   .regular ⟨.polynomial 65,[23, 591, 6, 594, 20],⟨areaIndex (1,2,7),true,(36199/200000)⟩⟩, .regular ⟨.polynomial 5,[595, 20, 12, 592, 21],⟨areaIndex (2,7,9),true,(204943/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[627, 13, 38, 25, 571],⟨areaIndex (0,2,5),true,(248427/1000000)⟩⟩, .regular ⟨.polynomial 6,[32, 57, 14, 591, 529],⟨areaIndex (4,5,9),true,(62419/500000)⟩⟩,
   .regular ⟨.polynomial 12,[37, 582, 34, 15, 573],⟨areaIndex (2,8,9),true,(237221/1000000)⟩⟩, .regular ⟨.polynomial 66,[604, 1, 16, 590, 30],⟨areaIndex (3,5,9),true,(4997/40000)⟩⟩,
   .regular ⟨.polynomial 16,[35, 616, 600, 11, 603, 617, 28],⟨areaIndex (4,5,7),true,(98199/500000)⟩⟩, .regular ⟨.polynomial 17,[601, 616, 598, 618, 35, 617, 29],⟨areaIndex (5,7,8),true,(141209/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[599, 39, 3, 618, 6, 617, 30],⟨areaIndex (7,8,9),true,(105839/1000000)⟩⟩, .regular ⟨.polynomial 68,[46, 605, 592, 18, 626, 606, 30],⟨areaIndex (0,7,8),true,(65363/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(65363/500000)⟩, ⟨areaIndex (7,8,9),true,(105839/1000000)⟩, ⟨areaIndex (5,7,8),true,(141209/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(98199/500000)⟩, ⟨areaIndex (3,5,9),true,(4997/40000)⟩, ⟨areaIndex (2,8,9),true,(237221/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(62419/500000)⟩, ⟨areaIndex (0,2,5),true,(248427/1000000)⟩, ⟨areaIndex (2,7,9),true,(204943/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(36199/200000)⟩, ⟨areaIndex (0,2,7),true,(2042/15625)⟩, ⟨areaIndex (3,4,7),true,(40239/125000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 76,[588, 19, 624, 39, 46, 606, 35],⟨areaIndex (0,5,8),true,(90939/500000)⟩⟩, .regular ⟨.polynomial 18,[621, 13, 615, 14, 42, 608, 583],⟨areaIndex (3,7,9),true,(71269/500000)⟩⟩,
   .regular ⟨.polynomial 75,[590, 19, 42, 41, 16, 608, 37],⟨areaIndex (1,5,8),true,(186233/500000)⟩⟩, .regular ⟨.polynomial 54,[18, 607, 14, 36, 623, 42, 539],⟨areaIndex (1,4,7),true,(31183/125000)⟩⟩,
   .regular ⟨.polynomial 55,[0, 592, 595, 18, 619, 10, 27],⟨areaIndex (1,4,8),true,(52959/250000)⟩⟩, .regular ⟨.polynomial 21,[30, 593, 598, 26, 606, 9, 28],⟨areaIndex (2,3,8),true,(47949/250000)⟩⟩,
   .regular ⟨.polynomial 77,[19, 594, 604, 11, 45, 598, 542],⟨areaIndex (4,8,9),true,(106583/1000000)⟩⟩, .regular ⟨.polynomial 71,[17, 7, 608],⟨areaIndex (0,2,8),true,(177207/500000)⟩⟩,
   .regular ⟨.polynomial 57,[635, 8, 601],⟨areaIndex (0,3,7),true,(158363/500000)⟩⟩, .regular ⟨.polynomial 23,[8, 633, 597],⟨areaIndex (0,5,9),true,(183939/500000)⟩⟩,
   .regular ⟨.polynomial 24,[19, 630, 35],⟨areaIndex (1,2,3),true,(14579/31250)⟩⟩, .regular ⟨.polynomial 79,[20, 7, 618],⟨areaIndex (1,2,4),true,(523459/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(523459/1000000)⟩, ⟨areaIndex (1,2,3),true,(14579/31250)⟩, ⟨areaIndex (0,5,9),true,(183939/500000)⟩,
   ⟨areaIndex (0,3,7),true,(158363/500000)⟩, ⟨areaIndex (0,2,8),true,(177207/500000)⟩, ⟨areaIndex (4,8,9),true,(106583/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(47949/250000)⟩, ⟨areaIndex (1,4,8),true,(52959/250000)⟩, ⟨areaIndex (1,4,7),true,(31183/125000)⟩,
   ⟨areaIndex (1,5,8),true,(186233/500000)⟩, ⟨areaIndex (3,7,9),true,(71269/500000)⟩, ⟨areaIndex (0,5,8),true,(90939/500000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 25,[45, 591, 33],⟨areaIndex (1,2,9),true,(218933/1000000)⟩⟩, .regular ⟨.polynomial 58,[22, 628, 614],⟨areaIndex (1,2,8),true,(73399/200000)⟩⟩,
   .regular ⟨.polynomial 80,[633, 9, 36],⟨areaIndex (1,3,4),true,(110187/250000)⟩⟩, .regular ⟨.polynomial 26,[635, 629, 13],⟨areaIndex (1,3,9),true,(164269/500000)⟩⟩,
   .regular ⟨.polynomial 81,[633, 595, 50],⟨areaIndex (1,4,5),false,(552971/1000000)⟩⟩, .regular ⟨.polynomial 82,[14, 57, 605],⟨areaIndex (1,5,9),true,(189247/250000)⟩⟩,
   .regular ⟨.polynomial 59,[633, 632, 19],⟨areaIndex (1,8,9),true,(291839/1000000)⟩⟩, .regular ⟨.polynomial 28,[626, 623, 22],⟨areaIndex (2,4,5),true,(191199/500000)⟩⟩,
   .regular ⟨.polynomial 29,[626, 25, 13],⟨areaIndex (2,4,9),true,(109201/250000)⟩⟩, .regular ⟨.polynomial 30,[625, 622, 23],⟨areaIndex (2,5,8),true,(327209/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[0, 599, 610],⟨areaIndex (2,8,9),false,(373597/1000000)⟩⟩, .regular ⟨.polynomial 32,[25, 611, 24],⟨areaIndex (5,7,9),true,(21253/62500)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(21253/62500)⟩, ⟨areaIndex (2,8,9),false,(373597/1000000)⟩, ⟨areaIndex (2,5,8),true,(327209/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(109201/250000)⟩, ⟨areaIndex (2,4,5),true,(191199/500000)⟩, ⟨areaIndex (1,8,9),true,(291839/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(189247/250000)⟩, ⟨areaIndex (1,4,5),false,(552971/1000000)⟩, ⟨areaIndex (1,3,9),true,(164269/500000)⟩,
   ⟨areaIndex (1,3,4),true,(110187/250000)⟩, ⟨areaIndex (1,2,8),true,(73399/200000)⟩, ⟨areaIndex (1,2,9),true,(218933/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 35,[13],⟨areaIndex (1,2,5),true,(14579/31250)⟩⟩, .regular ⟨.polynomial 37,[5],⟨areaIndex (2,3,4),false,(308801/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[610, 20, 653, 18, 652, 6, 624],⟨areaIndex (4,5,8),true,(61609/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[606, 615, 8, 24, 2, 604],⟨areaIndex (2,5,8),false,(213651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,2,9, false⟩,[607, 616, 9, 25, 15, 49],⟨areaIndex (2,8,9),true,(237647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 31, 630, 633, 4, 15],⟨areaIndex (1,2,7),true,(181411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[2, 32, 631, 634, 51, 1],⟨areaIndex (2,7,9),true,(205243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,5,9, false⟩,[608, 7, 0, 635, 608],⟨areaIndex (5,7,9),false,(495563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,3,4, false⟩,[0, 33, 620, 34, 630, 43, 627],⟨areaIndex (3,4,8),true,(67979/500000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(67979/500000)⟩, ⟨areaIndex (5,7,9),false,(495563/1000000)⟩, ⟨areaIndex (2,7,9),true,(205243/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(181411/1000000)⟩, ⟨areaIndex (2,8,9),true,(237647/1000000)⟩, ⟨areaIndex (2,5,8),false,(213651/500000)⟩,
   ⟨areaIndex (4,5,8),true,(61609/500000)⟩, ⟨areaIndex (2,3,4),false,(308801/500000)⟩, ⟨areaIndex (1,2,5),true,(14579/31250)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(77727/250000)⟩, ⟨areaIndex (0,2,5),true,(248427/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(158363/500000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(183939/500000)⟩, ⟨areaIndex (1,2,3),true,(14579/31250)⟩, ⟨areaIndex (1,2,4),true,(523459/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(181411/1000000)⟩, ⟨areaIndex (1,2,8),true,(73399/200000)⟩, ⟨areaIndex (1,2,9),true,(218933/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(110187/250000)⟩, ⟨areaIndex (1,3,9),true,(164269/500000)⟩, ⟨areaIndex (1,4,5),false,(552971/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(31183/125000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,5,9),true,(189247/250000)⟩,
   ⟨areaIndex (2,3,4),false,(308801/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(191199/500000)⟩, ⟨areaIndex (2,4,9),true,(109201/250000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(327209/1000000)⟩, ⟨areaIndex (2,5,8),false,(213651/500000)⟩, ⟨areaIndex (2,5,9),true,(176343/250000)⟩,
   ⟨areaIndex (2,7,9),true,(205243/1000000)⟩, ⟨areaIndex (2,8,9),true,(237647/1000000)⟩, ⟨areaIndex (2,8,9),false,(373597/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(40239/125000)⟩, ⟨areaIndex (3,4,8),true,(67979/500000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(71269/500000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(61609/500000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmpmpmmppStage0
