module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21133/200000),(907/1000)), ((119863/1000000),(448587/500000)), ((21133/200000),(907/1000)), ((119863/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(119149/157000))]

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
   Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (3,5,8) true, Bracket.fact (0,8,9) false, Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩, ⟨areaIndex (0,1,9),false,(5234489787859/6280000000000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(20131564659/200000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (35729857/39250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123580509/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179868435341/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (5234489787859/6280000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (176095620581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (454853/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (20131564659/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms1 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,3,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation2 : Relation := .fan (0,2,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,3,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,2,3,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨7,0,3,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨7,2,3,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨8,0,1,3,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,2,3,4,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 3 2 4 8 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 4 0 3 5 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 4 0 3 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 7 0 3 4 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 7 0 3 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 8 0 3 4 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 7 8 0 3 4 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 9 0 2 3 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,1,3,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,3,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,3,8,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,4,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (1,2,3,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,3,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (2,4,5,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,7,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def terms30 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms31 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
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

def relation34 : Relation := .fan (0,1,3) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,3,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (0,8,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (1,2,3) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,3,8) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (3,5,7) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨8,2,3,7,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨9,0,3,7,8⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 0 3 2 7 8 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 2 5 1 3 4 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 3 8 0 2 4 5

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 7 8 1 2 3 5

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 7 9 0 1 2 3

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (0,7,8,9)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (1,2,4,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (2,3,8,9)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (1,2,4) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (2,4,8) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨8,0,2,3,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨8,2,4,7,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (0,2,3,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,2,3,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (2,4,7,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (2,4,8,9)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 2 7 3 4 8 9

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (0,2,3,8)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (3,5,7,8)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨3,2,4,8,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (0,1,7,9)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 2 8 1 3 4 7

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (0,2,8,9)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .fan (0,2,3) 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (0,3,7) 8

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 7 9 0 2 4 8

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .affine (0,2,7,9)

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .affine (2,4,7,9)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .fan (2,3,5) 7

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨7,0,1,8,9⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (0,2,4,8)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (0,2,5,8)

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .affine (0,2,7,9)

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .affine (1,2,3,5)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (2,3,7,9)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .fan (4,5,7) 8

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .six 2 5 0 1 3 7

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (0,1,7,9)

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .affine (0,3,7,9)

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .affine (1,7,8,9)

def clause90 : Clause := [(relation90.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 21],⟨areaIndex (0,7,8),false,(281727/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 14],⟨areaIndex (3,7,8),false,(187287/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 47, 25],⟨areaIndex (0,2,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 3,[10, 51, 43],⟨areaIndex (3,8,9),false,(415137/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[57, 44, 56, 52, 11],⟨areaIndex (0,2,8),true,(10279/40000)⟩⟩, .regular ⟨.polynomial 5,[56, 45, 53, 49, 12],⟨areaIndex (0,4,8),true,(117673/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[56, 33, 54, 35, 16],⟨areaIndex (3,5,8),true,(12577/125000)⟩⟩, .regular ⟨.polynomial 7,[1, 29, 51, 30, 16],⟨areaIndex (4,8,9),true,(232049/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[57, 29, 50, 36, 6],⟨areaIndex (0,2,7),true,(184721/1000000)⟩⟩, .regular ⟨.polynomial 9,[58, 22, 50, 25, 8],⟨areaIndex (3,7,9),true,(122799/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[38, 23, 31, 0, 8],⟨areaIndex (2,7,9),true,(53579/500000)⟩⟩, .regular ⟨.polynomial 11,[59, 42, 51, 45, 7],⟨areaIndex (0,1,8),true,(31251/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(31251/250000)⟩, ⟨areaIndex (2,7,9),true,(53579/500000)⟩, ⟨areaIndex (3,7,9),true,(122799/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(184721/1000000)⟩, ⟨areaIndex (4,8,9),true,(232049/1000000)⟩, ⟨areaIndex (3,5,8),true,(12577/125000)⟩,
   ⟨areaIndex (0,4,8),true,(117673/1000000)⟩, ⟨areaIndex (0,2,8),true,(10279/40000)⟩, ⟨areaIndex (3,8,9),false,(415137/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(509577/1000000)⟩, ⟨areaIndex (3,7,8),false,(187287/1000000)⟩, ⟨areaIndex (0,7,8),false,(281727/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[39, 26, 33, 5, 10],⟨areaIndex (2,5,8),true,(188503/1000000)⟩⟩, .regular ⟨.polynomial 13,[39, 5, 33, 30, 9],⟨areaIndex (2,4,9),true,(57243/500000)⟩⟩,
   .regular ⟨.polynomial 14,[37, 61, 34, 65, 0, 62, 24],⟨areaIndex (4,8,9),true,(129181/500000)⟩⟩, .regular ⟨.polynomial 15,[65, 38, 58, 45, 63, 40, 24],⟨areaIndex (3,5,8),true,(115137/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[64, 2, 56, 46, 63, 39, 25],⟨areaIndex (3,8,9),true,(269191/1000000)⟩⟩, .regular ⟨.polynomial 16,[13, 26, 65, 3, 57, 47, 64],⟨areaIndex (2,4,8),false,(58049/125000)⟩⟩,
   .regular ⟨.polynomial 17,[69, 7, 35, 9, 65, 42, 24],⟨areaIndex (2,3,7),true,(21021/200000)⟩⟩, .regular ⟨.polynomial 18,[67, 8, 59, 0, 66, 40, 15],⟨areaIndex (0,2,7),true,(125057/500000)⟩⟩,
   .regular ⟨.polynomial 19,[71, 40, 37, 15, 67, 43, 26],⟨areaIndex (2,3,8),true,(17441/62500)⟩⟩, .regular ⟨.polynomial 20,[72, 34, 38, 63, 68, 36, 27],⟨areaIndex (3,7,8),true,(46897/500000)⟩⟩,
   .regular ⟨.polynomial 21,[75, 35, 1, 63, 70, 11, 19],⟨areaIndex (3,7,9),true,(197143/1000000)⟩⟩, .regular ⟨.polynomial 22,[11, 71, 57],⟨areaIndex (0,1,3),true,(77751/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(77751/250000)⟩, ⟨areaIndex (3,7,9),true,(197143/1000000)⟩, ⟨areaIndex (3,7,8),true,(46897/500000)⟩,
   ⟨areaIndex (2,3,8),true,(17441/62500)⟩, ⟨areaIndex (0,2,7),true,(125057/500000)⟩, ⟨areaIndex (2,3,7),true,(21021/200000)⟩,
   ⟨areaIndex (2,4,8),false,(58049/125000)⟩, ⟨areaIndex (3,8,9),true,(269191/1000000)⟩, ⟨areaIndex (3,5,8),true,(115137/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(129181/500000)⟩, ⟨areaIndex (2,4,9),true,(57243/500000)⟩, ⟨areaIndex (2,5,8),true,(188503/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[72, 66, 2],⟨areaIndex (0,3,7),true,(139897/500000)⟩⟩, .regular ⟨.polynomial 24,[73, 32, 8],⟨areaIndex (0,8,9),false,(212473/500000)⟩⟩,
   .regular ⟨.polynomial 25,[20, 68, 41],⟨areaIndex (0,4,7),true,(303673/1000000)⟩⟩, .regular ⟨.polynomial 26,[66, 62, 8],⟨areaIndex (1,2,3),true,(58221/200000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 49, 6],⟨areaIndex (2,3,8),true,(291899/1000000)⟩⟩, .regular ⟨.polynomial 28,[30, 52, 16],⟨areaIndex (4,5,8),false,(207037/500000)⟩⟩,
   .regular ⟨.polynomial 29,[51, 19, 43],⟨areaIndex (2,8,9),true,(146579/500000)⟩⟩, .support 30 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [0, 5] ⟨areaIndex (0,2,9),true,(85691/500000)⟩,
   .support 31 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [1, 14] ⟨areaIndex (2,4,9),true,(80039/500000)⟩, .regular ⟨.polynomial 32,[5],⟨areaIndex (1,2,5),true,(58221/200000)⟩⟩,
   .regular ⟨.polynomial 33,[53],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[45, 6, 83, 30, 81, 60, 54],⟨areaIndex (4,5,8),true,(38787/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(38787/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(58221/200000)⟩,
   ⟨areaIndex (2,4,9),true,(80039/500000)⟩, ⟨areaIndex (0,2,9),true,(85691/500000)⟩, ⟨areaIndex (2,8,9),true,(146579/500000)⟩,
   ⟨areaIndex (4,5,8),false,(207037/500000)⟩, ⟨areaIndex (2,3,8),true,(291899/1000000)⟩, ⟨areaIndex (1,2,3),true,(58221/200000)⟩,
   ⟨areaIndex (0,4,7),true,(303673/1000000)⟩, ⟨areaIndex (0,8,9),false,(212473/500000)⟩, ⟨areaIndex (0,3,7),true,(139897/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[45, 60, 9, 16, 89, 66],⟨areaIndex (2,3,7),true,(10681/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[46, 60, 31, 32, 84, 63, 54],⟨areaIndex (3,8,9),true,(283203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[45, 15, 79, 13, 93, 10, 76],⟨areaIndex (1,2,7),true,(58203/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,2, false⟩,[46, 1, 79, 87, 92, 7],⟨areaIndex (0,2,8),true,(66559/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[47, 2, 80, 88, 47],⟨areaIndex (0,8,9),false,(205467/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,9, true⟩,[48, 3, 81, 89, 52, 45],⟨areaIndex (1,8,9),false,(68911/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[49, 4, 82, 90, 52, 68],⟨areaIndex (2,3,8),false,(463327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,4, true⟩,[50, 5, 83, 91, 52, 73, 10],⟨areaIndex (2,4,8),false,(404057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[51, 6, 84, 92, 52, 46],⟨areaIndex (2,8,9),false,(541229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, true⟩,[4, 58, 86, 87, 92, 7],⟨areaIndex (3,7,9),true,(110577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[4, 59, 78, 79, 83, 64, 63],⟨areaIndex (3,4,7),true,(25023/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[12, 31, 34, 18, 102, 23, 101],⟨areaIndex (0,1,8),true,(34577/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(34577/250000)⟩, ⟨areaIndex (3,4,7),true,(25023/250000)⟩, ⟨areaIndex (3,7,9),true,(110577/500000)⟩,
   ⟨areaIndex (2,8,9),false,(541229/1000000)⟩, ⟨areaIndex (2,4,8),false,(404057/1000000)⟩, ⟨areaIndex (2,3,8),false,(463327/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(68911/100000)⟩, ⟨areaIndex (0,8,9),false,(205467/500000)⟩, ⟨areaIndex (0,2,8),true,(66559/250000)⟩,
   ⟨areaIndex (1,2,7),true,(58203/500000)⟩, ⟨areaIndex (3,8,9),true,(283203/1000000)⟩, ⟨areaIndex (2,3,7),true,(10681/100000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[5, 26, 69, 11, 103, 24, 0],⟨areaIndex (0,1,7),true,(147203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[6, 27, 70, 12, 51, 45],⟨areaIndex (3,7,9),false,(376847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[51, 14, 37, 73, 15, 69],⟨areaIndex (3,5,8),false,(40613/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[7, 66, 72, 75, 16, 70, 0],⟨areaIndex (3,5,7),false,(35097/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[8, 67, 73, 76, 53, 22],⟨areaIndex (4,5,7),false,(285533/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,3, true⟩,[8, 66, 42, 74, 106, 101, 100],⟨areaIndex (0,3,7),true,(299541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,8, true⟩,[9, 67, 43, 75, 14, 94],⟨areaIndex (0,7,8),true,(11711/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,8, false⟩,[10, 68, 44, 76, 26, 17],⟨areaIndex (3,7,8),true,(4941/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 70, 0, 40, 32, 110, 7],⟨areaIndex (0,1,8),true,(140217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,5, true⟩,[4, 71, 72, 21, 76, 5],⟨areaIndex (3,5,8),false,(181753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[5, 72, 73, 22, 5],⟨areaIndex (4,5,8),false,(192533/500000)⟩⟩, .regular ⟨.polynomial 1,[3, 72],⟨areaIndex (0,3,9),true,(69867/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(69867/100000)⟩, ⟨areaIndex (4,5,8),false,(192533/500000)⟩, ⟨areaIndex (3,5,8),false,(181753/500000)⟩,
   ⟨areaIndex (0,1,8),true,(140217/1000000)⟩, ⟨areaIndex (3,7,8),true,(4941/50000)⟩, ⟨areaIndex (0,7,8),true,(11711/125000)⟩,
   ⟨areaIndex (0,3,7),true,(299541/1000000)⟩, ⟨areaIndex (4,5,7),false,(285533/500000)⟩, ⟨areaIndex (3,5,7),false,(35097/62500)⟩,
   ⟨areaIndex (3,5,8),false,(40613/100000)⟩, ⟨areaIndex (3,7,9),false,(376847/1000000)⟩, ⟨areaIndex (0,1,7),true,(147203/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[3, 108, 94],⟨areaIndex (0,1,3),true,(326217/1000000)⟩⟩, .regular ⟨.polynomial 35,[68, 102, 15],⟨areaIndex (0,3,7),false,(472983/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 103, 75],⟨areaIndex (0,8,9),true,(34961/125000)⟩⟩, .regular ⟨.polynomial 37,[24, 98, 26],⟨areaIndex (1,2,3),true,(39527/125000)⟩⟩,
   .regular ⟨.polynomial 38,[27, 85, 8],⟨areaIndex (2,3,8),true,(29863/100000)⟩⟩, .regular ⟨.polynomial 39,[49, 9, 79],⟨areaIndex (3,5,7),true,(306957/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[120, 91, 112, 32, 69],⟨areaIndex (0,2,5),true,(103921/1000000)⟩⟩, .regular ⟨.polynomial 9,[13, 80, 108, 11, 17],⟨areaIndex (0,7,8),true,(98309/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[31, 82, 89, 2, 66],⟨areaIndex (2,5,7),true,(205461/1000000)⟩⟩, .regular ⟨.polynomial 10,[32, 82, 90, 23, 67],⟨areaIndex (2,7,9),true,(32571/200000)⟩⟩,
   .regular ⟨.polynomial 42,[118, 55, 7, 88, 66],⟨areaIndex (0,4,8),true,(24107/200000)⟩⟩, .regular ⟨.polynomial 12,[6, 85, 92, 55, 69],⟨areaIndex (2,5,8),true,(205461/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(205461/1000000)⟩, ⟨areaIndex (0,4,8),true,(24107/200000)⟩, ⟨areaIndex (2,7,9),true,(32571/200000)⟩,
   ⟨areaIndex (2,5,7),true,(205461/1000000)⟩, ⟨areaIndex (0,7,8),true,(98309/1000000)⟩, ⟨areaIndex (0,2,5),true,(103921/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(306957/1000000)⟩, ⟨areaIndex (2,3,8),true,(29863/100000)⟩, ⟨areaIndex (1,2,3),true,(39527/125000)⟩,
   ⟨areaIndex (0,8,9),true,(34961/125000)⟩, ⟨areaIndex (0,3,7),false,(472983/1000000)⟩, ⟨areaIndex (0,1,3),true,(326217/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 43,[7, 85, 93, 34, 27],⟨areaIndex (3,7,8),true,(99977/1000000)⟩⟩, .regular ⟨.polynomial 44,[13, 86, 114, 35, 32],⟨areaIndex (3,7,9),true,(222211/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[97, 14, 43, 125, 41, 122, 84],⟨areaIndex (4,8,9),true,(26611/100000)⟩⟩, .regular ⟨.polynomial 45,[96, 15, 88, 128, 5, 123, 13],⟨areaIndex (2,8,9),true,(152927/500000)⟩⟩,
   .regular ⟨.polynomial 46,[113, 7, 29, 42, 111, 101, 41],⟨areaIndex (1,4,7),true,(2129/15625)⟩⟩, .regular ⟨.polynomial 17,[128, 7, 94, 57, 17, 101, 83],⟨areaIndex (2,3,7),true,(59439/500000)⟩⟩,
   .regular ⟨.polynomial 18,[126, 8, 15, 0, 18, 99, 74],⟨areaIndex (0,2,7),true,(273091/1000000)⟩⟩, .regular ⟨.polynomial 47,[104, 127, 125, 14, 12, 97, 88],⟨areaIndex (3,5,8),true,(57839/500000)⟩⟩,
   .regular ⟨.polynomial 48,[16, 94, 116, 101, 46, 7, 45],⟨areaIndex (1,7,8),true,(53581/500000)⟩⟩, .regular ⟨.polynomial 49,[136, 7, 17, 122, 20, 11, 91],⟨areaIndex (1,7,9),true,(459/4000)⟩⟩,
   .regular ⟨.polynomial 21,[135, 95, 17, 123, 130, 12, 32],⟨areaIndex (0,2,8),true,(57031/200000)⟩⟩, .regular ⟨.polynomial 50,[15, 124, 96],⟨areaIndex (0,8,9),true,(284309/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(284309/1000000)⟩, ⟨areaIndex (0,2,8),true,(57031/200000)⟩, ⟨areaIndex (1,7,9),true,(459/4000)⟩,
   ⟨areaIndex (1,7,8),true,(53581/500000)⟩, ⟨areaIndex (3,5,8),true,(57839/500000)⟩, ⟨areaIndex (0,2,7),true,(273091/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(59439/500000)⟩, ⟨areaIndex (1,4,7),true,(2129/15625)⟩, ⟨areaIndex (2,8,9),true,(152927/500000)⟩,
   ⟨areaIndex (4,8,9),true,(26611/100000)⟩, ⟨areaIndex (3,7,9),true,(222211/1000000)⟩, ⟨areaIndex (3,7,8),true,(99977/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 26,[45, 119, 6],⟨areaIndex (1,2,3),true,(82071/250000)⟩⟩, .regular ⟨.polynomial 51,[46, 8, 109],⟨areaIndex (1,2,4),true,(172831/500000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 107, 13],⟨areaIndex (2,3,8),true,(62371/200000)⟩⟩, .regular ⟨.polynomial 52,[44, 11, 49],⟨areaIndex (2,3,9),true,(12573/100000)⟩⟩,
   .regular ⟨.polynomial 29,[109, 18, 101],⟨areaIndex (2,8,9),true,(69771/200000)⟩⟩, .support 31 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [0, 45] ⟨areaIndex (2,4,9),true,(105533/500000)⟩,
   .regular ⟨.polynomial 32,[5],⟨areaIndex (1,2,5),true,(82071/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[100, 114, 20, 8, 31, 3, 108],⟨areaIndex (3,8,9),true,(72289/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[99, 0, 8, 140, 99],⟨areaIndex (0,8,9),false,(404981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,9, true⟩,[100, 1, 9, 141, 104, 97],⟨areaIndex (1,8,9),false,(172059/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[101, 2, 10, 142, 104, 6],⟨areaIndex (2,3,8),false,(226697/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,4, true⟩,[102, 3, 11, 143, 104, 125, 5],⟨areaIndex (2,4,8),false,(48911/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(48911/125000)⟩, ⟨areaIndex (2,3,8),false,(226697/500000)⟩, ⟨areaIndex (1,8,9),false,(172059/250000)⟩,
   ⟨areaIndex (0,8,9),false,(404981/1000000)⟩, ⟨areaIndex (3,8,9),true,(72289/250000)⟩, ⟨areaIndex (1,2,5),true,(82071/250000)⟩,
   ⟨areaIndex (2,4,9),true,(105533/500000)⟩, ⟨areaIndex (2,8,9),true,(69771/200000)⟩, ⟨areaIndex (2,3,9),true,(12573/100000)⟩,
   ⟨areaIndex (2,3,8),true,(62371/200000)⟩, ⟨areaIndex (1,2,4),true,(172831/500000)⟩, ⟨areaIndex (1,2,3),true,(82071/250000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[103, 4, 12, 144, 104, 98],⟨areaIndex (2,8,9),false,(269941/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[104, 5, 13, 145, 104],⟨areaIndex (3,8,9),false,(102457/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, true⟩,[5, 111, 139, 30, 38, 6],⟨areaIndex (3,7,9),true,(56711/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[5, 112, 17, 18, 136, 117, 116],⟨areaIndex (3,4,7),true,(100101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[65, 20, 28, 13, 155, 39, 154],⟨areaIndex (0,1,8),true,(14583/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[66, 21, 29, 14, 16, 10],⟨areaIndex (1,2,8),true,(187239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[7, 29, 123, 24, 157, 41, 1],⟨areaIndex (0,1,7),true,(154689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[8, 30, 124, 25, 105, 5],⟨areaIndex (3,7,9),false,(370773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[8, 119, 125, 128, 18, 2],⟨areaIndex (1,2,7),true,(63329/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[9, 120, 126, 129, 70, 124, 47],⟨areaIndex (3,5,7),false,(135037/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[10, 121, 127, 130, 107, 47],⟨areaIndex (4,5,7),false,(277019/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,3, true⟩,[10, 120, 37, 128, 160, 155, 47],⟨areaIndex (0,3,7),true,(15043/50000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(15043/50000)⟩, ⟨areaIndex (4,5,7),false,(277019/500000)⟩, ⟨areaIndex (3,5,7),false,(135037/250000)⟩,
   ⟨areaIndex (1,2,7),true,(63329/500000)⟩, ⟨areaIndex (3,7,9),false,(370773/1000000)⟩, ⟨areaIndex (0,1,7),true,(154689/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(187239/1000000)⟩, ⟨areaIndex (0,1,8),true,(14583/100000)⟩, ⟨areaIndex (3,4,7),true,(100101/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(56711/250000)⟩, ⟨areaIndex (3,8,9),false,(102457/250000)⟩, ⟨areaIndex (2,8,9),false,(269941/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,8, false⟩,[11, 121, 38, 129, 21, 16],⟨areaIndex (3,7,8),true,(10353/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,8, false⟩,[12, 122, 39, 130, 132, 34],⟨areaIndex (4,7,8),true,(939/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 124, 1, 30, 49, 164, 7],⟨areaIndex (0,1,8),true,(29273/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[5, 125, 2, 31, 26, 20, 6],⟨areaIndex (1,2,8),true,(100009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,5, true⟩,[5, 126, 2, 76, 131, 6],⟨areaIndex (3,5,8),false,(342323/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 126],⟨areaIndex (0,3,9),true,(35169/50000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 162, 148],⟨areaIndex (0,1,3),true,(66473/200000)⟩⟩, .regular ⟨.polynomial 37,[10, 150, 37],⟨areaIndex (1,2,3),true,(42317/125000)⟩⟩,
   .regular ⟨.polynomial 53,[11, 39, 140],⟨areaIndex (1,2,4),true,(177957/500000)⟩⟩, .regular ⟨.polynomial 38,[39, 138, 8],⟨areaIndex (2,3,8),true,(19713/62500)⟩⟩,
   .regular ⟨.polynomial 54,[142, 139, 8],⟨areaIndex (2,4,8),true,(2799/10000)⟩⟩, .regular ⟨.polynomial 39,[39, 10, 133],⟨areaIndex (3,5,7),true,(19513/62500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(19513/62500)⟩, ⟨areaIndex (2,4,8),true,(2799/10000)⟩, ⟨areaIndex (2,3,8),true,(19713/62500)⟩,
   ⟨areaIndex (1,2,4),true,(177957/500000)⟩, ⟨areaIndex (1,2,3),true,(42317/125000)⟩, ⟨areaIndex (0,1,3),true,(66473/200000)⟩,
   ⟨areaIndex (0,3,9),true,(35169/50000)⟩, ⟨areaIndex (3,5,8),false,(342323/1000000)⟩, ⟨areaIndex (1,2,8),true,(100009/500000)⟩,
   ⟨areaIndex (0,1,8),true,(29273/200000)⟩, ⟨areaIndex (4,7,8),true,(939/10000)⟩, ⟨areaIndex (3,7,8),true,(10353/100000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 55,[3, 141, 8, 144, 24],⟨areaIndex (1,2,7),true,(33033/250000)⟩⟩, .regular ⟨.polynomial 40,[175, 146, 167, 30, 124],⟨areaIndex (0,2,5),true,(107843/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[14, 135, 163, 13, 18],⟨areaIndex (0,7,8),true,(12679/125000)⟩⟩, .regular ⟨.polynomial 41,[45, 137, 144, 3, 121],⟨areaIndex (2,5,7),true,(214061/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[46, 137, 145, 25, 122],⟨areaIndex (2,7,9),true,(171673/1000000)⟩⟩, .regular ⟨.polynomial 56,[173, 36, 41, 7, 27],⟨areaIndex (0,2,8),true,(29797/100000)⟩⟩,
   .regular ⟨.polynomial 42,[174, 51, 42, 144, 28],⟨areaIndex (0,4,8),true,(124903/1000000)⟩⟩, .regular ⟨.polynomial 12,[9, 141, 148, 47, 125],⟨areaIndex (2,5,8),true,(214061/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 141, 149, 36, 31],⟨areaIndex (3,7,8),true,(52071/500000)⟩⟩, .regular ⟨.polynomial 57,[10, 142, 150, 54, 32],⟨areaIndex (4,7,8),true,(18811/200000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 143, 171, 38, 37],⟨areaIndex (3,7,9),true,(113963/500000)⟩⟩, .regular ⟨.polynomial 14,[12, 17, 42, 182, 41, 179, 141],⟨areaIndex (4,8,9),true,(139891/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(139891/500000)⟩, ⟨areaIndex (3,7,9),true,(113963/500000)⟩, ⟨areaIndex (4,7,8),true,(18811/200000)⟩,
   ⟨areaIndex (3,7,8),true,(52071/500000)⟩, ⟨areaIndex (2,5,8),true,(214061/1000000)⟩, ⟨areaIndex (0,4,8),true,(124903/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(29797/100000)⟩, ⟨areaIndex (2,7,9),true,(171673/1000000)⟩, ⟨areaIndex (2,5,7),true,(214061/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(12679/125000)⟩, ⟨areaIndex (0,2,5),true,(107843/1000000)⟩, ⟨areaIndex (1,2,7),true,(33033/250000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 46,[169, 8, 32, 41, 167, 157, 97],⟨areaIndex (1,4,7),true,(70871/500000)⟩⟩, .regular ⟨.polynomial 17,[184, 8, 150, 54, 19, 157, 139],⟨areaIndex (2,3,7),true,(30703/250000)⟩⟩,
   .regular ⟨.polynomial 18,[182, 9, 50, 0, 20, 155, 36],⟨areaIndex (0,2,7),true,(283769/1000000)⟩⟩, .regular ⟨.polynomial 47,[160, 183, 181, 17, 13, 153, 144],⟨areaIndex (3,5,8),true,(117861/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[20, 150, 172, 157, 45, 7, 101],⟨areaIndex (1,7,8),true,(115057/1000000)⟩⟩, .regular ⟨.polynomial 49,[192, 6, 21, 178, 22, 12, 147],⟨areaIndex (1,7,9),true,(122021/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[3, 30, 4],⟨areaIndex (0,2,3),true,(707441/1000000)⟩⟩, .regular ⟨.polynomial 59,[149, 25, 141],⟨areaIndex (0,2,9),false,(138057/200000)⟩⟩,
   .regular ⟨.polynomial 50,[17, 181, 153],⟨areaIndex (0,8,9),true,(35929/125000)⟩⟩, .regular ⟨.polynomial 26,[20, 176, 7],⟨areaIndex (1,2,3),true,(43493/125000)⟩⟩,
   .regular ⟨.polynomial 51,[21, 9, 166],⟨areaIndex (1,2,4),true,(183437/500000)⟩⟩, .regular ⟨.polynomial 27,[9, 164, 14],⟨areaIndex (2,3,8),true,(159977/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(159977/500000)⟩, ⟨areaIndex (1,2,4),true,(183437/500000)⟩, ⟨areaIndex (1,2,3),true,(43493/125000)⟩,
   ⟨areaIndex (0,8,9),true,(35929/125000)⟩, ⟨areaIndex (0,2,9),false,(138057/200000)⟩, ⟨areaIndex (0,2,3),true,(707441/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(122021/1000000)⟩, ⟨areaIndex (1,7,8),true,(115057/1000000)⟩, ⟨areaIndex (3,5,8),true,(117861/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(283769/1000000)⟩, ⟨areaIndex (2,3,7),true,(30703/250000)⟩, ⟨areaIndex (1,4,7),true,(70871/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 52,[49, 55, 52],⟨areaIndex (2,3,9),true,(184617/1000000)⟩⟩, .regular ⟨.polynomial 60,[169, 166, 15],⟨areaIndex (2,4,8),true,(56011/200000)⟩⟩,
   .regular ⟨.polynomial 61,[50, 57, 14],⟨areaIndex (2,4,9),true,(237349/1000000)⟩⟩, .regular ⟨.polynomial 29,[168, 22, 160],⟨areaIndex (2,8,9),true,(357673/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6],⟨areaIndex (1,2,5),true,(43493/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[158, 3, 22, 23, 35, 4, 166],⟨areaIndex (3,8,9),true,(149941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[157, 0, 9, 198, 157],⟨areaIndex (0,8,9),false,(78851/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,9, true⟩,[158, 1, 10, 199, 162, 155],⟨areaIndex (1,8,9),false,(343861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[159, 2, 11, 200, 162, 7],⟨areaIndex (2,3,8),false,(110717/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,4, true⟩,[160, 3, 12, 201, 162, 183, 6],⟨areaIndex (2,4,8),false,(76843/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[161, 4, 13, 202, 14, 156],⟨areaIndex (2,8,9),false,(53717/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[162, 5, 14, 203, 162],⟨areaIndex (3,8,9),false,(81341/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(81341/200000)⟩, ⟨areaIndex (2,8,9),false,(53717/100000)⟩, ⟨areaIndex (2,4,8),false,(76843/200000)⟩,
   ⟨areaIndex (2,3,8),false,(110717/250000)⟩, ⟨areaIndex (1,8,9),false,(343861/500000)⟩, ⟨areaIndex (0,8,9),false,(78851/200000)⟩,
   ⟨areaIndex (3,8,9),true,(149941/500000)⟩, ⟨areaIndex (1,2,5),true,(43493/125000)⟩, ⟨areaIndex (2,8,9),true,(357673/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(237349/1000000)⟩, ⟨areaIndex (2,4,8),true,(56011/200000)⟩, ⟨areaIndex (2,3,9),true,(184617/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,4,9, false⟩,[163, 6, 15, 204, 162, 173],⟨areaIndex (4,8,9),false,(210399/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, true⟩,[6, 170, 198, 34, 43, 7],⟨areaIndex (3,7,9),true,(236657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[6, 171, 20, 21, 195, 176, 175],⟨areaIndex (3,4,7),true,(50053/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[124, 23, 31, 15, 214, 44, 213],⟨areaIndex (0,1,8),true,(37373/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[125, 24, 32, 16, 18, 11],⟨areaIndex (1,2,8),true,(204859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[8, 32, 182, 27, 216, 46, 1],⟨areaIndex (0,1,7),true,(158931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[9, 33, 183, 28, 164, 6],⟨areaIndex (3,7,9),false,(18311/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[9, 33, 184, 187, 20, 2],⟨areaIndex (1,2,7),true,(138389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[10, 34, 185, 188, 189, 36],⟨areaIndex (2,5,7),true,(219797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[11, 35, 186, 189, 130, 184, 52],⟨areaIndex (3,5,7),false,(528267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,3, true⟩,[11, 179, 41, 187, 27, 214, 52],⟨areaIndex (0,3,7),true,(76263/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,8, false⟩,[12, 180, 42, 188, 23, 17],⟨areaIndex (3,7,8),true,(107311/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(107311/1000000)⟩, ⟨areaIndex (0,3,7),true,(76263/250000)⟩, ⟨areaIndex (3,5,7),false,(528267/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(219797/1000000)⟩, ⟨areaIndex (1,2,7),true,(138389/1000000)⟩, ⟨areaIndex (3,7,9),false,(18311/50000)⟩,
   ⟨areaIndex (0,1,7),true,(158931/1000000)⟩, ⟨areaIndex (1,2,8),true,(204859/1000000)⟩, ⟨areaIndex (0,1,8),true,(37373/250000)⟩,
   ⟨areaIndex (3,4,7),true,(50053/500000)⟩, ⟨areaIndex (3,7,9),true,(236657/1000000)⟩, ⟨areaIndex (4,8,9),false,(210399/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,4,8, false⟩,[13, 181, 43, 189, 22, 36],⟨areaIndex (4,7,8),true,(24231/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 183, 1, 33, 54, 223, 7],⟨areaIndex (0,1,8),true,(149849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[4, 184, 2, 34, 28, 21, 6],⟨areaIndex (1,2,8),true,(217849/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 184],⟨areaIndex (0,3,9),true,(707161/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 220, 206],⟨areaIndex (0,1,3),true,(335849/1000000)⟩⟩, .regular ⟨.polynomial 37,[9, 208, 39],⟨areaIndex (1,2,3),true,(354201/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 41, 198],⟨areaIndex (1,2,4),true,(373131/1000000)⟩⟩, .regular ⟨.polynomial 38,[41, 196, 7],⟨areaIndex (2,3,8),true,(323123/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[200, 197, 7],⟨areaIndex (2,4,8),true,(70731/250000)⟩⟩, .regular ⟨.polynomial 55,[2, 198, 6, 201, 23],⟨areaIndex (1,2,7),true,(143047/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[232, 203, 224, 29, 181],⟨areaIndex (0,2,5),true,(109917/1000000)⟩⟩, .regular ⟨.polynomial 9,[12, 192, 220, 11, 16],⟨areaIndex (0,7,8),true,(104717/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(104717/1000000)⟩, ⟨areaIndex (0,2,5),true,(109917/1000000)⟩, ⟨areaIndex (1,2,7),true,(143047/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(70731/250000)⟩, ⟨areaIndex (2,3,8),true,(323123/1000000)⟩, ⟨areaIndex (1,2,4),true,(373131/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(354201/1000000)⟩, ⟨areaIndex (0,1,3),true,(335849/1000000)⟩, ⟨areaIndex (0,3,9),true,(707161/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(217849/1000000)⟩, ⟨areaIndex (0,1,8),true,(149849/1000000)⟩, ⟨areaIndex (4,7,8),true,(24231/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 10,[46, 193, 201, 22, 178],⟨areaIndex (2,7,9),true,(178499/1000000)⟩⟩, .regular ⟨.polynomial 56,[229, 33, 40, 5, 25],⟨areaIndex (0,2,8),true,(310149/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[230, 50, 41, 200, 26],⟨areaIndex (0,4,8),true,(129703/1000000)⟩⟩, .regular ⟨.polynomial 12,[7, 197, 204, 47, 181],⟨areaIndex (2,5,8),true,(6843/31250)⟩⟩,
   .regular ⟨.polynomial 43,[8, 197, 205, 34, 29],⟨areaIndex (3,7,8),true,(5393/50000)⟩⟩, .regular ⟨.polynomial 57,[8, 198, 206, 53, 30],⟨areaIndex (4,7,8),true,(97421/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 199, 227, 36, 35],⟨areaIndex (3,7,9),true,(237549/1000000)⟩⟩, .regular ⟨.polynomial 14,[10, 15, 39, 238, 40, 235, 197],⟨areaIndex (4,8,9),true,(287041/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[225, 23, 29, 39, 223, 213, 153],⟨areaIndex (1,4,7),true,(28967/200000)⟩⟩, .regular ⟨.polynomial 62,[207, 8, 39, 213, 206, 210, 32],⟨areaIndex (2,3,7),true,(3157/25000)⟩⟩,
   .regular ⟨.polynomial 47,[215, 238, 236, 14, 11, 208, 199],⟨areaIndex (3,5,8),true,(59447/500000)⟩⟩, .regular ⟨.polynomial 48,[17, 205, 227, 212, 42, 6, 156],⟨areaIndex (1,7,8),true,(60173/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(60173/500000)⟩, ⟨areaIndex (3,5,8),true,(59447/500000)⟩, ⟨areaIndex (2,3,7),true,(3157/25000)⟩,
   ⟨areaIndex (1,4,7),true,(28967/200000)⟩, ⟨areaIndex (4,8,9),true,(287041/1000000)⟩, ⟨areaIndex (3,7,9),true,(237549/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(97421/1000000)⟩, ⟨areaIndex (3,7,8),true,(5393/50000)⟩, ⟨areaIndex (2,5,8),true,(6843/31250)⟩,
   ⟨areaIndex (0,4,8),true,(129703/1000000)⟩, ⟨areaIndex (0,2,8),true,(310149/1000000)⟩, ⟨areaIndex (2,7,9),true,(178499/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 49,[247, 5, 18, 233, 19, 11, 202],⟨areaIndex (1,7,9),true,(2557/20000)⟩⟩, .regular ⟨.polynomial 63,[11, 241, 17],⟨areaIndex (0,2,3),true,(11348/15625)⟩⟩,
   .regular ⟨.polynomial 59,[204, 22, 196],⟨areaIndex (0,2,9),false,(85813/125000)⟩⟩, .regular ⟨.polynomial 50,[15, 236, 208],⟨areaIndex (0,8,9),true,(290717/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[18, 231, 6],⟨areaIndex (1,2,3),true,(362327/1000000)⟩⟩, .regular ⟨.polynomial 51,[19, 8, 221],⟨areaIndex (1,2,4),true,(190441/500000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 219, 13],⟨areaIndex (2,3,8),true,(16357/50000)⟩⟩, .regular ⟨.polynomial 52,[46, 51, 49],⟨areaIndex (2,3,9),true,(214687/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[224, 221, 14],⟨areaIndex (2,4,8),true,(283421/1000000)⟩⟩, .regular ⟨.polynomial 61,[47, 53, 13],⟨areaIndex (2,4,9),true,(260499/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[223, 21, 215],⟨areaIndex (2,8,9),true,(364499/1000000)⟩⟩, .regular ⟨.polynomial 64,[37, 18, 217],⟨areaIndex (3,5,8),false,(327407/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(327407/1000000)⟩, ⟨areaIndex (2,8,9),true,(364499/1000000)⟩, ⟨areaIndex (2,4,9),true,(260499/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(283421/1000000)⟩, ⟨areaIndex (2,3,9),true,(214687/1000000)⟩, ⟨areaIndex (2,3,8),true,(16357/50000)⟩,
   ⟨areaIndex (1,2,4),true,(190441/500000)⟩, ⟨areaIndex (1,2,3),true,(362327/1000000)⟩, ⟨areaIndex (0,8,9),true,(290717/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(85813/125000)⟩, ⟨areaIndex (0,2,3),true,(11348/15625)⟩, ⟨areaIndex (1,7,9),true,(2557/20000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 32,[7],⟨areaIndex (1,2,5),true,(362327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[214, 4, 22, 23, 33, 5, 222],⟨areaIndex (3,8,9),true,(308351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,1, true⟩,[213, 0, 10, 254, 218, 217],⟨areaIndex (0,1,8),false,(265007/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[214, 1, 11, 255, 214],⟨areaIndex (0,8,9),false,(192893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,9, true⟩,[215, 2, 12, 256, 219, 212],⟨areaIndex (1,8,9),false,(687181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[216, 3, 13, 257, 219, 9],⟨areaIndex (2,3,8),false,(217781/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,4, true⟩,[217, 4, 14, 258, 219, 240, 8],⟨areaIndex (2,4,8),false,(377307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[218, 5, 15, 259, 16, 213],⟨areaIndex (2,8,9),false,(106883/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[219, 6, 16, 260, 219],⟨areaIndex (3,8,9),false,(20171/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,4,9, false⟩,[220, 7, 17, 261, 219, 230],⟨areaIndex (4,8,9),false,(13023/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[6, 227, 255, 34, 7, 225],⟨areaIndex (0,1,7),false,(559421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,8, true⟩,[7, 228, 256, 35, 263, 2],⟨areaIndex (3,7,8),false,(186499/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(186499/1000000)⟩, ⟨areaIndex (0,1,7),false,(559421/1000000)⟩, ⟨areaIndex (4,8,9),false,(13023/31250)⟩,
   ⟨areaIndex (3,8,9),false,(20171/50000)⟩, ⟨areaIndex (2,8,9),false,(106883/200000)⟩, ⟨areaIndex (2,4,8),false,(377307/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(217781/500000)⟩, ⟨areaIndex (1,8,9),false,(687181/1000000)⟩, ⟨areaIndex (0,8,9),false,(192893/500000)⟩,
   ⟨areaIndex (0,1,8),false,(265007/500000)⟩, ⟨areaIndex (3,8,9),true,(308351/1000000)⟩, ⟨areaIndex (1,2,5),true,(362327/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,9, true⟩,[8, 229, 257, 36, 44, 10],⟨areaIndex (3,7,9),true,(48961/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,1,9, true⟩,[221, 0, 24, 252, 221],⟨areaIndex (1,7,9),false,(45767/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[9, 231, 25, 26, 255, 236, 235],⟨areaIndex (3,4,7),true,(6257/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[184, 28, 35, 20, 274, 46, 273],⟨areaIndex (0,1,8),true,(15163/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[185, 29, 36, 21, 23, 15],⟨areaIndex (1,2,8),true,(218161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[11, 36, 242, 31, 276, 48, 1],⟨areaIndex (0,1,7),true,(3237/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[12, 37, 243, 32, 224, 9],⟨areaIndex (3,7,9),false,(181211/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[12, 37, 244, 247, 25, 2],⟨areaIndex (1,2,7),true,(73827/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[13, 38, 245, 248, 249, 40],⟨areaIndex (2,5,7),true,(225033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[14, 39, 246, 249, 190, 244, 21],⟨areaIndex (3,5,7),false,(517657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,3, true⟩,[14, 239, 45, 247, 32, 274, 54],⟨areaIndex (0,3,7),true,(969/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,8, false⟩,[15, 240, 46, 248, 28, 21],⟨areaIndex (3,7,8),true,(110589/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(110589/1000000)⟩, ⟨areaIndex (0,3,7),true,(969/3125)⟩, ⟨areaIndex (3,5,7),false,(517657/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(225033/1000000)⟩, ⟨areaIndex (1,2,7),true,(73827/500000)⟩, ⟨areaIndex (3,7,9),false,(181211/500000)⟩,
   ⟨areaIndex (0,1,7),true,(3237/20000)⟩, ⟨areaIndex (1,2,8),true,(218161/1000000)⟩, ⟨areaIndex (0,1,8),true,(15163/100000)⟩,
   ⟨areaIndex (3,4,7),true,(6257/62500)⟩, ⟨areaIndex (1,7,9),false,(45767/125000)⟩, ⟨areaIndex (3,7,9),true,(48961/200000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,4,8, false⟩,[16, 241, 47, 249, 27, 40],⟨areaIndex (4,7,8),true,(12409/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 243, 1, 38, 56, 283, 7],⟨areaIndex (0,1,8),true,(76221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[4, 244, 2, 39, 33, 25, 6],⟨areaIndex (1,2,8),true,(116041/500000)⟩⟩, .regular ⟨.polynomial 1,[3, 244],⟨areaIndex (0,3,9),true,(710439/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 280, 266],⟨areaIndex (0,1,3),true,(169221/500000)⟩⟩, .regular ⟨.polynomial 37,[9, 268, 43],⟨areaIndex (1,2,3),true,(183467/500000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 45, 258],⟨areaIndex (1,2,4),true,(385489/1000000)⟩⟩, .regular ⟨.polynomial 38,[45, 256, 7],⟨areaIndex (2,3,8),true,(329869/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[260, 257, 7],⟨areaIndex (2,4,8),true,(35659/125000)⟩⟩, .regular ⟨.polynomial 55,[2, 258, 6, 261, 26],⟨areaIndex (1,2,7),true,(152221/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[2, 255, 38, 256, 25],⟨areaIndex (2,3,4),true,(25107/200000)⟩⟩, .regular ⟨.polynomial 40,[293, 264, 285, 34, 242],⟨areaIndex (0,2,5),true,(55717/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(55717/500000)⟩, ⟨areaIndex (2,3,4),true,(25107/200000)⟩, ⟨areaIndex (1,2,7),true,(152221/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(35659/125000)⟩, ⟨areaIndex (2,3,8),true,(329869/1000000)⟩, ⟨areaIndex (1,2,4),true,(385489/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(183467/500000)⟩, ⟨areaIndex (0,1,3),true,(169221/500000)⟩, ⟨areaIndex (0,3,9),true,(710439/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(116041/500000)⟩, ⟨areaIndex (0,1,8),true,(76221/500000)⟩, ⟨areaIndex (4,7,8),true,(12409/125000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 9,[13, 253, 281, 12, 17],⟨areaIndex (0,7,8),true,(53973/500000)⟩⟩, .regular ⟨.polynomial 10,[51, 254, 262, 24, 25],⟨areaIndex (2,7,9),true,(92523/500000)⟩⟩,
   .regular ⟨.polynomial 56,[290, 39, 46, 6, 29],⟨areaIndex (0,2,8),true,(321741/1000000)⟩⟩, .regular ⟨.polynomial 42,[291, 55, 47, 261, 30],⟨areaIndex (0,4,8),true,(133189/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 258, 265, 53, 28],⟨areaIndex (2,5,8),true,(223781/1000000)⟩⟩, .regular ⟨.polynomial 43,[9, 258, 266, 39, 33],⟨areaIndex (3,7,8),true,(13883/125000)⟩⟩,
   .regular ⟨.polynomial 57,[9, 259, 267, 58, 34],⟨areaIndex (4,7,8),true,(19919/200000)⟩⟩, .regular ⟨.polynomial 44,[15, 260, 288, 41, 39],⟨areaIndex (3,7,9),true,(49119/200000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 16, 45, 299, 46, 296, 258],⟨areaIndex (4,8,9),true,(58617/200000)⟩⟩, .regular ⟨.polynomial 46,[286, 24, 30, 44, 284, 274, 214],⟨areaIndex (1,4,7),true,(29453/200000)⟩⟩,
   .regular ⟨.polynomial 62,[268, 8, 44, 274, 267, 271, 36],⟨areaIndex (2,3,7),true,(65431/500000)⟩⟩, .regular ⟨.polynomial 47,[276, 299, 297, 15, 11, 269, 260],⟨areaIndex (3,5,8),true,(59883/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(59883/500000)⟩, ⟨areaIndex (2,3,7),true,(65431/500000)⟩, ⟨areaIndex (1,4,7),true,(29453/200000)⟩,
   ⟨areaIndex (4,8,9),true,(58617/200000)⟩, ⟨areaIndex (3,7,9),true,(49119/200000)⟩, ⟨areaIndex (4,7,8),true,(19919/200000)⟩,
   ⟨areaIndex (3,7,8),true,(13883/125000)⟩, ⟨areaIndex (2,5,8),true,(223781/1000000)⟩, ⟨areaIndex (0,4,8),true,(133189/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(321741/1000000)⟩, ⟨areaIndex (2,7,9),true,(92523/500000)⟩, ⟨areaIndex (0,7,8),true,(53973/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 48,[18, 266, 288, 273, 47, 6, 217],⟨areaIndex (1,7,8),true,(62321/500000)⟩⟩, .regular ⟨.polynomial 49,[308, 5, 19, 294, 20, 11, 263],⟨areaIndex (1,7,9),true,(132977/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[39, 295, 36],⟨areaIndex (0,1,9),false,(832557/1000000)⟩⟩, .regular ⟨.polynomial 63,[12, 303, 19],⟨areaIndex (0,2,3),true,(74461/100000)⟩⟩,
   .regular ⟨.polynomial 59,[266, 24, 258],⟨areaIndex (0,2,9),false,(341613/500000)⟩⟩, .regular ⟨.polynomial 50,[16, 298, 270],⟨areaIndex (0,8,9),true,(146973/500000)⟩⟩,
   .regular ⟨.polynomial 26,[20, 293, 7],⟨areaIndex (1,2,3),true,(376083/1000000)⟩⟩, .regular ⟨.polynomial 51,[21, 9, 283],⟨areaIndex (1,2,4),true,(196243/500000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 281, 14],⟨areaIndex (2,3,8),true,(167463/500000)⟩⟩, .regular ⟨.polynomial 52,[51, 58, 55],⟨areaIndex (2,3,9),true,(29661/125000)⟩⟩,
   .regular ⟨.polynomial 60,[286, 283, 15],⟨areaIndex (2,4,8),true,(57119/200000)⟩⟩, .regular ⟨.polynomial 61,[52, 60, 14],⟨areaIndex (2,4,9),true,(280277/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(280277/1000000)⟩, ⟨areaIndex (2,4,8),true,(57119/200000)⟩, ⟨areaIndex (2,3,9),true,(29661/125000)⟩,
   ⟨areaIndex (2,3,8),true,(167463/500000)⟩, ⟨areaIndex (1,2,4),true,(196243/500000)⟩, ⟨areaIndex (1,2,3),true,(376083/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(146973/500000)⟩, ⟨areaIndex (0,2,9),false,(341613/500000)⟩, ⟨areaIndex (0,2,3),true,(74461/100000)⟩,
   ⟨areaIndex (0,1,9),false,(832557/1000000)⟩, ⟨areaIndex (1,7,9),true,(132977/1000000)⟩, ⟨areaIndex (1,7,8),true,(62321/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 29,[285, 22, 277],⟨areaIndex (2,8,9),true,(185523/500000)⟩⟩, .regular ⟨.polynomial 64,[39, 19, 279],⟨areaIndex (3,5,8),false,(313593/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[7],⟨areaIndex (1,2,5),true,(376083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[276, 4, 23, 24, 35, 5, 284],⟨areaIndex (3,8,9),true,(39353/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,1, true⟩,[275, 0, 10, 316, 280, 13],⟨areaIndex (0,1,8),false,(26133/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[276, 1, 11, 317, 276],⟨areaIndex (0,8,9),false,(379313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,9, true⟩,[277, 2, 12, 318, 15, 274],⟨areaIndex (1,8,9),false,(686161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[278, 3, 13, 319, 281, 9],⟨areaIndex (2,3,8),false,(429203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,4, true⟩,[279, 4, 14, 320, 281, 33, 8],⟨areaIndex (2,4,8),false,(92053/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[280, 5, 15, 321, 16, 275],⟨areaIndex (2,8,9),false,(13299/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[281, 6, 16, 322, 281],⟨areaIndex (3,8,9),false,(400191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,4,9, false⟩,[282, 7, 17, 323, 281, 292],⟨areaIndex (4,8,9),false,(51593/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(51593/125000)⟩, ⟨areaIndex (3,8,9),false,(400191/1000000)⟩, ⟨areaIndex (2,8,9),false,(13299/25000)⟩,
   ⟨areaIndex (2,4,8),false,(92053/250000)⟩, ⟨areaIndex (2,3,8),false,(429203/1000000)⟩, ⟨areaIndex (1,8,9),false,(686161/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(379313/1000000)⟩, ⟨areaIndex (0,1,8),false,(26133/50000)⟩, ⟨areaIndex (3,8,9),true,(39353/125000)⟩,
   ⟨areaIndex (1,2,5),true,(376083/1000000)⟩, ⟨areaIndex (3,5,8),false,(313593/1000000)⟩, ⟨areaIndex (2,8,9),true,(185523/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[6, 289, 317, 35, 7, 21],⟨areaIndex (0,1,7),false,(552451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,8, true⟩,[7, 290, 318, 36, 325, 2],⟨areaIndex (3,7,8),false,(5661/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, true⟩,[8, 291, 319, 37, 46, 10],⟨areaIndex (3,7,9),true,(125687/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,1,9, true⟩,[283, 0, 25, 314, 283],⟨areaIndex (1,7,9),false,(359567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[9, 293, 26, 27, 317, 298, 297],⟨areaIndex (3,4,7),true,(50061/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[246, 29, 36, 20, 336, 48, 335],⟨areaIndex (0,1,8),true,(153557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[10, 36, 303, 31, 337, 49, 0],⟨areaIndex (0,1,7),true,(82323/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[11, 37, 304, 32, 285, 8],⟨areaIndex (3,7,9),false,(22407/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[11, 37, 305, 308, 24, 53],⟨areaIndex (1,2,7),true,(39437/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[12, 38, 306, 309, 250, 304, 19],⟨areaIndex (3,5,7),false,(504551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,3, true⟩,[12, 299, 44, 307, 30, 334, 54],⟨areaIndex (0,3,7),true,(314861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,8, false⟩,[13, 300, 45, 308, 26, 19],⟨areaIndex (3,7,8),true,(14199/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(14199/125000)⟩, ⟨areaIndex (0,3,7),true,(314861/1000000)⟩, ⟨areaIndex (3,5,7),false,(504551/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(39437/250000)⟩, ⟨areaIndex (3,7,9),false,(22407/62500)⟩, ⟨areaIndex (0,1,7),true,(82323/500000)⟩,
   ⟨areaIndex (0,1,8),true,(153557/1000000)⟩, ⟨areaIndex (3,4,7),true,(50061/500000)⟩, ⟨areaIndex (1,7,9),false,(359567/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(125687/500000)⟩, ⟨areaIndex (3,7,8),false,(5661/31250)⟩, ⟨areaIndex (0,1,7),false,(552451/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,4,8, false⟩,[14, 301, 46, 309, 25, 39],⟨areaIndex (4,7,8),true,(101167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 303, 1, 37, 56, 343, 6],⟨areaIndex (0,1,8),true,(155247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[4, 304, 2, 38, 31, 23, 5],⟨areaIndex (1,2,8),true,(123573/500000)⟩⟩, .regular ⟨.polynomial 1,[3, 304],⟨areaIndex (0,3,9),true,(356721/500000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 340, 326],⟨areaIndex (0,1,3),true,(341247/1000000)⟩⟩, .regular ⟨.polynomial 37,[8, 328, 42],⟨areaIndex (1,2,3),true,(38161/100000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 44, 318],⟨areaIndex (1,2,4),true,(398013/1000000)⟩⟩, .regular ⟨.polynomial 38,[44, 316, 7],⟨areaIndex (2,3,8),true,(168727/500000)⟩⟩,
   .regular ⟨.polynomial 54,[320, 317, 7],⟨areaIndex (2,4,8),true,(287167/1000000)⟩⟩, .regular ⟨.polynomial 55,[2, 318, 6, 321, 24],⟨areaIndex (1,2,7),true,(162949/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[2, 315, 36, 316, 23],⟨areaIndex (2,3,4),true,(133563/1000000)⟩⟩, .regular ⟨.polynomial 40,[353, 324, 345, 32, 302],⟨areaIndex (0,2,5),true,(56443/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(56443/500000)⟩, ⟨areaIndex (2,3,4),true,(133563/1000000)⟩, ⟨areaIndex (1,2,7),true,(162949/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(287167/1000000)⟩, ⟨areaIndex (2,3,8),true,(168727/500000)⟩, ⟨areaIndex (1,2,4),true,(398013/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(38161/100000)⟩, ⟨areaIndex (0,1,3),true,(341247/1000000)⟩, ⟨areaIndex (0,3,9),true,(356721/500000)⟩,
   ⟨areaIndex (1,2,8),true,(123573/500000)⟩, ⟨areaIndex (0,1,8),true,(155247/1000000)⟩, ⟨areaIndex (4,7,8),true,(101167/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 9,[13, 313, 341, 12, 16],⟨areaIndex (0,7,8),true,(111143/1000000)⟩⟩, .regular ⟨.polynomial 10,[50, 314, 322, 22, 23],⟨areaIndex (2,7,9),true,(24529/125000)⟩⟩,
   .regular ⟨.polynomial 56,[350, 37, 44, 6, 27],⟨areaIndex (0,2,8),true,(334091/1000000)⟩⟩, .regular ⟨.polynomial 42,[351, 54, 45, 321, 28],⟨areaIndex (0,4,8),true,(136419/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 318, 325, 52, 26],⟨areaIndex (2,5,8),true,(29341/125000)⟩⟩, .regular ⟨.polynomial 43,[9, 318, 326, 37, 31],⟨areaIndex (3,7,8),true,(57017/500000)⟩⟩,
   .regular ⟨.polynomial 57,[9, 319, 327, 57, 32],⟨areaIndex (4,7,8),true,(50721/500000)⟩⟩, .regular ⟨.polynomial 44,[15, 320, 348, 39, 37],⟨areaIndex (3,7,9),true,(25211/100000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 16, 43, 359, 44, 356, 318],⟨areaIndex (4,8,9),true,(298319/1000000)⟩⟩, .regular ⟨.polynomial 62,[327, 7, 41, 333, 326, 330, 33],⟨areaIndex (2,3,7),true,(68053/500000)⟩⟩,
   .regular ⟨.polynomial 67,[347, 331, 29, 19, 345, 13, 38],⟨areaIndex (1,4,7),true,(75707/500000)⟩⟩, .regular ⟨.polynomial 47,[336, 359, 357, 15, 11, 329, 320],⟨areaIndex (3,5,8),true,(120719/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(120719/1000000)⟩, ⟨areaIndex (1,4,7),true,(75707/500000)⟩, ⟨areaIndex (2,3,7),true,(68053/500000)⟩,
   ⟨areaIndex (4,8,9),true,(298319/1000000)⟩, ⟨areaIndex (3,7,9),true,(25211/100000)⟩, ⟨areaIndex (4,7,8),true,(50721/500000)⟩,
   ⟨areaIndex (3,7,8),true,(57017/500000)⟩, ⟨areaIndex (2,5,8),true,(29341/125000)⟩, ⟨areaIndex (0,4,8),true,(136419/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(334091/1000000)⟩, ⟨areaIndex (2,7,9),true,(24529/125000)⟩, ⟨areaIndex (0,7,8),true,(111143/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 48,[18, 326, 348, 333, 45, 6, 277],⟨areaIndex (1,7,8),true,(129063/1000000)⟩⟩, .regular ⟨.polynomial 49,[368, 5, 19, 354, 20, 11, 323],⟨areaIndex (1,7,9),true,(13999/100000)⟩⟩,
   .regular ⟨.polynomial 66,[37, 355, 34],⟨areaIndex (0,1,9),false,(409509/500000)⟩⟩, .regular ⟨.polynomial 59,[325, 23, 317],⟨areaIndex (0,2,9),false,(680223/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[13, 46, 51],⟨areaIndex (0,2,9),true,(5091/15625)⟩⟩, .regular ⟨.polynomial 50,[16, 358, 330],⟨areaIndex (0,8,9),true,(297143/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[20, 353, 8],⟨areaIndex (1,2,3),true,(78411/200000)⟩⟩, .regular ⟨.polynomial 51,[21, 8, 343],⟨areaIndex (1,2,4),true,(407363/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 341, 14],⟨areaIndex (2,3,8),true,(17157/50000)⟩⟩, .regular ⟨.polynomial 52,[49, 56, 53],⟨areaIndex (2,3,9),true,(256667/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[346, 343, 15],⟨areaIndex (2,4,8),true,(143721/500000)⟩⟩, .regular ⟨.polynomial 61,[50, 58, 14],⟨areaIndex (2,4,9),true,(301153/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(301153/1000000)⟩, ⟨areaIndex (2,4,8),true,(143721/500000)⟩, ⟨areaIndex (2,3,9),true,(256667/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(17157/50000)⟩, ⟨areaIndex (1,2,4),true,(407363/1000000)⟩, ⟨areaIndex (1,2,3),true,(78411/200000)⟩,
   ⟨areaIndex (0,8,9),true,(297143/1000000)⟩, ⟨areaIndex (0,2,9),true,(5091/15625)⟩, ⟨areaIndex (0,2,9),false,(680223/1000000)⟩,
   ⟨areaIndex (0,1,9),false,(409509/500000)⟩, ⟨areaIndex (1,7,9),true,(13999/100000)⟩, ⟨areaIndex (1,7,8),true,(129063/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 29,[345, 22, 337],⟨areaIndex (2,8,9),true,(47779/125000)⟩⟩, .regular ⟨.polynomial 64,[39, 19, 339],⟨areaIndex (3,5,8),false,(297517/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[7],⟨areaIndex (1,2,5),true,(78411/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[337, 6, 375, 24, 10, 334],⟨areaIndex (0,8,9),false,(371719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[337, 5, 24, 25, 337],⟨areaIndex (0,2,8),false,(114429/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[338, 6, 25, 26, 37, 7, 346],⟨areaIndex (3,8,9),true,(20039/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,9, true⟩,[337, 0, 12, 378, 15, 334],⟨areaIndex (1,8,9),false,(67881/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[338, 1, 13, 379, 341, 9],⟨areaIndex (2,3,8),false,(21163/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,4, true⟩,[339, 2, 14, 380, 341, 33, 8],⟨areaIndex (2,4,8),false,(2869/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[340, 3, 15, 381, 17, 335],⟨areaIndex (2,8,9),false,(264839/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[341, 4, 16, 382, 341],⟨areaIndex (3,8,9),false,(198497/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,4,9, false⟩,[342, 5, 17, 383, 341, 352],⟨areaIndex (4,8,9),false,(51099/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(51099/125000)⟩, ⟨areaIndex (3,8,9),false,(198497/500000)⟩, ⟨areaIndex (2,8,9),false,(264839/500000)⟩,
   ⟨areaIndex (2,4,8),false,(2869/8000)⟩, ⟨areaIndex (2,3,8),false,(21163/50000)⟩, ⟨areaIndex (1,8,9),false,(67881/100000)⟩,
   ⟨areaIndex (3,8,9),true,(20039/62500)⟩, ⟨areaIndex (0,2,8),false,(114429/250000)⟩, ⟨areaIndex (0,8,9),false,(371719/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(78411/200000)⟩, ⟨areaIndex (3,5,8),false,(297517/1000000)⟩, ⟨areaIndex (2,8,9),true,(47779/125000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,0,9, true⟩,[8, 349, 377, 35, 8],⟨areaIndex (0,7,9),false,(20947/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,8, true⟩,[9, 350, 378, 36, 385, 2],⟨areaIndex (3,7,8),false,(4377/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, true⟩,[10, 351, 379, 37, 46, 8],⟨areaIndex (3,7,9),true,(258711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[8, 352, 25, 26, 376, 357, 356],⟨areaIndex (3,4,7),true,(100199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[305, 28, 35, 19, 395, 47, 394],⟨areaIndex (0,1,8),true,(31449/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[306, 29, 36, 20, 22, 14],⟨areaIndex (1,2,8),true,(124893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[10, 36, 363, 32, 397, 49, 1],⟨areaIndex (0,1,7),true,(42051/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[11, 37, 364, 33, 44, 10],⟨areaIndex (2,4,7),false,(7693/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[12, 38, 365, 34, 346, 9],⟨areaIndex (3,7,9),false,(354411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[12, 38, 366, 369, 25, 3],⟨areaIndex (1,2,7),true,(85207/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[13, 39, 367, 370, 311, 365, 20],⟨areaIndex (3,5,7),false,(489623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,8, false⟩,[13, 360, 45, 368, 26, 17],⟨areaIndex (3,7,8),true,(58271/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(58271/500000)⟩, ⟨areaIndex (3,5,7),false,(489623/1000000)⟩, ⟨areaIndex (1,2,7),true,(85207/500000)⟩,
   ⟨areaIndex (3,7,9),false,(354411/1000000)⟩, ⟨areaIndex (2,4,7),false,(7693/50000)⟩, ⟨areaIndex (0,1,7),true,(42051/250000)⟩,
   ⟨areaIndex (1,2,8),true,(124893/500000)⟩, ⟨areaIndex (0,1,8),true,(31449/200000)⟩, ⟨areaIndex (3,4,7),true,(100199/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(258711/1000000)⟩, ⟨areaIndex (3,7,8),false,(4377/25000)⟩, ⟨areaIndex (0,7,9),false,(20947/125000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,4,8, false⟩,[14, 361, 46, 369, 25, 39],⟨areaIndex (4,7,8),true,(51423/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 363, 1, 37, 56, 403, 6],⟨areaIndex (0,1,8),true,(79347/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[3, 364, 2, 38, 31, 23, 4],⟨areaIndex (1,2,8),true,(66317/250000)⟩⟩, .regular ⟨.polynomial 1,[3, 364],⟨areaIndex (0,3,9),true,(89549/125000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 400, 386],⟨areaIndex (0,1,3),true,(172347/500000)⟩⟩, .regular ⟨.polynomial 69,[50, 401, 32],⟨areaIndex (0,2,3),true,(770231/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[51, 50, 31],⟨areaIndex (0,2,4),true,(11843/15625)⟩⟩, .regular ⟨.polynomial 70,[403, 54, 7],⟨areaIndex (0,3,7),true,(64137/200000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 391, 46],⟨areaIndex (1,2,3),true,(2497/6250)⟩⟩, .regular ⟨.polynomial 53,[11, 46, 381],⟨areaIndex (1,2,4),true,(103707/250000)⟩⟩,
   .regular ⟨.polynomial 38,[48, 379, 10],⟨areaIndex (2,3,8),true,(21603/62500)⟩⟩, .regular ⟨.polynomial 54,[383, 380, 10],⟨areaIndex (2,4,8),true,(144423/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(144423/500000)⟩, ⟨areaIndex (2,3,8),true,(21603/62500)⟩, ⟨areaIndex (1,2,4),true,(103707/250000)⟩,
   ⟨areaIndex (1,2,3),true,(2497/6250)⟩, ⟨areaIndex (0,3,7),true,(64137/200000)⟩, ⟨areaIndex (0,2,4),true,(11843/15625)⟩,
   ⟨areaIndex (0,2,3),true,(770231/1000000)⟩, ⟨areaIndex (0,1,3),true,(172347/500000)⟩, ⟨areaIndex (0,3,9),true,(89549/125000)⟩,
   ⟨areaIndex (1,2,8),true,(66317/250000)⟩, ⟨areaIndex (0,1,8),true,(79347/500000)⟩, ⟨areaIndex (4,7,8),true,(51423/500000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 55,[2, 381, 9, 384, 27],⟨areaIndex (1,2,7),true,(35273/200000)⟩⟩, .regular ⟨.polynomial 65,[2, 378, 39, 379, 26],⟨areaIndex (2,3,4),true,(70549/500000)⟩⟩,
   .regular ⟨.polynomial 40,[416, 387, 408, 35, 365],⟨areaIndex (0,2,5),true,(11457/100000)⟩⟩, .regular ⟨.polynomial 9,[7, 376, 404, 15, 18],⟨areaIndex (0,7,8),true,(114731/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[54, 377, 385, 25, 26],⟨areaIndex (2,7,9),true,(209721/1000000)⟩⟩, .regular ⟨.polynomial 71,[62, 383, 413, 5, 33],⟨areaIndex (0,4,8),true,(136873/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[414, 41, 48, 7, 31],⟨areaIndex (0,2,8),true,(348253/1000000)⟩⟩, .regular ⟨.polynomial 72,[1, 42, 49, 7, 38],⟨areaIndex (4,8,9),true,(60363/200000)⟩⟩,
   .regular ⟨.polynomial 42,[416, 0, 50, 386, 33],⟨areaIndex (0,4,8),true,(17539/125000)⟩⟩, .regular ⟨.polynomial 73,[9, 39, 44, 387, 37],⟨areaIndex (4,8,9),true,(302789/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[11, 384, 391, 58, 32],⟨areaIndex (2,5,8),true,(247727/1000000)⟩⟩, .regular ⟨.polynomial 43,[12, 384, 392, 41, 37],⟨areaIndex (3,7,8),true,(58491/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(58491/500000)⟩, ⟨areaIndex (2,5,8),true,(247727/1000000)⟩, ⟨areaIndex (4,8,9),true,(302789/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(17539/125000)⟩, ⟨areaIndex (4,8,9),true,(60363/200000)⟩, ⟨areaIndex (0,2,8),true,(348253/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(136873/1000000)⟩, ⟨areaIndex (2,7,9),true,(209721/1000000)⟩, ⟨areaIndex (0,7,8),true,(114731/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(11457/100000)⟩, ⟨areaIndex (2,3,4),true,(70549/500000)⟩, ⟨areaIndex (1,2,7),true,(35273/200000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 57,[12, 385, 393, 2, 38],⟨areaIndex (4,7,8),true,(51939/500000)⟩⟩, .regular ⟨.polynomial 14,[13, 21, 48, 424, 49, 421, 383],⟨areaIndex (4,8,9),true,(304009/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[422, 9, 56, 64, 22, 395, 39],⟨areaIndex (0,2,7),true,(39853/125000)⟩⟩, .regular ⟨.polynomial 62,[393, 10, 45, 399, 392, 396, 39],⟨areaIndex (2,3,7),true,(14181/100000)⟩⟩,
   .regular ⟨.polynomial 67,[413, 397, 36, 25, 411, 16, 44],⟨areaIndex (1,4,7),true,(39561/250000)⟩⟩, .regular ⟨.polynomial 47,[402, 425, 423, 18, 14, 395, 386],⟨areaIndex (3,5,8),true,(121761/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[21, 392, 414, 399, 51, 6, 343],⟨areaIndex (1,7,8),true,(67091/500000)⟩⟩, .regular ⟨.polynomial 21,[25, 392, 20, 420, 427, 14, 50],⟨areaIndex (3,7,9),true,(269339/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[25, 393, 20, 421, 11, 15, 51],⟨areaIndex (4,7,9),true,(13849/50000)⟩⟩, .regular ⟨.polynomial 59,[391, 29, 383],⟨areaIndex (0,2,9),false,(677273/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[7, 45, 17],⟨areaIndex (0,2,9),true,(360969/1000000)⟩⟩, .regular ⟨.polynomial 50,[19, 424, 396],⟨areaIndex (0,8,9),true,(300731/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(300731/1000000)⟩, ⟨areaIndex (0,2,9),true,(360969/1000000)⟩, ⟨areaIndex (0,2,9),false,(677273/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(13849/50000)⟩, ⟨areaIndex (3,7,9),true,(269339/1000000)⟩, ⟨areaIndex (1,7,8),true,(67091/500000)⟩,
   ⟨areaIndex (3,5,8),true,(121761/1000000)⟩, ⟨areaIndex (1,4,7),true,(39561/250000)⟩, ⟨areaIndex (2,3,7),true,(14181/100000)⟩,
   ⟨areaIndex (0,2,7),true,(39853/125000)⟩, ⟨areaIndex (4,8,9),true,(304009/1000000)⟩, ⟨areaIndex (4,7,8),true,(51939/500000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 26,[23, 419, 8],⟨areaIndex (1,2,3),true,(16447/40000)⟩⟩, .regular ⟨.polynomial 51,[24, 8, 409],⟨areaIndex (1,2,4),true,(427609/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 407, 14],⟨areaIndex (2,3,8),true,(21987/62500)⟩⟩, .regular ⟨.polynomial 52,[55, 62, 57],⟨areaIndex (2,3,9),true,(69899/250000)⟩⟩,
   .regular ⟨.polynomial 60,[412, 409, 15],⟨areaIndex (2,4,8),true,(144939/500000)⟩⟩, .regular ⟨.polynomial 76,[45, 24, 8],⟨areaIndex (2,4,9),true,(332841/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[411, 25, 403],⟨areaIndex (2,8,9),true,(395721/1000000)⟩⟩, .regular ⟨.polynomial 64,[13, 19, 405],⟨areaIndex (3,5,7),true,(331743/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[45, 20, 406],⟨areaIndex (3,5,8),false,(279641/1000000)⟩⟩, .regular ⟨.polynomial 32,[8],⟨areaIndex (1,2,5),true,(16447/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[404, 7, 442, 27, 11, 401],⟨areaIndex (0,8,9),false,(5633/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[404, 6, 26, 28, 404],⟨areaIndex (0,2,8),false,(451387/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(451387/1000000)⟩, ⟨areaIndex (0,8,9),false,(5633/15625)⟩, ⟨areaIndex (1,2,5),true,(16447/40000)⟩,
   ⟨areaIndex (3,5,8),false,(279641/1000000)⟩, ⟨areaIndex (3,5,7),true,(331743/1000000)⟩, ⟨areaIndex (2,8,9),true,(395721/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(332841/1000000)⟩, ⟨areaIndex (2,4,8),true,(144939/500000)⟩, ⟨areaIndex (2,3,9),true,(69899/250000)⟩,
   ⟨areaIndex (2,3,8),true,(21987/62500)⟩, ⟨areaIndex (1,2,4),true,(427609/1000000)⟩, ⟨areaIndex (1,2,3),true,(16447/40000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[405, 7, 27, 29, 44, 8, 413],⟨areaIndex (3,8,9),true,(1024/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[404, 0, 13, 445, 407, 9],⟨areaIndex (2,3,8),false,(104113/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,4, true⟩,[405, 1, 14, 446, 407, 36, 8],⟨areaIndex (2,4,8),false,(173687/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[406, 2, 15, 447, 17, 401],⟨areaIndex (2,8,9),false,(131839/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[407, 3, 16, 448, 407],⟨areaIndex (3,8,9),false,(196703/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,4,9, false⟩,[408, 4, 17, 449, 407, 418],⟨areaIndex (4,8,9),false,(101089/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,9, true⟩,[7, 415, 443, 38, 7],⟨areaIndex (0,7,9),false,(152781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,8, true⟩,[8, 416, 444, 39, 451, 2],⟨areaIndex (3,7,8),false,(33289/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[369, 26, 33, 17, 459, 51, 458],⟨areaIndex (0,1,8),true,(10109/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[370, 27, 34, 18, 20, 11],⟨areaIndex (1,2,8),true,(271783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[8, 34, 427, 30, 461, 53, 1],⟨areaIndex (0,1,7),true,(34523/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[9, 35, 428, 31, 45, 8],⟨areaIndex (2,4,7),false,(140713/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(140713/1000000)⟩, ⟨areaIndex (0,1,7),true,(34523/200000)⟩, ⟨areaIndex (1,2,8),true,(271783/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(10109/62500)⟩, ⟨areaIndex (3,7,8),false,(33289/200000)⟩, ⟨areaIndex (0,7,9),false,(152781/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(101089/250000)⟩, ⟨areaIndex (3,8,9),false,(196703/500000)⟩, ⟨areaIndex (2,8,9),false,(131839/250000)⟩,
   ⟨areaIndex (2,4,8),false,(173687/500000)⟩, ⟨areaIndex (2,3,8),false,(104113/250000)⟩, ⟨areaIndex (3,8,9),true,(1024/3125)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[10, 36, 429, 32, 410, 7],⟨areaIndex (3,7,9),false,(349569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,8, false⟩,[10, 36, 430, 433, 13, 40],⟨areaIndex (0,7,8),false,(172129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[11, 37, 431, 434, 24, 4],⟨areaIndex (1,2,7),true,(187243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[12, 38, 432, 435, 436, 40],⟨areaIndex (2,5,7),true,(252121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[13, 39, 433, 436, 377, 431, 19],⟨areaIndex (3,5,7),false,(471319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,9, true⟩,[13, 426, 48, 434, 13],⟨areaIndex (2,7,9),false,(85339/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[14, 427, 49, 435, 52, 432, 431],⟨areaIndex (3,4,7),true,(50741/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,8, false⟩,[15, 428, 50, 436, 28, 18],⟨areaIndex (3,7,8),true,(4793/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,8, false⟩,[16, 429, 51, 437, 27, 42],⟨areaIndex (4,7,8),true,(26183/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 431, 1, 39, 64, 471, 10],⟨areaIndex (0,1,8),true,(163231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[5, 432, 2, 40, 33, 24, 7],⟨areaIndex (1,2,8),true,(288359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,5, true⟩,[6, 433, 3, 41, 6],⟨areaIndex (3,5,8),false,(129247/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(129247/500000)⟩, ⟨areaIndex (1,2,8),true,(288359/1000000)⟩, ⟨areaIndex (0,1,8),true,(163231/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(26183/250000)⟩, ⟨areaIndex (3,7,8),true,(4793/40000)⟩, ⟨areaIndex (3,4,7),true,(50741/500000)⟩,
   ⟨areaIndex (2,7,9),false,(85339/250000)⟩, ⟨areaIndex (3,5,7),false,(471319/1000000)⟩, ⟨areaIndex (2,5,7),true,(252121/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(187243/1000000)⟩, ⟨areaIndex (0,7,8),false,(172129/1000000)⟩, ⟨areaIndex (3,7,9),false,(349569/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 34,[2, 468, 454],⟨areaIndex (0,1,3),true,(349231/1000000)⟩⟩, .regular ⟨.polynomial 69,[54, 469, 34],⟨areaIndex (0,2,3),true,(158609/200000)⟩⟩,
   .regular ⟨.polynomial 2,[55, 53, 33],⟨areaIndex (0,2,4),true,(778443/1000000)⟩⟩, .regular ⟨.polynomial 70,[471, 59, 7],⟨areaIndex (0,3,7),true,(81889/250000)⟩⟩,
   .regular ⟨.polynomial 3,[472, 40, 27],⟨areaIndex (0,3,9),true,(721411/1000000)⟩⟩, .regular ⟨.polynomial 37,[14, 460, 49],⟨areaIndex (1,2,3),true,(422053/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[15, 49, 450],⟨areaIndex (1,2,4),true,(438487/1000000)⟩⟩, .regular ⟨.polynomial 77,[51, 15, 35],⟨areaIndex (2,3,5),true,(362837/500000)⟩⟩,
   .regular ⟨.polynomial 38,[52, 449, 12],⟨areaIndex (2,3,8),true,(70927/200000)⟩⟩, .regular ⟨.polynomial 54,[453, 450, 12],⟨areaIndex (2,4,8),true,(72683/250000)⟩⟩,
   .regular ⟨.polynomial 55,[3, 451, 11, 454, 31],⟨areaIndex (1,2,7),true,(194593/1000000)⟩⟩, .regular ⟨.polynomial 65,[2, 448, 43, 449, 30],⟨areaIndex (2,3,4),true,(14993/100000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(14993/100000)⟩, ⟨areaIndex (1,2,7),true,(194593/1000000)⟩, ⟨areaIndex (2,4,8),true,(72683/250000)⟩,
   ⟨areaIndex (2,3,8),true,(70927/200000)⟩, ⟨areaIndex (2,3,5),true,(362837/500000)⟩, ⟨areaIndex (1,2,4),true,(438487/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(422053/1000000)⟩, ⟨areaIndex (0,3,9),true,(721411/1000000)⟩, ⟨areaIndex (0,3,7),true,(81889/250000)⟩,
   ⟨areaIndex (0,2,4),true,(778443/1000000)⟩, ⟨areaIndex (0,2,3),true,(158609/200000)⟩, ⟨areaIndex (0,1,3),true,(349231/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 78,[25, 445, 473, 53, 22],⟨areaIndex (1,7,9),true,(518/3125)⟩⟩, .regular ⟨.polynomial 9,[9, 446, 474, 17, 24],⟨areaIndex (0,7,8),true,(59511/500000)⟩⟩,
   .regular ⟨.polynomial 10,[58, 447, 455, 54, 30],⟨areaIndex (2,7,9),true,(114863/500000)⟩⟩, .regular ⟨.polynomial 71,[68, 453, 483, 5, 37],⟨areaIndex (0,4,8),true,(71347/500000)⟩⟩,
   .regular ⟨.polynomial 79,[484, 65, 479, 7, 40],⟨areaIndex (3,5,8),true,(24821/200000)⟩⟩, .regular ⟨.polynomial 79,[41, 17, 485, 66, 8],⟨areaIndex (0,5,8),false,(264053/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[2, 47, 54, 8, 42],⟨areaIndex (4,8,9),true,(318793/1000000)⟩⟩, .regular ⟨.polynomial 42,[487, 0, 55, 457, 38],⟨areaIndex (0,4,8),true,(146453/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[11, 454, 461, 3, 36],⟨areaIndex (2,5,8),true,(66873/250000)⟩⟩, .regular ⟨.polynomial 43,[12, 454, 462, 44, 41],⟨areaIndex (3,7,8),true,(120327/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[12, 455, 463, 3, 42],⟨areaIndex (4,7,8),true,(10749/100000)⟩⟩, .regular ⟨.polynomial 18,[491, 8, 59, 67, 18, 464, 42],⟨areaIndex (0,2,7),true,(333249/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(333249/1000000)⟩, ⟨areaIndex (4,7,8),true,(10749/100000)⟩, ⟨areaIndex (3,7,8),true,(120327/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(66873/250000)⟩, ⟨areaIndex (0,4,8),true,(146453/1000000)⟩, ⟨areaIndex (4,8,9),true,(318793/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(264053/1000000)⟩, ⟨areaIndex (3,5,8),true,(24821/200000)⟩, ⟨areaIndex (0,4,8),true,(71347/500000)⟩,
   ⟨areaIndex (2,7,9),true,(114863/500000)⟩, ⟨areaIndex (0,7,8),true,(59511/500000)⟩, ⟨areaIndex (1,7,9),true,(518/3125)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 62,[462, 9, 47, 468, 461, 465, 42],⟨areaIndex (2,3,7),true,(14959/100000)⟩⟩, .regular ⟨.polynomial 67,[482, 466, 30, 26, 480, 15, 47],⟨areaIndex (1,4,7),true,(10481/62500)⟩⟩,
   .regular ⟨.polynomial 48,[20, 460, 482, 467, 52, 4, 411],⟨areaIndex (1,7,8),true,(5619/40000)⟩⟩, .regular ⟨.polynomial 21,[25, 460, 18, 488, 495, 12, 38],⟨areaIndex (0,2,8),true,(366447/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[26, 461, 19, 489, 496, 13, 52],⟨areaIndex (3,7,9),true,(283789/1000000)⟩⟩, .regular ⟨.polynomial 74,[26, 462, 19, 490, 9, 14, 53],⟨areaIndex (4,7,9),true,(147409/500000)⟩⟩,
   .regular ⟨.polynomial 58,[460, 26, 5],⟨areaIndex (0,2,7),false,(422197/1000000)⟩⟩, .regular ⟨.polynomial 80,[460, 11, 21],⟨areaIndex (0,2,8),false,(55549/125000)⟩⟩,
   .regular ⟨.polynomial 81,[0, 14, 11],⟨areaIndex (0,2,5),false,(440953/1000000)⟩⟩, .regular ⟨.polynomial 82,[2, 494, 39],⟨areaIndex (0,2,9),false,(670553/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[10, 51, 19],⟨areaIndex (0,2,9),true,(205097/500000)⟩⟩, .regular ⟨.polynomial 50,[21, 496, 468],⟨areaIndex (0,8,9),true,(152511/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(152511/500000)⟩, ⟨areaIndex (0,2,9),true,(205097/500000)⟩, ⟨areaIndex (0,2,9),false,(670553/1000000)⟩,
   ⟨areaIndex (0,2,5),false,(440953/1000000)⟩, ⟨areaIndex (0,2,8),false,(55549/125000)⟩, ⟨areaIndex (0,2,7),false,(422197/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(147409/500000)⟩, ⟨areaIndex (3,7,9),true,(283789/1000000)⟩, ⟨areaIndex (0,2,8),true,(366447/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(5619/40000)⟩, ⟨areaIndex (1,4,7),true,(10481/62500)⟩, ⟨areaIndex (2,3,7),true,(14959/100000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 83,[461, 62, 28],⟨areaIndex (1,3,5),true,(442849/1000000)⟩⟩, .regular ⟨.polynomial 26,[26, 492, 12],⟨areaIndex (1,2,3),true,(437183/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[27, 12, 482],⟨areaIndex (1,2,4),true,(455289/1000000)⟩⟩, .regular ⟨.polynomial 27,[61, 480, 17],⟨areaIndex (2,3,7),false,(13/64)⟩⟩,
   .regular ⟨.polynomial 27,[15, 481, 18],⟨areaIndex (2,3,8),true,(362917/1000000)⟩⟩, .regular ⟨.polynomial 84,[1, 26, 12],⟨areaIndex (2,3,9),true,(31039/100000)⟩⟩,
   .regular ⟨.polynomial 28,[32, 21, 426],⟨areaIndex (2,4,5),true,(178343/250000)⟩⟩, .regular ⟨.polynomial 60,[487, 484, 20],⟨areaIndex (2,4,8),true,(29349/100000)⟩⟩,
   .regular ⟨.polynomial 76,[56, 29, 14],⟨areaIndex (2,4,9),true,(383831/1000000)⟩⟩, .regular ⟨.polynomial 29,[486, 30, 478],⟨areaIndex (2,8,9),true,(207863/500000)⟩⟩,
   .regular ⟨.polynomial 64,[53, 24, 480],⟨areaIndex (3,5,8),false,(32249/125000)⟩⟩, .regular ⟨.polynomial 32,[9],⟨areaIndex (1,2,5),true,(437183/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(437183/1000000)⟩, ⟨areaIndex (3,5,8),false,(32249/125000)⟩, ⟨areaIndex (2,8,9),true,(207863/500000)⟩,
   ⟨areaIndex (2,4,9),true,(383831/1000000)⟩, ⟨areaIndex (2,4,8),true,(29349/100000)⟩, ⟨areaIndex (2,4,5),true,(178343/250000)⟩,
   ⟨areaIndex (2,3,9),true,(31039/100000)⟩, ⟨areaIndex (2,3,8),true,(362917/1000000)⟩, ⟨areaIndex (2,3,7),false,(13/64)⟩,
   ⟨areaIndex (1,2,4),true,(455289/1000000)⟩, ⟨areaIndex (1,2,3),true,(437183/1000000)⟩, ⟨areaIndex (1,3,5),true,(442849/1000000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[478, 7, 516, 20, 13, 475],⟨areaIndex (0,8,9),false,(69137/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[479, 8, 517, 21, 515, 6, 488],⟨areaIndex (4,5,8),true,(157151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[479, 6, 30, 22, 479],⟨areaIndex (0,2,8),false,(220817/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[480, 7, 31, 23, 46, 9, 488],⟨areaIndex (3,8,9),true,(338321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[479, 0, 16, 520, 482, 10],⟨areaIndex (2,3,8),false,(407911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,4, true⟩,[480, 1, 17, 521, 482, 41, 8],⟨areaIndex (2,4,8),false,(332353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[481, 2, 18, 522, 20, 476],⟨areaIndex (2,8,9),false,(523037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[482, 3, 19, 523, 482],⟨areaIndex (3,8,9),false,(77823/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,4,9, false⟩,[483, 4, 20, 524, 482, 493],⟨areaIndex (4,8,9),false,(399051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,3, false⟩,[8, 490, 518, 43, 56, 511, 481],⟨areaIndex (1,3,7),false,(206203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, true⟩,[9, 491, 519, 44, 53, 6],⟨areaIndex (3,7,9),true,(2851/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,2,5, false⟩,[483, 0, 46, 514, 11, 444, 479],⟨areaIndex (2,5,7),false,(36379/100000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(36379/100000)⟩, ⟨areaIndex (3,7,9),true,(2851/10000)⟩, ⟨areaIndex (1,3,7),false,(206203/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(399051/1000000)⟩, ⟨areaIndex (3,8,9),false,(77823/200000)⟩, ⟨areaIndex (2,8,9),false,(523037/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(332353/1000000)⟩, ⟨areaIndex (2,3,8),false,(407911/1000000)⟩, ⟨areaIndex (3,8,9),true,(338321/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(220817/500000)⟩, ⟨areaIndex (4,5,8),true,(157151/1000000)⟩, ⟨areaIndex (0,8,9),false,(69137/200000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[445, 43, 39, 19, 535, 59, 534],⟨areaIndex (0,1,8),true,(168567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[446, 44, 40, 20, 23, 13],⟨areaIndex (1,2,8),true,(303863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[9, 40, 503, 37, 537, 61, 1],⟨areaIndex (0,1,7),true,(17913/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[10, 41, 504, 38, 485, 7],⟨areaIndex (3,7,9),false,(1072/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,8, false⟩,[11, 42, 505, 39, 20, 502],⟨areaIndex (4,7,8),true,(107777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,8, false⟩,[11, 0, 506, 509, 14, 45],⟨areaIndex (0,7,8),false,(30699/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[12, 1, 507, 510, 27, 4],⟨areaIndex (1,2,7),true,(53107/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[13, 2, 508, 511, 452, 506, 20],⟨areaIndex (3,5,7),false,(44557/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,8, true⟩,[14, 3, 509, 512, 15, 506],⟨areaIndex (3,7,8),false,(76801/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,8, true⟩,[14, 502, 54, 510, 41, 33],⟨areaIndex (0,7,8),true,(3731/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,8, false⟩,[15, 503, 55, 511, 29, 18],⟨areaIndex (3,7,8),true,(24937/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,8, false⟩,[16, 504, 56, 512, 27, 52],⟨areaIndex (4,7,8),true,(27217/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(27217/250000)⟩, ⟨areaIndex (3,7,8),true,(24937/200000)⟩, ⟨areaIndex (0,7,8),true,(3731/31250)⟩,
   ⟨areaIndex (3,7,8),false,(76801/500000)⟩, ⟨areaIndex (3,5,7),false,(44557/100000)⟩, ⟨areaIndex (1,2,7),true,(53107/250000)⟩,
   ⟨areaIndex (0,7,8),false,(30699/200000)⟩, ⟨areaIndex (4,7,8),true,(107777/1000000)⟩, ⟨areaIndex (3,7,9),false,(1072/3125)⟩,
   ⟨areaIndex (0,1,7),true,(17913/100000)⟩, ⟨areaIndex (1,2,8),true,(303863/1000000)⟩, ⟨areaIndex (0,1,8),true,(168567/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 506, 1, 55, 71, 546, 9],⟨areaIndex (0,1,8),true,(17047/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[5, 507, 2, 56, 35, 25, 6],⟨areaIndex (1,2,8),true,(40279/125000)⟩⟩,
   .regular ⟨.polynomial 34,[1, 542, 528],⟨areaIndex (0,1,3),true,(35647/100000)⟩⟩, .regular ⟨.polynomial 69,[47, 543, 34],⟨areaIndex (0,2,3),true,(205591/250000)⟩⟩,
   .regular ⟨.polynomial 70,[544, 6, 5],⟨areaIndex (0,3,7),true,(337077/1000000)⟩⟩, .regular ⟨.polynomial 3,[545, 41, 25],⟨areaIndex (0,3,9),true,(736343/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[8, 539, 511],⟨areaIndex (0,8,9),true,(19087/62500)⟩⟩, .regular ⟨.polynomial 36,[30, 9, 512],⟨areaIndex (0,7,9),false,(133293/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 535, 55],⟨areaIndex (1,2,3),true,(227509/500000)⟩⟩, .regular ⟨.polynomial 53,[14, 55, 525],⟨areaIndex (1,2,4),true,(118281/250000)⟩⟩,
   .regular ⟨.polynomial 38,[57, 523, 11],⟨areaIndex (2,3,8),true,(14691/40000)⟩⟩, .regular ⟨.polynomial 54,[527, 524, 11],⟨areaIndex (2,4,8),true,(73717/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(73717/250000)⟩, ⟨areaIndex (2,3,8),true,(14691/40000)⟩, ⟨areaIndex (1,2,4),true,(118281/250000)⟩,
   ⟨areaIndex (1,2,3),true,(227509/500000)⟩, ⟨areaIndex (0,7,9),false,(133293/1000000)⟩, ⟨areaIndex (0,8,9),true,(19087/62500)⟩,
   ⟨areaIndex (0,3,9),true,(736343/1000000)⟩, ⟨areaIndex (0,3,7),true,(337077/1000000)⟩, ⟨areaIndex (0,2,3),true,(205591/250000)⟩,
   ⟨areaIndex (0,1,3),true,(35647/100000)⟩, ⟨areaIndex (1,2,8),true,(40279/125000)⟩, ⟨areaIndex (0,1,8),true,(17047/100000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 39,[67, 13, 518],⟨areaIndex (3,5,7),true,(34179/100000)⟩⟩, .regular ⟨.polynomial 85,[35, 13, 519],⟨areaIndex (4,5,7),true,(359019/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 7, 51, 554, 513],⟨areaIndex (0,2,8),true,(367523/1000000)⟩⟩, .regular ⟨.polynomial 55,[5, 528, 13, 531, 33],⟨areaIndex (1,2,7),true,(111279/500000)⟩⟩,
   .regular ⟨.polynomial 65,[5, 525, 46, 526, 32],⟨areaIndex (2,3,4),true,(40491/250000)⟩⟩, .regular ⟨.polynomial 78,[26, 522, 550, 62, 23],⟨areaIndex (1,7,9),true,(193643/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[13, 523, 551, 19, 26],⟨areaIndex (0,7,8),true,(62593/500000)⟩⟩, .regular ⟨.polynomial 41,[66, 525, 532, 6, 22],⟨areaIndex (2,5,7),true,(297511/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[67, 525, 533, 33, 23],⟨areaIndex (2,7,9),true,(263187/1000000)⟩⟩, .regular ⟨.polynomial 86,[537, 527, 534, 7, 33],⟨areaIndex (4,7,8),true,(23111/200000)⟩⟩,
   .regular ⟨.polynomial 71,[7, 532, 562, 10, 41],⟨areaIndex (0,4,8),true,(151019/1000000)⟩⟩, .regular ⟨.polynomial 56,[563, 49, 16, 12, 44],⟨areaIndex (3,8,9),true,(85379/250000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(85379/250000)⟩, ⟨areaIndex (0,4,8),true,(151019/1000000)⟩, ⟨areaIndex (4,7,8),true,(23111/200000)⟩,
   ⟨areaIndex (2,7,9),true,(263187/1000000)⟩, ⟨areaIndex (2,5,7),true,(297511/1000000)⟩, ⟨areaIndex (0,7,8),true,(62593/500000)⟩,
   ⟨areaIndex (1,7,9),true,(193643/1000000)⟩, ⟨areaIndex (2,3,4),true,(40491/250000)⟩, ⟨areaIndex (1,2,7),true,(111279/500000)⟩,
   ⟨areaIndex (0,2,8),true,(367523/1000000)⟩, ⟨areaIndex (4,5,7),true,(359019/1000000)⟩, ⟨areaIndex (3,5,7),true,(34179/100000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 72,[1, 50, 17, 12, 45],⟨areaIndex (4,8,9),true,(173031/500000)⟩⟩, .regular ⟨.polynomial 42,[565, 0, 18, 535, 41],⟨areaIndex (0,4,8),true,(1557/10000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 531, 539, 2, 43],⟨areaIndex (3,7,8),true,(31507/250000)⟩⟩, .regular ⟨.polynomial 16,[567, 54, 20, 10, 21, 15, 528],⟨areaIndex (3,8,9),true,(42861/125000)⟩⟩,
   .regular ⟨.polynomial 87,[25, 8, 23, 52, 42, 67, 485],⟨areaIndex (0,1,7),true,(179153/1000000)⟩⟩, .regular ⟨.polynomial 18,[569, 8, 22, 76, 23, 542, 45],⟨areaIndex (0,2,7),true,(71259/200000)⟩⟩,
   .regular ⟨.polynomial 62,[540, 9, 2, 546, 539, 543, 45],⟨areaIndex (2,3,7),true,(162921/1000000)⟩⟩, .regular ⟨.polynomial 48,[22, 537, 66, 544, 55, 4, 488],⟨areaIndex (1,7,8),true,(15281/100000)⟩⟩,
   .regular ⟨.polynomial 21,[28, 537, 21, 565, 572, 11, 40],⟨areaIndex (0,2,8),true,(98467/250000)⟩⟩, .regular ⟨.polynomial 21,[29, 538, 22, 566, 573, 12, 54],⟨areaIndex (3,7,9),true,(152969/500000)⟩⟩,
   .regular ⟨.polynomial 88,[5, 26, 16],⟨areaIndex (0,1,9),true,(239503/1000000)⟩⟩, .regular ⟨.polynomial 75,[5, 27, 14],⟨areaIndex (0,2,9),true,(486189/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(486189/1000000)⟩, ⟨areaIndex (0,1,9),true,(239503/1000000)⟩, ⟨areaIndex (3,7,9),true,(152969/500000)⟩,
   ⟨areaIndex (0,2,8),true,(98467/250000)⟩, ⟨areaIndex (1,7,8),true,(15281/100000)⟩, ⟨areaIndex (2,3,7),true,(162921/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(71259/200000)⟩, ⟨areaIndex (0,1,7),true,(179153/1000000)⟩, ⟨areaIndex (3,8,9),true,(42861/125000)⟩,
   ⟨areaIndex (3,7,8),true,(31507/250000)⟩, ⟨areaIndex (0,4,8),true,(1557/10000)⟩, ⟨areaIndex (4,8,9),true,(173031/500000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 23,[576, 17, 9],⟨areaIndex (0,3,7),true,(172107/500000)⟩⟩, .regular ⟨.polynomial 89,[0, 570, 3],⟨areaIndex (0,3,9),true,(46447/62500)⟩⟩,
   .regular ⟨.polynomial 26,[22, 565, 7],⟨areaIndex (1,2,3),true,(478479/1000000)⟩⟩, .regular ⟨.polynomial 90,[7, 21, 544],⟨areaIndex (1,8,9),true,(439453/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[59, 553, 13],⟨areaIndex (2,3,7),false,(188883/1000000)⟩⟩, .regular ⟨.polynomial 27,[10, 554, 14],⟨areaIndex (2,3,8),true,(381949/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[1, 21, 8],⟨areaIndex (2,3,9),true,(190121/500000)⟩⟩, .regular ⟨.polynomial 60,[559, 556, 21],⟨areaIndex (2,4,8),true,(60311/200000)⟩⟩,
   .regular ⟨.polynomial 32,[5],⟨areaIndex (1,2,5),true,(478479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[547, 3, 585, 12, 9, 544],⟨areaIndex (0,8,9),false,(321169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[547, 2, 20, 13, 8, 3, 555],⟨areaIndex (3,8,9),true,(91531/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,9, false⟩,[1, 552, 580, 28, 12, 7],⟨areaIndex (1,7,9),true,(196603/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(196603/1000000)⟩, ⟨areaIndex (3,8,9),true,(91531/250000)⟩, ⟨areaIndex (0,8,9),false,(321169/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(478479/1000000)⟩, ⟨areaIndex (2,4,8),true,(60311/200000)⟩, ⟨areaIndex (2,3,9),true,(190121/500000)⟩,
   ⟨areaIndex (2,3,8),true,(381949/1000000)⟩, ⟨areaIndex (2,3,7),false,(188883/1000000)⟩, ⟨areaIndex (1,8,9),true,(439453/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(478479/1000000)⟩, ⟨areaIndex (0,3,9),true,(46447/62500)⟩, ⟨areaIndex (0,3,7),true,(172107/500000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,9, true⟩,[2, 553, 581, 29, 10, 1],⟨areaIndex (3,7,9),true,(321209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,2,5, false⟩,[545, 0, 1, 576, 4, 506, 541],⟨areaIndex (2,5,7),false,(275681/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(275681/1000000)⟩, ⟨areaIndex (3,7,9),true,(321209/1000000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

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
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hb44 := replayFast_sound hs hx hr hb43 steps43_checked
  have hb45 := replayFast_sound hs hx hr hb44 steps44_checked
  have hb46 := replayFast_sound hs hx hr hb45 steps45_checked
  exact false_of_endpoints (l := 30) (u := 0)
    (index := areaIndex (2,5,7)) (low := (297511/1000000))
    (high := (275681/1000000)) hb46
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmpmStage0
