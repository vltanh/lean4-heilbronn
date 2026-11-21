module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rpmppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmppmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(313341/500000)), ((21139/200000),(589857/1000000)), ((100247/200000),(881577/1000000)), ((83193/200000),(907/1000)), ((100247/200000),(881577/1000000)), ((493181/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((42569/200000),(788577/1000000)), ((137943/500000),(366959/500000)), ((122549/1000000),(602577/1000000)), ((134913/250000),(907/1000)), ((71/100),(1)), ((119863/1000000),(35801/50000))]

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
   Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (0,3,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(417963781243/500000000000)⟩, ⟨areaIndex (3,4,5),false,(17965339051/31250000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(99753/200000)⟩, ⟨areaIndex (1,4,9),false,(42344719449/50000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(7297742039/10000000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,8),false,(375424998001/500000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(73172031403/100000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(9658408413/12500000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(13284660949/31250000000)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(15038390637/50000000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(13988581309/31250000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(100247/200000)⟩,
   ⟨areaIndex (0,2,3),true,(26827968597/100000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(7655280551/50000000000)⟩,
   ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (417963781243/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (17965339051/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (99753/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (42344719449/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (7297742039/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (375424998001/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (73172031403/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (9658408413/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (13284660949/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (15038390637/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (13988581309/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (100247/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (26827968597/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (7655280551/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 3 1 4 5 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 7 3 4 5 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 7 8 0 2 4 5

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (0,3,7,8)

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (1,4,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,4,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (3,4,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def terms16 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation19 : Relation := .fan (0,3,4) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (0,3,5) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (1,2,4) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (1,3,4) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (1,4,5) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (1,8,9) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (2,8,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨3,2,4,8,9⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 2 8 0 3 7 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 4 7 2 3 8 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,4,5,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,7,8,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def terms36 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation37 : Relation := .fan (0,4,5) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 29, 19],⟨areaIndex (2,5,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 23, 20],⟨areaIndex (3,4,8),false,(388891/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[66, 53, 63, 58, 17],⟨areaIndex (0,2,5),true,(9391/100000)⟩⟩, .regular ⟨.polynomial 3,[67, 34, 0, 48, 17],⟨areaIndex (1,2,5),true,(25733/250000)⟩⟩,
   .regular ⟨.polynomial 4,[39, 28, 36, 30, 7],⟨areaIndex (3,5,9),true,(16411/125000)⟩⟩, .regular ⟨.polynomial 5,[66, 36, 56, 1, 10],⟨areaIndex (0,2,5),true,(105787/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 25, 46, 28, 7],⟨areaIndex (1,5,8),true,(30267/250000)⟩⟩, .regular ⟨.polynomial 7,[42, 26, 38, 29, 8],⟨areaIndex (2,5,8),true,(90519/500000)⟩⟩,
   .regular ⟨.polynomial 8,[41, 27, 37, 30, 7],⟨areaIndex (3,4,8),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 9,[49, 61, 29, 72, 48, 62, 22],⟨areaIndex (1,5,7),true,(131323/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[36, 38, 29, 44, 32, 40, 8],⟨areaIndex (2,5,7),true,(139/1250)⟩⟩, .regular ⟨.polynomial 11,[67, 28, 62, 39, 5, 29, 13],⟨areaIndex (0,7,8),true,(23367/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(23367/250000)⟩, ⟨areaIndex (2,5,7),true,(139/1250)⟩, ⟨areaIndex (1,5,7),true,(131323/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(101837/1000000)⟩, ⟨areaIndex (2,5,8),true,(90519/500000)⟩, ⟨areaIndex (1,5,8),true,(30267/250000)⟩,
   ⟨areaIndex (0,2,5),true,(105787/1000000)⟩, ⟨areaIndex (3,5,9),true,(16411/125000)⟩, ⟨areaIndex (1,2,5),true,(25733/250000)⟩,
   ⟨areaIndex (0,2,5),true,(9391/100000)⟩, ⟨areaIndex (3,4,8),false,(388891/1000000)⟩, ⟨areaIndex (2,5,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[64, 0, 33],⟨areaIndex (0,3,8),true,(69867/250000)⟩⟩, .regular ⟨.polynomial 13,[51, 6, 32],⟨areaIndex (1,4,5),true,(76767/250000)⟩⟩,
   .regular ⟨.polynomial 14,[16, 6, 33],⟨areaIndex (2,4,8),false,(607539/1000000)⟩⟩, .regular ⟨.polynomial 15,[6, 37, 34],⟨areaIndex (3,4,5),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[67],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (2,3,5),false,(712163/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[49],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[32, 44, 69, 71, 83, 65, 64],⟨areaIndex (1,2,7),true,(729/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[33, 45, 70, 72, 78, 61, 57],⟨areaIndex (1,7,9),true,(729/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[32, 42, 9, 73, 76, 53, 48],⟨areaIndex (2,7,9),true,(116037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[32, 41, 70, 71, 31, 30],⟨areaIndex (0,8,9),false,(154929/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[33, 42, 71, 72, 83, 62, 13],⟨areaIndex (1,7,8),true,(97593/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(97593/1000000)⟩, ⟨areaIndex (0,8,9),false,(154929/200000)⟩, ⟨areaIndex (2,7,9),true,(116037/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(729/6250)⟩, ⟨areaIndex (1,2,7),true,(729/6250)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(712163/1000000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(287837/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(607539/1000000)⟩, ⟨areaIndex (1,4,5),true,(76767/250000)⟩, ⟨areaIndex (0,3,8),true,(69867/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[1, 40, 71, 12, 78, 15, 48],⟨areaIndex (3,4,7),true,(116391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[31, 0, 64, 67, 84, 12, 74],⟨areaIndex (0,7,8),true,(58381/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, true⟩,[31, 45, 19, 64, 33, 7, 8],⟨areaIndex (2,3,8),false,(654469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[0, 48, 55, 61, 23, 70, 20],⟨areaIndex (1,5,7),true,(154491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[30, 48, 17, 58, 60, 52, 23],⟨areaIndex (3,7,9),true,(97039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[31, 48, 21, 58, 93, 91, 90],⟨areaIndex (0,1,8),true,(105343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[32, 49, 22, 59, 66, 14],⟨areaIndex (3,4,8),true,(51793/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[16, 49, 59, 61, 95, 93, 1],⟨areaIndex (0,1,7),true,(10409/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,5, true⟩,[17, 50, 60, 62, 15, 83, 80],⟨areaIndex (0,5,7),true,(18743/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[34, 52, 55, 2, 96, 95, 94],⟨areaIndex (0,1,8),true,(112131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[35, 53, 56, 3, 91, 90, 17],⟨areaIndex (0,2,8),true,(38487/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,3, true⟩,[36, 54, 57, 4, 48, 47],⟨areaIndex (0,3,8),false,(713749/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(713749/1000000)⟩, ⟨areaIndex (0,2,8),true,(38487/125000)⟩, ⟨areaIndex (0,1,8),true,(112131/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(18743/125000)⟩, ⟨areaIndex (0,1,7),true,(10409/100000)⟩, ⟨areaIndex (3,4,8),true,(51793/500000)⟩,
   ⟨areaIndex (0,1,8),true,(105343/1000000)⟩, ⟨areaIndex (3,7,9),true,(97039/1000000)⟩, ⟨areaIndex (1,5,7),true,(154491/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(654469/1000000)⟩, ⟨areaIndex (0,7,8),true,(58381/500000)⟩, ⟨areaIndex (3,4,7),true,(116391/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[37, 55, 58, 5, 79, 22],⟨areaIndex (1,5,8),true,(15261/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[38, 56, 59, 6, 18, 19],⟨areaIndex (2,3,8),false,(132813/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[39, 57, 60, 7, 74, 40],⟨areaIndex (2,4,8),false,(115439/200000)⟩⟩, .regular ⟨.polynomial 19,[91, 89, 14],⟨areaIndex (0,3,4),true,(302391/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[92, 7, 63],⟨areaIndex (0,3,5),true,(41993/125000)⟩⟩, .regular ⟨.polynomial 21,[21, 80, 71],⟨areaIndex (1,2,4),true,(3783/12500)⟩⟩,
   .regular ⟨.polynomial 22,[84, 81, 17],⟨areaIndex (1,3,4),true,(302391/1000000)⟩⟩, .regular ⟨.polynomial 23,[81, 6, 62],⟨areaIndex (1,4,5),true,(38511/125000)⟩⟩,
   .regular ⟨.polynomial 24,[20, 23, 60],⟨areaIndex (1,8,9),true,(307233/1000000)⟩⟩, .regular ⟨.polynomial 25,[73, 23, 61],⟨areaIndex (2,8,9),true,(302037/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[15, 68, 65],⟨areaIndex (3,4,5),true,(144793/500000)⟩⟩, .regular ⟨.polynomial 3,[111, 78, 30, 5, 61],⟨areaIndex (1,2,5),true,(16899/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(16899/100000)⟩, ⟨areaIndex (3,4,5),true,(144793/500000)⟩, ⟨areaIndex (2,8,9),true,(302037/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(307233/1000000)⟩, ⟨areaIndex (1,4,5),true,(38511/125000)⟩, ⟨areaIndex (1,3,4),true,(302391/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(3783/12500)⟩, ⟨areaIndex (0,3,5),true,(41993/125000)⟩, ⟨areaIndex (0,3,4),true,(302391/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(115439/200000)⟩, ⟨areaIndex (2,3,8),false,(132813/250000)⟩, ⟨areaIndex (1,5,8),true,(15261/125000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[79, 76, 78, 40, 9],⟨areaIndex (2,5,7),true,(140989/1000000)⟩⟩, .regular ⟨.polynomial 27,[106, 73, 9, 81, 30],⟨areaIndex (0,3,9),true,(173439/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[96, 74, 7, 82, 31],⟨areaIndex (1,3,9),true,(120167/1000000)⟩⟩, .regular ⟨.polynomial 4,[86, 75, 83, 4, 32],⟨areaIndex (3,5,9),true,(217211/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[85, 76, 84, 21, 33],⟨areaIndex (3,8,9),true,(29069/250000)⟩⟩, .regular ⟨.polynomial 30,[89, 72, 82, 6, 55],⟨areaIndex (3,4,8),true,(5207/50000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 73, 105, 76, 55],⟨areaIndex (0,5,8),true,(99479/1000000)⟩⟩, .regular ⟨.polynomial 6,[98, 74, 11, 77, 56],⟨areaIndex (1,5,8),true,(122253/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[108, 10, 27, 21, 6, 84, 18],⟨areaIndex (0,7,9),true,(34869/250000)⟩⟩, .regular ⟨.polynomial 33,[4, 87, 11, 32, 89, 75, 19],⟨areaIndex (4,7,9),true,(12851/125000)⟩⟩,
   .regular ⟨.polynomial 34,[107, 3, 77],⟨areaIndex (0,4,5),true,(285479/1000000)⟩⟩, .regular ⟨.polynomial 35,[33, 2, 75],⟨areaIndex (0,8,9),true,(174619/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(174619/500000)⟩, ⟨areaIndex (0,4,5),true,(285479/1000000)⟩, ⟨areaIndex (4,7,9),true,(12851/125000)⟩,
   ⟨areaIndex (0,7,9),true,(34869/250000)⟩, ⟨areaIndex (1,5,8),true,(122253/1000000)⟩, ⟨areaIndex (0,5,8),true,(99479/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(5207/50000)⟩, ⟨areaIndex (3,8,9),true,(29069/250000)⟩, ⟨areaIndex (3,5,9),true,(217211/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(120167/1000000)⟩, ⟨areaIndex (0,3,9),true,(173439/1000000)⟩, ⟨areaIndex (2,5,7),true,(140989/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 13,[98, 4, 79],⟨areaIndex (1,4,5),true,(308253/1000000)⟩⟩, .regular ⟨.polynomial 15,[7, 83, 80],⟨areaIndex (3,4,5),true,(14507/50000)⟩⟩,
   .support 36 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [16, 23] ⟨areaIndex (2,4,9),true,(65811/500000)⟩, .regular ⟨.polynomial 16,[4],⟨areaIndex (0,2,5),true,(285479/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (2,3,5),false,(35493/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[29, 86, 39, 117, 123, 14, 20],⟨areaIndex (1,7,9),true,(62679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[30, 87, 40, 118, 121, 98, 20],⟨areaIndex (2,7,9),true,(120237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[77, 86, 12, 116, 35, 106, 39],⟨areaIndex (1,7,8),true,(101699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[77, 10, 11, 118, 132, 26, 112],⟨areaIndex (1,2,7),true,(126221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[46, 85, 12, 43, 29, 15, 93],⟨areaIndex (3,4,7),true,(7509/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[74, 12, 4, 109, 36, 119, 10],⟨areaIndex (0,7,8),true,(6173/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[33, 92, 99, 105, 135, 134, 37],⟨areaIndex (0,1,7),true,(10653/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(10653/100000)⟩, ⟨areaIndex (0,7,8),true,(6173/50000)⟩, ⟨areaIndex (3,4,7),true,(7509/62500)⟩,
   ⟨areaIndex (1,2,7),true,(126221/1000000)⟩, ⟨areaIndex (1,7,8),true,(101699/1000000)⟩, ⟨areaIndex (2,7,9),true,(120237/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(62679/500000)⟩, ⟨areaIndex (2,3,5),false,(35493/50000)⟩, ⟨areaIndex (0,2,5),true,(285479/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(65811/500000)⟩, ⟨areaIndex (3,4,5),true,(14507/50000)⟩, ⟨areaIndex (1,4,5),true,(308253/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[34, 93, 100, 106, 8, 31, 17],⟨areaIndex (0,5,7),true,(86717/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[35, 94, 101, 107, 25, 116, 17],⟨areaIndex (1,5,7),true,(37479/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[76, 94, 25, 104, 106, 98, 22],⟨areaIndex (3,7,9),true,(106103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[77, 94, 67, 104, 111, 13],⟨areaIndex (3,4,8),true,(20863/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[78, 95, 68, 105, 108, 100, 24],⟨areaIndex (3,8,9),true,(13231/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[78, 96, 99, 1, 134, 133, 13],⟨areaIndex (0,2,8),true,(61817/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[79, 97, 100, 2, 37, 19],⟨areaIndex (0,5,8),true,(100527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[80, 98, 101, 3, 122, 18],⟨areaIndex (1,5,8),true,(122279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[81, 99, 102, 4, 61, 15],⟨areaIndex (2,3,8),false,(264847/500000)⟩⟩, .regular ⟨.polynomial 19,[133, 131, 11],⟨areaIndex (0,3,4),true,(9567/31250)⟩⟩,
   .regular ⟨.polynomial 20,[134, 9, 105],⟨areaIndex (0,3,5),true,(179717/500000)⟩⟩, .regular ⟨.polynomial 37,[132, 4, 102],⟨areaIndex (0,4,5),true,(286527/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(286527/1000000)⟩, ⟨areaIndex (0,3,5),true,(179717/500000)⟩, ⟨areaIndex (0,3,4),true,(9567/31250)⟩,
   ⟨areaIndex (2,3,8),false,(264847/500000)⟩, ⟨areaIndex (1,5,8),true,(122279/1000000)⟩, ⟨areaIndex (0,5,8),true,(100527/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(61817/200000)⟩, ⟨areaIndex (3,8,9),true,(13231/100000)⟩, ⟨areaIndex (3,4,8),true,(20863/200000)⟩,
   ⟨areaIndex (3,7,9),true,(106103/1000000)⟩, ⟨areaIndex (1,5,7),true,(37479/200000)⟩, ⟨areaIndex (0,5,7),true,(86717/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 21,[15, 123, 114],⟨areaIndex (1,2,4),true,(312221/1000000)⟩⟩, .regular ⟨.polynomial 22,[127, 124, 15],⟨areaIndex (1,3,4),true,(9567/31250)⟩⟩,
   .regular ⟨.polynomial 23,[124, 6, 105],⟨areaIndex (1,4,5),true,(308279/1000000)⟩⟩, .regular ⟨.polynomial 24,[19, 21, 103],⟨areaIndex (1,8,9),true,(320057/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[116, 21, 104],⟨areaIndex (2,8,9),true,(306237/1000000)⟩⟩, .regular ⟨.polynomial 1,[13, 111, 108],⟨areaIndex (3,4,5),true,(58063/200000)⟩⟩,
   .regular ⟨.polynomial 3,[154, 121, 26, 5, 104],⟨areaIndex (1,2,5),true,(174317/1000000)⟩⟩, .regular ⟨.polynomial 27,[148, 115, 9, 123, 72],⟨areaIndex (0,3,9),true,(174579/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[138, 116, 6, 124, 73],⟨areaIndex (1,3,9),true,(30327/250000)⟩⟩, .regular ⟨.polynomial 4,[128, 117, 125, 3, 74],⟨areaIndex (3,5,9),true,(27179/125000)⟩⟩,
   .regular ⟨.polynomial 30,[130, 113, 123, 4, 96],⟨areaIndex (3,4,8),true,(104371/1000000)⟩⟩, .regular ⟨.polynomial 38,[126, 119, 32, 5, 95],⟨areaIndex (2,3,4),true,(122921/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(122921/1000000)⟩, ⟨areaIndex (3,4,8),true,(104371/1000000)⟩, ⟨areaIndex (3,5,9),true,(27179/125000)⟩,
   ⟨areaIndex (1,3,9),true,(30327/250000)⟩, ⟨areaIndex (0,3,9),true,(174579/1000000)⟩, ⟨areaIndex (1,2,5),true,(174317/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(58063/200000)⟩, ⟨areaIndex (2,8,9),true,(306237/1000000)⟩, ⟨areaIndex (1,8,9),true,(320057/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(308279/1000000)⟩, ⟨areaIndex (1,3,4),true,(9567/31250)⟩, ⟨areaIndex (1,2,4),true,(312221/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 31,[13, 115, 12, 118, 97],⟨areaIndex (0,5,8),true,(104497/1000000)⟩⟩, .regular ⟨.polynomial 6,[140, 116, 10, 119, 98],⟨areaIndex (1,5,8),true,(30571/250000)⟩⟩,
   .regular ⟨.polynomial 32,[150, 9, 23, 20, 6, 126, 17],⟨areaIndex (0,7,9),true,(146331/1000000)⟩⟩, .regular ⟨.polynomial 33,[22, 129, 10, 29, 131, 117, 18],⟨areaIndex (4,7,9),true,(54509/500000)⟩⟩,
   .regular ⟨.polynomial 34,[149, 3, 119],⟨areaIndex (0,4,5),true,(290497/1000000)⟩⟩, .regular ⟨.polynomial 35,[30, 2, 117],⟨areaIndex (0,8,9),true,(362791/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 124, 121],⟨areaIndex (3,4,5),true,(290371/1000000)⟩⟩, .support 36 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [14, 64] ⟨areaIndex (2,4,9),true,(33363/250000)⟩,
   .regular ⟨.polynomial 16,[3],⟨areaIndex (0,2,5),true,(290497/1000000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (2,3,5),false,(709629/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[10],⟨areaIndex (2,4,5),false,(877079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[71, 128, 36, 159, 165, 14, 19],⟨areaIndex (1,7,9),true,(127481/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(127481/1000000)⟩, ⟨areaIndex (2,4,5),false,(877079/1000000)⟩, ⟨areaIndex (2,3,5),false,(709629/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(290497/1000000)⟩, ⟨areaIndex (2,4,9),true,(33363/250000)⟩, ⟨areaIndex (3,4,5),true,(290371/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(362791/1000000)⟩, ⟨areaIndex (0,4,5),true,(290497/1000000)⟩, ⟨areaIndex (4,7,9),true,(54509/500000)⟩,
   ⟨areaIndex (0,7,9),true,(146331/1000000)⟩, ⟨areaIndex (1,5,8),true,(30571/250000)⟩, ⟨areaIndex (0,5,8),true,(104497/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[72, 129, 37, 160, 163, 140, 19],⟨areaIndex (2,7,9),true,(7549/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[119, 128, 12, 158, 37, 148, 35],⟨areaIndex (1,7,8),true,(21187/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[119, 10, 11, 160, 174, 25, 154],⟨areaIndex (1,2,7),true,(129447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[88, 127, 12, 40, 29, 16, 135],⟨areaIndex (3,4,7),true,(3773/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[116, 12, 4, 151, 78, 161, 10],⟨areaIndex (0,7,8),true,(125089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[32, 134, 141, 147, 177, 176, 79],⟨areaIndex (0,1,7),true,(10657/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[33, 135, 142, 148, 9, 31, 17],⟨areaIndex (0,5,7),true,(181913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[34, 136, 143, 149, 24, 158, 17],⟨areaIndex (1,5,7),true,(94271/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 136, 67, 146, 148, 140, 22],⟨areaIndex (3,7,9),true,(106193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[10, 136, 109, 146, 21, 14],⟨areaIndex (3,4,8),true,(105401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[11, 137, 110, 147, 150, 142, 24],⟨areaIndex (3,8,9),true,(132581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[120, 138, 141, 1, 176, 175, 14],⟨areaIndex (0,2,8),true,(155019/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(155019/500000)⟩, ⟨areaIndex (3,8,9),true,(132581/1000000)⟩, ⟨areaIndex (3,4,8),true,(105401/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(106193/1000000)⟩, ⟨areaIndex (1,5,7),true,(94271/500000)⟩, ⟨areaIndex (0,5,7),true,(181913/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(10657/100000)⟩, ⟨areaIndex (0,7,8),true,(125089/1000000)⟩, ⟨areaIndex (3,4,7),true,(3773/31250)⟩,
   ⟨areaIndex (1,2,7),true,(129447/1000000)⟩, ⟨areaIndex (1,7,8),true,(21187/200000)⟩, ⟨areaIndex (2,7,9),true,(7549/62500)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[121, 139, 142, 2, 37, 19],⟨areaIndex (0,5,8),true,(105139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[122, 140, 143, 3, 102, 15],⟨areaIndex (2,3,8),false,(264769/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[123, 141, 144, 4, 26, 15],⟨areaIndex (2,4,8),false,(22937/40000)⟩⟩, .regular ⟨.polynomial 19,[175, 173, 11],⟨areaIndex (0,3,4),true,(19171/62500)⟩⟩,
   .regular ⟨.polynomial 20,[176, 9, 147],⟨areaIndex (0,3,5),true,(367913/1000000)⟩⟩, .regular ⟨.polynomial 37,[174, 4, 144],⟨areaIndex (0,4,5),true,(291139/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[15, 165, 156],⟨areaIndex (1,2,4),true,(315447/1000000)⟩⟩, .regular ⟨.polynomial 22,[169, 166, 15],⟨areaIndex (1,3,4),true,(19171/62500)⟩⟩,
   .regular ⟨.polynomial 24,[18, 20, 144],⟨areaIndex (1,8,9),true,(20401/62500)⟩⟩, .regular ⟨.polynomial 25,[157, 20, 145],⟨areaIndex (2,8,9),true,(9587/31250)⟩⟩,
   .regular ⟨.polynomial 1,[12, 152, 149],⟨areaIndex (3,4,5),true,(291401/1000000)⟩⟩, .regular ⟨.polynomial 3,[195, 162, 26, 4, 145],⟨areaIndex (1,2,5),true,(177157/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(177157/1000000)⟩, ⟨areaIndex (3,4,5),true,(291401/1000000)⟩, ⟨areaIndex (2,8,9),true,(9587/31250)⟩,
   ⟨areaIndex (1,8,9),true,(20401/62500)⟩, ⟨areaIndex (1,3,4),true,(19171/62500)⟩, ⟨areaIndex (1,2,4),true,(315447/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(291139/1000000)⟩, ⟨areaIndex (0,3,5),true,(367913/1000000)⟩, ⟨areaIndex (0,3,4),true,(19171/62500)⟩,
   ⟨areaIndex (2,4,8),false,(22937/40000)⟩, ⟨areaIndex (2,3,8),false,(264769/500000)⟩, ⟨areaIndex (0,5,8),true,(105139/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 26,[163, 160, 162, 124, 9],⟨areaIndex (2,5,7),true,(35479/250000)⟩⟩, .regular ⟨.polynomial 27,[190, 157, 9, 165, 114],⟨areaIndex (0,3,9),true,(174759/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[180, 158, 6, 166, 115],⟨areaIndex (1,3,9),true,(7593/62500)⟩⟩, .regular ⟨.polynomial 4,[170, 159, 167, 4, 116],⟨areaIndex (3,5,9),true,(108881/500000)⟩⟩,
   .regular ⟨.polynomial 30,[40, 155, 165, 5, 29],⟨areaIndex (3,4,8),true,(1652/15625)⟩⟩, .regular ⟨.polynomial 38,[168, 161, 33, 6, 137],⟨areaIndex (2,3,4),true,(12373/100000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 157, 12, 160, 139],⟨areaIndex (0,5,8),true,(53307/500000)⟩⟩, .regular ⟨.polynomial 32,[191, 9, 22, 19, 5, 167, 17],⟨areaIndex (0,7,9),true,(29349/200000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 170, 10, 28, 172, 158, 18],⟨areaIndex (4,7,9),true,(21913/200000)⟩⟩, .regular ⟨.polynomial 34,[190, 2, 160],⟨areaIndex (0,4,5),true,(146307/500000)⟩⟩,
   .regular ⟨.polynomial 35,[29, 2, 158],⟨areaIndex (0,8,9),true,(182417/500000)⟩⟩, .regular ⟨.polynomial 15,[6, 165, 162],⟨areaIndex (3,4,5),true,(18233/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(18233/62500)⟩, ⟨areaIndex (0,8,9),true,(182417/500000)⟩, ⟨areaIndex (0,4,5),true,(146307/500000)⟩,
   ⟨areaIndex (4,7,9),true,(21913/200000)⟩, ⟨areaIndex (0,7,9),true,(29349/200000)⟩, ⟨areaIndex (0,5,8),true,(53307/500000)⟩,
   ⟨areaIndex (2,3,4),true,(12373/100000)⟩, ⟨areaIndex (3,4,8),true,(1652/15625)⟩, ⟨areaIndex (3,5,9),true,(108881/500000)⟩,
   ⟨areaIndex (1,3,9),true,(7593/62500)⟩, ⟨areaIndex (0,3,9),true,(174759/1000000)⟩, ⟨areaIndex (2,5,7),true,(35479/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.support 36 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [14, 21] ⟨areaIndex (2,4,9),true,(134821/1000000)⟩, .regular ⟨.polynomial 16,[3],⟨areaIndex (0,2,5),true,(146307/500000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (2,3,5),false,(44267/62500)⟩⟩, .regular ⟨.polynomial 18,[9],⟨areaIndex (2,4,5),false,(87627/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[112, 169, 35, 200, 206, 13, 19],⟨areaIndex (1,7,9),true,(64203/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[113, 170, 36, 201, 204, 181, 19],⟨areaIndex (2,7,9),true,(24171/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[160, 169, 11, 199, 36, 189, 34],⟨areaIndex (1,7,8),true,(53039/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[160, 10, 11, 201, 215, 24, 195],⟨areaIndex (1,2,7),true,(16261/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[129, 168, 12, 39, 28, 15, 176],⟨areaIndex (3,4,7),true,(121071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[157, 12, 4, 192, 119, 202, 10],⟨areaIndex (0,7,8),true,(5013/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[32, 175, 182, 188, 218, 217, 120],⟨areaIndex (0,1,7),true,(53287/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[33, 176, 183, 189, 9, 30, 16],⟨areaIndex (0,5,7),true,(18517/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(18517/100000)⟩, ⟨areaIndex (0,1,7),true,(53287/500000)⟩, ⟨areaIndex (0,7,8),true,(5013/40000)⟩,
   ⟨areaIndex (3,4,7),true,(121071/1000000)⟩, ⟨areaIndex (1,2,7),true,(16261/125000)⟩, ⟨areaIndex (1,7,8),true,(53039/500000)⟩,
   ⟨areaIndex (2,7,9),true,(24171/200000)⟩, ⟨areaIndex (1,7,9),true,(64203/500000)⟩, ⟨areaIndex (2,4,5),false,(87627/100000)⟩,
   ⟨areaIndex (2,3,5),false,(44267/62500)⟩, ⟨areaIndex (0,2,5),true,(146307/500000)⟩, ⟨areaIndex (2,4,9),true,(134821/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[34, 177, 184, 190, 24, 199, 58],⟨areaIndex (1,5,7),true,(9453/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 177, 24, 187, 189, 181, 21],⟨areaIndex (3,7,9),true,(106241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[10, 177, 150, 187, 20, 14],⟨areaIndex (3,4,8),true,(3313/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[11, 178, 151, 188, 191, 183, 23],⟨areaIndex (3,8,9),true,(132723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[161, 179, 182, 1, 217, 216, 14],⟨areaIndex (0,2,8),true,(77613/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[162, 180, 183, 2, 36, 19],⟨areaIndex (0,5,8),true,(106853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[163, 181, 184, 3, 143, 15],⟨areaIndex (2,3,8),false,(26431/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[164, 182, 185, 4, 25, 15],⟨areaIndex (2,4,8),false,(572747/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[216, 214, 11],⟨areaIndex (0,3,4),true,(307071/1000000)⟩⟩, .regular ⟨.polynomial 20,[217, 9, 188],⟨areaIndex (0,3,5),true,(37117/100000)⟩⟩,
   .regular ⟨.polynomial 37,[215, 4, 185],⟨areaIndex (0,4,5),true,(292853/1000000)⟩⟩, .regular ⟨.polynomial 21,[15, 206, 197],⟨areaIndex (1,2,4),true,(39511/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(39511/125000)⟩, ⟨areaIndex (0,4,5),true,(292853/1000000)⟩, ⟨areaIndex (0,3,5),true,(37117/100000)⟩,
   ⟨areaIndex (0,3,4),true,(307071/1000000)⟩, ⟨areaIndex (2,4,8),false,(572747/1000000)⟩, ⟨areaIndex (2,3,8),false,(26431/50000)⟩,
   ⟨areaIndex (0,5,8),true,(106853/1000000)⟩, ⟨areaIndex (0,2,8),true,(77613/250000)⟩, ⟨areaIndex (3,8,9),true,(132723/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(3313/31250)⟩, ⟨areaIndex (3,7,9),true,(106241/1000000)⟩, ⟨areaIndex (1,5,7),true,(9453/50000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 22,[210, 207, 15],⟨areaIndex (1,3,4),true,(307071/1000000)⟩⟩, .regular ⟨.polynomial 24,[18, 20, 185],⟨areaIndex (1,8,9),true,(81871/250000)⟩⟩,
   .regular ⟨.polynomial 25,[198, 20, 186],⟨areaIndex (2,8,9),true,(61371/200000)⟩⟩, .regular ⟨.polynomial 1,[12, 193, 190],⟨areaIndex (3,4,5),true,(18251/62500)⟩⟩,
   .regular ⟨.polynomial 3,[236, 203, 26, 4, 186],⟨areaIndex (1,2,5),true,(11133/62500)⟩⟩, .regular ⟨.polynomial 26,[204, 201, 203, 165, 9],⟨areaIndex (2,5,7),true,(35521/250000)⟩⟩,
   .regular ⟨.polynomial 27,[231, 198, 9, 206, 155],⟨areaIndex (0,3,9),true,(174861/1000000)⟩⟩, .regular ⟨.polynomial 28,[221, 199, 6, 207, 156],⟨areaIndex (1,3,9),true,(12159/100000)⟩⟩,
   .regular ⟨.polynomial 4,[211, 200, 208, 4, 157],⟨areaIndex (3,5,9),true,(217949/1000000)⟩⟩, .regular ⟨.polynomial 30,[39, 196, 206, 5, 29],⟨areaIndex (3,4,8),true,(26527/250000)⟩⟩,
   .regular ⟨.polynomial 38,[209, 202, 33, 6, 178],⟨areaIndex (2,3,4),true,(124307/1000000)⟩⟩, .regular ⟨.polynomial 31,[13, 198, 12, 201, 180],⟨areaIndex (0,5,8),true,(53709/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(53709/500000)⟩, ⟨areaIndex (2,3,4),true,(124307/1000000)⟩, ⟨areaIndex (3,4,8),true,(26527/250000)⟩,
   ⟨areaIndex (3,5,9),true,(217949/1000000)⟩, ⟨areaIndex (1,3,9),true,(12159/100000)⟩, ⟨areaIndex (0,3,9),true,(174861/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(35521/250000)⟩, ⟨areaIndex (1,2,5),true,(11133/62500)⟩, ⟨areaIndex (3,4,5),true,(18251/62500)⟩,
   ⟨areaIndex (2,8,9),true,(61371/200000)⟩, ⟨areaIndex (1,8,9),true,(81871/250000)⟩, ⟨areaIndex (1,3,4),true,(307071/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 32,[232, 9, 22, 19, 5, 208, 17],⟨areaIndex (0,7,9),true,(73571/500000)⟩⟩, .regular ⟨.polynomial 33,[21, 211, 10, 28, 213, 199, 18],⟨areaIndex (4,7,9),true,(109991/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[231, 2, 201],⟨areaIndex (0,4,5),true,(146709/500000)⟩⟩, .regular ⟨.polynomial 35,[29, 2, 199],⟨areaIndex (0,8,9),true,(365467/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 206, 203],⟨areaIndex (3,4,5),true,(73027/250000)⟩⟩, .support 36 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [14, 21] ⟨areaIndex (2,4,9),true,(8441/62500)⟩,
   .regular ⟨.polynomial 16,[3],⟨areaIndex (0,2,5),true,(146709/500000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (2,3,5),false,(176973/250000)⟩⟩,
   .regular ⟨.polynomial 18,[9],⟨areaIndex (2,4,5),false,(875693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[153, 210, 35, 241, 247, 13, 19],⟨areaIndex (1,7,9),true,(32143/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[154, 211, 36, 242, 245, 222, 19],⟨areaIndex (2,7,9),true,(3777/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[201, 210, 11, 240, 36, 230, 34],⟨areaIndex (1,7,8),true,(5307/50000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(5307/50000)⟩, ⟨areaIndex (2,7,9),true,(3777/31250)⟩, ⟨areaIndex (1,7,9),true,(32143/250000)⟩,
   ⟨areaIndex (2,4,5),false,(875693/1000000)⟩, ⟨areaIndex (2,3,5),false,(176973/250000)⟩, ⟨areaIndex (0,2,5),true,(146709/500000)⟩,
   ⟨areaIndex (2,4,9),true,(8441/62500)⟩, ⟨areaIndex (3,4,5),true,(73027/250000)⟩, ⟨areaIndex (0,8,9),true,(365467/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(146709/500000)⟩, ⟨areaIndex (4,7,9),true,(109991/1000000)⟩, ⟨areaIndex (0,7,9),true,(73571/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[201, 10, 11, 242, 256, 24, 236],⟨areaIndex (1,2,7),true,(16287/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[170, 209, 12, 39, 28, 15, 217],⟨areaIndex (3,4,7),true,(12119/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[198, 12, 4, 233, 160, 243, 10],⟨areaIndex (0,7,8),true,(25081/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[32, 216, 223, 229, 259, 258, 161],⟨areaIndex (0,1,7),true,(106597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[33, 217, 224, 230, 9, 30, 16],⟨areaIndex (0,5,7),true,(93271/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[34, 218, 225, 231, 24, 240, 99],⟨areaIndex (1,5,7),true,(189347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 218, 24, 228, 230, 222, 21],⟨areaIndex (3,7,9),true,(106269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[10, 218, 191, 228, 20, 14],⟨areaIndex (3,4,8),true,(26567/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[11, 219, 192, 229, 232, 224, 23],⟨areaIndex (3,8,9),true,(132809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[202, 220, 223, 1, 258, 257, 14],⟨areaIndex (0,2,8),true,(310611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[203, 221, 224, 2, 36, 19],⟨areaIndex (0,5,8),true,(10751/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[204, 222, 225, 3, 184, 15],⟨areaIndex (2,3,8),false,(528363/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(528363/1000000)⟩, ⟨areaIndex (0,5,8),true,(10751/100000)⟩, ⟨areaIndex (0,2,8),true,(310611/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(132809/1000000)⟩, ⟨areaIndex (3,4,8),true,(26567/250000)⟩, ⟨areaIndex (3,7,9),true,(106269/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(189347/1000000)⟩, ⟨areaIndex (0,5,7),true,(93271/500000)⟩, ⟨areaIndex (0,1,7),true,(106597/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(25081/200000)⟩, ⟨areaIndex (3,4,7),true,(12119/100000)⟩, ⟨areaIndex (1,2,7),true,(16287/125000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[205, 223, 226, 4, 25, 15],⟨areaIndex (2,4,8),false,(572263/1000000)⟩⟩, .regular ⟨.polynomial 19,[257, 255, 11],⟨areaIndex (0,3,4),true,(30719/100000)⟩⟩,
   .regular ⟨.polynomial 20,[258, 9, 229],⟨areaIndex (0,3,5),true,(186271/500000)⟩⟩, .regular ⟨.polynomial 37,[256, 4, 226],⟨areaIndex (0,4,5),true,(29351/100000)⟩⟩,
   .regular ⟨.polynomial 21,[15, 247, 238],⟨areaIndex (1,2,4),true,(39537/125000)⟩⟩, .regular ⟨.polynomial 22,[251, 248, 15],⟨areaIndex (1,3,4),true,(30719/100000)⟩⟩,
   .regular ⟨.polynomial 24,[18, 20, 226],⟨areaIndex (1,8,9),true,(10241/31250)⟩⟩, .regular ⟨.polynomial 25,[239, 20, 227],⟨areaIndex (2,8,9),true,(19179/62500)⟩⟩,
   .regular ⟨.polynomial 1,[12, 234, 231],⟨areaIndex (3,4,5),true,(73067/250000)⟩⟩, .regular ⟨.polynomial 26,[244, 241, 243, 205, 8],⟨areaIndex (2,5,7),true,(35551/250000)⟩⟩,
   .regular ⟨.polynomial 27,[271, 238, 8, 246, 195],⟨areaIndex (0,3,9),true,(174897/1000000)⟩⟩, .regular ⟨.polynomial 28,[261, 239, 5, 247, 196],⟨areaIndex (1,3,9),true,(60813/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(60813/500000)⟩, ⟨areaIndex (0,3,9),true,(174897/1000000)⟩, ⟨areaIndex (2,5,7),true,(35551/250000)⟩,
   ⟨areaIndex (3,4,5),true,(73067/250000)⟩, ⟨areaIndex (2,8,9),true,(19179/62500)⟩, ⟨areaIndex (1,8,9),true,(10241/31250)⟩,
   ⟨areaIndex (1,3,4),true,(30719/100000)⟩, ⟨areaIndex (1,2,4),true,(39537/125000)⟩, ⟨areaIndex (0,4,5),true,(29351/100000)⟩,
   ⟨areaIndex (0,3,5),true,(186271/500000)⟩, ⟨areaIndex (0,3,4),true,(30719/100000)⟩, ⟨areaIndex (2,4,8),false,(572263/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 4,[251, 240, 248, 3, 197],⟨areaIndex (3,5,9),true,(109013/500000)⟩⟩, .regular ⟨.polynomial 30,[38, 236, 246, 4, 28],⟨areaIndex (3,4,8),true,(106319/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[249, 242, 32, 5, 218],⟨areaIndex (2,3,4),true,(12443/100000)⟩⟩, .regular ⟨.polynomial 31,[12, 238, 11, 241, 220],⟨areaIndex (0,5,8),true,(107747/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[272, 8, 21, 18, 5, 248, 16],⟨areaIndex (0,7,9),true,(14727/100000)⟩⟩, .regular ⟨.polynomial 33,[20, 251, 9, 27, 253, 239, 17],⟨areaIndex (4,7,9),true,(11013/100000)⟩⟩,
   .regular ⟨.polynomial 34,[271, 2, 241],⟨areaIndex (0,4,5),true,(293747/1000000)⟩⟩, .regular ⟨.polynomial 35,[28, 2, 239],⟨areaIndex (0,8,9),true,(14627/40000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 246, 243],⟨areaIndex (3,4,5),true,(292319/1000000)⟩⟩, .support 36 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [13, 20] ⟨areaIndex (2,4,9),true,(27041/200000)⟩,
   .regular ⟨.polynomial 16,[3],⟨areaIndex (0,2,5),true,(293747/1000000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (2,3,5),false,(707681/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(707681/1000000)⟩, ⟨areaIndex (0,2,5),true,(293747/1000000)⟩, ⟨areaIndex (2,4,9),true,(27041/200000)⟩,
   ⟨areaIndex (3,4,5),true,(292319/1000000)⟩, ⟨areaIndex (0,8,9),true,(14627/40000)⟩, ⟨areaIndex (0,4,5),true,(293747/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(11013/100000)⟩, ⟨areaIndex (0,7,9),true,(14727/100000)⟩, ⟨areaIndex (0,5,8),true,(107747/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(12443/100000)⟩, ⟨areaIndex (3,4,8),true,(106319/1000000)⟩, ⟨areaIndex (3,5,9),true,(109013/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 18,[9],⟨areaIndex (2,4,5),false,(87557/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[193, 250, 34, 281, 287, 13, 18],⟨areaIndex (1,7,9),true,(32153/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[194, 251, 35, 282, 285, 262, 18],⟨areaIndex (2,7,9),true,(60433/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[241, 250, 11, 280, 35, 270, 33],⟨areaIndex (1,7,8),true,(106177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[241, 10, 11, 282, 296, 23, 276],⟨areaIndex (1,2,7),true,(130363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[210, 249, 12, 38, 27, 15, 257],⟨areaIndex (3,4,7),true,(60623/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[238, 12, 4, 273, 200, 283, 10],⟨areaIndex (0,7,8),true,(125431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[31, 256, 263, 269, 8, 28, 15],⟨areaIndex (0,5,7),true,(187093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 256, 22, 266, 268, 260, 19],⟨areaIndex (3,7,9),true,(106279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[8, 256, 229, 266, 18, 12],⟨areaIndex (3,4,8),true,(106363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[9, 257, 230, 267, 270, 262, 21],⟨areaIndex (3,8,9),true,(132839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[240, 258, 261, 1, 296, 295, 12],⟨areaIndex (0,2,8),true,(77669/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(77669/250000)⟩, ⟨areaIndex (3,8,9),true,(132839/1000000)⟩, ⟨areaIndex (3,4,8),true,(106363/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(106279/1000000)⟩, ⟨areaIndex (0,5,7),true,(187093/1000000)⟩, ⟨areaIndex (0,7,8),true,(125431/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(60623/500000)⟩, ⟨areaIndex (1,2,7),true,(130363/1000000)⟩, ⟨areaIndex (1,7,8),true,(106177/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(60433/500000)⟩, ⟨areaIndex (1,7,9),true,(32153/250000)⟩, ⟨areaIndex (2,4,5),false,(87557/100000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[241, 259, 262, 2, 33, 17],⟨areaIndex (0,5,8),true,(21557/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[242, 260, 263, 3, 222, 13],⟨areaIndex (2,3,8),false,(26411/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[243, 261, 264, 4, 23, 13],⟨areaIndex (2,4,8),false,(1788/3125)⟩⟩, .regular ⟨.polynomial 19,[295, 293, 9],⟨areaIndex (0,3,4),true,(153623/500000)⟩⟩,
   .regular ⟨.polynomial 20,[296, 8, 267],⟨areaIndex (0,3,5),true,(373093/1000000)⟩⟩, .regular ⟨.polynomial 37,[294, 4, 264],⟨areaIndex (0,4,5),true,(58757/200000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 285, 276],⟨areaIndex (1,2,4),true,(316363/1000000)⟩⟩, .regular ⟨.polynomial 22,[289, 286, 13],⟨areaIndex (1,3,4),true,(153623/500000)⟩⟩,
   .regular ⟨.polynomial 24,[16, 18, 264],⟨areaIndex (1,8,9),true,(327789/1000000)⟩⟩, .regular ⟨.polynomial 25,[277, 18, 265],⟨areaIndex (2,8,9),true,(153433/500000)⟩⟩,
   .regular ⟨.polynomial 1,[12, 272, 269],⟨areaIndex (3,4,5),true,(292363/1000000)⟩⟩, .regular ⟨.polynomial 26,[282, 279, 281, 243, 8],⟨areaIndex (2,5,7),true,(14223/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(14223/100000)⟩, ⟨areaIndex (3,4,5),true,(292363/1000000)⟩, ⟨areaIndex (2,8,9),true,(153433/500000)⟩,
   ⟨areaIndex (1,8,9),true,(327789/1000000)⟩, ⟨areaIndex (1,3,4),true,(153623/500000)⟩, ⟨areaIndex (1,2,4),true,(316363/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(58757/200000)⟩, ⟨areaIndex (0,3,5),true,(373093/1000000)⟩, ⟨areaIndex (0,3,4),true,(153623/500000)⟩,
   ⟨areaIndex (2,4,8),false,(1788/3125)⟩, ⟨areaIndex (2,3,8),false,(26411/50000)⟩, ⟨areaIndex (0,5,8),true,(21557/200000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 27,[309, 276, 8, 284, 233],⟨areaIndex (0,3,9),true,(87457/500000)⟩⟩, .regular ⟨.polynomial 28,[299, 277, 5, 285, 234],⟨areaIndex (1,3,9),true,(121643/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[289, 278, 286, 3, 235],⟨areaIndex (3,5,9),true,(43611/200000)⟩⟩, .regular ⟨.polynomial 30,[36, 274, 284, 4, 26],⟨areaIndex (3,4,8),true,(106377/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[287, 280, 30, 5, 256],⟨areaIndex (2,3,4),true,(124497/1000000)⟩⟩, .regular ⟨.polynomial 31,[12, 276, 11, 279, 258],⟨areaIndex (0,5,8),true,(2697/25000)⟩⟩,
   .regular ⟨.polynomial 32,[310, 8, 21, 18, 5, 286, 16],⟨areaIndex (0,7,9),true,(36833/250000)⟩⟩, .regular ⟨.polynomial 33,[20, 289, 9, 25, 291, 277, 17],⟨areaIndex (4,7,9),true,(55099/500000)⟩⟩,
   .regular ⟨.polynomial 34,[309, 2, 279],⟨areaIndex (0,4,5),true,(7347/25000)⟩⟩, .regular ⟨.polynomial 35,[26, 2, 277],⟨areaIndex (0,8,9),true,(365763/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 284, 281],⟨areaIndex (3,4,5),true,(292377/1000000)⟩⟩, .support 36 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [13, 20] ⟨areaIndex (2,4,9),true,(135237/1000000)⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(135237/1000000)⟩, ⟨areaIndex (3,4,5),true,(292377/1000000)⟩, ⟨areaIndex (0,8,9),true,(365763/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(7347/25000)⟩, ⟨areaIndex (4,7,9),true,(55099/500000)⟩, ⟨areaIndex (0,7,9),true,(36833/250000)⟩,
   ⟨areaIndex (0,5,8),true,(2697/25000)⟩, ⟨areaIndex (2,3,4),true,(124497/1000000)⟩, ⟨areaIndex (3,4,8),true,(106377/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(43611/200000)⟩, ⟨areaIndex (1,3,9),true,(121643/1000000)⟩, ⟨areaIndex (0,3,9),true,(87457/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 16,[3],⟨areaIndex (0,2,5),true,(7347/25000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (2,3,5),false,(707623/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9],⟨areaIndex (2,4,5),false,(875503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[231, 288, 32, 319, 325, 13, 18],⟨areaIndex (1,7,9),true,(64313/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[277, 8, 9, 318, 332, 21, 312],⟨areaIndex (1,2,7),true,(13039/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[246, 285, 10, 34, 25, 13, 293],⟨areaIndex (3,4,7),true,(24253/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[274, 10, 2, 309, 236, 319, 8],⟨areaIndex (0,7,8),true,(62721/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[29, 292, 299, 305, 6, 26, 13],⟨areaIndex (0,5,7),true,(187321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[5, 292, 20, 302, 304, 296, 17],⟨areaIndex (3,7,9),true,(106283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[6, 292, 265, 302, 16, 10],⟨areaIndex (3,4,8),true,(106397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[7, 293, 266, 303, 306, 298, 19],⟨areaIndex (3,8,9),true,(132851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[276, 294, 297, 1, 332, 331, 10],⟨areaIndex (0,2,8),true,(155351/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(155351/500000)⟩, ⟨areaIndex (3,8,9),true,(132851/1000000)⟩, ⟨areaIndex (3,4,8),true,(106397/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(106283/1000000)⟩, ⟨areaIndex (0,5,7),true,(187321/1000000)⟩, ⟨areaIndex (0,7,8),true,(62721/500000)⟩,
   ⟨areaIndex (3,4,7),true,(24253/200000)⟩, ⟨areaIndex (1,2,7),true,(13039/100000)⟩, ⟨areaIndex (1,7,9),true,(64313/500000)⟩,
   ⟨areaIndex (2,4,5),false,(875503/1000000)⟩, ⟨areaIndex (2,3,5),false,(707623/1000000)⟩, ⟨areaIndex (0,2,5),true,(7347/25000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[277, 295, 298, 2, 31, 15],⟨areaIndex (0,5,8),true,(13487/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[278, 296, 299, 3, 258, 11],⟨areaIndex (2,3,8),false,(528181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[279, 297, 300, 4, 21, 11],⟨areaIndex (2,4,8),false,(71513/125000)⟩⟩, .regular ⟨.polynomial 19,[331, 329, 9],⟨areaIndex (0,3,4),true,(61453/200000)⟩⟩,
   .regular ⟨.polynomial 20,[332, 8, 303],⟨areaIndex (0,3,5),true,(373321/1000000)⟩⟩, .regular ⟨.polynomial 37,[330, 4, 300],⟨areaIndex (0,4,5),true,(36737/125000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 321, 312],⟨areaIndex (1,2,4),true,(31639/100000)⟩⟩, .regular ⟨.polynomial 1,[9, 305, 302],⟨areaIndex (3,4,5),true,(292397/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[315, 312, 314, 276, 5],⟨areaIndex (2,5,7),true,(35561/250000)⟩⟩, .regular ⟨.polynomial 27,[342, 309, 5, 317, 266],⟨areaIndex (0,3,9),true,(4373/25000)⟩⟩,
   .regular ⟨.polynomial 4,[321, 310, 318, 2, 267],⟨areaIndex (3,5,9),true,(43613/200000)⟩⟩, .regular ⟨.polynomial 30,[30, 306, 316, 3, 20],⟨areaIndex (3,4,8),true,(106403/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(106403/1000000)⟩, ⟨areaIndex (3,5,9),true,(43613/200000)⟩, ⟨areaIndex (0,3,9),true,(4373/25000)⟩,
   ⟨areaIndex (2,5,7),true,(35561/250000)⟩, ⟨areaIndex (3,4,5),true,(292397/1000000)⟩, ⟨areaIndex (1,2,4),true,(31639/100000)⟩,
   ⟨areaIndex (0,4,5),true,(36737/125000)⟩, ⟨areaIndex (0,3,5),true,(373321/1000000)⟩, ⟨areaIndex (0,3,4),true,(61453/200000)⟩,
   ⟨areaIndex (2,4,8),false,(71513/125000)⟩, ⟨areaIndex (2,3,8),false,(528181/1000000)⟩, ⟨areaIndex (0,5,8),true,(13487/125000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 38,[319, 312, 24, 4, 288],⟨areaIndex (2,3,4),true,(62257/500000)⟩⟩, .regular ⟨.polynomial 31,[8, 308, 7, 311, 290],⟨areaIndex (0,5,8),true,(21587/200000)⟩⟩,
   .regular ⟨.polynomial 32,[342, 40, 17, 14, 4, 318, 12],⟨areaIndex (0,7,9),true,(147351/1000000)⟩⟩, .regular ⟨.polynomial 33,[16, 321, 41, 21, 323, 309, 13],⟨areaIndex (4,7,9),true,(5511/50000)⟩⟩,
   .regular ⟨.polynomial 34,[341, 2, 311],⟨areaIndex (0,4,5),true,(58787/200000)⟩⟩, .regular ⟨.polynomial 15,[5, 315, 312],⟨areaIndex (3,4,5),true,(292403/1000000)⟩⟩,
   .support 36 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [44, 15] ⟨areaIndex (2,4,9),true,(135253/1000000)⟩, .regular ⟨.polynomial 16,[2],⟨areaIndex (0,2,5),true,(58787/200000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (2,3,5),false,(707597/1000000)⟩⟩, .regular ⟨.polynomial 18,[8],⟨areaIndex (2,4,5),false,(437743/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[307, 6, 7, 348, 362, 15, 342],⟨areaIndex (1,2,7),true,(130399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[276, 315, 8, 28, 19, 11, 323],⟨areaIndex (3,4,7),true,(121273/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(121273/1000000)⟩, ⟨areaIndex (1,2,7),true,(130399/1000000)⟩, ⟨areaIndex (2,4,5),false,(437743/500000)⟩,
   ⟨areaIndex (2,3,5),false,(707597/1000000)⟩, ⟨areaIndex (0,2,5),true,(58787/200000)⟩, ⟨areaIndex (2,4,9),true,(135253/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(292403/1000000)⟩, ⟨areaIndex (0,4,5),true,(58787/200000)⟩, ⟨areaIndex (4,7,9),true,(5511/50000)⟩,
   ⟨areaIndex (0,7,9),true,(147351/1000000)⟩, ⟨areaIndex (0,5,8),true,(21587/200000)⟩, ⟨areaIndex (2,3,4),true,(62257/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[22, 321, 328, 334, 4, 19, 10],⟨areaIndex (0,5,7),true,(187413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[3, 321, 16, 331, 333, 325, 14],⟨areaIndex (3,7,9),true,(21257/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[4, 321, 294, 331, 13, 8],⟨areaIndex (3,4,8),true,(106409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[5, 322, 295, 332, 335, 327, 16],⟨areaIndex (3,8,9),true,(26571/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[305, 323, 326, 1, 361, 360, 8],⟨areaIndex (0,2,8),true,(310713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[306, 324, 327, 2, 24, 12],⟨areaIndex (0,5,8),true,(107941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[307, 325, 328, 3, 287, 9],⟨areaIndex (2,3,8),false,(528163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[308, 326, 329, 4, 18, 9],⟨areaIndex (2,4,8),false,(572089/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[360, 358, 8],⟨areaIndex (0,3,4),true,(307273/1000000)⟩⟩, .regular ⟨.polynomial 20,[361, 8, 332],⟨areaIndex (0,3,5),true,(373413/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[359, 4, 329],⟨areaIndex (0,4,5),true,(293941/1000000)⟩⟩, .regular ⟨.polynomial 21,[12, 350, 341],⟨areaIndex (1,2,4),true,(316399/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(316399/1000000)⟩, ⟨areaIndex (0,4,5),true,(293941/1000000)⟩, ⟨areaIndex (0,3,5),true,(373413/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(307273/1000000)⟩, ⟨areaIndex (2,4,8),false,(572089/1000000)⟩, ⟨areaIndex (2,3,8),false,(528163/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(107941/1000000)⟩, ⟨areaIndex (0,2,8),true,(310713/1000000)⟩, ⟨areaIndex (3,8,9),true,(26571/200000)⟩,
   ⟨areaIndex (3,4,8),true,(106409/1000000)⟩, ⟨areaIndex (3,7,9),true,(21257/200000)⟩, ⟨areaIndex (0,5,7),true,(187413/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 1,[9, 334, 331],⟨areaIndex (3,4,5),true,(292409/1000000)⟩⟩, .regular ⟨.polynomial 27,[370, 337, 4, 345, 294],⟨areaIndex (0,3,9),true,(87461/500000)⟩⟩,
   .regular ⟨.polynomial 30,[25, 333, 343, 1, 16],⟨areaIndex (3,4,8),true,(106411/1000000)⟩⟩, .regular ⟨.polynomial 38,[346, 339, 20, 2, 315],⟨areaIndex (2,3,4),true,(124521/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 335, 5, 338, 317],⟨areaIndex (0,5,8),true,(107957/1000000)⟩⟩, .regular ⟨.polynomial 32,[369, 67, 15, 12, 3, 345, 10],⟨areaIndex (0,7,9),true,(921/6250)⟩⟩,
   .regular ⟨.polynomial 33,[14, 348, 68, 18, 350, 336, 11],⟨areaIndex (4,7,9),true,(110229/1000000)⟩⟩, .regular ⟨.polynomial 34,[368, 2, 338],⟨areaIndex (0,4,5),true,(293957/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[5, 342, 339],⟨areaIndex (3,4,5),true,(292411/1000000)⟩⟩, .support 36 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [71, 13] ⟨areaIndex (2,4,9),true,(67629/500000)⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (0,2,5),true,(293957/1000000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (2,3,5),false,(707589/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(707589/1000000)⟩, ⟨areaIndex (0,2,5),true,(293957/1000000)⟩, ⟨areaIndex (2,4,9),true,(67629/500000)⟩,
   ⟨areaIndex (3,4,5),true,(292411/1000000)⟩, ⟨areaIndex (0,4,5),true,(293957/1000000)⟩, ⟨areaIndex (4,7,9),true,(110229/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(921/6250)⟩, ⟨areaIndex (0,5,8),true,(107957/1000000)⟩, ⟨areaIndex (2,3,4),true,(124521/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(106411/1000000)⟩, ⟨areaIndex (0,3,9),true,(87461/500000)⟩, ⟨areaIndex (3,4,5),true,(292409/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 18,[8],⟨areaIndex (2,4,5),false,(875479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[334, 6, 7, 375, 389, 13, 369],⟨areaIndex (1,2,7),true,(130403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[19, 347, 354, 360, 3, 16, 9],⟨areaIndex (0,5,7),true,(3749/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[2, 346, 319, 356, 11, 6],⟨areaIndex (3,4,8),true,(106413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[329, 347, 350, 0, 18, 8],⟨areaIndex (0,5,8),true,(2699/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[330, 348, 351, 1, 310, 5],⟨areaIndex (2,3,8),false,(264079/500000)⟩⟩,
   .regular ⟨.polynomial 20,[382, 3, 353],⟨areaIndex (0,3,5),true,(7469/20000)⟩⟩, .regular ⟨.polynomial 37,[380, 2, 350],⟨areaIndex (0,4,5),true,(7349/25000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 371, 362],⟨areaIndex (1,2,4),true,(316403/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 355, 352],⟨areaIndex (3,4,5),true,(292413/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[369, 358, 366, 0, 315],⟨areaIndex (3,5,9),true,(21807/100000)⟩⟩, .regular ⟨.polynomial 30,[19, 354, 364, 1, 10],⟨areaIndex (3,4,8),true,(53207/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(53207/500000)⟩, ⟨areaIndex (3,5,9),true,(21807/100000)⟩, ⟨areaIndex (3,4,5),true,(292413/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(316403/1000000)⟩, ⟨areaIndex (0,4,5),true,(7349/25000)⟩, ⟨areaIndex (0,3,5),true,(7469/20000)⟩,
   ⟨areaIndex (2,3,8),false,(264079/500000)⟩, ⟨areaIndex (0,5,8),true,(2699/25000)⟩, ⟨areaIndex (3,4,8),true,(106413/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(3749/20000)⟩, ⟨areaIndex (1,2,7),true,(130403/1000000)⟩, ⟨areaIndex (2,4,5),false,(875479/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 38,[367, 360, 14, 2, 336],⟨areaIndex (2,3,4),true,(31131/250000)⟩⟩, .regular ⟨.polynomial 31,[6, 356, 5, 359, 338],⟨areaIndex (0,5,8),true,(53983/500000)⟩⟩,
   .regular ⟨.polynomial 34,[387, 0, 357],⟨areaIndex (0,4,5),true,(146983/500000)⟩⟩, .regular ⟨.polynomial 15,[3, 361, 358],⟨areaIndex (3,4,5),true,(146207/500000)⟩⟩,
   .regular ⟨.polynomial 16,[1],⟨areaIndex (0,2,5),true,(146983/500000)⟩⟩, .regular ⟨.polynomial 18,[4],⟨areaIndex (2,4,5),false,(218869/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[12, 363, 370, 376, 1, 11, 4],⟨areaIndex (0,5,7),true,(23433/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[1, 362, 335, 372, 6, 3],⟨areaIndex (3,4,8),true,(21283/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[345, 363, 366, 0, 13, 5],⟨areaIndex (0,5,8),true,(107967/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(107967/1000000)⟩, ⟨areaIndex (3,4,8),true,(21283/200000)⟩, ⟨areaIndex (0,5,7),true,(23433/125000)⟩,
   ⟨areaIndex (2,4,5),false,(218869/250000)⟩, ⟨areaIndex (0,2,5),true,(146983/500000)⟩, ⟨areaIndex (3,4,5),true,(146207/500000)⟩,
   ⟨areaIndex (0,4,5),true,(146983/500000)⟩, ⟨areaIndex (0,5,8),true,(53983/500000)⟩, ⟨areaIndex (2,3,4),true,(31131/250000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(7469/20000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(23433/125000)⟩,
   ⟨areaIndex (0,5,8),true,(107967/1000000)⟩, ⟨areaIndex (1,2,4),true,(316403/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(21807/100000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hsub : exported.all (state28.contains) = true := by decide +kernel
  intro e he
  exact hb29 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmppmmStage0
