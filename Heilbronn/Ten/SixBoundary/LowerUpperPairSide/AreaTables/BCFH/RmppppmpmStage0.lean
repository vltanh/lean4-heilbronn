module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmppppmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppppmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(588433/1000000)), ((21139/200000),(536261/1000000)), ((347/500),(881577/1000000)), ((597739/1000000),(907/1000)), ((347/500),(881577/1000000)), ((597739/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((127331/500000),(330141/500000)), ((212863/1000000),(25761/40000)), ((210423/1000000),(67121/125000)), ((16827/31250),(441997/500000)), ((418487/500000),(1)), ((119863/1000000),(565663/1000000))]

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) true,
   Bracket.fact (5,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(16964347499/31250000000)⟩, ⟨areaIndex (4,5,9),false,(205886372613/250000000000)⟩, ⟨areaIndex (3,5,9),false,(401149209/500000000)⟩,
   ⟨areaIndex (2,5,9),false,(349285061/500000000)⟩, ⟨areaIndex (2,5,8),false,(573322539487/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(467729/500000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,8),false,(171468758177/250000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,8),false,(738002909971/1000000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(184864082457/250000000000)⟩, ⟨areaIndex (0,1,3),false,(759268057987/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(32329266831/125000000000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(4880514803/20000000000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(37634347/250000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(157739/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,8,9) false false
      [((-1),[10, 13]), ((1),[5, 10]), ((1),[11, 12]), ((-1),[5, 12])] (16964347499/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (205886372613/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (401149209/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (349285061/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (573322539487/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (467729/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (171468758177/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (738002909971/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (184864082457/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (759268057987/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (32329266831/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (4880514803/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (37634347/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (157739/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (347/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (2,5,8) 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .fan (3,5,9) 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .fan (3,5,9) 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨5,0,1,4,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨9,4,5,7,8⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 0 2 4 5 7 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 0 2 4 5 8 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 0 4 2 3 5 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 0 4 2 5 7 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 0 4 3 5 8 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 1 4 2 3 5 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 1 7 2 4 5 8

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 1 7 2 4 5 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 1 7 3 4 5 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 1 7 3 5 8 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 4 3 5 8 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 2 7 1 4 5 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 3 5 0 2 4 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 4 7 2 3 5 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 5 7 1 2 3 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 5 9 0 3 4 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 5 9 1 3 4 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 7 8 1 2 3 9

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 7 8 2 4 5 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 7 8 3 4 5 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 7 9 0 2 4 5

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 7 9 0 3 5 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (1,2,7,8)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (3,5,7,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (4,5,7,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (5,7,8,9)

def clause48 : Clause := [(relation48.index facts false).getD []]

def terms49 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms52 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms53 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms54 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms55 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms56 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms57 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation58 : Relation := .fan (1,2,8) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (1,4,8) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (3,5,7) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (4,5,7) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (4,5,9) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨2,0,1,5,8⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨5,1,2,4,9⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨7,1,3,8,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨8,1,2,4,5⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨8,3,4,5,9⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨8,4,5,7,9⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 1 4 3 5 8 9

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 2 3 1 4 5 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 2 8 4 5 7 9

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 4 8 2 5 7 9

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 7 9 1 4 5 8

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .affine (2,3,5,8)

def clause78 : Clause := [(relation78.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   clause49_holds S hbox hs,
   clause50_holds S hbox hs,
   clause51_holds S hbox hs,
   clause52_holds S hs,
   clause53_holds S hs,
   clause54_holds S hs,
   clause55_holds S hs,
   clause56_holds S hs,
   clause57_holds S hs,
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 21],⟨areaIndex (3,7,8),false,(202449/1000000)⟩⟩, .regular ⟨.polynomial 0,[3, 30],⟨areaIndex (7,8,9),false,(202449/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[9, 51, 29],⟨areaIndex (1,5,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 2,[9, 42, 34],⟨areaIndex (2,3,8),false,(281729/500000)⟩⟩,
   .regular ⟨.polynomial 3,[9, 43, 31],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 4,[9, 43, 29],⟨areaIndex (2,5,7),false,(387323/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 38, 29],⟨areaIndex (3,7,9),false,(430299/1000000)⟩⟩, .regular ⟨.polynomial 6,[9, 38, 29],⟨areaIndex (3,8,9),false,(430299/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[73, 68, 72, 70, 27],⟨areaIndex (0,2,5),true,(30593/250000)⟩⟩, .regular ⟨.polynomial 8,[74, 60, 73, 65, 28],⟨areaIndex (1,2,5),true,(107121/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[75, 51, 72, 65, 21],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 10,[1, 54, 66, 56, 14],⟨areaIndex (1,2,3),true,(26663/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(26663/250000)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (1,2,5),true,(107121/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(30593/250000)⟩, ⟨areaIndex (3,8,9),false,(430299/1000000)⟩, ⟨areaIndex (3,7,9),false,(430299/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(387323/1000000)⟩, ⟨areaIndex (2,4,8),false,(509577/1000000)⟩, ⟨areaIndex (2,3,8),false,(281729/500000)⟩,
   ⟨areaIndex (1,5,8),false,(509577/1000000)⟩, ⟨areaIndex (7,8,9),false,(202449/1000000)⟩, ⟨areaIndex (3,7,8),false,(202449/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[57, 50, 56, 52, 16],⟨areaIndex (2,3,7),true,(154529/1000000)⟩⟩, .regular ⟨.polynomial 12,[75, 47, 71, 59, 8],⟨areaIndex (0,3,4),true,(14827/100000)⟩⟩,
   .regular ⟨.polynomial 13,[76, 40, 74, 55, 19],⟨areaIndex (0,4,9),true,(575767/1000000)⟩⟩, .regular ⟨.polynomial 14,[71, 41, 66, 56, 20],⟨areaIndex (1,4,9),true,(49347/250000)⟩⟩,
   .regular ⟨.polynomial 15,[65, 42, 0, 43, 23],⟨areaIndex (4,8,9),true,(120229/500000)⟩⟩, .regular ⟨.polynomial 16,[81, 43, 77, 65, 24],⟨areaIndex (0,5,9),true,(3761/25000)⟩⟩,
   .regular ⟨.polynomial 17,[71, 40, 66, 49, 20],⟨areaIndex (1,5,8),true,(2157/8000)⟩⟩, .regular ⟨.polynomial 18,[55, 41, 50, 45, 21],⟨areaIndex (4,5,8),true,(112787/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[72, 58, 67, 7, 19],⟨areaIndex (1,2,7),true,(28427/250000)⟩⟩, .regular ⟨.polynomial 20,[76, 51, 69, 64, 29],⟨areaIndex (2,5,9),true,(4957/40000)⟩⟩,
   .regular ⟨.polynomial 21,[65, 48, 0, 55, 24],⟨areaIndex (2,4,9),true,(94811/1000000)⟩⟩, .regular ⟨.polynomial 22,[49, 44, 6, 46, 23],⟨areaIndex (4,7,9),true,(80043/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(80043/500000)⟩, ⟨areaIndex (2,4,9),true,(94811/1000000)⟩, ⟨areaIndex (2,5,9),true,(4957/40000)⟩,
   ⟨areaIndex (1,2,7),true,(28427/250000)⟩, ⟨areaIndex (4,5,8),true,(112787/1000000)⟩, ⟨areaIndex (1,5,8),true,(2157/8000)⟩,
   ⟨areaIndex (0,5,9),true,(3761/25000)⟩, ⟨areaIndex (4,8,9),true,(120229/500000)⟩, ⟨areaIndex (1,4,9),true,(49347/250000)⟩,
   ⟨areaIndex (0,4,9),true,(575767/1000000)⟩, ⟨areaIndex (0,3,4),true,(14827/100000)⟩, ⟨areaIndex (2,3,7),true,(154529/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[52, 13, 47, 86, 0, 15, 25],⟨areaIndex (0,2,7),true,(33529/250000)⟩⟩, .regular ⟨.polynomial 24,[5, 14, 47, 87, 8, 16, 26],⟨areaIndex (0,2,8),true,(283761/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[71, 84, 57, 88, 65, 12, 22],⟨areaIndex (0,4,5),true,(302509/1000000)⟩⟩, .regular ⟨.polynomial 26,[50, 89, 64, 0, 5, 86, 41],⟨areaIndex (2,5,7),true,(118391/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[59, 13, 50, 14, 58, 86, 20],⟨areaIndex (0,4,5),true,(370569/1000000)⟩⟩, .regular ⟨.polynomial 28,[59, 85, 7, 83, 72, 80, 35],⟨areaIndex (1,4,9),true,(205961/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[72, 77, 10, 9, 69, 80, 25],⟨areaIndex (1,5,7),true,(25343/125000)⟩⟩, .regular ⟨.polynomial 30,[57, 10, 9, 81, 8, 0, 36],⟨areaIndex (1,7,9),true,(124391/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[68, 0, 62, 82, 65, 1, 33],⟨areaIndex (1,3,7),true,(115313/1000000)⟩⟩, .regular ⟨.polynomial 32,[64, 1, 55, 0, 63, 80, 25],⟨areaIndex (1,5,7),true,(50329/200000)⟩⟩,
   .regular ⟨.polynomial 33,[26, 39, 65, 11, 56, 80, 64],⟨areaIndex (2,4,8),false,(486289/1000000)⟩⟩, .regular ⟨.polynomial 34,[86, 73, 15, 14, 84, 7, 32],⟨areaIndex (2,4,7),true,(108323/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(108323/500000)⟩, ⟨areaIndex (2,4,8),false,(486289/1000000)⟩, ⟨areaIndex (1,5,7),true,(50329/200000)⟩,
   ⟨areaIndex (1,3,7),true,(115313/1000000)⟩, ⟨areaIndex (1,7,9),true,(124391/1000000)⟩, ⟨areaIndex (1,5,7),true,(25343/125000)⟩,
   ⟨areaIndex (1,4,9),true,(205961/1000000)⟩, ⟨areaIndex (0,4,5),true,(370569/1000000)⟩, ⟨areaIndex (2,5,7),true,(118391/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(302509/1000000)⟩, ⟨areaIndex (0,2,8),true,(283761/1000000)⟩, ⟨areaIndex (0,2,7),true,(33529/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[98, 67, 94, 81, 10, 72, 1],⟨areaIndex (0,3,5),true,(159857/500000)⟩⟩, .regular ⟨.polynomial 36,[67, 1, 15, 72, 80, 65, 43],⟨areaIndex (4,7,9),true,(200783/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[26, 61, 81, 4, 93, 70, 32],⟨areaIndex (1,3,9),true,(153021/1000000)⟩⟩, .regular ⟨.polynomial 38,[25, 61, 73, 21, 97, 69, 40],⟨areaIndex (0,3,8),true,(14559/100000)⟩⟩,
   .regular ⟨.polynomial 39,[94, 63, 75, 88, 90, 70, 41],⟨areaIndex (1,3,7),true,(122927/1000000)⟩⟩, .regular ⟨.polynomial 40,[84, 88, 2, 79, 96, 70, 39],⟨areaIndex (1,2,3),true,(155737/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[68, 80, 20, 67, 19, 66, 47],⟨areaIndex (7,8,9),true,(96287/1000000)⟩⟩, .regular ⟨.polynomial 42,[79, 0, 73, 68, 76, 67, 44],⟨areaIndex (3,7,8),true,(49873/500000)⟩⟩,
   .regular ⟨.polynomial 43,[106, 67, 15, 81, 35, 6, 49],⟨areaIndex (0,7,9),true,(5607/40000)⟩⟩, .regular ⟨.polynomial 44,[8, 2, 76, 0, 5, 68, 38],⟨areaIndex (0,5,8),true,(133303/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[25, 93, 84],⟨areaIndex (1,2,8),true,(74927/250000)⟩⟩, .regular ⟨.polynomial 46,[78, 3, 71],⟨areaIndex (3,5,7),true,(142873/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(142873/500000)⟩, ⟨areaIndex (1,2,8),true,(74927/250000)⟩, ⟨areaIndex (0,5,8),true,(133303/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(5607/40000)⟩, ⟨areaIndex (3,7,8),true,(49873/500000)⟩, ⟨areaIndex (7,8,9),true,(96287/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(155737/1000000)⟩, ⟨areaIndex (1,3,7),true,(122927/1000000)⟩, ⟨areaIndex (0,3,8),true,(14559/100000)⟩,
   ⟨areaIndex (1,3,9),true,(153021/1000000)⟩, ⟨areaIndex (4,7,9),true,(200783/1000000)⟩, ⟨areaIndex (0,3,5),true,(159857/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 47,[28, 73, 72],⟨areaIndex (4,5,7),true,(298787/1000000)⟩⟩, .regular ⟨.polynomial 48,[73, 72, 6],⟨areaIndex (5,8,9),true,(282287/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[76],⟨areaIndex (2,5,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 50,[84],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[88],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 52,[11],⟨areaIndex (1,2,5),true,(155737/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[25],⟨areaIndex (0,2,5),true,(370569/1000000)⟩⟩, .regular ⟨.polynomial 54,[91],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[76, 15, 117, 119, 114, 105, 90],⟨areaIndex (4,7,8),true,(57891/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[73, 95, 114, 32, 43, 103, 91],⟨areaIndex (3,4,7),true,(1612/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[73, 38, 12, 116, 72, 71],⟨areaIndex (0,8,9),false,(3761/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[74, 39, 13, 117, 120, 1, 11],⟨areaIndex (3,7,8),true,(117849/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(117849/1000000)⟩, ⟨areaIndex (0,8,9),false,(3761/5000)⟩, ⟨areaIndex (3,4,7),true,(1612/15625)⟩,
   ⟨areaIndex (4,7,8),true,(57891/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(370569/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(155737/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(153/500)⟩, ⟨areaIndex (5,8,9),true,(282287/1000000)⟩, ⟨areaIndex (4,5,7),true,(298787/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[1, 17, 15, 117, 125, 13, 115],⟨areaIndex (1,2,7),true,(411/3125)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[71, 99, 108, 0, 115, 107, 95],⟨areaIndex (3,4,7),true,(13031/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[71, 14, 28, 21, 117, 105, 40],⟨areaIndex (2,7,9),true,(96839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[70, 43, 44, 112, 128, 81, 80],⟨areaIndex (0,2,8),false,(723451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[71, 44, 45, 113, 10, 69],⟨areaIndex (2,5,8),false,(234933/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[72, 45, 46, 114, 120, 42, 43],⟨areaIndex (2,8,9),true,(5167/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[73, 46, 47, 115, 27, 99, 96],⟨areaIndex (3,8,9),true,(145441/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[74, 47, 48, 116, 37, 93],⟨areaIndex (4,8,9),true,(122993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[3, 92, 106, 40, 111, 98, 1],⟨areaIndex (3,7,9),true,(52363/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[4, 93, 107, 41, 46, 95, 1],⟨areaIndex (4,7,9),true,(125749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[17, 20, 3, 101, 116, 75, 47],⟨areaIndex (2,4,8),false,(407593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[18, 21, 4, 102, 18],⟨areaIndex (3,8,9),false,(8237/20000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(8237/20000)⟩, ⟨areaIndex (2,4,8),false,(407593/1000000)⟩, ⟨areaIndex (4,7,9),true,(125749/500000)⟩,
   ⟨areaIndex (3,7,9),true,(52363/200000)⟩, ⟨areaIndex (4,8,9),true,(122993/500000)⟩, ⟨areaIndex (3,8,9),true,(145441/500000)⟩,
   ⟨areaIndex (2,8,9),true,(5167/50000)⟩, ⟨areaIndex (2,5,8),false,(234933/500000)⟩, ⟨areaIndex (0,2,8),false,(723451/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(96839/1000000)⟩, ⟨areaIndex (3,4,7),true,(13031/125000)⟩, ⟨areaIndex (1,2,7),true,(411/3125)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[19, 22, 5, 103, 108, 98],⟨areaIndex (4,5,8),true,(28837/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[20, 23, 6, 104, 106, 21],⟨areaIndex (4,8,9),false,(189249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,5,9, true⟩,[21, 24, 7, 105, 21],⟨areaIndex (5,8,9),false,(80651/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,2,5, true⟩,[23, 98, 5, 26, 117, 53],⟨areaIndex (2,5,7),true,(32259/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[24, 99, 6, 27, 24],⟨areaIndex (4,5,7),false,(442639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[2, 34, 100, 101, 23, 30, 132],⟨areaIndex (1,2,7),true,(155651/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[116, 18],⟨areaIndex (2,3,5),true,(717699/1000000)⟩⟩, .regular ⟨.polynomial 56,[117, 22],⟨areaIndex (2,4,5),true,(44727/62500)⟩⟩,
   .regular ⟨.polynomial 0,[20, 37],⟨areaIndex (3,5,9),true,(360493/500000)⟩⟩, .regular ⟨.polynomial 0,[28, 38],⟨areaIndex (3,7,8),false,(23/125)⟩⟩,
   .regular ⟨.polynomial 0,[29, 22],⟨areaIndex (7,8,9),false,(81219/500000)⟩⟩, .regular ⟨.polynomial 57,[26, 40],⟨areaIndex (4,5,9),true,(718919/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(718919/1000000)⟩, ⟨areaIndex (7,8,9),false,(81219/500000)⟩, ⟨areaIndex (3,7,8),false,(23/125)⟩,
   ⟨areaIndex (3,5,9),true,(360493/500000)⟩, ⟨areaIndex (2,4,5),true,(44727/62500)⟩, ⟨areaIndex (2,3,5),true,(717699/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(155651/1000000)⟩, ⟨areaIndex (4,5,7),false,(442639/1000000)⟩, ⟨areaIndex (2,5,7),true,(32259/250000)⟩,
   ⟨areaIndex (5,8,9),false,(80651/200000)⟩, ⟨areaIndex (4,8,9),false,(189249/500000)⟩, ⟨areaIndex (4,5,8),true,(28837/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 58,[6, 131, 122],⟨areaIndex (1,2,8),true,(341651/1000000)⟩⟩, .regular ⟨.polynomial 59,[135, 132, 28],⟨areaIndex (1,4,8),true,(150891/500000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 124, 110],⟨areaIndex (2,5,8),true,(78759/250000)⟩⟩, .regular ⟨.polynomial 60,[118, 27, 111],⟨areaIndex (3,5,7),true,(303849/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[15, 31, 112],⟨areaIndex (4,5,7),true,(32413/100000)⟩⟩, .regular ⟨.polynomial 62,[37, 0, 112],⟨areaIndex (4,7,9),false,(370007/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[155, 3, 35, 5, 26],⟨areaIndex (1,2,5),true,(215499/1000000)⟩⟩, .regular ⟨.polynomial 10,[0, 134, 146, 12, 40],⟨areaIndex (1,2,3),true,(283619/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 135, 147, 13, 104],⟨areaIndex (2,5,9),true,(125053/1000000)⟩⟩, .regular ⟨.polynomial 64,[2, 70, 148, 13, 42],⟨areaIndex (1,2,4),true,(142133/500000)⟩⟩,
   .regular ⟨.polynomial 65,[0, 128, 8, 140, 23],⟨areaIndex (1,3,4),true,(152541/1000000)⟩⟩, .regular ⟨.polynomial 66,[1, 22, 9, 15, 102],⟨areaIndex (2,4,8),true,(282169/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(282169/1000000)⟩, ⟨areaIndex (1,3,4),true,(152541/1000000)⟩, ⟨areaIndex (1,2,4),true,(142133/500000)⟩,
   ⟨areaIndex (2,5,9),true,(125053/1000000)⟩, ⟨areaIndex (1,2,3),true,(283619/1000000)⟩, ⟨areaIndex (1,2,5),true,(215499/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(370007/1000000)⟩, ⟨areaIndex (4,5,7),true,(32413/100000)⟩, ⟨areaIndex (3,5,7),true,(303849/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(78759/250000)⟩, ⟨areaIndex (1,4,8),true,(150891/500000)⟩, ⟨areaIndex (1,2,8),true,(341651/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 14,[2, 12, 147, 73, 101],⟨areaIndex (1,4,9),true,(153227/500000)⟩⟩, .regular ⟨.polynomial 15,[11, 13, 0, 24, 104],⟨areaIndex (4,8,9),true,(143099/500000)⟩⟩,
   .regular ⟨.polynomial 67,[7, 14, 149, 5, 103],⟨areaIndex (1,5,9),true,(137091/500000)⟩⟩, .regular ⟨.polynomial 18,[135, 49, 130, 15, 46],⟨areaIndex (4,5,8),true,(29573/250000)⟩⟩,
   .regular ⟨.polynomial 68,[150, 12, 66, 38, 23],⟨areaIndex (1,3,7),true,(24621/200000)⟩⟩, .regular ⟨.polynomial 69,[0, 58, 148, 32, 19],⟨areaIndex (1,7,9),true,(196751/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[17, 2, 16, 15, 31],⟨areaIndex (1,5,8),true,(332407/1000000)⟩⟩, .regular ⟨.polynomial 71,[137, 53, 134, 5, 31],⟨areaIndex (4,5,8),true,(128369/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[0, 61, 47, 54, 30],⟨areaIndex (5,7,8),true,(119007/1000000)⟩⟩, .regular ⟨.polynomial 20,[160, 24, 6, 148, 54],⟨areaIndex (1,3,9),true,(302453/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[161, 25, 7, 149, 114],⟨areaIndex (2,5,9),true,(5259/40000)⟩⟩, .regular ⟨.polynomial 21,[150, 23, 0, 140, 54],⟨areaIndex (2,4,9),true,(100473/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(100473/1000000)⟩, ⟨areaIndex (2,5,9),true,(5259/40000)⟩, ⟨areaIndex (1,3,9),true,(302453/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(119007/1000000)⟩, ⟨areaIndex (4,5,8),true,(128369/1000000)⟩, ⟨areaIndex (1,5,8),true,(332407/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(196751/1000000)⟩, ⟨areaIndex (1,3,7),true,(24621/200000)⟩, ⟨areaIndex (4,5,8),true,(29573/250000)⟩,
   ⟨areaIndex (1,5,9),true,(137091/500000)⟩, ⟨areaIndex (4,8,9),true,(143099/500000)⟩, ⟨areaIndex (1,4,9),true,(153227/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 28,[27, 14, 1, 13, 151, 159, 52],⟨areaIndex (1,4,9),true,(159619/500000)⟩⟩, .regular ⟨.polynomial 73,[140, 0, 59, 14, 28, 23, 37],⟨areaIndex (1,4,5),true,(704941/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[6, 18, 7, 156, 24, 31, 117],⟨areaIndex (2,3,8),true,(165817/500000)⟩⟩, .regular ⟨.polynomial 75,[22, 45, 134, 15, 27, 149, 21],⟨areaIndex (2,5,8),true,(171073/500000)⟩⟩,
   .regular ⟨.polynomial 76,[135, 16, 49, 8, 5, 55, 38],⟨areaIndex (2,5,7),true,(17799/125000)⟩⟩, .regular ⟨.polynomial 40,[156, 160, 7, 151, 168, 53, 30],⟨areaIndex (1,2,3),true,(146939/500000)⟩⟩,
   .regular ⟨.polynomial 41,[30, 152, 7, 57, 6, 9, 119],⟨areaIndex (7,8,9),true,(106671/1000000)⟩⟩, .regular ⟨.polynomial 42,[151, 0, 34, 58, 148, 10, 63],⟨areaIndex (3,7,8),true,(26543/200000)⟩⟩,
   .regular ⟨.polynomial 77,[6, 1, 12, 14, 30, 139, 26],⟨areaIndex (1,5,8),true,(173671/500000)⟩⟩, .regular ⟨.polynomial 78,[6, 5, 148],⟨areaIndex (2,3,5),true,(38339/50000)⟩⟩,
   .regular ⟨.polynomial 46,[149, 2, 13],⟨areaIndex (3,5,7),true,(172361/500000)⟩⟩, .regular ⟨.polynomial 52,[5],⟨areaIndex (1,2,5),true,(146939/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(146939/500000)⟩, ⟨areaIndex (3,5,7),true,(172361/500000)⟩, ⟨areaIndex (2,3,5),true,(38339/50000)⟩,
   ⟨areaIndex (1,5,8),true,(173671/500000)⟩, ⟨areaIndex (3,7,8),true,(26543/200000)⟩, ⟨areaIndex (7,8,9),true,(106671/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(146939/500000)⟩, ⟨areaIndex (2,5,7),true,(17799/125000)⟩, ⟨areaIndex (2,5,8),true,(171073/500000)⟩,
   ⟨areaIndex (2,3,8),true,(165817/500000)⟩, ⟨areaIndex (1,4,5),true,(704941/1000000)⟩, ⟨areaIndex (1,4,9),true,(159619/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[127, 16, 3, 34, 6, 166, 2],⟨areaIndex (2,3,8),true,(365917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[128, 17, 4, 35, 1, 126],⟨areaIndex (2,5,8),false,(204317/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[129, 18, 5, 36, 177, 14, 15],⟨areaIndex (2,8,9),true,(21823/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[130, 19, 6, 37, 17, 156, 42],⟨areaIndex (3,8,9),true,(338471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[2, 19, 162, 11, 167, 43, 0],⟨areaIndex (3,7,9),true,(160729/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,8, true⟩,[72, 148, 0, 6, 4, 3, 2],⟨areaIndex (2,7,8),false,(11297/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(11297/125000)⟩, ⟨areaIndex (3,7,9),true,(160729/500000)⟩, ⟨areaIndex (3,8,9),true,(338471/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(21823/200000)⟩, ⟨areaIndex (2,5,8),false,(204317/500000)⟩, ⟨areaIndex (2,3,8),true,(365917/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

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
  exact false_of_endpoints (l := 164) (u := 0)
    (index := areaIndex (2,7,8)) (low := (93/1000))
    (high := (11297/125000)) hb11
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppppmpmStage0
