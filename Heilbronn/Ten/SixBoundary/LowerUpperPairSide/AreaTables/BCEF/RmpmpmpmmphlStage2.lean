module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpmpmpmmpHL-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphlStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((1879/15625),(587899/1000000)), ((27057/250000),(78551/200000)), ((147441/250000),(881577/1000000)), ((607783/1000000),(907/1000)), ((27057/250000),(78551/200000)), ((607783/1000000),(97951/100000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((84083/200000),(684353/1000000)), ((26657/125000),(481677/1000000)), ((150123/250000),(907/1000)), ((126503/250000),(842969/1000000)), ((746691/1000000),(1)), ((1879/15625),(127553/250000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(80511143559/100000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,4,5),false,(292239649187/500000000000)⟩,
   ⟨areaIndex (2,3,8),false,(354771012887/1000000000000)⟩, ⟨areaIndex (2,3,4),false,(26468411/31250000)⟩, ⟨areaIndex (1,5,9),false,(116089852007/125000000000)⟩,
   ⟨areaIndex (1,3,9),false,(21924883449/31250000000)⟩, ⟨areaIndex (1,3,5),false,(24291559693/25000000000)⟩, ⟨areaIndex (1,2,4),false,(773349/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(13746/15625)⟩, ⟨areaIndex (0,4,5),false,(33747630477/100000000000)⟩,
   ⟨areaIndex (0,3,9),false,(98343/125000)⟩, ⟨areaIndex (0,3,5),false,(429627/500000)⟩, ⟨areaIndex (0,2,4),false,(12856144087/15625000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(207760350813/500000000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(207737/1000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(607783/1000000)⟩, ⟨areaIndex (1,3,4),true,(121449/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(73641667921/500000000000)⟩, ⟨areaIndex (0,4,7),true,(184749636531/1000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(280838950509/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(27057/250000)⟩, ⟨areaIndex (0,1,3),true,(43255018039/250000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (80511143559/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (292239649187/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (354771012887/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (26468411/31250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (116089852007/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (21924883449/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (24291559693/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (773349/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (13746/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (33747630477/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (98343/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (429627/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (12856144087/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (207760350813/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,8) false true
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (207737/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (607783/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (121449/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (73641667921/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (184749636531/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (280838950509/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (27057/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (43255018039/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,4,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 0 9 1 3 4 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 3 0 5 7 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 3 2 4 5 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 3 2 5 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 4 0 1 3 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 3 9 2 4 5 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 4 8 2 3 5 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 8 9 2 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,3,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,5,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,2,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,2,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,3,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,4,5,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,5,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,5,8,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def terms23 : SignedPoly := [((13746/15625),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (1,3,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (3,4,7) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 1 3 2 4 7 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 4 0 3 5 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 2 5 1 3 4 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,3,4,7)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (1,2,4) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,2,4,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def terms41 : SignedPoly := [((1),[(4,5,7),(4,5,8)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(5,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 8) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation42 : Relation := .fan (1,2,3) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (3,5,7) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   clause23_holds S hbox hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[53, 49, 33],⟨areaIndex (0,2,4),true,(370749/1000000)⟩⟩, .regular ⟨.polynomial 1,[52, 49, 25],⟨areaIndex (0,3,4),true,(333283/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[15, 53, 24],⟨areaIndex (0,5,8),false,(336627/500000)⟩⟩, .regular ⟨.polynomial 3,[52, 49, 20],⟨areaIndex (0,4,9),true,(370749/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 36, 40, 37, 6],⟨areaIndex (2,3,7),true,(88271/500000)⟩⟩, .regular ⟨.polynomial 5,[57, 27, 56, 36, 8],⟨areaIndex (0,5,8),true,(36689/250000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 52, 31, 60, 47, 2, 18],⟨areaIndex (1,4,7),true,(148587/1000000)⟩⟩, .regular ⟨.polynomial 7,[22, 65, 53, 49, 54, 48, 13],⟨areaIndex (0,5,7),true,(70241/500000)⟩⟩,
   .regular ⟨.polynomial 8,[42, 49, 40, 51, 41, 50, 17],⟨areaIndex (4,5,7),true,(12513/62500)⟩⟩, .regular ⟨.polynomial 9,[41, 49, 38, 51, 40, 50, 18],⟨areaIndex (5,7,8),true,(4103/31250)⟩⟩,
   .regular ⟨.polynomial 10,[68, 43, 51, 9, 65, 47, 18],⟨areaIndex (0,3,7),true,(721/6250)⟩⟩, .regular ⟨.polynomial 11,[2, 46, 43, 34, 44, 32, 13],⟨areaIndex (3,7,9),true,(120643/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(120643/1000000)⟩, ⟨areaIndex (0,3,7),true,(721/6250)⟩, ⟨areaIndex (5,7,8),true,(4103/31250)⟩,
   ⟨areaIndex (4,5,7),true,(12513/62500)⟩, ⟨areaIndex (0,5,7),true,(70241/500000)⟩, ⟨areaIndex (1,4,7),true,(148587/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(36689/250000)⟩, ⟨areaIndex (2,3,7),true,(88271/500000)⟩, ⟨areaIndex (0,4,9),true,(370749/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(336627/500000)⟩, ⟨areaIndex (0,3,4),true,(333283/1000000)⟩, ⟨areaIndex (0,2,4),true,(370749/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[48, 28, 42, 36, 47, 30, 12],⟨areaIndex (2,4,8),true,(24627/200000)⟩⟩, .regular ⟨.polynomial 13,[39, 40, 47, 32, 49, 29, 17],⟨areaIndex (5,8,9),true,(117047/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[65, 8, 36],⟨areaIndex (0,3,5),true,(83189/250000)⟩⟩, .regular ⟨.polynomial 15,[4, 61, 3],⟨areaIndex (0,3,9),true,(329003/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 62, 31],⟨areaIndex (0,5,9),true,(163241/500000)⟩⟩, .regular ⟨.polynomial 17,[62, 58, 12],⟨areaIndex (1,2,3),true,(181271/500000)⟩⟩,
   .regular ⟨.polynomial 18,[63, 11, 51],⟨areaIndex (1,2,4),true,(334587/1000000)⟩⟩, .regular ⟨.polynomial 19,[60, 57, 7],⟨areaIndex (1,3,9),true,(306643/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[53, 52, 11],⟨areaIndex (2,4,5),true,(12069/31250)⟩⟩, .regular ⟨.polynomial 21,[43, 41, 11],⟨areaIndex (3,5,7),true,(19831/62500)⟩⟩,
   .regular ⟨.polynomial 22,[44, 41, 8],⟨areaIndex (3,5,9),true,(303047/1000000)⟩⟩, .regular ⟨.polynomial 23,[49],⟨areaIndex (3,5,9),false,(98343/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(98343/125000)⟩, ⟨areaIndex (3,5,9),true,(303047/1000000)⟩, ⟨areaIndex (3,5,7),true,(19831/62500)⟩,
   ⟨areaIndex (2,4,5),true,(12069/31250)⟩, ⟨areaIndex (1,3,9),true,(306643/1000000)⟩, ⟨areaIndex (1,2,4),true,(334587/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(181271/500000)⟩, ⟨areaIndex (0,5,9),true,(163241/500000)⟩, ⟨areaIndex (0,3,9),true,(329003/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(83189/250000)⟩, ⟨areaIndex (5,8,9),true,(117047/1000000)⟩, ⟨areaIndex (2,4,8),true,(24627/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[6],⟨areaIndex (1,2,5),true,(181271/500000)⟩⟩, .regular ⟨.polynomial 25,[51],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 25,[62],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 26,[6],⟨areaIndex (2,3,4),false,(19181/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[42, 61, 77, 81, 12, 63, 51],⟨areaIndex (3,7,9),true,(70349/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[41, 0, 75, 18, 88, 11, 73],⟨areaIndex (1,2,7),true,(62431/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,4, true⟩,[39, 25, 71, 0, 11, 73],⟨areaIndex (1,4,7),true,(154089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, true⟩,[40, 26, 72, 1, 6, 73],⟨areaIndex (1,5,7),true,(39483/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[40, 65, 1, 2, 12, 67, 55],⟨areaIndex (3,7,9),true,(74361/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[39, 0, 71, 74, 89, 18, 16],⟨areaIndex (0,5,7),true,(155729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[39, 49, 72, 2, 73, 52, 50],⟨areaIndex (4,7,8),true,(104489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[37, 26, 67, 68, 7, 8],⟨areaIndex (3,4,7),false,(233577/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(233577/500000)⟩, ⟨areaIndex (4,7,8),true,(104489/1000000)⟩, ⟨areaIndex (0,5,7),true,(155729/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(74361/500000)⟩, ⟨areaIndex (1,5,7),true,(39483/250000)⟩, ⟨areaIndex (1,4,7),true,(154089/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(62431/500000)⟩, ⟨areaIndex (3,7,9),true,(70349/500000)⟩, ⟨areaIndex (2,3,4),false,(19181/31250)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(181271/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[38, 27, 68, 69, 10, 62],⟨areaIndex (3,5,7),false,(301783/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[39, 28, 69, 70, 72, 60, 14],⟨areaIndex (3,7,9),true,(156017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 3, 58, 62, 23, 88, 4],⟨areaIndex (0,5,8),true,(79557/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[40, 55, 58, 63, 34, 72, 67],⟨areaIndex (2,7,8),true,(20839/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[41, 56, 59, 64, 18, 31, 55],⟨areaIndex (5,7,8),true,(137423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 0, 61, 63, 76, 71, 69],⟨areaIndex (2,8,9),true,(121659/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 62],⟨areaIndex (2,3,5),true,(140809/200000)⟩⟩, .regular ⟨.polynomial 2,[94, 4, 65],⟨areaIndex (0,3,5),true,(172557/500000)⟩⟩,
   .regular ⟨.polynomial 28,[85, 82, 6],⟨areaIndex (1,3,9),true,(342017/1000000)⟩⟩, .regular ⟨.polynomial 29,[69, 65, 10],⟨areaIndex (3,4,7),true,(290489/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[83, 78, 3, 79, 48],⟨areaIndex (2,3,7),true,(8907/50000)⟩⟩, .regular ⟨.polynomial 30,[84, 77, 82, 26, 21],⟨areaIndex (2,4,9),true,(167417/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(167417/1000000)⟩, ⟨areaIndex (2,3,7),true,(8907/50000)⟩, ⟨areaIndex (3,4,7),true,(290489/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(342017/1000000)⟩, ⟨areaIndex (0,3,5),true,(172557/500000)⟩, ⟨areaIndex (2,3,5),true,(140809/200000)⟩,
   ⟨areaIndex (2,8,9),true,(121659/1000000)⟩, ⟨areaIndex (5,7,8),true,(137423/1000000)⟩, ⟨areaIndex (2,7,8),true,(20839/200000)⟩,
   ⟨areaIndex (0,5,8),true,(79557/500000)⟩, ⟨areaIndex (3,7,9),true,(156017/1000000)⟩, ⟨areaIndex (3,5,7),false,(301783/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[20, 24, 83, 74, 5],⟨areaIndex (3,4,9),false,(134721/200000)⟩⟩, .regular ⟨.polynomial 8,[28, 90, 81, 92, 82, 91, 58],⟨areaIndex (4,5,7),true,(107287/500000)⟩⟩,
   .regular ⟨.polynomial 32,[83, 5, 78, 93, 2, 91, 59],⟨areaIndex (4,7,9),true,(149641/1000000)⟩⟩, .regular ⟨.polynomial 33,[7, 38, 73, 50, 102, 30, 23],⟨areaIndex (0,5,8),true,(91963/500000)⟩⟩,
   .regular ⟨.polynomial 34,[95, 84, 6, 27, 93, 31, 26],⟨areaIndex (1,4,7),true,(217977/1000000)⟩⟩, .regular ⟨.polynomial 12,[10, 69, 83, 77, 88, 71, 29],⟨areaIndex (2,4,8),true,(127197/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[105, 2, 76],⟨areaIndex (0,3,5),true,(184963/500000)⟩⟩, .regular ⟨.polynomial 17,[25, 96, 8],⟨areaIndex (1,2,3),true,(198001/500000)⟩⟩,
   .regular ⟨.polynomial 18,[26, 3, 89],⟨areaIndex (1,2,4),true,(435839/1000000)⟩⟩, .regular ⟨.polynomial 35,[100, 98, 21],⟨areaIndex (1,4,7),true,(233091/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[91, 90, 8],⟨areaIndex (2,4,5),true,(200287/500000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (1,2,5),true,(198001/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(198001/500000)⟩, ⟨areaIndex (2,4,5),true,(200287/500000)⟩, ⟨areaIndex (1,4,7),true,(233091/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(435839/1000000)⟩, ⟨areaIndex (1,2,3),true,(198001/500000)⟩, ⟨areaIndex (0,3,5),true,(184963/500000)⟩,
   ⟨areaIndex (2,4,8),true,(127197/1000000)⟩, ⟨areaIndex (1,4,7),true,(217977/1000000)⟩, ⟨areaIndex (0,5,8),true,(91963/500000)⟩,
   ⟨areaIndex (4,7,9),true,(149641/1000000)⟩, ⟨areaIndex (4,5,7),true,(107287/500000)⟩, ⟨areaIndex (3,4,9),false,(134721/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 25,[17],⟨areaIndex (3,4,5),false,(59191/200000)⟩⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (2,3,4),false,(299713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[72, 11, 108, 111, 121, 5, 106],⟨areaIndex (1,2,7),true,(64621/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[72, 16, 104, 0, 120, 62, 61],⟨areaIndex (0,4,7),true,(92659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[66, 14, 96, 97, 7, 4],⟨areaIndex (1,2,7),true,(132359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[67, 15, 97, 98, 3, 4],⟨areaIndex (3,4,7),false,(455761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[17, 82, 85, 90, 19, 99, 94],⟨areaIndex (2,7,8),true,(52377/500000)⟩⟩, .regular ⟨.polynomial 27,[0, 87],⟨areaIndex (2,3,5),true,(176151/250000)⟩⟩,
   .regular ⟨.polynomial 0,[121, 4, 101],⟨areaIndex (0,2,4),true,(185659/500000)⟩⟩, .regular ⟨.polynomial 36,[4, 11, 102],⟨areaIndex (1,2,4),true,(9169/20000)⟩⟩,
   .regular ⟨.polynomial 37,[0, 102, 10, 103, 72],⟨areaIndex (1,2,7),true,(33989/250000)⟩⟩, .regular ⟨.polynomial 4,[108, 103, 3, 104, 73],⟨areaIndex (2,3,7),true,(178229/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(178229/1000000)⟩, ⟨areaIndex (1,2,7),true,(33989/250000)⟩, ⟨areaIndex (1,2,4),true,(9169/20000)⟩,
   ⟨areaIndex (0,2,4),true,(185659/500000)⟩, ⟨areaIndex (2,3,5),true,(176151/250000)⟩, ⟨areaIndex (2,7,8),true,(52377/500000)⟩,
   ⟨areaIndex (3,4,7),false,(455761/1000000)⟩, ⟨areaIndex (1,2,7),true,(132359/1000000)⟩, ⟨areaIndex (0,4,7),true,(92659/500000)⟩,
   ⟨areaIndex (1,2,7),true,(64621/500000)⟩, ⟨areaIndex (2,3,4),false,(299713/500000)⟩, ⟨areaIndex (3,4,5),false,(59191/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 31,[10, 48, 107, 98, 4],⟨areaIndex (3,4,9),false,(65703/100000)⟩⟩, .regular ⟨.polynomial 38,[129, 5, 18, 13, 80],⟨areaIndex (0,2,5),true,(109101/500000)⟩⟩,
   .regular ⟨.polynomial 8,[15, 115, 106, 117, 107, 116, 83],⟨areaIndex (4,5,7),true,(216499/1000000)⟩⟩, .regular ⟨.polynomial 33,[20, 21, 97, 6, 126, 16, 13],⟨areaIndex (0,5,8),true,(39651/200000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 92, 106, 100, 111, 94, 52],⟨areaIndex (2,4,8),true,(127263/1000000)⟩⟩, .regular ⟨.polynomial 14,[128, 1, 99],⟨areaIndex (0,3,5),true,(76851/200000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 119, 6],⟨areaIndex (1,2,3),true,(81437/200000)⟩⟩, .regular ⟨.polynomial 18,[8, 21, 112],⟨areaIndex (1,2,4),true,(462047/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[123, 121, 14],⟨areaIndex (1,4,7),true,(61121/250000)⟩⟩, .regular ⟨.polynomial 20,[114, 113, 6],⟨areaIndex (2,4,5),true,(402499/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (1,2,5),true,(81437/200000)⟩⟩, .regular ⟨.polynomial 25,[15],⟨areaIndex (3,4,5),false,(73849/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(73849/250000)⟩, ⟨areaIndex (1,2,5),true,(81437/200000)⟩, ⟨areaIndex (2,4,5),true,(402499/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(61121/250000)⟩, ⟨areaIndex (1,2,4),true,(462047/1000000)⟩, ⟨areaIndex (1,2,3),true,(81437/200000)⟩,
   ⟨areaIndex (0,3,5),true,(76851/200000)⟩, ⟨areaIndex (2,4,8),true,(127263/1000000)⟩, ⟨areaIndex (0,5,8),true,(39651/200000)⟩,
   ⟨areaIndex (4,5,7),true,(216499/1000000)⟩, ⟨areaIndex (0,2,5),true,(109101/500000)⟩, ⟨areaIndex (3,4,9),false,(65703/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 26,[2],⟨areaIndex (2,3,4),false,(597501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[94, 13, 126, 14, 142, 16, 83],⟨areaIndex (0,4,7),true,(46893/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[88, 11, 118, 119, 17, 12],⟨areaIndex (0,2,7),true,(46901/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[89, 12, 119, 120, 7, 4],⟨areaIndex (1,2,7),true,(34577/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[90, 13, 120, 121, 3, 4],⟨areaIndex (3,4,7),false,(11359/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[16, 105, 108, 113, 17, 122, 117],⟨areaIndex (2,7,8),true,(105063/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 110],⟨areaIndex (2,3,5),true,(704913/1000000)⟩⟩, .regular ⟨.polynomial 0,[4, 5, 124],⟨areaIndex (0,2,4),true,(187187/500000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 11, 125],⟨areaIndex (1,2,4),true,(29737/62500)⟩⟩, .regular ⟨.polynomial 39,[1, 125, 19, 126, 95],⟨areaIndex (0,2,7),true,(5893/62500)⟩⟩,
   .regular ⟨.polynomial 37,[1, 126, 11, 127, 96],⟨areaIndex (1,2,7),true,(28099/200000)⟩⟩, .regular ⟨.polynomial 4,[132, 127, 4, 128, 97],⟨areaIndex (2,3,7),true,(89139/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(89139/500000)⟩, ⟨areaIndex (1,2,7),true,(28099/200000)⟩, ⟨areaIndex (0,2,7),true,(5893/62500)⟩,
   ⟨areaIndex (1,2,4),true,(29737/62500)⟩, ⟨areaIndex (0,2,4),true,(187187/500000)⟩, ⟨areaIndex (2,3,5),true,(704913/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(105063/1000000)⟩, ⟨areaIndex (3,4,7),false,(11359/25000)⟩, ⟨areaIndex (1,2,7),true,(34577/250000)⟩,
   ⟨areaIndex (0,2,7),true,(46901/500000)⟩, ⟨areaIndex (0,4,7),true,(46893/250000)⟩, ⟨areaIndex (2,3,4),false,(597501/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 31,[11, 72, 131, 122, 5],⟨areaIndex (3,4,9),false,(327297/500000)⟩⟩, .regular ⟨.polynomial 38,[153, 6, 19, 14, 104],⟨areaIndex (0,2,5),true,(114247/500000)⟩⟩,
   .regular ⟨.polynomial 8,[16, 139, 130, 141, 131, 140, 107],⟨areaIndex (4,5,7),true,(216757/1000000)⟩⟩, .regular ⟨.polynomial 33,[21, 22, 121, 7, 150, 17, 14],⟨areaIndex (0,5,8),true,(101381/500000)⟩⟩,
   .regular ⟨.polynomial 12,[9, 116, 130, 124, 135, 118, 76],⟨areaIndex (2,4,8),true,(1273/10000)⟩⟩, .regular ⟨.polynomial 40,[7, 15, 134],⟨areaIndex (0,2,4),true,(18743/50000)⟩⟩,
   .regular ⟨.polynomial 14,[153, 2, 124],⟨areaIndex (0,3,5),true,(194381/500000)⟩⟩, .regular ⟨.polynomial 17,[8, 144, 7],⟨areaIndex (1,2,3),true,(411773/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 23, 137],⟨areaIndex (1,2,4),true,(477979/1000000)⟩⟩, .regular ⟨.polynomial 35,[148, 146, 16],⟨areaIndex (1,4,7),true,(49177/200000)⟩⟩,
   .regular ⟨.polynomial 20,[139, 138, 7],⟨areaIndex (2,4,5),true,(402757/1000000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (1,2,5),true,(411773/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(411773/1000000)⟩, ⟨areaIndex (2,4,5),true,(402757/1000000)⟩, ⟨areaIndex (1,4,7),true,(49177/200000)⟩,
   ⟨areaIndex (1,2,4),true,(477979/1000000)⟩, ⟨areaIndex (1,2,3),true,(411773/1000000)⟩, ⟨areaIndex (0,3,5),true,(194381/500000)⟩,
   ⟨areaIndex (0,2,4),true,(18743/50000)⟩, ⟨areaIndex (2,4,8),true,(1273/10000)⟩, ⟨areaIndex (0,5,8),true,(101381/500000)⟩,
   ⟨areaIndex (4,5,7),true,(216757/1000000)⟩, ⟨areaIndex (0,2,5),true,(114247/500000)⟩, ⟨areaIndex (3,4,9),false,(327297/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 25,[17],⟨areaIndex (3,4,5),false,(295087/1000000)⟩⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (2,3,4),false,(597243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[119, 14, 151, 15, 167, 8, 108],⟨areaIndex (0,4,7),true,(94759/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[113, 12, 143, 144, 9, 13],⟨areaIndex (0,2,7),true,(96003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[114, 13, 144, 145, 7, 4],⟨areaIndex (1,2,7),true,(141573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[115, 14, 145, 146, 3, 4],⟨areaIndex (3,4,7),false,(90827/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[17, 130, 133, 138, 18, 147, 142],⟨areaIndex (2,7,8),true,(21023/200000)⟩⟩, .regular ⟨.polynomial 27,[0, 135],⟨areaIndex (2,3,5),true,(140993/200000)⟩⟩,
   .regular ⟨.polynomial 0,[4, 5, 149],⟨areaIndex (0,2,4),true,(378521/1000000)⟩⟩, .regular ⟨.polynomial 36,[4, 11, 150],⟨areaIndex (1,2,4),true,(240229/500000)⟩⟩,
   .regular ⟨.polynomial 39,[1, 150, 20, 151, 120],⟨areaIndex (0,2,7),true,(19317/200000)⟩⟩, .regular ⟨.polynomial 37,[1, 151, 11, 152, 121],⟨areaIndex (1,2,7),true,(8873/62500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(8873/62500)⟩, ⟨areaIndex (0,2,7),true,(19317/200000)⟩, ⟨areaIndex (1,2,4),true,(240229/500000)⟩,
   ⟨areaIndex (0,2,4),true,(378521/1000000)⟩, ⟨areaIndex (2,3,5),true,(140993/200000)⟩, ⟨areaIndex (2,7,8),true,(21023/200000)⟩,
   ⟨areaIndex (3,4,7),false,(90827/200000)⟩, ⟨areaIndex (1,2,7),true,(141573/1000000)⟩, ⟨areaIndex (0,2,7),true,(96003/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(94759/500000)⟩, ⟨areaIndex (2,3,4),false,(597243/1000000)⟩, ⟨areaIndex (3,4,5),false,(295087/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 4,[157, 152, 4, 153, 122],⟨areaIndex (2,3,7),true,(178287/1000000)⟩⟩, .regular ⟨.polynomial 31,[11, 97, 156, 147, 5],⟨areaIndex (3,4,9),false,(327129/500000)⟩⟩,
   .regular ⟨.polynomial 38,[178, 6, 19, 14, 129],⟨areaIndex (0,2,5),true,(7257/31250)⟩⟩, .regular ⟨.polynomial 8,[16, 164, 155, 166, 156, 165, 132],⟨areaIndex (4,5,7),true,(27099/125000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 23, 146, 7, 175, 17, 14],⟨areaIndex (0,5,8),true,(5113/25000)⟩⟩, .regular ⟨.polynomial 12,[9, 141, 155, 149, 160, 143, 101],⟨areaIndex (2,4,8),true,(63653/500000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 15, 159],⟨areaIndex (0,2,4),true,(379103/1000000)⟩⟩, .regular ⟨.polynomial 14,[178, 2, 149],⟨areaIndex (0,3,5),true,(9763/25000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 169, 7],⟨areaIndex (1,2,3),true,(82651/200000)⟩⟩, .regular ⟨.polynomial 18,[9, 23, 162],⟨areaIndex (1,2,4),true,(480853/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[173, 171, 16],⟨areaIndex (1,4,7),true,(24611/100000)⟩⟩, .regular ⟨.polynomial 20,[164, 163, 7],⟨areaIndex (2,4,5),true,(50349/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(50349/125000)⟩, ⟨areaIndex (1,4,7),true,(24611/100000)⟩, ⟨areaIndex (1,2,4),true,(480853/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(82651/200000)⟩, ⟨areaIndex (0,3,5),true,(9763/25000)⟩, ⟨areaIndex (0,2,4),true,(379103/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(63653/500000)⟩, ⟨areaIndex (0,5,8),true,(5113/25000)⟩, ⟨areaIndex (4,5,7),true,(27099/125000)⟩,
   ⟨areaIndex (0,2,5),true,(7257/31250)⟩, ⟨areaIndex (3,4,9),false,(327129/500000)⟩, ⟨areaIndex (2,3,7),true,(178287/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 24,[3],⟨areaIndex (1,2,5),true,(82651/200000)⟩⟩, .regular ⟨.polynomial 25,[17],⟨areaIndex (3,4,5),false,(59007/200000)⟩⟩,
   .regular ⟨.polynomial 26,[2],⟨areaIndex (2,3,4),false,(74651/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[144, 14, 176, 15, 192, 8, 133],⟨areaIndex (0,4,7),true,(38113/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[138, 12, 168, 169, 9, 13],⟨areaIndex (0,2,7),true,(97271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[139, 13, 169, 170, 7, 4],⟨areaIndex (1,2,7),true,(71133/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[140, 14, 170, 171, 3, 4],⟨areaIndex (3,4,7),false,(454103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[17, 155, 158, 163, 18, 172, 167],⟨areaIndex (2,7,8),true,(105123/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 160],⟨areaIndex (2,3,5),true,(704973/1000000)⟩⟩, .regular ⟨.polynomial 0,[4, 5, 174],⟨areaIndex (0,2,4),true,(95209/250000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 11, 175],⟨areaIndex (1,2,4),true,(15043/31250)⟩⟩, .regular ⟨.polynomial 39,[1, 175, 20, 176, 145],⟨areaIndex (0,2,7),true,(97547/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(97547/1000000)⟩, ⟨areaIndex (1,2,4),true,(15043/31250)⟩, ⟨areaIndex (0,2,4),true,(95209/250000)⟩,
   ⟨areaIndex (2,3,5),true,(704973/1000000)⟩, ⟨areaIndex (2,7,8),true,(105123/1000000)⟩, ⟨areaIndex (3,4,7),false,(454103/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(71133/500000)⟩, ⟨areaIndex (0,2,7),true,(97271/1000000)⟩, ⟨areaIndex (0,4,7),true,(38113/200000)⟩,
   ⟨areaIndex (2,3,4),false,(74651/125000)⟩, ⟨areaIndex (3,4,5),false,(59007/200000)⟩, ⟨areaIndex (1,2,5),true,(82651/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 37,[1, 176, 11, 177, 146],⟨areaIndex (1,2,7),true,(2847/20000)⟩⟩, .regular ⟨.polynomial 4,[182, 177, 4, 178, 147],⟨areaIndex (2,3,7),true,(11143/62500)⟩⟩,
   .regular ⟨.polynomial 31,[11, 122, 181, 172, 5],⟨areaIndex (3,4,9),false,(654211/1000000)⟩⟩, .regular ⟨.polynomial 38,[203, 6, 19, 14, 154],⟨areaIndex (0,2,5),true,(46713/200000)⟩⟩,
   .regular ⟨.polynomial 8,[16, 189, 180, 191, 181, 190, 157],⟨areaIndex (4,5,7),true,(216797/1000000)⟩⟩, .regular ⟨.polynomial 33,[21, 23, 171, 7, 200, 17, 14],⟨areaIndex (0,5,8),true,(51319/250000)⟩⟩,
   .regular ⟨.polynomial 12,[9, 166, 180, 174, 185, 168, 126],⟨areaIndex (2,4,8),true,(127307/1000000)⟩⟩, .regular ⟨.polynomial 40,[7, 15, 184],⟨areaIndex (0,2,4),true,(47639/125000)⟩⟩,
   .regular ⟨.polynomial 14,[203, 2, 174],⟨areaIndex (0,3,5),true,(97819/250000)⟩⟩, .regular ⟨.polynomial 17,[8, 194, 7],⟨areaIndex (1,2,3),true,(206819/500000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 23, 187],⟨areaIndex (1,2,4),true,(24073/50000)⟩⟩, .regular ⟨.polynomial 35,[198, 196, 16],⟨areaIndex (1,4,7),true,(123071/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(123071/500000)⟩, ⟨areaIndex (1,2,4),true,(24073/50000)⟩, ⟨areaIndex (1,2,3),true,(206819/500000)⟩,
   ⟨areaIndex (0,3,5),true,(97819/250000)⟩, ⟨areaIndex (0,2,4),true,(47639/125000)⟩, ⟨areaIndex (2,4,8),true,(127307/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(51319/250000)⟩, ⟨areaIndex (4,5,7),true,(216797/1000000)⟩, ⟨areaIndex (0,2,5),true,(46713/200000)⟩,
   ⟨areaIndex (3,4,9),false,(654211/1000000)⟩, ⟨areaIndex (2,3,7),true,(11143/62500)⟩, ⟨areaIndex (1,2,7),true,(2847/20000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 20,[189, 188, 7],⟨areaIndex (2,4,5),true,(402797/1000000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (1,2,5),true,(206819/500000)⟩⟩,
   .regular ⟨.polynomial 25,[17],⟨areaIndex (3,4,5),false,(295027/1000000)⟩⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (2,3,4),false,(597203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[169, 14, 201, 15, 217, 8, 158],⟨areaIndex (0,4,7),true,(95479/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[163, 12, 193, 194, 9, 13],⟨areaIndex (0,2,7),true,(24451/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[164, 13, 194, 195, 7, 4],⟨areaIndex (1,2,7),true,(17803/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[165, 14, 195, 196, 3, 4],⟨areaIndex (3,4,7),false,(227049/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[17, 180, 183, 188, 18, 197, 192],⟨areaIndex (2,7,8),true,(26281/250000)⟩⟩, .regular ⟨.polynomial 27,[0, 185],⟨areaIndex (2,3,5),true,(352487/500000)⟩⟩,
   .regular ⟨.polynomial 0,[4, 5, 199],⟨areaIndex (0,2,4),true,(190881/500000)⟩⟩, .regular ⟨.polynomial 36,[4, 11, 200],⟨areaIndex (1,2,4),true,(240783/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(240783/500000)⟩, ⟨areaIndex (0,2,4),true,(190881/500000)⟩, ⟨areaIndex (2,3,5),true,(352487/500000)⟩,
   ⟨areaIndex (2,7,8),true,(26281/250000)⟩, ⟨areaIndex (3,4,7),false,(227049/500000)⟩, ⟨areaIndex (1,2,7),true,(17803/125000)⟩,
   ⟨areaIndex (0,2,7),true,(24451/250000)⟩, ⟨areaIndex (0,4,7),true,(95479/500000)⟩, ⟨areaIndex (2,3,4),false,(597203/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(295027/1000000)⟩, ⟨areaIndex (1,2,5),true,(206819/500000)⟩, ⟨areaIndex (2,4,5),true,(402797/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 39,[1, 200, 20, 201, 170],⟨areaIndex (0,2,7),true,(24477/250000)⟩⟩, .regular ⟨.polynomial 37,[1, 201, 11, 202, 171],⟨areaIndex (1,2,7),true,(142441/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[226, 4, 17, 12, 177],⟨areaIndex (0,2,5),true,(234041/1000000)⟩⟩, .regular ⟨.polynomial 33,[18, 20, 193, 4, 222, 14, 11],⟨areaIndex (0,5,8),true,(41117/200000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 11, 205],⟨areaIndex (0,2,4),true,(190933/500000)⟩⟩, .regular ⟨.polynomial 14,[224, 1, 195],⟨areaIndex (0,3,5),true,(78317/200000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 215, 28],⟨areaIndex (1,2,3),true,(413729/1000000)⟩⟩, .regular ⟨.polynomial 18,[5, 19, 208],⟨areaIndex (1,2,4),true,(481583/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[219, 217, 12],⟨areaIndex (1,4,7),true,(246147/1000000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (1,2,5),true,(413729/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[12],⟨areaIndex (3,4,5),false,(147513/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[188, 33, 220, 9, 236, 6, 177],⟨areaIndex (0,4,7),true,(11943/62500)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(11943/62500)⟩, ⟨areaIndex (3,4,5),false,(147513/500000)⟩, ⟨areaIndex (1,2,5),true,(413729/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(246147/1000000)⟩, ⟨areaIndex (1,2,4),true,(481583/1000000)⟩, ⟨areaIndex (1,2,3),true,(413729/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(78317/200000)⟩, ⟨areaIndex (0,2,4),true,(190933/500000)⟩, ⟨areaIndex (0,5,8),true,(41117/200000)⟩,
   ⟨areaIndex (0,2,5),true,(234041/1000000)⟩, ⟨areaIndex (1,2,7),true,(142441/1000000)⟩, ⟨areaIndex (0,2,7),true,(24477/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[182, 31, 212, 213, 7, 9],⟨areaIndex (0,2,7),true,(49/500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[183, 32, 213, 214, 5, 3],⟨areaIndex (1,2,7),true,(71229/500000)⟩⟩,
   .regular ⟨.polynomial 0,[1, 2, 215],⟨areaIndex (0,2,4),true,(47761/125000)⟩⟩, .regular ⟨.polynomial 36,[1, 6, 216],⟨areaIndex (1,2,4),true,(96321/200000)⟩⟩,
   .regular ⟨.polynomial 37,[0, 216, 6, 217, 186],⟨areaIndex (1,2,7),true,(142461/1000000)⟩⟩, .regular ⟨.polynomial 33,[11, 34, 207, 2, 236, 28, 25],⟨areaIndex (0,5,8),true,(205701/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 227, 40],⟨areaIndex (1,2,3),true,(413749/1000000)⟩⟩, .regular ⟨.polynomial 18,[2, 10, 220],⟨areaIndex (1,2,4),true,(60201/125000)⟩⟩,
   .regular ⟨.polynomial 24,[1],⟨areaIndex (1,2,5),true,(413749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[202, 211, 3, 240, 200, 10],⟨areaIndex (4,5,8),false,(72697/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[192, 41, 222, 223, 2, 1],⟨areaIndex (1,2,7),true,(28493/200000)⟩⟩, .regular ⟨.polynomial 36,[0, 14, 224],⟨areaIndex (1,2,4),true,(120403/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(120403/250000)⟩, ⟨areaIndex (1,2,7),true,(28493/200000)⟩, ⟨areaIndex (4,5,8),false,(72697/250000)⟩,
   ⟨areaIndex (1,2,5),true,(413749/1000000)⟩, ⟨areaIndex (1,2,4),true,(60201/125000)⟩, ⟨areaIndex (1,2,3),true,(413749/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(205701/1000000)⟩, ⟨areaIndex (1,2,7),true,(142461/1000000)⟩, ⟨areaIndex (1,2,4),true,(96321/200000)⟩,
   ⟨areaIndex (0,2,4),true,(47761/125000)⟩, ⟨areaIndex (1,2,7),true,(71229/500000)⟩, ⟨areaIndex (0,2,7),true,(49/500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 37,[0, 224, 3, 225, 194],⟨areaIndex (1,2,7),true,(71233/500000)⟩⟩, .regular ⟨.polynomial 17,[0, 234, 47],⟨areaIndex (1,2,3),true,(206877/500000)⟩⟩,
   .regular ⟨.polynomial 18,[1, 17, 227],⟨areaIndex (1,2,4),true,(481613/1000000)⟩⟩, .support 41 ⟨areaIndex (4,5,7), areaIndex (4,5,8), areaIndex (5,7,8), (1023/1000)⟩ [46, 5] ⟨areaIndex (5,7,8),true,(38793/250000)⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (1,2,5),true,(206877/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,2,3, true⟩,[205, 230, 20, 4, 206, 37],⟨areaIndex (2,3,7),false,(455277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[200, 49, 230, 231, 3, 1],⟨areaIndex (1,2,7),true,(142467/1000000)⟩⟩, .regular ⟨.polynomial 42,[0, 240, 53],⟨areaIndex (1,2,3),true,(82751/200000)⟩⟩,
   .regular ⟨.polynomial 43,[222, 220, 4],⟨areaIndex (3,5,7),true,(85293/250000)⟩⟩, .regular ⟨.polynomial 24,[1],⟨areaIndex (1,2,5),true,(82751/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[176, 1, 234, 56, 0, 244],⟨areaIndex (1,5,7),true,(43591/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(43591/200000)⟩, ⟨areaIndex (1,2,5),true,(82751/200000)⟩, ⟨areaIndex (3,5,7),true,(85293/250000)⟩,
   ⟨areaIndex (1,2,3),true,(82751/200000)⟩, ⟨areaIndex (1,2,7),true,(142467/1000000)⟩, ⟨areaIndex (2,3,7),false,(455277/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(206877/500000)⟩, ⟨areaIndex (5,7,8),true,(38793/250000)⟩, ⟨areaIndex (1,2,4),true,(481613/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(206877/500000)⟩, ⟨areaIndex (1,2,7),true,(71233/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),false,(429627/500000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),false,(336627/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (1,2,4),false,(773349/1000000)⟩, ⟨areaIndex (1,2,5),true,(82751/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(43591/200000)⟩, ⟨areaIndex (2,3,7),false,(455277/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(121659/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(216797/1000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state16.contains) = true := by decide +kernel
  intro e he
  exact hb17 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphlStage2
