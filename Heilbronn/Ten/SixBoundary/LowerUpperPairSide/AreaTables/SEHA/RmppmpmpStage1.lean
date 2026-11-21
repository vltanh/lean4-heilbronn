module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmppmpmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmpmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((120299/1000000),(38389/100000)), ((105717/1000000),(267269/1000000)), ((143443/200000),(878767/1000000)), ((143491/200000),(907/1000)), ((353627/500000),(878767/1000000)), ((736409/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((31277/50000),(785767/1000000)), ((402283/1000000),(117481/200000)), ((127013/500000),(464521/1000000)), ((19217/40000),(736591/1000000)), ((172673/200000),(1)), ((69957/500000),(408053/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(115089346479/200000000000)⟩, ⟨areaIndex (2,5,7),false,(19593907083/40000000000)⟩, ⟨areaIndex (2,4,8),false,(624741/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(878767/1000000)⟩, ⟨areaIndex (2,3,5),false,(186659801/200000000)⟩, ⟨areaIndex (1,5,7),false,(148429738877/200000000000)⟩,
   ⟨areaIndex (1,4,5),false,(878767/1000000)⟩, ⟨areaIndex (1,3,5),false,(990168319/1000000000)⟩, ⟨areaIndex (1,2,5),false,(15461/20000)⟩,
   ⟨areaIndex (1,2,4),false,(15461/20000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(879701/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(691240015667/1000000000000)⟩, ⟨areaIndex (0,4,5),false,(773052208667/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(879701/1000000)⟩,
   ⟨areaIndex (0,2,5),false,(773052208667/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(878767/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(67567597289/250000000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(353627/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(359876425141/500000000000)⟩, ⟨areaIndex (2,3,4),true,(121233/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(47636513413/100000000000)⟩, ⟨areaIndex (1,5,7),true,(185675881983/500000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(365671591687/500000000000)⟩, ⟨areaIndex (1,3,4),true,(89051157/500000000)⟩, ⟨areaIndex (1,2,7),true,(90502813359/500000000000)⟩,
   ⟨areaIndex (1,2,5),true,(165672141957/500000000000)⟩, ⟨areaIndex (1,2,4),true,(224973/500000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(506634334547/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(15641819463/100000000000)⟩, ⟨areaIndex (0,2,5),true,(50566382917/200000000000)⟩, ⟨areaIndex (0,2,4),true,(71339107171/100000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(26265584747/250000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(178081299563/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(45857135213/250000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (115089346479/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (19593907083/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (624741/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (878767/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (186659801/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (148429738877/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (878767/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990168319/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (15461/20000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (15461/20000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5, 12]), ((-1),[0, 12])] (879701/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (691240015667/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (773052208667/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (879701/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (773052208667/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (878767/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (67567597289/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (353627/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (359876425141/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (121233/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (47636513413/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (185675881983/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (365671591687/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (89051157/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (90502813359/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (165672141957/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (224973/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (506634334547/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (15641819463/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (50566382917/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (71339107171/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (26265584747/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (178081299563/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (45857135213/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (4,5,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 4 1 2 3 7

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 4 2 5 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 4 2 5 8 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 5 0 2 4 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 4 0 1 3 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 4 1 3 5 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 4 1 5 7 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 5 0 3 4 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 5 1 3 4 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 4 8 0 1 3 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 8 2 3 4 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 7 9 0 2 4 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,2,4,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,5,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (1,2,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,3,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (2,4,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (2,5,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (2,5,8,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (3,5,7,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def terms29 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,3,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (0,5,7) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (1,2,4) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,3,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,5,7) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (2,4,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (3,5,9) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (3,8,9) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨2,0,4,5,8⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 1 3 2 4 5 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 2 5 0 3 8 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 2 5 1 3 7 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 2 5 1 3 8 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 4 7 2 3 5 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 5 9 1 2 4 7

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 5 9 2 3 4 7

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 7 9 1 2 3 5

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,5,8,9)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (1,2,4,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (1,5,7,8)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (1,5,8,9)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (4,5,7,9)

def clause58 : Clause := [(relation58.index facts false).getD []]

def terms59 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation60 : Relation := .fan (0,4,9) 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (0,5,9) 8

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .fan (1,2,3) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (1,5,9) 8

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .fan (2,3,5) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 5 9 2 4 7 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (0,4,5) 8

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨4,0,3,5,7⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨5,1,2,8,9⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 3 7 0 1 2 4

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 5 9 0 1 4 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (1,4,7,9)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (2,3,5,7)

def clause76 : Clause := [(relation76.index facts true).getD []]

def terms77 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause77 : Clause := [(terms77.index facts).getD []]

theorem clause77_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause77).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms77 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms77,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation78 : Relation := .fan (1,4,5) 8

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .fan (2,3,5) 8

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 2 4 0 7 8 9

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 3 7 1 2 4 5

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .six 4 7 2 3 8 9

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .fan (2,3,8) 7

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .fan (2,5,9) 8

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .fan (4,8,9) 7

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .six 2 3 1 7 8 9

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .six 2 5 0 4 7 8

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .affine (0,4,7,9)

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .affine (1,3,5,8)

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .affine (1,4,5,8)

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .fan (1,3,5) 8

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .fan (2,4,5) 8

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨4,1,3,5,7⟩

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .six 5 9 0 2 4 7

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .affine (0,2,4,7)

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .affine (2,4,5,8)

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .fan (0,2,4) 7

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .fan (2,5,7) 8

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .plucker ⟨2,1,4,5,8⟩

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .plucker ⟨4,2,3,7,9⟩

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .plucker ⟨8,4,5,7,9⟩

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .six 2 5 0 3 4 7

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .six 3 7 1 2 4 8

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .six 8 9 1 2 4 7

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .six 8 9 2 3 4 7

def clause108 : Clause := [(relation108.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   clause29_holds S hbox hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   clause59_holds S hs,
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   clause77_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[22, 21, 19],⟨areaIndex (4,5,9),true,(45627/100000)⟩⟩, .regular ⟨.polynomial 1,[39, 33, 38, 35, 4],⟨areaIndex (2,3,7),true,(114661/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[40, 32, 38, 37, 6],⟨areaIndex (2,4,9),true,(26679/250000)⟩⟩, .regular ⟨.polynomial 3,[45, 1, 44, 40, 13],⟨areaIndex (3,5,7),true,(217281/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[56, 24, 52, 35, 5],⟨areaIndex (0,5,8),true,(10097/100000)⟩⟩, .regular ⟨.polynomial 5,[50, 25, 45, 36, 6],⟨areaIndex (1,5,8),true,(13341/100000)⟩⟩,
   .regular ⟨.polynomial 6,[43, 26, 37, 2, 7],⟨areaIndex (3,5,8),true,(1779/10000)⟩⟩, .regular ⟨.polynomial 7,[42, 25, 38, 6, 7],⟨areaIndex (4,5,8),true,(188041/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 65, 49, 61, 52, 59, 18],⟨areaIndex (0,4,7),true,(20727/125000)⟩⟩, .regular ⟨.polynomial 9,[41, 59, 29, 62, 40, 0, 22],⟨areaIndex (2,7,8),true,(27867/200000)⟩⟩,
   .regular ⟨.polynomial 10,[41, 59, 28, 63, 40, 60, 23],⟨areaIndex (2,8,9),true,(11271/62500)⟩⟩, .regular ⟨.polynomial 11,[64, 5, 44, 67, 61, 56, 17],⟨areaIndex (0,2,8),true,(5403/31250)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(5403/31250)⟩, ⟨areaIndex (2,8,9),true,(11271/62500)⟩, ⟨areaIndex (2,7,8),true,(27867/200000)⟩,
   ⟨areaIndex (0,4,7),true,(20727/125000)⟩, ⟨areaIndex (4,5,8),true,(188041/1000000)⟩, ⟨areaIndex (3,5,8),true,(1779/10000)⟩,
   ⟨areaIndex (1,5,8),true,(13341/100000)⟩, ⟨areaIndex (0,5,8),true,(10097/100000)⟩, ⟨areaIndex (3,5,7),true,(217281/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(26679/250000)⟩, ⟨areaIndex (2,3,7),true,(114661/1000000)⟩, ⟨areaIndex (4,5,9),true,(45627/100000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[70, 46, 53, 65, 67, 50, 21],⟨areaIndex (0,3,7),true,(62183/500000)⟩⟩, .regular ⟨.polynomial 13,[55, 47, 53, 51, 54, 48, 22],⟨areaIndex (3,5,7),true,(28913/125000)⟩⟩,
   .regular ⟨.polynomial 14,[54, 11, 33, 60, 53, 48, 17],⟨areaIndex (1,7,9),true,(143127/1000000)⟩⟩, .regular ⟨.polynomial 15,[66, 46, 41, 67, 65, 52, 18],⟨areaIndex (0,3,8),true,(59741/500000)⟩⟩,
   .regular ⟨.polynomial 16,[59, 48, 43, 61, 57, 51, 20],⟨areaIndex (1,4,7),true,(78367/500000)⟩⟩, .regular ⟨.polynomial 17,[75, 9, 59, 67, 73, 43, 31],⟨areaIndex (1,4,8),true,(31589/250000)⟩⟩,
   .regular ⟨.polynomial 18,[56, 38, 46, 8, 53, 42, 22],⟨areaIndex (4,7,8),true,(2411/25000)⟩⟩, .regular ⟨.polynomial 19,[72, 36, 69, 48, 7, 40, 21],⟨areaIndex (0,7,9),true,(72889/500000)⟩⟩,
   .regular ⟨.polynomial 20,[73, 70, 22],⟨areaIndex (0,2,8),true,(3633/20000)⟩⟩, .regular ⟨.polynomial 21,[71, 16, 13],⟨areaIndex (0,4,5),true,(382011/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[17, 69, 42],⟨areaIndex (0,5,7),true,(28697/100000)⟩⟩, .regular ⟨.polynomial 23,[67, 64, 21],⟨areaIndex (1,2,3),true,(194333/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(194333/500000)⟩, ⟨areaIndex (0,5,7),true,(28697/100000)⟩, ⟨areaIndex (0,4,5),true,(382011/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(3633/20000)⟩, ⟨areaIndex (0,7,9),true,(72889/500000)⟩, ⟨areaIndex (4,7,8),true,(2411/25000)⟩,
   ⟨areaIndex (1,4,8),true,(31589/250000)⟩, ⟨areaIndex (1,4,7),true,(78367/500000)⟩, ⟨areaIndex (0,3,8),true,(59741/500000)⟩,
   ⟨areaIndex (1,7,9),true,(143127/1000000)⟩, ⟨areaIndex (3,5,7),true,(28913/125000)⟩, ⟨areaIndex (0,3,7),true,(62183/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[22, 14, 48],⟨areaIndex (2,3,8),true,(86749/250000)⟩⟩, .regular ⟨.polynomial 25,[59, 15, 6],⟨areaIndex (2,4,8),true,(13151/40000)⟩⟩,
   .regular ⟨.polynomial 26,[57, 16, 46],⟨areaIndex (2,5,7),true,(65067/200000)⟩⟩, .regular ⟨.polynomial 27,[58, 16, 45],⟨areaIndex (2,5,9),true,(5724/15625)⟩⟩,
   .regular ⟨.polynomial 28,[14, 51, 47],⟨areaIndex (3,5,9),true,(52163/125000)⟩⟩, .regular ⟨.polynomial 29,[28],⟨areaIndex (2,5,9),false,(54373/100000)⟩⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (4,5,9),false,(9901/15625)⟩⟩, .regular ⟨.polynomial 30,[7],⟨areaIndex (1,2,5),true,(194333/500000)⟩⟩,
   .regular ⟨.polynomial 31,[10],⟨areaIndex (0,2,5),true,(382011/1000000)⟩⟩, .regular ⟨.polynomial 32,[61],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[47, 26, 29, 84, 92, 77, 76],⟨areaIndex (1,3,8),true,(122977/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[48, 27, 30, 85, 90, 18, 75],⟨areaIndex (1,7,8),true,(71923/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(71923/500000)⟩, ⟨areaIndex (1,3,8),true,(122977/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(382011/1000000)⟩, ⟨areaIndex (1,2,5),true,(194333/500000)⟩, ⟨areaIndex (4,5,9),false,(9901/15625)⟩,
   ⟨areaIndex (2,5,9),false,(54373/100000)⟩, ⟨areaIndex (3,5,9),true,(52163/125000)⟩, ⟨areaIndex (2,5,9),true,(5724/15625)⟩,
   ⟨areaIndex (2,5,7),true,(65067/200000)⟩, ⟨areaIndex (2,4,8),true,(13151/40000)⟩, ⟨areaIndex (2,3,8),true,(86749/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[49, 28, 31, 86, 23, 63, 22],⟨areaIndex (3,7,8),true,(117267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[49, 57, 84, 32, 88, 65, 64],⟨areaIndex (3,4,8),true,(25383/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[48, 36, 79, 82, 95, 91, 89],⟨areaIndex (0,4,7),true,(117317/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[49, 37, 80, 83, 93, 18, 23],⟨areaIndex (0,7,8),true,(55893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[50, 38, 81, 84, 22, 14, 2],⟨areaIndex (4,7,8),true,(27217/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[46, 61, 5, 35, 84, 69, 68],⟨areaIndex (3,4,8),true,(6479/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 28, 15, 40, 101, 100, 98],⟨areaIndex (0,1,7),true,(31359/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[9, 36, 74, 18, 102, 101, 99],⟨areaIndex (0,1,8),true,(1598/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[10, 37, 75, 19, 12, 86],⟨areaIndex (1,5,8),true,(75611/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[48, 67, 18, 79, 91, 13],⟨areaIndex (1,2,7),true,(20771/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[49, 68, 19, 80, 82, 71, 17],⟨areaIndex (3,7,9),true,(127321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[48, 67, 37, 78, 14, 24],⟨areaIndex (0,5,8),true,(127009/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(127009/1000000)⟩, ⟨areaIndex (3,7,9),true,(127321/1000000)⟩, ⟨areaIndex (1,2,7),true,(20771/100000)⟩,
   ⟨areaIndex (1,5,8),true,(75611/500000)⟩, ⟨areaIndex (0,1,8),true,(1598/15625)⟩, ⟨areaIndex (0,1,7),true,(31359/250000)⟩,
   ⟨areaIndex (3,4,8),true,(6479/62500)⟩, ⟨areaIndex (4,7,8),true,(27217/200000)⟩, ⟨areaIndex (0,7,8),true,(55893/500000)⟩,
   ⟨areaIndex (0,4,7),true,(117317/500000)⟩, ⟨areaIndex (3,4,8),true,(25383/250000)⟩, ⟨areaIndex (3,7,8),true,(117267/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[18, 66, 37, 79, 51, 45],⟨areaIndex (2,4,8),false,(111981/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[19, 67, 38, 80, 86, 20],⟨areaIndex (3,5,8),true,(194483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[19, 69, 71, 72, 19],⟨areaIndex (4,5,7),false,(27979/62500)⟩⟩, .regular ⟨.polynomial 33,[10, 71],⟨areaIndex (2,4,5),true,(147187/200000)⟩⟩,
   .regular ⟨.polynomial 34,[39, 32, 5],⟨areaIndex (0,3,9),true,(79493/200000)⟩⟩, .regular ⟨.polynomial 35,[5, 13, 73],⟨areaIndex (0,5,7),true,(66359/200000)⟩⟩,
   .regular ⟨.polynomial 36,[8, 37, 88],⟨areaIndex (1,2,4),true,(114361/250000)⟩⟩, .regular ⟨.polynomial 37,[96, 40, 8],⟨areaIndex (1,3,9),true,(45431/125000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 20, 76],⟨areaIndex (1,5,7),true,(97017/250000)⟩⟩, .regular ⟨.polynomial 39,[91, 47, 16],⟨areaIndex (2,4,8),true,(18421/50000)⟩⟩,
   .regular ⟨.polynomial 40,[44, 11, 77],⟨areaIndex (3,5,9),true,(3613/8000)⟩⟩, .regular ⟨.polynomial 41,[22, 12, 76],⟨areaIndex (3,8,9),true,(84397/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(84397/250000)⟩, ⟨areaIndex (3,5,9),true,(3613/8000)⟩, ⟨areaIndex (2,4,8),true,(18421/50000)⟩,
   ⟨areaIndex (1,5,7),true,(97017/250000)⟩, ⟨areaIndex (1,3,9),true,(45431/125000)⟩, ⟨areaIndex (1,2,4),true,(114361/250000)⟩,
   ⟨areaIndex (0,5,7),true,(66359/200000)⟩, ⟨areaIndex (0,3,9),true,(79493/200000)⟩, ⟨areaIndex (2,4,5),true,(147187/200000)⟩,
   ⟨areaIndex (4,5,7),false,(27979/62500)⟩, ⟨areaIndex (3,5,8),true,(194483/1000000)⟩, ⟨areaIndex (2,4,8),false,(111981/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 42,[113, 91, 27, 2, 63],⟨areaIndex (0,2,8),true,(47131/200000)⟩⟩, .regular ⟨.polynomial 2,[99, 33, 97, 9, 27],⟨areaIndex (2,4,9),true,(4977/40000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 87, 0, 90, 31],⟨areaIndex (2,3,4),true,(126271/1000000)⟩⟩, .regular ⟨.polynomial 4,[30, 83, 9, 94, 64],⟨areaIndex (0,5,8),true,(135519/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[32, 14, 106, 95, 30],⟨areaIndex (1,5,8),true,(19791/125000)⟩⟩, .regular ⟨.polynomial 45,[33, 6, 107, 37, 31],⟨areaIndex (1,5,9),true,(488917/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[14, 84, 97, 65, 36],⟨areaIndex (4,5,8),true,(40783/200000)⟩⟩, .regular ⟨.polynomial 9,[40, 117, 87, 120, 98, 28, 80],⟨areaIndex (2,7,8),true,(38297/250000)⟩⟩,
   .regular ⟨.polynomial 10,[99, 117, 86, 121, 40, 118, 81],⟨areaIndex (2,8,9),true,(190843/1000000)⟩⟩, .regular ⟨.polynomial 46,[17, 110, 42, 112, 103, 111, 79],⟨areaIndex (4,5,7),true,(140057/500000)⟩⟩,
   .regular ⟨.polynomial 46,[18, 111, 43, 113, 104, 112, 19],⟨areaIndex (1,2,3),true,(434253/1000000)⟩⟩, .regular ⟨.polynomial 12,[129, 105, 112, 124, 28, 8, 80],⟨areaIndex (0,3,7),true,(64189/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(64189/500000)⟩, ⟨areaIndex (1,2,3),true,(434253/1000000)⟩, ⟨areaIndex (4,5,7),true,(140057/500000)⟩,
   ⟨areaIndex (2,8,9),true,(190843/1000000)⟩, ⟨areaIndex (2,7,8),true,(38297/250000)⟩, ⟨areaIndex (4,5,8),true,(40783/200000)⟩,
   ⟨areaIndex (1,5,9),true,(488917/1000000)⟩, ⟨areaIndex (1,5,8),true,(19791/125000)⟩, ⟨areaIndex (0,5,8),true,(135519/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(126271/1000000)⟩, ⟨areaIndex (2,4,9),true,(4977/40000)⟩, ⟨areaIndex (0,2,8),true,(47131/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 13,[114, 106, 15, 9, 113, 20, 81],⟨areaIndex (3,5,7),true,(47981/200000)⟩⟩, .regular ⟨.polynomial 15,[124, 104, 31, 40, 123, 110, 76],⟨areaIndex (0,3,8),true,(137789/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 46, 14, 41, 21, 105, 40],⟨areaIndex (0,8,9),true,(3728/15625)⟩⟩, .regular ⟨.polynomial 16,[118, 48, 102, 43, 116, 23, 41],⟨areaIndex (1,4,7),true,(44799/250000)⟩⟩,
   .regular ⟨.polynomial 48,[117, 107, 39, 44, 41, 49, 42],⟨areaIndex (1,7,8),true,(18501/125000)⟩⟩, .regular ⟨.polynomial 49,[42, 49, 17, 45, 21, 108, 43],⟨areaIndex (1,8,9),true,(281269/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[19, 112, 50, 105, 114, 8, 44],⟨areaIndex (4,7,9),true,(7037/62500)⟩⟩, .regular ⟨.polynomial 17,[137, 12, 121, 129, 135, 37, 93],⟨areaIndex (1,4,8),true,(130793/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[25, 99, 114, 14, 4, 52, 49],⟨areaIndex (1,2,7),true,(24249/100000)⟩⟩, .regular ⟨.polynomial 52,[18, 100, 108, 53, 115, 22, 50],⟨areaIndex (2,3,7),true,(6929/50000)⟩⟩,
   .regular ⟨.polynomial 19,[135, 99, 132, 111, 21, 3, 33],⟨areaIndex (0,7,9),true,(181329/1000000)⟩⟩, .regular ⟨.polynomial 53,[12, 102, 125, 112, 51, 36, 49],⟨areaIndex (1,7,9),true,(87037/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(87037/500000)⟩, ⟨areaIndex (0,7,9),true,(181329/1000000)⟩, ⟨areaIndex (2,3,7),true,(6929/50000)⟩,
   ⟨areaIndex (1,2,7),true,(24249/100000)⟩, ⟨areaIndex (1,4,8),true,(130793/1000000)⟩, ⟨areaIndex (4,7,9),true,(7037/62500)⟩,
   ⟨areaIndex (1,8,9),true,(281269/1000000)⟩, ⟨areaIndex (1,7,8),true,(18501/125000)⟩, ⟨areaIndex (1,4,7),true,(44799/250000)⟩,
   ⟨areaIndex (0,8,9),true,(3728/15625)⟩, ⟨areaIndex (0,3,8),true,(137789/1000000)⟩, ⟨areaIndex (3,5,7),true,(47981/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 21,[134, 20, 17],⟨areaIndex (0,4,5),true,(216217/500000)⟩⟩, .regular ⟨.polynomial 54,[21, 10, 103],⟨areaIndex (0,5,9),true,(467111/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 127, 4],⟨areaIndex (1,2,3),true,(47407/100000)⟩⟩, .regular ⟨.polynomial 55,[6, 11, 121],⟨areaIndex (1,2,4),true,(257343/500000)⟩⟩,
   .regular ⟨.polynomial 56,[23, 11, 108],⟨areaIndex (1,5,7),true,(49917/125000)⟩⟩, .regular ⟨.polynomial 57,[24, 11, 107],⟨areaIndex (1,5,9),true,(532597/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[124, 22, 49],⟨areaIndex (2,4,8),true,(382273/1000000)⟩⟩, .regular ⟨.polynomial 26,[122, 23, 111],⟨areaIndex (2,5,7),true,(84797/250000)⟩⟩,
   .regular ⟨.polynomial 27,[123, 23, 110],⟨areaIndex (2,5,9),true,(376843/1000000)⟩⟩, .regular ⟨.polynomial 28,[20, 46, 112],⟨areaIndex (3,5,9),true,(230113/500000)⟩⟩,
   .regular ⟨.polynomial 58,[24, 15, 113],⟨areaIndex (4,5,9),true,(242853/500000)⟩⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(257147/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(257147/500000)⟩, ⟨areaIndex (4,5,9),true,(242853/500000)⟩, ⟨areaIndex (3,5,9),true,(230113/500000)⟩,
   ⟨areaIndex (2,5,9),true,(376843/1000000)⟩, ⟨areaIndex (2,5,7),true,(84797/250000)⟩, ⟨areaIndex (2,4,8),true,(382273/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(532597/1000000)⟩, ⟨areaIndex (1,5,7),true,(49917/125000)⟩, ⟨areaIndex (1,2,4),true,(257343/500000)⟩,
   ⟨areaIndex (1,2,3),true,(47407/100000)⟩, ⟨areaIndex (0,5,9),true,(467111/1000000)⟩, ⟨areaIndex (0,4,5),true,(216217/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 29,[3],⟨areaIndex (4,5,9),false,(623157/1000000)⟩⟩, .regular ⟨.polynomial 30,[10],⟨areaIndex (1,2,5),true,(47407/100000)⟩⟩,
   .regular ⟨.polynomial 31,[13],⟨areaIndex (0,2,5),true,(216217/500000)⟩⟩, .regular ⟨.polynomial 59,[36],⟨areaIndex (2,4,5),false,(873729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[113, 33, 36, 150, 158, 143, 142],⟨areaIndex (1,3,8),true,(246063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[114, 34, 37, 151, 58, 25, 12],⟨areaIndex (1,7,8),true,(167811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[115, 35, 38, 152, 30, 129, 29],⟨areaIndex (3,7,8),true,(30001/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[113, 21, 144, 22, 160, 156, 154],⟨areaIndex (0,4,7),true,(235381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[114, 22, 145, 23, 146, 141],⟨areaIndex (3,5,7),true,(242487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[115, 23, 146, 24, 25, 14, 63],⟨areaIndex (4,7,8),true,(9151/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[72, 1, 14, 24, 165, 164, 162],⟨areaIndex (0,1,7),true,(126817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[7, 37, 15, 141, 19, 9],⟨areaIndex (1,2,7),true,(50053/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(50053/200000)⟩, ⟨areaIndex (0,1,7),true,(126817/1000000)⟩, ⟨areaIndex (4,7,8),true,(9151/62500)⟩,
   ⟨areaIndex (3,5,7),true,(242487/1000000)⟩, ⟨areaIndex (0,4,7),true,(235381/1000000)⟩, ⟨areaIndex (3,7,8),true,(30001/250000)⟩,
   ⟨areaIndex (1,7,8),true,(167811/1000000)⟩, ⟨areaIndex (1,3,8),true,(246063/1000000)⟩, ⟨areaIndex (2,4,5),false,(873729/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(216217/500000)⟩, ⟨areaIndex (1,2,5),true,(47407/100000)⟩, ⟨areaIndex (4,5,9),false,(623157/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[8, 38, 16, 142, 74, 136],⟨areaIndex (3,5,7),false,(105563/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[60, 3, 41, 143, 145, 134, 49],⟨areaIndex (3,7,9),true,(1069/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[14, 128, 41, 141, 11, 24],⟨areaIndex (0,5,8),true,(32533/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[15, 129, 42, 142, 13, 21],⟨areaIndex (1,5,8),true,(45509/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[16, 130, 43, 143, 12, 50],⟨areaIndex (2,4,8),false,(133809/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[17, 131, 44, 144, 150, 19],⟨areaIndex (3,5,8),true,(3334/15625)⟩⟩,
   .regular ⟨.polynomial 33,[8, 134],⟨areaIndex (2,4,5),true,(373133/500000)⟩⟩, .regular ⟨.polynomial 34,[43, 32, 5],⟨areaIndex (0,3,9),true,(110833/250000)⟩⟩,
   .regular ⟨.polynomial 60,[12, 33, 37],⟨areaIndex (0,4,9),true,(264651/500000)⟩⟩, .regular ⟨.polynomial 61,[6, 42, 135],⟨areaIndex (0,5,9),true,(494257/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[10, 159, 36],⟨areaIndex (1,2,3),true,(96369/200000)⟩⟩, .regular ⟨.polynomial 36,[11, 43, 153],⟨areaIndex (1,2,4),true,(522461/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(522461/1000000)⟩, ⟨areaIndex (1,2,3),true,(96369/200000)⟩, ⟨areaIndex (0,5,9),true,(494257/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(264651/500000)⟩, ⟨areaIndex (0,3,9),true,(110833/250000)⟩, ⟨areaIndex (2,4,5),true,(373133/500000)⟩,
   ⟨areaIndex (3,5,8),true,(3334/15625)⟩, ⟨areaIndex (2,4,8),false,(133809/250000)⟩, ⟨areaIndex (1,5,8),true,(45509/250000)⟩,
   ⟨areaIndex (0,5,8),true,(32533/200000)⟩, ⟨areaIndex (3,7,9),true,(1069/8000)⟩, ⟨areaIndex (3,5,7),false,(105563/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 37,[161, 36, 10],⟨areaIndex (1,3,9),true,(400699/1000000)⟩⟩, .regular ⟨.polynomial 38,[9, 19, 141],⟨areaIndex (1,5,7),true,(442847/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[10, 44, 140],⟨areaIndex (1,5,9),true,(111261/200000)⟩⟩, .regular ⟨.polynomial 64,[41, 31, 18],⟨areaIndex (2,3,5),true,(144051/200000)⟩⟩,
   .regular ⟨.polynomial 39,[158, 56, 18],⟨areaIndex (2,4,8),true,(98151/250000)⟩⟩, .regular ⟨.polynomial 40,[20, 15, 144],⟨areaIndex (3,5,9),true,(58639/125000)⟩⟩,
   .regular ⟨.polynomial 41,[23, 16, 143],⟨areaIndex (3,8,9),true,(346629/1000000)⟩⟩, .regular ⟨.polynomial 42,[180, 158, 28, 2, 27],⟨areaIndex (0,2,8),true,(67561/250000)⟩⟩,
   .regular ⟨.polynomial 2,[65, 35, 164, 13, 94],⟨areaIndex (2,4,9),true,(64491/500000)⟩⟩, .regular ⟨.polynomial 65,[171, 156, 170, 157, 20],⟨areaIndex (1,3,4),true,(181559/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[187, 5, 180, 10, 146],⟨areaIndex (1,4,8),true,(33713/250000)⟩⟩, .regular ⟨.polynomial 67,[184, 89, 181, 68, 18],⟨areaIndex (0,3,4),true,(160109/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(160109/1000000)⟩, ⟨areaIndex (1,4,8),true,(33713/250000)⟩, ⟨areaIndex (1,3,4),true,(181559/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(64491/500000)⟩, ⟨areaIndex (0,2,8),true,(67561/250000)⟩, ⟨areaIndex (3,8,9),true,(346629/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(58639/125000)⟩, ⟨areaIndex (2,4,8),true,(98151/250000)⟩, ⟨areaIndex (2,3,5),true,(144051/200000)⟩,
   ⟨areaIndex (1,5,9),true,(111261/200000)⟩, ⟨areaIndex (1,5,7),true,(442847/1000000)⟩, ⟨areaIndex (1,3,9),true,(400699/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 43,[17, 157, 3, 160, 35],⟨areaIndex (2,3,4),true,(65311/500000)⟩⟩, .regular ⟨.polynomial 68,[34, 151, 15, 164, 37],⟨areaIndex (0,5,8),true,(167573/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[36, 20, 176, 165, 100],⟨areaIndex (1,5,8),true,(46629/250000)⟩⟩, .regular ⟨.polynomial 7,[20, 153, 166, 40, 39],⟨areaIndex (4,5,8),true,(111389/500000)⟩⟩,
   .regular ⟨.polynomial 10,[167, 19, 154, 189, 43, 186, 149],⟨areaIndex (2,8,9),true,(97417/500000)⟩⟩, .regular ⟨.polynomial 46,[22, 178, 45, 7, 171, 179, 147],⟨areaIndex (4,5,7),true,(286743/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[196, 172, 179, 191, 31, 5, 147],⟨areaIndex (0,3,7),true,(64659/500000)⟩⟩, .regular ⟨.polynomial 13,[181, 173, 17, 6, 180, 24, 148],⟨areaIndex (3,5,7),true,(63147/250000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 171, 98, 41, 190, 16, 40],⟨areaIndex (0,3,8),true,(36253/250000)⟩⟩, .regular ⟨.polynomial 47,[0, 48, 14, 42, 25, 172, 107],⟨areaIndex (0,8,9),true,(270971/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 50, 169, 44, 183, 27, 108],⟨areaIndex (1,4,7),true,(7721/40000)⟩⟩, .regular ⟨.polynomial 49,[42, 50, 16, 45, 22, 174, 109],⟨areaIndex (1,8,9),true,(20281/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(20281/62500)⟩, ⟨areaIndex (1,4,7),true,(7721/40000)⟩, ⟨areaIndex (0,8,9),true,(270971/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(36253/250000)⟩, ⟨areaIndex (3,5,7),true,(63147/250000)⟩, ⟨areaIndex (0,3,7),true,(64659/500000)⟩,
   ⟨areaIndex (4,5,7),true,(286743/1000000)⟩, ⟨areaIndex (2,8,9),true,(97417/500000)⟩, ⟨areaIndex (4,5,8),true,(111389/500000)⟩,
   ⟨areaIndex (1,5,8),true,(46629/250000)⟩, ⟨areaIndex (0,5,8),true,(167573/1000000)⟩, ⟨areaIndex (2,3,4),true,(65311/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 50,[18, 178, 51, 171, 180, 6, 110],⟨areaIndex (4,7,9),true,(58071/500000)⟩⟩, .regular ⟨.polynomial 51,[25, 164, 179, 22, 2, 52, 48],⟨areaIndex (1,2,7),true,(277723/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[13, 165, 173, 53, 180, 20, 49],⟨areaIndex (2,3,7),true,(9109/62500)⟩⟩, .regular ⟨.polynomial 69,[181, 165, 41, 54, 22, 166, 50],⟨areaIndex (2,7,8),true,(80507/500000)⟩⟩,
   .regular ⟨.polynomial 19,[201, 165, 198, 177, 20, 3, 35],⟨areaIndex (0,7,9),true,(39751/200000)⟩⟩, .regular ⟨.polynomial 53,[30, 168, 191, 178, 51, 39, 115],⟨areaIndex (1,7,9),true,(97119/500000)⟩⟩,
   .regular ⟨.polynomial 21,[200, 16, 14],⟨areaIndex (0,4,5),true,(483351/1000000)⟩⟩, .regular ⟨.polynomial 54,[17, 9, 169],⟨areaIndex (0,5,9),true,(66443/125000)⟩⟩,
   .regular ⟨.polynomial 23,[6, 193, 5],⟨areaIndex (1,2,3),true,(516467/1000000)⟩⟩, .regular ⟨.polynomial 56,[18, 51, 173],⟨areaIndex (1,5,7),true,(447327/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[19, 10, 172],⟨areaIndex (1,5,9),true,(151003/250000)⟩⟩, .regular ⟨.polynomial 25,[189, 7, 49],⟨areaIndex (2,4,8),true,(40043/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(40043/100000)⟩, ⟨areaIndex (1,5,9),true,(151003/250000)⟩, ⟨areaIndex (1,5,7),true,(447327/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(516467/1000000)⟩, ⟨areaIndex (0,5,9),true,(66443/125000)⟩, ⟨areaIndex (0,4,5),true,(483351/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(97119/500000)⟩, ⟨areaIndex (0,7,9),true,(39751/200000)⟩, ⟨areaIndex (2,7,8),true,(80507/500000)⟩,
   ⟨areaIndex (2,3,7),true,(9109/62500)⟩, ⟨areaIndex (1,2,7),true,(277723/1000000)⟩, ⟨areaIndex (4,7,9),true,(58071/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 26,[187, 8, 176],⟨areaIndex (2,5,7),true,(173507/500000)⟩⟩, .regular ⟨.polynomial 27,[188, 20, 175],⟨areaIndex (2,5,9),true,(190417/500000)⟩⟩,
   .regular ⟨.polynomial 58,[20, 13, 177],⟨areaIndex (4,5,9),true,(99177/200000)⟩⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(100823/200000)⟩⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (4,5,9),false,(309583/500000)⟩⟩, .regular ⟨.polynomial 30,[8],⟨areaIndex (1,2,5),true,(516467/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[11],⟨areaIndex (0,2,5),true,(483351/1000000)⟩⟩, .regular ⟨.polynomial 59,[30],⟨areaIndex (2,4,5),false,(434689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[177, 28, 30, 214, 222, 34, 206],⟨areaIndex (1,3,8),true,(124119/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[178, 29, 31, 215, 58, 22, 11],⟨areaIndex (1,7,8),true,(89863/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[179, 30, 32, 216, 27, 193, 26],⟨areaIndex (3,7,8),true,(15333/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[177, 20, 208, 21, 224, 220, 35],⟨areaIndex (0,4,7),true,(119013/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(119013/500000)⟩, ⟨areaIndex (3,7,8),true,(15333/125000)⟩, ⟨areaIndex (1,7,8),true,(89863/500000)⟩,
   ⟨areaIndex (1,3,8),true,(124119/500000)⟩, ⟨areaIndex (2,4,5),false,(434689/500000)⟩, ⟨areaIndex (0,2,5),true,(483351/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(516467/1000000)⟩, ⟨areaIndex (4,5,9),false,(309583/500000)⟩, ⟨areaIndex (2,5,9),false,(100823/200000)⟩,
   ⟨areaIndex (4,5,9),true,(99177/200000)⟩, ⟨areaIndex (2,5,9),true,(190417/500000)⟩, ⟨areaIndex (2,5,7),true,(173507/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[178, 21, 209, 22, 37, 12, 126],⟨areaIndex (4,7,8),true,(74991/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[174, 189, 3, 34, 39, 197, 196],⟨areaIndex (3,4,8),true,(104097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[136, 30, 13, 23, 229, 228, 226],⟨areaIndex (0,1,7),true,(127597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[137, 31, 14, 24, 18, 9],⟨areaIndex (1,2,7),true,(280587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[138, 32, 15, 25, 208, 14],⟨areaIndex (2,7,9),true,(12097/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 35, 16, 207, 139, 201],⟨areaIndex (3,5,7),false,(51353/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[61, 5, 26, 208, 210, 199, 47],⟨areaIndex (3,7,9),true,(137069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[15, 193, 38, 206, 12, 23],⟨areaIndex (0,5,8),true,(187229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[16, 194, 39, 207, 14, 21],⟨areaIndex (1,5,8),true,(206707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[17, 195, 40, 208, 13, 48],⟨areaIndex (2,4,8),false,(104963/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[18, 196, 41, 209, 63, 19],⟨areaIndex (4,5,8),true,(114577/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[18, 198, 34, 41, 18],⟨areaIndex (4,5,7),false,(51253/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(51253/125000)⟩, ⟨areaIndex (4,5,8),true,(114577/500000)⟩, ⟨areaIndex (2,4,8),false,(104963/200000)⟩,
   ⟨areaIndex (1,5,8),true,(206707/1000000)⟩, ⟨areaIndex (0,5,8),true,(187229/1000000)⟩, ⟨areaIndex (3,7,9),true,(137069/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(51353/125000)⟩, ⟨areaIndex (2,7,9),true,(12097/125000)⟩, ⟨areaIndex (1,2,7),true,(280587/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(127597/1000000)⟩, ⟨areaIndex (3,4,8),true,(104097/1000000)⟩, ⟨areaIndex (4,7,8),true,(74991/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 33,[11, 200],⟨areaIndex (2,4,5),true,(93729/125000)⟩⟩, .regular ⟨.polynomial 34,[42, 32, 6],⟨areaIndex (0,3,9),true,(232571/500000)⟩⟩,
   .regular ⟨.polynomial 70,[232, 6, 3],⟨areaIndex (0,4,5),true,(509383/1000000)⟩⟩, .regular ⟨.polynomial 60,[15, 34, 38],⟨areaIndex (0,4,9),true,(552923/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[8, 42, 202],⟨areaIndex (0,5,9),true,(689/1250)⟩⟩, .regular ⟨.polynomial 62,[13, 226, 38],⟨areaIndex (1,2,3),true,(519331/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 43, 220],⟨areaIndex (1,2,4),true,(141653/250000)⟩⟩, .regular ⟨.polynomial 37,[228, 37, 12],⟨areaIndex (1,3,9),true,(424307/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 22, 208],⟨areaIndex (1,5,7),true,(479433/1000000)⟩⟩, .regular ⟨.polynomial 63,[12, 45, 207],⟨areaIndex (1,5,9),true,(624203/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[43, 33, 50],⟨areaIndex (2,3,5),true,(372673/500000)⟩⟩, .regular ⟨.polynomial 39,[225, 43, 22],⟨areaIndex (2,4,8),true,(100999/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(100999/250000)⟩, ⟨areaIndex (2,3,5),true,(372673/500000)⟩, ⟨areaIndex (1,5,9),true,(624203/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(479433/1000000)⟩, ⟨areaIndex (1,3,9),true,(424307/1000000)⟩, ⟨areaIndex (1,2,4),true,(141653/250000)⟩,
   ⟨areaIndex (1,2,3),true,(519331/1000000)⟩, ⟨areaIndex (0,5,9),true,(689/1250)⟩, ⟨areaIndex (0,4,9),true,(552923/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(509383/1000000)⟩, ⟨areaIndex (0,3,9),true,(232571/500000)⟩, ⟨areaIndex (2,4,5),true,(93729/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 40,[52, 17, 211],⟨areaIndex (3,5,9),true,(482657/1000000)⟩⟩, .regular ⟨.polynomial 41,[26, 18, 210],⟨areaIndex (3,8,9),true,(352733/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[247, 225, 31, 2, 30],⟨areaIndex (0,2,8),true,(75231/250000)⟩⟩, .regular ⟨.polynomial 2,[62, 37, 231, 14, 161],⟨areaIndex (2,4,9),true,(13173/100000)⟩⟩,
   .regular ⟨.polynomial 65,[238, 223, 237, 224, 22],⟨areaIndex (1,3,4),true,(18661/100000)⟩⟩, .regular ⟨.polynomial 71,[14, 224, 29, 225, 17],⟨areaIndex (0,3,4),true,(42381/250000)⟩⟩,
   .regular ⟨.polynomial 43,[17, 223, 2, 226, 37],⟨areaIndex (2,3,4),true,(33103/250000)⟩⟩, .regular ⟨.polynomial 68,[36, 217, 14, 230, 39],⟨areaIndex (0,5,8),true,(38171/200000)⟩⟩,
   .regular ⟨.polynomial 72,[38, 218, 10, 231, 40],⟨areaIndex (1,5,8),true,(3288/15625)⟩⟩, .regular ⟨.polynomial 7,[20, 219, 232, 42, 41],⟨areaIndex (4,5,8),true,(57453/250000)⟩⟩,
   .regular ⟨.polynomial 10,[233, 18, 220, 255, 44, 252, 215],⟨areaIndex (2,8,9),true,(39631/200000)⟩⟩, .regular ⟨.polynomial 46,[22, 244, 46, 6, 237, 245, 213],⟨areaIndex (4,5,7),true,(145897/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(145897/500000)⟩, ⟨areaIndex (2,8,9),true,(39631/200000)⟩, ⟨areaIndex (4,5,8),true,(57453/250000)⟩,
   ⟨areaIndex (1,5,8),true,(3288/15625)⟩, ⟨areaIndex (0,5,8),true,(38171/200000)⟩, ⟨areaIndex (2,3,4),true,(33103/250000)⟩,
   ⟨areaIndex (0,3,4),true,(42381/250000)⟩, ⟨areaIndex (1,3,4),true,(18661/100000)⟩, ⟨areaIndex (2,4,9),true,(13173/100000)⟩,
   ⟨areaIndex (0,2,8),true,(75231/250000)⟩, ⟨areaIndex (3,8,9),true,(352733/1000000)⟩, ⟨areaIndex (3,5,9),true,(482657/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 13,[246, 238, 15, 5, 245, 23, 213],⟨areaIndex (3,5,7),true,(260309/1000000)⟩⟩, .regular ⟨.polynomial 15,[7, 236, 35, 42, 255, 14, 41],⟨areaIndex (0,3,8),true,(155741/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 48, 12, 43, 24, 237, 172],⟨areaIndex (0,8,9),true,(150531/500000)⟩⟩, .regular ⟨.polynomial 16,[10, 50, 234, 45, 248, 26, 173],⟨areaIndex (1,4,7),true,(201237/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[43, 50, 14, 46, 20, 239, 174],⟨areaIndex (1,8,9),true,(21787/62500)⟩⟩, .regular ⟨.polynomial 73,[268, 236, 262, 250, 266, 62, 218],⟨areaIndex (0,3,7),true,(16323/125000)⟩⟩,
   .regular ⟨.polynomial 50,[17, 244, 52, 237, 246, 6, 176],⟨areaIndex (4,7,9),true,(59229/500000)⟩⟩, .regular ⟨.polynomial 74,[268, 229, 261, 21, 167, 52, 222],⟨areaIndex (1,4,8),true,(71233/500000)⟩⟩,
   .regular ⟨.polynomial 51,[25, 231, 246, 22, 4, 54, 51],⟨areaIndex (1,2,7),true,(151319/500000)⟩⟩, .regular ⟨.polynomial 52,[14, 232, 240, 55, 247, 20, 52],⟨areaIndex (2,3,7),true,(74793/500000)⟩⟩,
   .regular ⟨.polynomial 69,[248, 232, 45, 56, 22, 233, 53],⟨areaIndex (2,7,8),true,(1669/10000)⟩⟩, .regular ⟨.polynomial 19,[268, 232, 265, 42, 20, 4, 37],⟨areaIndex (0,7,9),true,(6609/31250)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(6609/31250)⟩, ⟨areaIndex (2,7,8),true,(1669/10000)⟩, ⟨areaIndex (2,3,7),true,(74793/500000)⟩,
   ⟨areaIndex (1,2,7),true,(151319/500000)⟩, ⟨areaIndex (1,4,8),true,(71233/500000)⟩, ⟨areaIndex (4,7,9),true,(59229/500000)⟩,
   ⟨areaIndex (0,3,7),true,(16323/125000)⟩, ⟨areaIndex (1,8,9),true,(21787/62500)⟩, ⟨areaIndex (1,4,7),true,(201237/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(150531/500000)⟩, ⟨areaIndex (0,3,8),true,(155741/1000000)⟩, ⟨areaIndex (3,5,7),true,(260309/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 53,[30, 235, 258, 43, 54, 41, 182],⟨areaIndex (1,7,9),true,(209333/1000000)⟩⟩, .regular ⟨.polynomial 21,[267, 17, 15],⟨areaIndex (0,4,5),true,(513667/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[18, 11, 236],⟨areaIndex (0,5,9),true,(584917/1000000)⟩⟩, .regular ⟨.polynomial 23,[6, 260, 5],⟨areaIndex (1,2,3),true,(68153/125000)⟩⟩,
   .regular ⟨.polynomial 55,[7, 12, 254],⟨areaIndex (1,2,4),true,(191/320)⟩⟩, .regular ⟨.polynomial 75,[13, 4, 10],⟨areaIndex (1,4,9),true,(132257/250000)⟩⟩,
   .regular ⟨.polynomial 56,[21, 56, 242],⟨areaIndex (1,5,7),true,(241579/500000)⟩⟩, .regular ⟨.polynomial 57,[22, 14, 241],⟨areaIndex (1,5,9),true,(81503/125000)⟩⟩,
   .regular ⟨.polynomial 76,[10, 67, 19],⟨areaIndex (2,3,5),true,(756909/1000000)⟩⟩, .regular ⟨.polynomial 24,[11, 10, 58],⟨areaIndex (2,3,8),true,(8783/20000)⟩⟩,
   .regular ⟨.polynomial 25,[260, 11, 57],⟨areaIndex (2,4,8),true,(204941/500000)⟩⟩, .regular ⟨.polynomial 26,[258, 12, 247],⟨areaIndex (2,5,7),true,(3529/10000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(3529/10000)⟩, ⟨areaIndex (2,4,8),true,(204941/500000)⟩, ⟨areaIndex (2,3,8),true,(8783/20000)⟩,
   ⟨areaIndex (2,3,5),true,(756909/1000000)⟩, ⟨areaIndex (1,5,9),true,(81503/125000)⟩, ⟨areaIndex (1,5,7),true,(241579/500000)⟩,
   ⟨areaIndex (1,4,9),true,(132257/250000)⟩, ⟨areaIndex (1,2,4),true,(191/320)⟩, ⟨areaIndex (1,2,3),true,(68153/125000)⟩,
   ⟨areaIndex (0,5,9),true,(584917/1000000)⟩, ⟨areaIndex (0,4,5),true,(513667/1000000)⟩, ⟨areaIndex (1,7,9),true,(209333/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 27,[259, 25, 246],⟨areaIndex (2,5,9),true,(76831/200000)⟩⟩, .regular ⟨.polynomial 28,[24, 54, 248],⟨areaIndex (3,5,9),true,(245189/500000)⟩⟩,
   .regular ⟨.polynomial 58,[26, 19, 249],⟨areaIndex (4,5,9),true,(125813/250000)⟩⟩, .regular ⟨.polynomial 77,[50],⟨areaIndex (2,4,9),false,(31271/125000)⟩⟩,
   .regular ⟨.polynomial 29,[1],⟨areaIndex (2,5,9),false,(124187/250000)⟩⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (4,5,9),false,(123169/200000)⟩⟩,
   .regular ⟨.polynomial 30,[14],⟨areaIndex (1,2,5),true,(68153/125000)⟩⟩, .regular ⟨.polynomial 31,[17],⟨areaIndex (0,2,5),true,(513667/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[37],⟨areaIndex (2,4,5),false,(216897/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[250, 35, 37, 287, 295, 40, 279],⟨areaIndex (1,3,8),true,(250129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[251, 36, 38, 288, 67, 30, 15],⟨areaIndex (1,7,8),true,(23569/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[252, 37, 39, 289, 29, 266, 34],⟨areaIndex (3,7,8),true,(1243/10000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(1243/10000)⟩, ⟨areaIndex (1,7,8),true,(23569/125000)⟩, ⟨areaIndex (1,3,8),true,(250129/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(216897/250000)⟩, ⟨areaIndex (0,2,5),true,(513667/1000000)⟩, ⟨areaIndex (1,2,5),true,(68153/125000)⟩,
   ⟨areaIndex (4,5,9),false,(123169/200000)⟩, ⟨areaIndex (2,5,9),false,(124187/250000)⟩, ⟨areaIndex (2,4,9),false,(31271/125000)⟩,
   ⟨areaIndex (4,5,9),true,(125813/250000)⟩, ⟨areaIndex (3,5,9),true,(245189/500000)⟩, ⟨areaIndex (2,5,9),true,(76831/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[250, 26, 281, 27, 297, 293, 42],⟨areaIndex (0,4,7),true,(244249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[251, 27, 282, 28, 197, 46, 35],⟨areaIndex (0,7,8),true,(152209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[252, 28, 283, 29, 30, 15, 72],⟨areaIndex (4,7,8),true,(2396/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[248, 263, 4, 42, 46, 271, 270],⟨areaIndex (3,4,8),true,(10473/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[210, 39, 16, 30, 303, 302, 300],⟨areaIndex (0,1,7),true,(16023/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[211, 40, 17, 31, 281, 16],⟨areaIndex (2,7,9),true,(99541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 42, 18, 280, 212, 274],⟨areaIndex (3,5,7),false,(50377/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[69, 4, 32, 281, 283, 272, 53],⟨areaIndex (3,7,9),true,(69513/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[15, 266, 45, 279, 12, 29],⟨areaIndex (0,5,8),true,(102837/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[16, 267, 46, 280, 14, 25],⟨areaIndex (1,5,8),true,(44829/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[17, 268, 47, 281, 216, 286],⟨areaIndex (2,3,8),false,(68747/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[18, 269, 48, 282, 14, 55],⟨areaIndex (2,4,8),false,(518071/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(518071/1000000)⟩, ⟨areaIndex (2,3,8),false,(68747/125000)⟩, ⟨areaIndex (1,5,8),true,(44829/200000)⟩,
   ⟨areaIndex (0,5,8),true,(102837/500000)⟩, ⟨areaIndex (3,7,9),true,(69513/500000)⟩, ⟨areaIndex (3,5,7),false,(50377/125000)⟩,
   ⟨areaIndex (2,7,9),true,(99541/1000000)⟩, ⟨areaIndex (0,1,7),true,(16023/125000)⟩, ⟨areaIndex (3,4,8),true,(10473/100000)⟩,
   ⟨areaIndex (4,7,8),true,(2396/15625)⟩, ⟨areaIndex (0,7,8),true,(152209/1000000)⟩, ⟨areaIndex (0,4,7),true,(244249/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[19, 270, 49, 283, 27, 22],⟨areaIndex (3,5,8),true,(116757/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[20, 271, 50, 284, 72, 22],⟨areaIndex (4,5,8),true,(234599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,9, false⟩,[21, 272, 51, 285, 22, 20],⟨areaIndex (4,8,9),false,(432087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[21, 274, 44, 51, 21],⟨areaIndex (4,5,7),false,(404387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,9, false⟩,[1, 273, 45, 13, 34, 47],⟨areaIndex (1,7,9),true,(26179/125000)⟩⟩, .regular ⟨.polynomial 33,[14, 277],⟨areaIndex (2,4,5),true,(376597/500000)⟩⟩,
   .regular ⟨.polynomial 34,[48, 42, 10],⟨areaIndex (0,3,9),true,(240549/500000)⟩⟩, .regular ⟨.polynomial 70,[309, 10, 5],⟨areaIndex (0,4,5),true,(533273/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[19, 44, 49],⟨areaIndex (0,4,9),true,(114839/200000)⟩⟩, .regular ⟨.polynomial 61,[12, 54, 279],⟨areaIndex (0,5,9),true,(74967/125000)⟩⟩,
   .regular ⟨.polynomial 37,[303, 5, 14],⟨areaIndex (1,3,9),true,(220729/500000)⟩⟩, .regular ⟨.polynomial 78,[51, 13, 9],⟨areaIndex (1,4,5),true,(60121/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(60121/100000)⟩, ⟨areaIndex (1,3,9),true,(220729/500000)⟩, ⟨areaIndex (0,5,9),true,(74967/125000)⟩,
   ⟨areaIndex (0,4,9),true,(114839/200000)⟩, ⟨areaIndex (0,4,5),true,(533273/1000000)⟩, ⟨areaIndex (0,3,9),true,(240549/500000)⟩,
   ⟨areaIndex (2,4,5),true,(376597/500000)⟩, ⟨areaIndex (1,7,9),true,(26179/125000)⟩, ⟨areaIndex (4,5,7),false,(404387/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(432087/1000000)⟩, ⟨areaIndex (4,5,8),true,(234599/1000000)⟩, ⟨areaIndex (3,5,8),true,(116757/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 63,[14, 55, 282],⟨areaIndex (1,5,9),true,(665737/1000000)⟩⟩, .regular ⟨.polynomial 79,[39, 296, 12],⟨areaIndex (2,3,5),true,(23927/31250)⟩⟩,
   .regular ⟨.polynomial 39,[300, 51, 23],⟨areaIndex (2,4,8),true,(103311/250000)⟩⟩, .regular ⟨.polynomial 40,[62, 19, 286],⟨areaIndex (3,5,9),true,(98467/200000)⟩⟩,
   .regular ⟨.polynomial 41,[28, 20, 285],⟨areaIndex (3,8,9),true,(178163/500000)⟩⟩, .regular ⟨.polynomial 42,[322, 300, 33, 2, 32],⟨areaIndex (0,2,8),true,(321137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[71, 41, 306, 12, 236],⟨areaIndex (2,4,9),true,(133311/1000000)⟩⟩, .regular ⟨.polynomial 65,[313, 298, 312, 299, 24],⟨areaIndex (1,3,4),true,(7609/40000)⟩⟩,
   .regular ⟨.polynomial 71,[12, 299, 31, 300, 16],⟨areaIndex (0,3,4),true,(44703/250000)⟩⟩, .regular ⟨.polynomial 43,[15, 298, 2, 301, 39],⟨areaIndex (2,3,4),true,(8367/62500)⟩⟩,
   .regular ⟨.polynomial 68,[38, 292, 12, 305, 41],⟨areaIndex (0,5,8),true,(3257/15625)⟩⟩, .regular ⟨.polynomial 72,[40, 293, 10, 306, 42],⟨areaIndex (1,5,8),true,(226713/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(226713/1000000)⟩, ⟨areaIndex (0,5,8),true,(3257/15625)⟩, ⟨areaIndex (2,3,4),true,(8367/62500)⟩,
   ⟨areaIndex (0,3,4),true,(44703/250000)⟩, ⟨areaIndex (1,3,4),true,(7609/40000)⟩, ⟨areaIndex (2,4,9),true,(133311/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(321137/1000000)⟩, ⟨areaIndex (3,8,9),true,(178163/500000)⟩, ⟨areaIndex (3,5,9),true,(98467/200000)⟩,
   ⟨areaIndex (2,4,8),true,(103311/250000)⟩, ⟨areaIndex (2,3,5),true,(23927/31250)⟩, ⟨areaIndex (1,5,9),true,(665737/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 7,[18, 294, 307, 45, 43],⟨areaIndex (4,5,8),true,(58807/250000)⟩⟩, .regular ⟨.polynomial 10,[308, 16, 295, 330, 48, 327, 290],⟨areaIndex (2,8,9),true,(100557/500000)⟩⟩,
   .regular ⟨.polynomial 46,[20, 319, 50, 6, 312, 320, 288],⟨areaIndex (4,5,7),true,(147833/500000)⟩⟩, .regular ⟨.polynomial 80,[37, 8, 296, 332, 72, 313, 27],⟨areaIndex (0,7,9),true,(221273/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 311, 36, 44, 330, 14, 43],⟨areaIndex (0,3,8),true,(10203/62500)⟩⟩, .regular ⟨.polynomial 47,[0, 52, 12, 45, 22, 312, 247],⟨areaIndex (0,8,9),true,(20017/62500)⟩⟩,
   .regular ⟨.polynomial 16,[10, 54, 309, 47, 323, 24, 248],⟨areaIndex (1,4,7),true,(51787/250000)⟩⟩, .regular ⟨.polynomial 49,[45, 54, 14, 48, 20, 314, 249],⟨areaIndex (1,8,9),true,(365403/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[343, 311, 337, 325, 341, 70, 293],⟨areaIndex (0,3,7),true,(131469/1000000)⟩⟩, .regular ⟨.polynomial 81,[27, 326, 21, 71, 50, 312, 294],⟨areaIndex (3,5,7),true,(272537/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[17, 320, 8, 313, 322, 43, 35],⟨areaIndex (4,7,9),true,(1878/15625)⟩⟩, .regular ⟨.polynomial 74,[344, 305, 337, 22, 243, 56, 298],⟨areaIndex (1,4,8),true,(147713/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(147713/1000000)⟩, ⟨areaIndex (4,7,9),true,(1878/15625)⟩, ⟨areaIndex (3,5,7),true,(272537/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(131469/1000000)⟩, ⟨areaIndex (1,8,9),true,(365403/1000000)⟩, ⟨areaIndex (1,4,7),true,(51787/250000)⟩,
   ⟨areaIndex (0,8,9),true,(20017/62500)⟩, ⟨areaIndex (0,3,8),true,(10203/62500)⟩, ⟨areaIndex (0,7,9),true,(221273/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(147833/500000)⟩, ⟨areaIndex (2,8,9),true,(100557/500000)⟩, ⟨areaIndex (4,5,8),true,(58807/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 51,[67, 307, 322, 23, 5, 59, 54],⟨areaIndex (1,2,7),true,(63977/200000)⟩⟩, .regular ⟨.polynomial 52,[15, 308, 316, 60, 323, 21, 55],⟨areaIndex (2,3,7),true,(2384/15625)⟩⟩,
   .regular ⟨.polynomial 69,[324, 308, 47, 61, 23, 309, 56],⟨areaIndex (2,7,8),true,(86051/500000)⟩⟩, .regular ⟨.polynomial 53,[71, 310, 333, 45, 56, 43, 257],⟨areaIndex (1,7,9),true,(10987/50000)⟩⟩,
   .regular ⟨.polynomial 21,[342, 17, 15],⟨areaIndex (0,4,5),true,(134169/250000)⟩⟩, .regular ⟨.polynomial 54,[18, 11, 311],⟨areaIndex (0,5,9),true,(15543/25000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 335, 4],⟨areaIndex (1,2,3),true,(565461/1000000)⟩⟩, .regular ⟨.polynomial 55,[6, 12, 329],⟨areaIndex (1,2,4),true,(620033/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[13, 4, 9],⟨areaIndex (1,4,9),true,(13677/25000)⟩⟩, .regular ⟨.polynomial 56,[21, 58, 317],⟨areaIndex (1,5,7),true,(101653/200000)⟩⟩,
   .regular ⟨.polynomial 57,[22, 14, 316],⟨areaIndex (1,5,9),true,(171279/250000)⟩⟩, .regular ⟨.polynomial 76,[9, 71, 13],⟨areaIndex (2,3,5),true,(778013/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(778013/1000000)⟩, ⟨areaIndex (1,5,9),true,(171279/250000)⟩, ⟨areaIndex (1,5,7),true,(101653/200000)⟩,
   ⟨areaIndex (1,4,9),true,(13677/25000)⟩, ⟨areaIndex (1,2,4),true,(620033/1000000)⟩, ⟨areaIndex (1,2,3),true,(565461/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(15543/25000)⟩, ⟨areaIndex (0,4,5),true,(134169/250000)⟩, ⟨areaIndex (1,7,9),true,(10987/50000)⟩,
   ⟨areaIndex (2,7,8),true,(86051/500000)⟩, ⟨areaIndex (2,3,7),true,(2384/15625)⟩, ⟨areaIndex (1,2,7),true,(63977/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 24,[10, 9, 60],⟨areaIndex (2,3,8),true,(224489/500000)⟩⟩, .regular ⟨.polynomial 25,[335, 10, 58],⟨areaIndex (2,4,8),true,(209223/500000)⟩⟩,
   .regular ⟨.polynomial 26,[333, 11, 322],⟨areaIndex (2,5,7),true,(179051/500000)⟩⟩, .regular ⟨.polynomial 27,[334, 25, 321],⟨areaIndex (2,5,9),true,(193557/500000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 56, 323],⟨areaIndex (3,5,9),true,(504563/1000000)⟩⟩, .regular ⟨.polynomial 58,[26, 18, 324],⟨areaIndex (4,5,9),true,(254429/500000)⟩⟩,
   .regular ⟨.polynomial 77,[48],⟨areaIndex (2,4,9),false,(123403/500000)⟩⟩, .regular ⟨.polynomial 29,[1],⟨areaIndex (2,5,9),false,(245571/500000)⟩⟩,
   .regular ⟨.polynomial 29,[4],⟨areaIndex (4,5,9),false,(306443/500000)⟩⟩, .regular ⟨.polynomial 30,[14],⟨areaIndex (1,2,5),true,(565461/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[17],⟨areaIndex (0,2,5),true,(134169/250000)⟩⟩, .regular ⟨.polynomial 59,[37],⟨areaIndex (2,4,5),false,(54133/62500)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(54133/62500)⟩, ⟨areaIndex (0,2,5),true,(134169/250000)⟩, ⟨areaIndex (1,2,5),true,(565461/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(306443/500000)⟩, ⟨areaIndex (2,5,9),false,(245571/500000)⟩, ⟨areaIndex (2,4,9),false,(123403/500000)⟩,
   ⟨areaIndex (4,5,9),true,(254429/500000)⟩, ⟨areaIndex (3,5,9),true,(504563/1000000)⟩, ⟨areaIndex (2,5,9),true,(193557/500000)⟩,
   ⟨areaIndex (2,5,7),true,(179051/500000)⟩, ⟨areaIndex (2,4,8),true,(209223/500000)⟩, ⟨areaIndex (2,3,8),true,(224489/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[325, 35, 37, 362, 370, 40, 354],⟨areaIndex (1,3,8),true,(31397/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[326, 36, 38, 363, 68, 30, 15],⟨areaIndex (1,7,8),true,(122/625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[327, 37, 39, 364, 29, 341, 28],⟨areaIndex (3,7,8),true,(3947/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[325, 25, 356, 26, 372, 368, 42],⟨areaIndex (0,4,7),true,(31269/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[326, 26, 357, 27, 272, 46, 35],⟨areaIndex (0,7,8),true,(79853/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[327, 27, 358, 28, 29, 15, 73],⟨areaIndex (4,7,8),true,(156219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[323, 338, 4, 42, 46, 346, 345],⟨areaIndex (3,4,8),true,(105183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[285, 33, 16, 29, 378, 377, 375],⟨areaIndex (0,1,7),true,(128703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, false⟩,[8, 41, 17, 354, 335, 333],⟨areaIndex (0,5,7),false,(690047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 42, 18, 355, 287, 349],⟨areaIndex (3,5,7),false,(1238/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, false⟩,[10, 45, 353, 20, 51, 18],⟨areaIndex (2,8,9),true,(201337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[11, 46, 354, 21, 289, 351],⟨areaIndex (3,5,8),false,(180717/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(180717/500000)⟩, ⟨areaIndex (2,8,9),true,(201337/1000000)⟩, ⟨areaIndex (3,5,7),false,(1238/3125)⟩,
   ⟨areaIndex (0,5,7),false,(690047/1000000)⟩, ⟨areaIndex (0,1,7),true,(128703/1000000)⟩, ⟨areaIndex (3,4,8),true,(105183/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(156219/1000000)⟩, ⟨areaIndex (0,7,8),true,(79853/500000)⟩, ⟨areaIndex (0,4,7),true,(31269/125000)⟩,
   ⟨areaIndex (3,7,8),true,(3947/31250)⟩, ⟨areaIndex (1,7,8),true,(122/625)⟩, ⟨areaIndex (1,3,8),true,(31397/125000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[72, 6, 33, 358, 360, 349, 55],⟨areaIndex (3,7,9),true,(14027/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[17, 343, 2, 356, 14, 31],⟨areaIndex (0,5,8),true,(219347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[18, 344, 3, 357, 16, 27],⟨areaIndex (1,5,8),true,(118401/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[19, 345, 4, 358, 293, 363],⟨areaIndex (2,3,8),false,(545901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[20, 346, 5, 359, 16, 57],⟨areaIndex (2,4,8),false,(4103/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[21, 347, 6, 360, 21],⟨areaIndex (2,8,9),false,(152571/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[22, 348, 7, 361, 30, 25],⟨areaIndex (3,5,8),true,(242861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[23, 349, 8, 362, 73, 25],⟨areaIndex (4,5,8),true,(9559/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,9, false⟩,[24, 350, 9, 363, 25, 23],⟨areaIndex (4,8,9),false,(85503/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[24, 352, 46, 54, 24],⟨areaIndex (4,5,7),false,(199847/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,9, false⟩,[1, 351, 47, 16, 37, 50],⟨areaIndex (1,7,9),true,(221739/1000000)⟩⟩, .regular ⟨.polynomial 33,[17, 355],⟨areaIndex (2,4,5),true,(756069/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(756069/1000000)⟩, ⟨areaIndex (1,7,9),true,(221739/1000000)⟩, ⟨areaIndex (4,5,7),false,(199847/500000)⟩,
   ⟨areaIndex (4,8,9),false,(85503/200000)⟩, ⟨areaIndex (4,5,8),true,(9559/40000)⟩, ⟨areaIndex (3,5,8),true,(242861/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(152571/500000)⟩, ⟨areaIndex (2,4,8),false,(4103/8000)⟩, ⟨areaIndex (2,3,8),false,(545901/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(118401/500000)⟩, ⟨areaIndex (0,5,8),true,(219347/1000000)⟩, ⟨areaIndex (3,7,9),true,(14027/100000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 34,[51, 56, 11],⟨areaIndex (0,3,9),true,(123253/250000)⟩⟩, .regular ⟨.polynomial 70,[387, 11, 5],⟨areaIndex (0,4,5),true,(275661/500000)⟩⟩,
   .regular ⟨.polynomial 61,[12, 56, 356],⟨areaIndex (0,5,9),true,(632619/1000000)⟩⟩, .regular ⟨.polynomial 37,[380, 4, 14],⟨areaIndex (1,3,9),true,(455009/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[52, 13, 8],⟨areaIndex (1,4,5),true,(62349/100000)⟩⟩, .regular ⟨.polynomial 63,[14, 57, 359],⟨areaIndex (1,5,9),true,(139041/200000)⟩⟩,
   .regular ⟨.polynomial 79,[41, 373, 11],⟨areaIndex (2,3,5),true,(784839/1000000)⟩⟩, .regular ⟨.polynomial 83,[53, 52, 28],⟨areaIndex (2,3,8),true,(225491/500000)⟩⟩,
   .regular ⟨.polynomial 39,[378, 53, 26],⟨areaIndex (2,4,8),true,(421321/1000000)⟩⟩, .regular ⟨.polynomial 84,[376, 22, 363],⟨areaIndex (2,5,9),true,(387337/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[60, 21, 365],⟨areaIndex (3,5,9),true,(505807/1000000)⟩⟩, .regular ⟨.polynomial 41,[32, 22, 364],⟨areaIndex (3,8,9),true,(179787/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(179787/500000)⟩, ⟨areaIndex (3,5,9),true,(505807/1000000)⟩, ⟨areaIndex (2,5,9),true,(387337/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(421321/1000000)⟩, ⟨areaIndex (2,3,8),true,(225491/500000)⟩, ⟨areaIndex (2,3,5),true,(784839/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(139041/200000)⟩, ⟨areaIndex (1,4,5),true,(62349/100000)⟩, ⟨areaIndex (1,3,9),true,(455009/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(632619/1000000)⟩, ⟨areaIndex (0,4,5),true,(275661/500000)⟩, ⟨areaIndex (0,3,9),true,(123253/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 85,[30, 61, 365],⟨areaIndex (4,8,9),true,(369411/1000000)⟩⟩, .regular ⟨.polynomial 2,[75, 3, 385, 13, 315],⟨areaIndex (2,4,9),true,(67347/500000)⟩⟩,
   .regular ⟨.polynomial 65,[392, 377, 391, 378, 28],⟨areaIndex (1,3,4),true,(193517/1000000)⟩⟩, .regular ⟨.polynomial 71,[13, 378, 35, 379, 17],⟨areaIndex (0,3,4),true,(37297/200000)⟩⟩,
   .regular ⟨.polynomial 43,[16, 377, 2, 380, 43],⟨areaIndex (2,3,4),true,(27033/200000)⟩⟩, .regular ⟨.polynomial 68,[42, 371, 14, 384, 45],⟨areaIndex (0,5,8),true,(221411/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[44, 372, 12, 385, 46],⟨areaIndex (1,5,8),true,(29839/125000)⟩⟩, .regular ⟨.polynomial 86,[11, 373, 386, 7, 31],⟨areaIndex (2,8,9),true,(104281/500000)⟩⟩,
   .regular ⟨.polynomial 86,[12, 374, 387, 8, 26],⟨areaIndex (3,5,8),true,(123519/500000)⟩⟩, .regular ⟨.polynomial 87,[12, 375, 388, 8, 27],⟨areaIndex (4,5,8),true,(60249/250000)⟩⟩,
   .regular ⟨.polynomial 46,[22, 399, 55, 7, 392, 400, 368],⟨areaIndex (4,5,7),true,(37397/125000)⟩⟩, .regular ⟨.polynomial 88,[45, 395, 376, 64, 75, 69, 31],⟨areaIndex (1,7,9),true,(115857/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(115857/500000)⟩, ⟨areaIndex (4,5,7),true,(37397/125000)⟩, ⟨areaIndex (4,5,8),true,(60249/250000)⟩,
   ⟨areaIndex (3,5,8),true,(123519/500000)⟩, ⟨areaIndex (2,8,9),true,(104281/500000)⟩, ⟨areaIndex (1,5,8),true,(29839/125000)⟩,
   ⟨areaIndex (0,5,8),true,(221411/1000000)⟩, ⟨areaIndex (2,3,4),true,(27033/200000)⟩, ⟨areaIndex (0,3,4),true,(37297/200000)⟩,
   ⟨areaIndex (1,3,4),true,(193517/1000000)⟩, ⟨areaIndex (2,4,9),true,(67347/500000)⟩, ⟨areaIndex (4,8,9),true,(369411/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 80,[43, 10, 377, 413, 78, 394, 31],⟨areaIndex (0,7,9),true,(229377/1000000)⟩⟩, .regular ⟨.polynomial 15,[9, 392, 42, 50, 411, 18, 49],⟨areaIndex (0,3,8),true,(169469/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 16, 14, 51, 25, 393, 328],⟨areaIndex (0,8,9),true,(67137/200000)⟩⟩, .regular ⟨.polynomial 89,[47, 394, 45, 52, 413, 60, 51],⟨areaIndex (0,7,8),true,(40527/250000)⟩⟩,
   .regular ⟨.polynomial 16,[13, 61, 391, 54, 405, 28, 330],⟨areaIndex (1,4,7),true,(52977/250000)⟩⟩, .regular ⟨.polynomial 49,[52, 19, 17, 55, 25, 396, 331],⟨areaIndex (1,8,9),true,(378093/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[425, 393, 419, 407, 423, 76, 375],⟨areaIndex (0,3,7),true,(66079/500000)⟩⟩, .regular ⟨.polynomial 81,[31, 408, 26, 77, 57, 394, 376],⟨areaIndex (3,5,7),true,(282041/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[20, 402, 12, 395, 404, 50, 40],⟨areaIndex (4,7,9),true,(123401/1000000)⟩⟩, .regular ⟨.polynomial 74,[426, 387, 419, 27, 325, 63, 380],⟨areaIndex (1,4,8),true,(3787/25000)⟩⟩,
   .regular ⟨.polynomial 51,[74, 389, 404, 28, 5, 24, 61],⟨areaIndex (1,2,7),true,(333499/1000000)⟩⟩, .regular ⟨.polynomial 52,[18, 390, 398, 25, 405, 24, 62],⟨areaIndex (2,3,7),true,(39009/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(39009/250000)⟩, ⟨areaIndex (1,2,7),true,(333499/1000000)⟩, ⟨areaIndex (1,4,8),true,(3787/25000)⟩,
   ⟨areaIndex (4,7,9),true,(123401/1000000)⟩, ⟨areaIndex (3,5,7),true,(282041/1000000)⟩, ⟨areaIndex (0,3,7),true,(66079/500000)⟩,
   ⟨areaIndex (1,8,9),true,(378093/1000000)⟩, ⟨areaIndex (1,4,7),true,(52977/250000)⟩, ⟨areaIndex (0,7,8),true,(40527/250000)⟩,
   ⟨areaIndex (0,8,9),true,(67137/200000)⟩, ⟨areaIndex (0,3,8),true,(169469/1000000)⟩, ⟨areaIndex (0,7,9),true,(229377/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 69,[406, 390, 54, 26, 27, 391, 63],⟨areaIndex (2,7,8),true,(44193/250000)⟩⟩, .regular ⟨.polynomial 21,[423, 19, 15],⟨areaIndex (0,4,5),true,(555407/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[58, 13, 5],⟨areaIndex (0,4,9),true,(60293/100000)⟩⟩, .regular ⟨.polynomial 54,[21, 12, 393],⟨areaIndex (0,5,9),true,(40631/62500)⟩⟩,
   .regular ⟨.polynomial 23,[5, 417, 4],⟨areaIndex (1,2,3),true,(116507/200000)⟩⟩, .regular ⟨.polynomial 55,[6, 12, 411],⟨areaIndex (1,2,4),true,(638407/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[65, 23, 21],⟨areaIndex (1,3,5),true,(368463/500000)⟩⟩, .regular ⟨.polynomial 92,[9, 24, 21],⟨areaIndex (1,4,5),true,(157797/250000)⟩⟩,
   .regular ⟨.polynomial 75,[15, 20, 11],⟨areaIndex (1,4,9),true,(567023/1000000)⟩⟩, .regular ⟨.polynomial 56,[26, 67, 401],⟨areaIndex (1,5,7),true,(8233/15625)⟩⟩,
   .regular ⟨.polynomial 57,[27, 16, 400],⟨areaIndex (1,5,9),true,(141961/200000)⟩⟩, .regular ⟨.polynomial 76,[11, 80, 15],⟨areaIndex (2,3,5),true,(796179/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(796179/1000000)⟩, ⟨areaIndex (1,5,9),true,(141961/200000)⟩, ⟨areaIndex (1,5,7),true,(8233/15625)⟩,
   ⟨areaIndex (1,4,9),true,(567023/1000000)⟩, ⟨areaIndex (1,4,5),true,(157797/250000)⟩, ⟨areaIndex (1,3,5),true,(368463/500000)⟩,
   ⟨areaIndex (1,2,4),true,(638407/1000000)⟩, ⟨areaIndex (1,2,3),true,(116507/200000)⟩, ⟨areaIndex (0,5,9),true,(40631/62500)⟩,
   ⟨areaIndex (0,4,9),true,(60293/100000)⟩, ⟨areaIndex (0,4,5),true,(555407/1000000)⟩, ⟨areaIndex (2,7,8),true,(44193/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 24,[12, 11, 69],⟨areaIndex (2,3,8),true,(57389/125000)⟩⟩, .regular ⟨.polynomial 25,[419, 12, 67],⟨areaIndex (2,4,8),true,(425991/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[417, 13, 406],⟨areaIndex (2,5,7),true,(90693/250000)⟩⟩, .regular ⟨.polynomial 27,[418, 31, 405],⟨areaIndex (2,5,9),true,(197281/500000)⟩⟩,
   .regular ⟨.polynomial 28,[20, 63, 407],⟨areaIndex (3,5,9),true,(515311/1000000)⟩⟩, .regular ⟨.polynomial 58,[30, 20, 408],⟨areaIndex (4,5,9),true,(515577/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[54],⟨areaIndex (2,4,9),false,(243931/1000000)⟩⟩, .regular ⟨.polynomial 29,[1],⟨areaIndex (2,5,9),false,(484423/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[4],⟨areaIndex (4,5,9),false,(302719/500000)⟩⟩, .regular ⟨.polynomial 30,[16],⟨areaIndex (1,2,5),true,(116507/200000)⟩⟩,
   .regular ⟨.polynomial 31,[20],⟨areaIndex (0,2,5),true,(555407/1000000)⟩⟩, .regular ⟨.polynomial 59,[42],⟨areaIndex (2,4,5),false,(172967/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(172967/200000)⟩, ⟨areaIndex (0,2,5),true,(555407/1000000)⟩, ⟨areaIndex (1,2,5),true,(116507/200000)⟩,
   ⟨areaIndex (4,5,9),false,(302719/500000)⟩, ⟨areaIndex (2,5,9),false,(484423/1000000)⟩, ⟨areaIndex (2,4,9),false,(243931/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(515577/1000000)⟩, ⟨areaIndex (3,5,9),true,(515311/1000000)⟩, ⟨areaIndex (2,5,9),true,(197281/500000)⟩,
   ⟨areaIndex (2,5,7),true,(90693/250000)⟩, ⟨areaIndex (2,4,8),true,(425991/1000000)⟩, ⟨areaIndex (2,3,8),true,(57389/125000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[409, 38, 42, 446, 454, 45, 17],⟨areaIndex (1,3,8),true,(50581/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[410, 39, 43, 447, 77, 32, 15],⟨areaIndex (1,7,8),true,(200439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[411, 40, 44, 448, 31, 425, 30],⟨areaIndex (3,7,8),true,(127949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[78, 419, 35, 45, 47, 427, 426],⟨areaIndex (3,4,8),true,(105599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[410, 28, 441, 29, 457, 453, 48],⟨areaIndex (0,4,7),true,(126927/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[411, 29, 442, 30, 409, 408],⟨areaIndex (1,5,7),false,(46153/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[412, 30, 443, 31, 22, 66, 430],⟨areaIndex (4,5,7),true,(151429/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[413, 31, 444, 32, 33, 17, 3],⟨areaIndex (4,7,8),true,(158849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[2, 424, 6, 49, 53, 432, 431],⟨areaIndex (3,4,8),true,(105659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[371, 48, 436, 20, 441, 17],⟨areaIndex (2,8,9),true,(104629/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[10, 48, 437, 20, 372, 434],⟨areaIndex (3,5,8),false,(70541/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[78, 3, 34, 441, 443, 432, 59],⟨areaIndex (3,7,9),true,(70669/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(70669/500000)⟩, ⟨areaIndex (3,5,8),false,(70541/200000)⟩, ⟨areaIndex (2,8,9),true,(104629/500000)⟩,
   ⟨areaIndex (3,4,8),true,(105659/1000000)⟩, ⟨areaIndex (4,7,8),true,(158849/1000000)⟩, ⟨areaIndex (4,5,7),true,(151429/500000)⟩,
   ⟨areaIndex (1,5,7),false,(46153/62500)⟩, ⟨areaIndex (0,4,7),true,(126927/500000)⟩, ⟨areaIndex (3,4,8),true,(105599/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(127949/1000000)⟩, ⟨areaIndex (1,7,8),true,(200439/1000000)⟩, ⟨areaIndex (1,3,8),true,(50581/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[16, 426, 2, 439, 13, 32],⟨areaIndex (0,5,8),true,(231433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[17, 427, 3, 440, 15, 26],⟨areaIndex (1,5,8),true,(31013/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[18, 428, 4, 441, 376, 446],⟨areaIndex (2,3,8),false,(540893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[19, 429, 5, 442, 15, 61],⟨areaIndex (2,4,8),false,(506913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[20, 430, 6, 443, 20],⟨areaIndex (2,8,9),false,(298423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[21, 431, 7, 444, 29, 24],⟨areaIndex (3,5,8),true,(251781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[22, 432, 8, 445, 78, 24],⟨areaIndex (4,5,8),true,(244131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,9, false⟩,[23, 433, 9, 446, 24, 22],⟨areaIndex (4,8,9),false,(419803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,5, false⟩,[23, 435, 47, 13, 429, 427],⟨areaIndex (0,5,7),false,(342009/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[24, 436, 48, 14, 24],⟨areaIndex (4,5,7),false,(389037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[2, 435, 49, 14, 43, 55],⟨areaIndex (0,7,9),true,(232243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,9, false⟩,[3, 436, 50, 15, 38, 53],⟨areaIndex (1,7,9),true,(118377/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(118377/500000)⟩, ⟨areaIndex (0,7,9),true,(232243/1000000)⟩, ⟨areaIndex (4,5,7),false,(389037/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(342009/500000)⟩, ⟨areaIndex (4,8,9),false,(419803/1000000)⟩, ⟨areaIndex (4,5,8),true,(244131/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(251781/1000000)⟩, ⟨areaIndex (2,8,9),false,(298423/1000000)⟩, ⟨areaIndex (2,4,8),false,(506913/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(540893/1000000)⟩, ⟨areaIndex (1,5,8),true,(31013/125000)⟩, ⟨areaIndex (0,5,8),true,(231433/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 34,[53, 1, 12],⟨areaIndex (0,3,9),true,(505739/1000000)⟩⟩, .regular ⟨.polynomial 70,[471, 12, 6],⟨areaIndex (0,4,5),true,(142141/250000)⟩⟩,
   .regular ⟨.polynomial 61,[13, 59, 440],⟨areaIndex (0,5,9),true,(330059/500000)⟩⟩, .regular ⟨.polynomial 93,[26, 13, 9],⟨areaIndex (1,3,5),true,(75279/100000)⟩⟩,
   .regular ⟨.polynomial 37,[465, 4, 16],⟨areaIndex (1,3,9),true,(117773/250000)⟩⟩, .regular ⟨.polynomial 78,[55, 15, 10],⟨areaIndex (1,4,5),true,(128743/200000)⟩⟩,
   .regular ⟨.polynomial 63,[16, 60, 444],⟨areaIndex (1,5,9),true,(719197/1000000)⟩⟩, .regular ⟨.polynomial 79,[42, 458, 13],⟨areaIndex (2,3,5),true,(803893/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[56, 55, 29],⟨areaIndex (2,3,8),true,(460757/1000000)⟩⟩, .regular ⟨.polynomial 94,[43, 460, 14],⟨areaIndex (2,4,5),true,(381561/500000)⟩⟩,
   .regular ⟨.polynomial 39,[464, 57, 26],⟨areaIndex (2,4,8),true,(428621/1000000)⟩⟩, .regular ⟨.polynomial 84,[462, 25, 449],⟨areaIndex (2,5,9),true,(197629/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(197629/500000)⟩, ⟨areaIndex (2,4,8),true,(428621/1000000)⟩, ⟨areaIndex (2,4,5),true,(381561/500000)⟩,
   ⟨areaIndex (2,3,8),true,(460757/1000000)⟩, ⟨areaIndex (2,3,5),true,(803893/1000000)⟩, ⟨areaIndex (1,5,9),true,(719197/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(128743/200000)⟩, ⟨areaIndex (1,3,9),true,(117773/250000)⟩, ⟨areaIndex (1,3,5),true,(75279/100000)⟩,
   ⟨areaIndex (0,5,9),true,(330059/500000)⟩, ⟨areaIndex (0,4,5),true,(142141/250000)⟩, ⟨areaIndex (0,3,9),true,(505739/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 40,[64, 24, 451],⟨areaIndex (3,5,9),true,(516379/1000000)⟩⟩, .regular ⟨.polynomial 41,[34, 25, 450],⟨areaIndex (3,8,9),true,(362287/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[31, 65, 453],⟨areaIndex (4,5,9),true,(519259/1000000)⟩⟩, .regular ⟨.polynomial 85,[31, 66, 452],⟨areaIndex (4,8,9),true,(1501/4000)⟩⟩,
   .regular ⟨.polynomial 2,[83, 4, 472, 6, 402],⟨areaIndex (2,4,9),true,(2743/20000)⟩⟩, .regular ⟨.polynomial 71,[15, 464, 36, 465, 19],⟨areaIndex (0,3,4),true,(983/5000)⟩⟩,
   .regular ⟨.polynomial 95,[12, 465, 73, 466, 20],⟨areaIndex (1,3,4),true,(102269/500000)⟩⟩, .regular ⟨.polynomial 43,[9, 464, 2, 467, 46],⟨areaIndex (2,3,4),true,(8643/62500)⟩⟩,
   .regular ⟨.polynomial 68,[45, 458, 17, 471, 48],⟨areaIndex (0,5,8),true,(233357/1000000)⟩⟩, .regular ⟨.polynomial 72,[47, 459, 14, 472, 49],⟨areaIndex (1,5,8),true,(249907/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[13, 460, 473, 8, 35],⟨areaIndex (2,8,9),true,(217017/1000000)⟩⟩, .regular ⟨.polynomial 86,[14, 461, 474, 9, 30],⟨areaIndex (3,5,8),true,(256491/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(256491/1000000)⟩, ⟨areaIndex (2,8,9),true,(217017/1000000)⟩, ⟨areaIndex (1,5,8),true,(249907/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(233357/1000000)⟩, ⟨areaIndex (2,3,4),true,(8643/62500)⟩, ⟨areaIndex (1,3,4),true,(102269/500000)⟩,
   ⟨areaIndex (0,3,4),true,(983/5000)⟩, ⟨areaIndex (2,4,9),true,(2743/20000)⟩, ⟨areaIndex (4,8,9),true,(1501/4000)⟩,
   ⟨areaIndex (4,5,9),true,(519259/1000000)⟩, ⟨areaIndex (3,8,9),true,(362287/1000000)⟩, ⟨areaIndex (3,5,9),true,(516379/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 87,[13, 462, 475, 8, 31],⟨areaIndex (4,5,8),true,(62629/250000)⟩⟩, .regular ⟨.polynomial 46,[15, 486, 58, 6, 479, 21, 455],⟨areaIndex (4,5,7),true,(155029/500000)⟩⟩,
   .regular ⟨.polynomial 88,[48, 482, 463, 69, 80, 74, 35],⟨areaIndex (1,7,9),true,(121847/500000)⟩⟩, .regular ⟨.polynomial 15,[9, 478, 42, 52, 497, 19, 51],⟨areaIndex (0,3,8),true,(175443/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 16, 14, 53, 27, 479, 414],⟨areaIndex (0,8,9),true,(4377/12500)⟩⟩, .regular ⟨.polynomial 89,[48, 480, 45, 54, 499, 62, 53],⟨areaIndex (0,7,8),true,(168323/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 63, 477, 56, 491, 20, 416],⟨areaIndex (1,4,7),true,(109893/500000)⟩⟩, .regular ⟨.polynomial 49,[54, 19, 17, 57, 26, 482, 417],⟨areaIndex (1,8,9),true,(489/1250)⟩⟩,
   .regular ⟨.polynomial 73,[511, 479, 505, 493, 509, 80, 461],⟨areaIndex (0,3,7),true,(26591/200000)⟩⟩, .regular ⟨.polynomial 81,[23, 494, 27, 81, 59, 480, 462],⟨areaIndex (3,5,7),true,(36477/125000)⟩⟩,
   .regular ⟨.polynomial 82,[20, 488, 11, 481, 490, 50, 43],⟨areaIndex (4,7,9),true,(31729/250000)⟩⟩, .regular ⟨.polynomial 74,[512, 473, 505, 28, 411, 20, 466],⟨areaIndex (1,4,8),true,(77613/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(77613/500000)⟩, ⟨areaIndex (4,7,9),true,(31729/250000)⟩, ⟨areaIndex (3,5,7),true,(36477/125000)⟩,
   ⟨areaIndex (0,3,7),true,(26591/200000)⟩, ⟨areaIndex (1,8,9),true,(489/1250)⟩, ⟨areaIndex (1,4,7),true,(109893/500000)⟩,
   ⟨areaIndex (0,7,8),true,(168323/1000000)⟩, ⟨areaIndex (0,8,9),true,(4377/12500)⟩, ⟨areaIndex (0,3,8),true,(175443/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(121847/500000)⟩, ⟨areaIndex (4,5,7),true,(155029/500000)⟩, ⟨areaIndex (4,5,8),true,(62629/250000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 96,[509, 475, 490, 33, 55, 24, 63],⟨areaIndex (0,2,7),true,(376709/1000000)⟩⟩, .regular ⟨.polynomial 51,[79, 476, 491, 30, 6, 25, 64],⟨areaIndex (1,2,7),true,(14081/40000)⟩⟩,
   .regular ⟨.polynomial 52,[18, 477, 485, 26, 492, 25, 65],⟨areaIndex (2,3,7),true,(40319/250000)⟩⟩, .regular ⟨.polynomial 69,[493, 477, 55, 27, 28, 478, 66],⟨areaIndex (2,7,8),true,(183829/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[3, 59, 494],⟨areaIndex (0,2,4),true,(723563/1000000)⟩⟩, .regular ⟨.polynomial 21,[511, 20, 16],⟨areaIndex (0,4,5),true,(576873/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[21, 13, 480],⟨areaIndex (0,5,9),true,(676517/1000000)⟩⟩, .regular ⟨.polynomial 23,[5, 504, 4],⟨areaIndex (1,2,3),true,(606301/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[67, 22, 20],⟨areaIndex (1,3,5),true,(759303/1000000)⟩⟩, .regular ⟨.polynomial 92,[9, 23, 20],⟨areaIndex (1,4,5),true,(655649/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[15, 19, 11],⟨areaIndex (1,4,9),true,(147599/250000)⟩⟩, .regular ⟨.polynomial 57,[25, 15, 485],⟨areaIndex (1,5,9),true,(734107/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(734107/1000000)⟩, ⟨areaIndex (1,4,9),true,(147599/250000)⟩, ⟨areaIndex (1,4,5),true,(655649/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(759303/1000000)⟩, ⟨areaIndex (1,2,3),true,(606301/1000000)⟩, ⟨areaIndex (0,5,9),true,(676517/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(576873/1000000)⟩, ⟨areaIndex (0,2,4),true,(723563/1000000)⟩, ⟨areaIndex (2,7,8),true,(183829/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(40319/250000)⟩, ⟨areaIndex (1,2,7),true,(14081/40000)⟩, ⟨areaIndex (0,2,7),true,(376709/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 76,[9, 81, 14],⟨areaIndex (2,3,5),true,(101983/125000)⟩⟩, .regular ⟨.polynomial 24,[10, 9, 70],⟨areaIndex (2,3,8),true,(236527/500000)⟩⟩,
   .regular ⟨.polynomial 98,[39, 501, 25],⟨areaIndex (2,4,5),true,(772137/1000000)⟩⟩, .regular ⟨.polynomial 25,[505, 11, 67],⟨areaIndex (2,4,8),true,(217839/500000)⟩⟩,
   .regular ⟨.polynomial 26,[503, 12, 492],⟨areaIndex (2,5,7),true,(369829/1000000)⟩⟩, .regular ⟨.polynomial 27,[504, 30, 491],⟨areaIndex (2,5,9),true,(403017/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[20, 66, 493],⟨areaIndex (3,5,9),true,(263077/500000)⟩⟩, .regular ⟨.polynomial 58,[29, 20, 494],⟨areaIndex (4,5,9),true,(264987/500000)⟩⟩,
   .regular ⟨.polynomial 77,[5],⟨areaIndex (2,4,9),false,(227863/1000000)⟩⟩, .regular ⟨.polynomial 29,[1],⟨areaIndex (2,5,9),false,(235013/500000)⟩⟩,
   .regular ⟨.polynomial 29,[4],⟨areaIndex (4,5,9),false,(596983/1000000)⟩⟩, .regular ⟨.polynomial 30,[15],⟨areaIndex (1,2,5),true,(606301/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(606301/1000000)⟩, ⟨areaIndex (4,5,9),false,(596983/1000000)⟩, ⟨areaIndex (2,5,9),false,(235013/500000)⟩,
   ⟨areaIndex (2,4,9),false,(227863/1000000)⟩, ⟨areaIndex (4,5,9),true,(264987/500000)⟩, ⟨areaIndex (3,5,9),true,(263077/500000)⟩,
   ⟨areaIndex (2,5,9),true,(403017/1000000)⟩, ⟨areaIndex (2,5,7),true,(369829/1000000)⟩, ⟨areaIndex (2,4,8),true,(217839/500000)⟩,
   ⟨areaIndex (2,4,5),true,(772137/1000000)⟩, ⟨areaIndex (2,3,8),true,(236527/500000)⟩, ⟨areaIndex (2,3,5),true,(101983/125000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 31,[18],⟨areaIndex (0,2,5),true,(576873/1000000)⟩⟩, .regular ⟨.polynomial 59,[41],⟨areaIndex (2,4,5),false,(53857/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[495, 37, 41, 532, 540, 43, 17],⟨areaIndex (1,3,8),true,(259079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[496, 38, 42, 533, 30, 510, 29],⟨areaIndex (3,7,8),true,(25973/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[67, 504, 34, 43, 46, 512, 511],⟨areaIndex (3,4,8),true,(21417/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[495, 26, 526, 27, 542, 24, 47],⟨areaIndex (0,4,7),true,(65143/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[496, 27, 527, 28, 20, 15, 514],⟨areaIndex (4,5,7),true,(7869/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[497, 28, 528, 29, 31, 15, 2],⟨areaIndex (4,7,8),true,(32461/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[454, 34, 15, 29, 547, 546, 544],⟨areaIndex (0,1,7),true,(8117/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[455, 35, 16, 30, 25, 9],⟨areaIndex (1,2,7),true,(355027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[456, 46, 521, 20, 526, 16],⟨areaIndex (2,8,9),true,(54933/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[9, 46, 522, 19, 457, 519],⟨areaIndex (3,5,8),false,(681/2000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(681/2000)⟩, ⟨areaIndex (2,8,9),true,(54933/250000)⟩, ⟨areaIndex (1,2,7),true,(355027/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(8117/62500)⟩, ⟨areaIndex (4,7,8),true,(32461/200000)⟩, ⟨areaIndex (4,5,7),true,(7869/25000)⟩,
   ⟨areaIndex (0,4,7),true,(65143/250000)⟩, ⟨areaIndex (3,4,8),true,(21417/200000)⟩, ⟨areaIndex (3,7,8),true,(25973/200000)⟩,
   ⟨areaIndex (1,3,8),true,(259079/1000000)⟩, ⟨areaIndex (2,4,5),false,(53857/62500)⟩, ⟨areaIndex (0,2,5),true,(576873/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[80, 4, 32, 526, 528, 517, 58],⟨areaIndex (3,7,9),true,(35601/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[15, 511, 2, 524, 12, 30],⟨areaIndex (0,5,8),true,(247997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[16, 512, 3, 525, 14, 26],⟨areaIndex (1,5,8),true,(132607/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[17, 513, 4, 526, 461, 531],⟨areaIndex (2,3,8),false,(529679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[18, 514, 5, 527, 18],⟨areaIndex (2,8,9),false,(142013/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[19, 515, 6, 528, 28, 22],⟨areaIndex (3,5,8),true,(265533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[20, 516, 7, 529, 27, 22],⟨areaIndex (4,5,8),true,(257637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,9, false⟩,[21, 517, 8, 530, 22, 20],⟨areaIndex (4,8,9),false,(405829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,5, false⟩,[21, 519, 45, 13, 513, 511],⟨areaIndex (0,5,7),false,(676067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[22, 520, 46, 14, 22],⟨areaIndex (4,5,7),false,(377067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,9, false⟩,[2, 519, 47, 14, 35, 50],⟨areaIndex (1,7,9),true,(64409/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,8, true⟩,[3, 520, 48, 15, 31, 12],⟨areaIndex (2,7,8),true,(93859/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(93859/500000)⟩, ⟨areaIndex (1,7,9),true,(64409/250000)⟩, ⟨areaIndex (4,5,7),false,(377067/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(676067/1000000)⟩, ⟨areaIndex (4,8,9),false,(405829/1000000)⟩, ⟨areaIndex (4,5,8),true,(257637/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(265533/1000000)⟩, ⟨areaIndex (2,8,9),false,(142013/500000)⟩, ⟨areaIndex (2,3,8),false,(529679/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(132607/500000)⟩, ⟨areaIndex (0,5,8),true,(247997/1000000)⟩, ⟨areaIndex (3,7,9),true,(35601/250000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,4,9, false⟩,[4, 521, 49, 16, 4],⟨areaIndex (4,7,9),false,(37631/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,5,8, false⟩,[5, 522, 50, 17, 6, 523],⟨areaIndex (5,7,8),true,(48117/500000)⟩⟩,
   .regular ⟨.polynomial 99,[49, 20, 540],⟨areaIndex (0,2,4),true,(730281/1000000)⟩⟩, .regular ⟨.polynomial 70,[557, 13, 8],⟨areaIndex (0,4,5),true,(299317/500000)⟩⟩,
   .regular ⟨.polynomial 61,[14, 59, 526],⟨areaIndex (0,5,9),true,(691157/1000000)⟩⟩, .regular ⟨.polynomial 36,[19, 58, 543],⟨areaIndex (1,2,4),true,(667813/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[27, 15, 12],⟨areaIndex (1,3,5),true,(394913/500000)⟩⟩, .regular ⟨.polynomial 37,[552, 8, 18],⟨areaIndex (1,3,9),true,(6163/12500)⟩⟩,
   .regular ⟨.polynomial 78,[56, 17, 13],⟨areaIndex (1,4,5),true,(678077/1000000)⟩⟩, .regular ⟨.polynomial 79,[43, 544, 15],⟨areaIndex (2,3,5),true,(831587/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[55, 10, 30],⟨areaIndex (2,3,8),true,(478859/1000000)⟩⟩, .regular ⟨.polynomial 94,[43, 546, 16],⟨areaIndex (2,4,5),true,(157263/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(157263/200000)⟩, ⟨areaIndex (2,3,8),true,(478859/1000000)⟩, ⟨areaIndex (2,3,5),true,(831587/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(678077/1000000)⟩, ⟨areaIndex (1,3,9),true,(6163/12500)⟩, ⟨areaIndex (1,3,5),true,(394913/500000)⟩,
   ⟨areaIndex (1,2,4),true,(667813/1000000)⟩, ⟨areaIndex (0,5,9),true,(691157/1000000)⟩, ⟨areaIndex (0,4,5),true,(299317/500000)⟩,
   ⟨areaIndex (0,2,4),true,(730281/1000000)⟩, ⟨areaIndex (5,7,8),true,(48117/500000)⟩, ⟨areaIndex (4,7,9),false,(37631/250000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 39,[550, 12, 28],⟨areaIndex (2,4,8),true,(443023/1000000)⟩⟩, .regular ⟨.polynomial 100,[548, 13, 11],⟨areaIndex (2,5,7),true,(47119/125000)⟩⟩,
   .regular ⟨.polynomial 84,[549, 27, 536],⟨areaIndex (2,5,9),true,(101433/250000)⟩⟩, .regular ⟨.polynomial 41,[35, 26, 536],⟨areaIndex (3,8,9),true,(365269/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[32, 65, 537],⟨areaIndex (4,8,9),true,(382221/1000000)⟩⟩, .regular ⟨.polynomial 101,[11, 552, 41, 4, 39],⟨areaIndex (1,2,8),true,(47973/125000)⟩⟩,
   .regular ⟨.polynomial 2,[82, 3, 558, 6, 488],⟨areaIndex (2,4,9),true,(71243/500000)⟩⟩, .regular ⟨.polynomial 3,[12, 64, 564, 9, 533],⟨areaIndex (3,5,7),true,(147491/500000)⟩⟩,
   .regular ⟨.polynomial 66,[581, 7, 574, 14, 540],⟨areaIndex (1,4,8),true,(40113/250000)⟩⟩, .regular ⟨.polynomial 71,[17, 552, 39, 553, 23],⟨areaIndex (0,3,4),true,(42383/200000)⟩⟩,
   .regular ⟨.polynomial 95,[13, 553, 75, 554, 24],⟨areaIndex (1,3,4),true,(221449/1000000)⟩⟩, .regular ⟨.polynomial 102,[561, 552, 4, 554, 22],⟨areaIndex (2,3,4),true,(145493/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(145493/1000000)⟩, ⟨areaIndex (1,3,4),true,(221449/1000000)⟩, ⟨areaIndex (0,3,4),true,(42383/200000)⟩,
   ⟨areaIndex (1,4,8),true,(40113/250000)⟩, ⟨areaIndex (3,5,7),true,(147491/500000)⟩, ⟨areaIndex (2,4,9),true,(71243/500000)⟩,
   ⟨areaIndex (1,2,8),true,(47973/125000)⟩, ⟨areaIndex (4,8,9),true,(382221/1000000)⟩, ⟨areaIndex (3,8,9),true,(365269/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(101433/250000)⟩, ⟨areaIndex (2,5,7),true,(47119/125000)⟩, ⟨areaIndex (2,4,8),true,(443023/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 68,[47, 546, 19, 559, 50],⟨areaIndex (0,5,8),true,(125447/500000)⟩⟩, .regular ⟨.polynomial 103,[563, 5, 11, 556, 27],⟨areaIndex (2,3,7),true,(82863/500000)⟩⟩,
   .regular ⟨.polynomial 86,[15, 548, 561, 10, 38],⟨areaIndex (2,8,9),true,(115277/500000)⟩⟩, .regular ⟨.polynomial 86,[16, 549, 562, 11, 34],⟨areaIndex (3,5,8),true,(69099/250000)⟩⟩,
   .regular ⟨.polynomial 87,[15, 550, 563, 11, 35],⟨areaIndex (4,5,8),true,(270213/1000000)⟩⟩, .regular ⟨.polynomial 104,[0, 550, 45, 551, 33],⟨areaIndex (5,7,8),true,(24779/250000)⟩⟩,
   .regular ⟨.polynomial 46,[18, 575, 16, 7, 568, 23, 544],⟨areaIndex (4,5,7),true,(331493/1000000)⟩⟩, .regular ⟨.polynomial 12,[593, 569, 576, 28, 46, 7, 544],⟨areaIndex (0,3,7),true,(33591/250000)⟩⟩,
   .regular ⟨.polynomial 105,[10, 18, 563, 55, 0, 20, 502],⟨areaIndex (0,4,7),true,(65927/250000)⟩⟩, .regular ⟨.polynomial 89,[0, 568, 49, 56, 587, 19, 55],⟨areaIndex (0,7,8),true,(88899/500000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 20, 565, 58, 579, 22, 504],⟨areaIndex (1,4,7),true,(234827/1000000)⟩⟩, .regular ⟨.polynomial 49,[56, 20, 19, 59, 27, 570, 505],⟨areaIndex (1,8,9),true,(410619/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(410619/1000000)⟩, ⟨areaIndex (1,4,7),true,(234827/1000000)⟩, ⟨areaIndex (0,7,8),true,(88899/500000)⟩,
   ⟨areaIndex (0,4,7),true,(65927/250000)⟩, ⟨areaIndex (0,3,7),true,(33591/250000)⟩, ⟨areaIndex (4,5,7),true,(331493/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(24779/250000)⟩, ⟨areaIndex (4,5,8),true,(270213/1000000)⟩, ⟨areaIndex (3,5,8),true,(69099/250000)⟩,
   ⟨areaIndex (2,8,9),true,(115277/500000)⟩, ⟨areaIndex (2,3,7),true,(82863/500000)⟩, ⟨areaIndex (0,5,8),true,(125447/500000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 106,[23, 581, 15, 10, 18, 567, 549],⟨areaIndex (3,7,8),true,(16733/125000)⟩⟩, .regular ⟨.polynomial 82,[21, 575, 10, 568, 577, 53, 45],⟨areaIndex (4,7,9),true,(13311/100000)⟩⟩,
   .regular ⟨.polynomial 69,[576, 560, 54, 23, 25, 561, 63],⟨areaIndex (2,7,8),true,(48453/250000)⟩⟩, .regular ⟨.polynomial 107,[33, 560, 577, 3, 4, 12, 43],⟨areaIndex (1,2,7),true,(19027/50000)⟩⟩,
   .regular ⟨.polynomial 108,[16, 561, 571, 13, 578, 24, 44],⟨areaIndex (2,3,7),true,(4247/25000)⟩⟩, .regular ⟨.polynomial 24,[0, 2, 4],⟨areaIndex (2,3,8),true,(124389/250000)⟩⟩,
   .regular ⟨.polynomial 25,[580, 3, 58],⟨areaIndex (2,4,8),true,(449117/1000000)⟩⟩, .regular ⟨.polynomial 27,[578, 16, 565],⟨areaIndex (2,5,9),true,(208277/500000)⟩⟩,
   .regular ⟨.polynomial 58,[69, 6, 567],⟨areaIndex (4,5,7),false,(370873/1000000)⟩⟩, .regular ⟨.polynomial 58,[14, 7, 568],⟨areaIndex (4,5,9),true,(557603/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(442397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[50, 17, 13, 22, 25, 579, 578],⟨areaIndex (3,4,8),true,(110433/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(110433/1000000)⟩, ⟨areaIndex (2,5,9),false,(442397/1000000)⟩, ⟨areaIndex (4,5,9),true,(557603/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(370873/1000000)⟩, ⟨areaIndex (2,5,9),true,(208277/500000)⟩, ⟨areaIndex (2,4,8),true,(449117/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(124389/250000)⟩, ⟨areaIndex (2,3,7),true,(4247/25000)⟩, ⟨areaIndex (1,2,7),true,(19027/50000)⟩,
   ⟨areaIndex (2,7,8),true,(48453/250000)⟩, ⟨areaIndex (4,7,9),true,(13311/100000)⟩, ⟨areaIndex (3,7,8),true,(16733/125000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[562, 7, 593, 8, 27, 5, 0],⟨areaIndex (4,7,8),true,(84031/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[519, 21, 584, 7, 589, 5],⟨areaIndex (2,8,9),true,(119023/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,7, false⟩,[3, 572, 0, 585, 588, 5, 12],⟨areaIndex (4,7,8),false,(41853/250000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(41853/250000)⟩, ⟨areaIndex (2,8,9),true,(119023/500000)⟩, ⟨areaIndex (4,7,8),true,(84031/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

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
  exact false_of_endpoints (l := 2) (u := 0)
    (index := areaIndex (4,7,8)) (low := (84031/500000))
    (high := (41853/250000)) hb47
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmpmpStage1
