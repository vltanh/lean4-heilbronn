module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmmpppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmpppmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((18809/125000),(13487/20000)), ((3421/31250),(201211/500000)), ((582231/1000000),(881577/1000000)), ((76079/125000),(907/1000)), ((582231/1000000),(881577/1000000)), ((76079/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((343103/1000000),(2339/3125)), ((133521/1000000),(538251/1000000)), ((247509/1000000),(183249/250000)), ((418089/1000000),(883983/1000000)), ((185061/250000),(1)), ((30111/250000),(54871/100000))]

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(688867929999/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(945852517/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(2970613691/3125000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(5472266731/7812500000)⟩,
   ⟨areaIndex (1,3,5),false,(30931847/31250000)⟩, ⟨areaIndex (1,3,4),false,(75348968039/125000000000)⟩, ⟨areaIndex (1,2,4),false,(154421/200000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,5),false,(106191/125000)⟩, ⟨areaIndex (0,3,4),false,(7284663063/12500000000)⟩,
   ⟨areaIndex (0,2,9),false,(15029962429/25000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(17588977781/20000000000)⟩,
   ⟨areaIndex (0,1,9),false,(1032181153/1562500000)⟩, ⟨areaIndex (0,1,4),false,(2902160697/4000000000)⟩, ⟨areaIndex (0,1,3),false,(7679734783/10000000000)⟩,
   ⟨areaIndex (0,1,2),false,(2082676027/4000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(76079/125000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(13679688911/125000000000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(5215336937/12500000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (688867929999/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (945852517/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (2970613691/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (5472266731/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (30931847/31250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (75348968039/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (154421/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (106191/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (7284663063/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (15029962429/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (17588977781/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (1032181153/1562500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (2902160697/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (7679734783/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (2082676027/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (76079/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (32596883/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (13679688911/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (5215336937/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,1,3,5,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 1 2 4 5 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 2 1 3 4 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 3 2 5 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 7 0 2 3 4

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 8 0 2 3 4

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 7 1 3 5 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 7 9 0 1 3 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,1,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,2,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,2,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,5,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,5,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (4,5,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (4,5,8,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def terms23 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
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

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,1,4) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,2,8) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,3,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,2,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,3,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (2,3,5) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (3,5,7) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (3,5,9) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 2 5 0 1 4 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 2 5 1 3 4 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 2 5 1 3 4 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 3 5 2 4 7 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (0,3,5,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,4,5,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def terms46 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation47 : Relation := .fan (1,2,4) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (0,2,7,8)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (1,2,7,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (0,1,9) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def terms54 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   clause46_holds S hs,
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   clause54_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 39, 22],⟨areaIndex (1,5,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[66, 53, 64, 60, 17],⟨areaIndex (0,2,5),true,(100877/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[65, 55, 63, 57, 19],⟨areaIndex (0,5,9),true,(112621/1000000)⟩⟩, .regular ⟨.polynomial 3,[66, 43, 64, 45, 6],⟨areaIndex (0,1,3),true,(25741/125000)⟩⟩,
   .regular ⟨.polynomial 4,[38, 34, 37, 36, 4],⟨areaIndex (2,4,7),true,(13281/125000)⟩⟩, .regular ⟨.polynomial 5,[1, 31, 61, 45, 12],⟨areaIndex (0,3,9),true,(32181/200000)⟩⟩,
   .regular ⟨.polynomial 6,[65, 45, 57, 54, 22],⟨areaIndex (2,4,8),true,(124719/1000000)⟩⟩, .regular ⟨.polynomial 7,[54, 32, 49, 38, 9],⟨areaIndex (1,5,8),true,(190289/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[42, 33, 39, 36, 10],⟨areaIndex (4,5,8),true,(95669/1000000)⟩⟩, .regular ⟨.polynomial 9,[0, 74, 40, 73, 2, 72, 10],⟨areaIndex (0,1,8),true,(55773/500000)⟩⟩,
   .regular ⟨.polynomial 10,[53, 67, 37, 75, 49, 70, 23],⟨areaIndex (1,3,8),true,(52703/500000)⟩⟩, .regular ⟨.polynomial 11,[43, 0, 41, 53, 42, 52, 20],⟨areaIndex (5,7,8),true,(8317/62500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(8317/62500)⟩, ⟨areaIndex (1,3,8),true,(52703/500000)⟩, ⟨areaIndex (0,1,8),true,(55773/500000)⟩,
   ⟨areaIndex (4,5,8),true,(95669/1000000)⟩, ⟨areaIndex (1,5,8),true,(190289/1000000)⟩, ⟨areaIndex (2,4,8),true,(124719/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(32181/200000)⟩, ⟨areaIndex (2,4,7),true,(13281/125000)⟩, ⟨areaIndex (0,1,3),true,(25741/125000)⟩,
   ⟨areaIndex (0,5,9),true,(112621/1000000)⟩, ⟨areaIndex (0,2,5),true,(100877/1000000)⟩, ⟨areaIndex (1,5,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[49, 74, 68, 58, 71, 53, 26],⟨areaIndex (1,4,7),true,(23083/200000)⟩⟩, .regular ⟨.polynomial 13,[73, 52, 50, 3, 69, 58, 26],⟨areaIndex (1,3,8),true,(29459/200000)⟩⟩,
   .regular ⟨.polynomial 14,[56, 44, 39, 60, 0, 46, 13],⟨areaIndex (2,3,7),true,(113503/1000000)⟩⟩, .regular ⟨.polynomial 15,[57, 64, 70, 53, 78, 38, 32],⟨areaIndex (5,7,9),true,(3711/31250)⟩⟩,
   .regular ⟨.polynomial 16,[6, 67, 55],⟨areaIndex (0,1,4),true,(148773/500000)⟩⟩, .regular ⟨.polynomial 17,[63, 58, 2],⟨areaIndex (1,2,3),true,(299503/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[64, 5, 13],⟨areaIndex (1,2,4),true,(314663/1000000)⟩⟩, .regular ⟨.polynomial 19,[51, 49, 7],⟨areaIndex (2,5,8),true,(9971/31250)⟩⟩,
   .regular ⟨.polynomial 20,[52, 49, 4],⟨areaIndex (2,5,9),true,(19047/62500)⟩⟩, .regular ⟨.polynomial 21,[12, 42, 9],⟨areaIndex (4,5,7),true,(321741/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[13, 42, 41],⟨areaIndex (4,5,9),true,(281669/1000000)⟩⟩, .regular ⟨.polynomial 23,[0],⟨areaIndex (2,5,9),false,(718331/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(718331/1000000)⟩, ⟨areaIndex (4,5,9),true,(281669/1000000)⟩, ⟨areaIndex (4,5,7),true,(321741/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(19047/62500)⟩, ⟨areaIndex (2,5,8),true,(9971/31250)⟩, ⟨areaIndex (1,2,4),true,(314663/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(299503/1000000)⟩, ⟨areaIndex (0,1,4),true,(148773/500000)⟩, ⟨areaIndex (5,7,9),true,(3711/31250)⟩,
   ⟨areaIndex (2,3,7),true,(113503/1000000)⟩, ⟨areaIndex (1,3,8),true,(29459/200000)⟩, ⟨areaIndex (1,4,7),true,(23083/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[3],⟨areaIndex (4,5,9),false,(43453/62500)⟩⟩, .regular ⟨.polynomial 24,[7],⟨areaIndex (1,2,5),true,(299503/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[54],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[43, 66, 78, 17, 92, 40],⟨areaIndex (0,2,8),false,(128731/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[44, 67, 79, 18, 46, 36],⟨areaIndex (1,2,8),false,(160227/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[45, 68, 80, 19, 88, 10],⟨areaIndex (2,4,8),true,(12929/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[46, 69, 81, 20, 28, 4, 31],⟨areaIndex (2,5,8),false,(120851/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[47, 70, 82, 21, 25, 71, 57],⟨areaIndex (3,8,9),true,(25109/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[47, 70, 81, 94, 88, 75, 58],⟨areaIndex (3,4,7),true,(129037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[5, 63, 83, 91, 92, 3],⟨areaIndex (2,4,7),true,(59477/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[46, 63, 83, 92, 89, 70, 58],⟨areaIndex (3,5,7),true,(85799/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[46, 62, 86, 89, 97, 76, 22],⟨areaIndex (1,7,8),true,(96577/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(96577/1000000)⟩, ⟨areaIndex (3,5,7),true,(85799/250000)⟩, ⟨areaIndex (2,4,7),true,(59477/500000)⟩,
   ⟨areaIndex (3,4,7),true,(129037/1000000)⟩, ⟨areaIndex (3,8,9),true,(25109/200000)⟩, ⟨areaIndex (2,5,8),false,(120851/200000)⟩,
   ⟨areaIndex (2,4,8),true,(12929/100000)⟩, ⟨areaIndex (1,2,8),false,(160227/250000)⟩, ⟨areaIndex (0,2,8),false,(128731/200000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(299503/1000000)⟩, ⟨areaIndex (4,5,9),false,(43453/62500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[45, 21, 77, 82, 19, 95, 92],⟨areaIndex (0,4,7),true,(67529/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[46, 22, 78, 83, 76, 7, 64],⟨areaIndex (4,7,8),true,(97863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[9, 68, 2, 84, 78, 73, 6],⟨areaIndex (3,7,9),true,(15589/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[44, 0, 77, 80, 102, 94, 36],⟨areaIndex (0,5,7),true,(1203/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[44, 31, 32, 79, 22, 77, 76],⟨areaIndex (2,3,8),true,(198793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[45, 32, 33, 80, 82, 8, 6],⟨areaIndex (3,7,8),true,(31793/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[46, 33, 34, 81, 82, 68, 66],⟨areaIndex (3,8,9),true,(66403/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[16, 68, 23, 2, 41, 98],⟨areaIndex (0,5,8),true,(27123/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[17, 69, 24, 3, 18, 86],⟨areaIndex (1,5,8),true,(244819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[18, 70, 25, 4, 79, 73],⟨areaIndex (4,5,8),true,(25969/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[47, 24, 78, 12, 47],⟨areaIndex (4,5,7),false,(669623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[48, 1, 27, 17, 112, 30, 110],⟨areaIndex (0,1,8),true,(167031/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(167031/1000000)⟩, ⟨areaIndex (4,5,7),false,(669623/1000000)⟩, ⟨areaIndex (4,5,8),true,(25969/250000)⟩,
   ⟨areaIndex (1,5,8),true,(244819/1000000)⟩, ⟨areaIndex (0,5,8),true,(27123/250000)⟩, ⟨areaIndex (3,8,9),true,(66403/500000)⟩,
   ⟨areaIndex (3,7,8),true,(31793/250000)⟩, ⟨areaIndex (2,3,8),true,(198793/1000000)⟩, ⟨areaIndex (0,5,7),true,(1203/10000)⟩,
   ⟨areaIndex (3,7,9),true,(15589/125000)⟩, ⟨areaIndex (4,7,8),true,(97863/1000000)⟩, ⟨areaIndex (0,4,7),true,(67529/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[17, 36, 78, 80, 84, 7],⟨areaIndex (2,3,7),true,(2147/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[18, 37, 79, 81, 84, 73, 6],⟨areaIndex (3,7,9),true,(127753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[26, 34, 79, 82, 115, 113, 111],⟨areaIndex (0,1,7),true,(2927/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[4, 39, 13, 5, 88, 87, 2],⟨areaIndex (2,3,8),true,(102743/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[27, 71, 72, 6, 15, 12, 101],⟨areaIndex (0,7,8),true,(4043/31250)⟩⟩, .regular ⟨.polynomial 26,[83, 11],⟨areaIndex (2,3,5),true,(363511/500000)⟩⟩,
   .regular ⟨.polynomial 27,[84, 16],⟨areaIndex (2,4,5),true,(697713/1000000)⟩⟩, .regular ⟨.polynomial 28,[7, 106, 94],⟨areaIndex (0,1,4),true,(353031/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[114, 3, 86],⟨areaIndex (0,2,8),true,(19711/62500)⟩⟩, .regular ⟨.polynomial 30,[111, 13, 82],⟨areaIndex (0,3,5),true,(73623/250000)⟩⟩,
   .regular ⟨.polynomial 31,[104, 22, 88],⟨areaIndex (1,2,8),true,(282577/1000000)⟩⟩, .regular ⟨.polynomial 32,[100, 97, 9],⟨areaIndex (1,3,9),true,(313753/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(313753/1000000)⟩, ⟨areaIndex (1,2,8),true,(282577/1000000)⟩, ⟨areaIndex (0,3,5),true,(73623/250000)⟩,
   ⟨areaIndex (0,2,8),true,(19711/62500)⟩, ⟨areaIndex (0,1,4),true,(353031/1000000)⟩, ⟨areaIndex (2,4,5),true,(697713/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(363511/500000)⟩, ⟨areaIndex (0,7,8),true,(4043/31250)⟩, ⟨areaIndex (2,3,8),true,(102743/500000)⟩,
   ⟨areaIndex (0,1,7),true,(2927/25000)⟩, ⟨areaIndex (3,7,9),true,(127753/1000000)⟩, ⟨areaIndex (2,3,7),true,(2147/15625)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[33, 11, 92],⟨areaIndex (3,5,7),false,(42287/62500)⟩⟩, .regular ⟨.polynomial 34,[86, 19, 49],⟨areaIndex (3,5,7),true,(88311/250000)⟩⟩,
   .regular ⟨.polynomial 35,[87, 19, 81],⟨areaIndex (3,5,9),true,(159403/500000)⟩⟩, .regular ⟨.polynomial 36,[9, 93, 11, 95, 32],⟨areaIndex (2,3,7),true,(897/6250)⟩⟩,
   .regular ⟨.polynomial 4,[9, 94, 34, 96, 33],⟨areaIndex (2,4,7),true,(63641/500000)⟩⟩, .regular ⟨.polynomial 37,[128, 11, 7, 39, 71],⟨areaIndex (0,2,5),true,(19677/125000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 91, 8, 46, 39],⟨areaIndex (0,5,8),true,(119739/1000000)⟩⟩, .regular ⟨.polynomial 39,[41, 5, 109, 99, 40],⟨areaIndex (1,5,7),true,(44763/250000)⟩⟩,
   .regular ⟨.polynomial 8,[13, 93, 48, 96, 41],⟨areaIndex (4,5,8),true,(1629/15625)⟩⟩, .regular ⟨.polynomial 11,[101, 55, 99, 111, 49, 110, 78],⟨areaIndex (5,7,8),true,(18007/125000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 50, 109, 4, 121, 44, 71],⟨areaIndex (0,1,8),true,(7039/40000)⟩⟩, .regular ⟨.polynomial 41,[114, 103, 38, 45, 112, 16, 44],⟨areaIndex (1,4,7),true,(130861/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(130861/1000000)⟩, ⟨areaIndex (0,1,8),true,(7039/40000)⟩, ⟨areaIndex (5,7,8),true,(18007/125000)⟩,
   ⟨areaIndex (4,5,8),true,(1629/15625)⟩, ⟨areaIndex (1,5,7),true,(44763/250000)⟩, ⟨areaIndex (0,5,8),true,(119739/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(19677/125000)⟩, ⟨areaIndex (2,4,7),true,(63641/500000)⟩, ⟨areaIndex (2,3,7),true,(897/6250)⟩,
   ⟨areaIndex (3,5,9),true,(159403/500000)⟩, ⟨areaIndex (3,5,7),true,(88311/250000)⟩, ⟨areaIndex (3,5,7),false,(42287/62500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 42,[115, 52, 99, 46, 111, 18, 73],⟨areaIndex (1,3,8),true,(2091/12500)⟩⟩, .regular ⟨.polynomial 43,[8, 98, 35, 19, 103, 101, 12],⟨areaIndex (2,4,8),true,(27087/200000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 125, 113],⟨areaIndex (0,1,4),true,(14479/40000)⟩⟩, .regular ⟨.polynomial 44,[129, 8, 100],⟨areaIndex (0,3,5),true,(305739/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[122, 117, 12],⟨areaIndex (1,2,3),true,(4119/12500)⟩⟩, .regular ⟨.polynomial 45,[78, 12, 109],⟨areaIndex (4,5,7),false,(132259/200000)⟩⟩,
   .regular ⟨.polynomial 19,[110, 108, 8],⟨areaIndex (2,5,8),true,(41257/125000)⟩⟩, .regular ⟨.polynomial 21,[10, 41, 9],⟨areaIndex (4,5,7),true,(13847/40000)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (1,2,5),true,(4119/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[97, 120, 132, 10, 15, 0, 82],⟨areaIndex (2,5,8),false,(14829/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[94, 111, 131, 140, 6, 28, 19],⟨areaIndex (3,5,7),true,(372929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[93, 108, 16, 137, 32, 124, 15],⟨areaIndex (1,7,8),true,(3283/31250)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(3283/31250)⟩, ⟨areaIndex (3,5,7),true,(372929/1000000)⟩, ⟨areaIndex (2,5,8),false,(14829/25000)⟩,
   ⟨areaIndex (1,2,5),true,(4119/12500)⟩, ⟨areaIndex (4,5,7),true,(13847/40000)⟩, ⟨areaIndex (2,5,8),true,(41257/125000)⟩,
   ⟨areaIndex (4,5,7),false,(132259/200000)⟩, ⟨areaIndex (1,2,3),true,(4119/12500)⟩, ⟨areaIndex (0,3,5),true,(305739/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(14479/40000)⟩, ⟨areaIndex (2,4,8),true,(27087/200000)⟩, ⟨areaIndex (1,3,8),true,(2091/12500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[93, 20, 125, 130, 13, 27, 138],⟨areaIndex (0,7,8),true,(69979/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[94, 21, 126, 131, 124, 11, 112],⟨areaIndex (4,7,8),true,(49343/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[90, 17, 41, 125, 9, 123, 32],⟨areaIndex (2,3,8),true,(20759/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[91, 18, 42, 126, 128, 54, 4],⟨areaIndex (3,7,8),true,(66269/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[92, 19, 43, 127, 28, 114, 25],⟨areaIndex (3,8,9),true,(142927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[62, 6, 121, 25, 8, 131],⟨areaIndex (1,5,7),true,(98947/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[63, 115, 11, 3, 24, 14],⟨areaIndex (0,5,8),true,(63699/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[64, 116, 12, 4, 10, 133],⟨areaIndex (1,5,8),true,(255267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[65, 117, 13, 5, 37, 120],⟨areaIndex (4,5,8),true,(105383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[94, 13, 125, 28, 158, 18, 156],⟨areaIndex (0,1,7),true,(60687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[95, 1, 15, 20, 159, 19, 157],⟨areaIndex (0,1,8),true,(96851/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[13, 25, 125, 127, 14, 36],⟨areaIndex (1,2,7),true,(95969/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(95969/1000000)⟩, ⟨areaIndex (0,1,8),true,(96851/500000)⟩, ⟨areaIndex (0,1,7),true,(60687/500000)⟩,
   ⟨areaIndex (4,5,8),true,(105383/1000000)⟩, ⟨areaIndex (1,5,8),true,(255267/1000000)⟩, ⟨areaIndex (0,5,8),true,(63699/500000)⟩,
   ⟨areaIndex (1,5,7),true,(98947/500000)⟩, ⟨areaIndex (3,8,9),true,(142927/1000000)⟩, ⟨areaIndex (3,7,8),true,(66269/500000)⟩,
   ⟨areaIndex (2,3,8),true,(20759/100000)⟩, ⟨areaIndex (4,7,8),true,(49343/500000)⟩, ⟨areaIndex (0,7,8),true,(69979/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[14, 26, 126, 128, 42, 9],⟨areaIndex (2,3,7),true,(29307/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[15, 27, 127, 129, 42, 23],⟨areaIndex (2,4,7),true,(130627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[16, 28, 128, 130, 133, 35, 9],⟨areaIndex (3,7,9),true,(136231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[21, 29, 13, 6, 136, 45, 2],⟨areaIndex (2,3,8),true,(53431/250000)⟩⟩,
   .regular ⟨.polynomial 46,[130, 14],⟨areaIndex (0,2,4),true,(87317/125000)⟩⟩, .regular ⟨.polynomial 26,[131, 13],⟨areaIndex (2,3,5),true,(183097/250000)⟩⟩,
   .regular ⟨.polynomial 27,[132, 16],⟨areaIndex (2,4,5),true,(87317/125000)⟩⟩, .regular ⟨.polynomial 28,[8, 154, 142],⟨areaIndex (0,1,4),true,(189851/500000)⟩⟩,
   .regular ⟨.polynomial 30,[158, 13, 129],⟨areaIndex (0,3,5),true,(156699/500000)⟩⟩, .regular ⟨.polynomial 47,[9, 33, 7],⟨areaIndex (1,2,4),true,(357457/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 22, 136],⟨areaIndex (1,2,8),true,(11761/40000)⟩⟩, .regular ⟨.polynomial 32,[148, 145, 8],⟨areaIndex (1,3,9),true,(322231/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(322231/1000000)⟩, ⟨areaIndex (1,2,8),true,(11761/40000)⟩, ⟨areaIndex (1,2,4),true,(357457/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(156699/500000)⟩, ⟨areaIndex (0,1,4),true,(189851/500000)⟩, ⟨areaIndex (2,4,5),true,(87317/125000)⟩,
   ⟨areaIndex (2,3,5),true,(183097/250000)⟩, ⟨areaIndex (0,2,4),true,(87317/125000)⟩, ⟨areaIndex (2,3,8),true,(53431/250000)⟩,
   ⟨areaIndex (3,7,9),true,(136231/1000000)⟩, ⟨areaIndex (2,4,7),true,(130627/1000000)⟩, ⟨areaIndex (2,3,7),true,(29307/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 33,[81, 11, 140],⟨areaIndex (3,5,7),false,(133493/200000)⟩⟩, .regular ⟨.polynomial 35,[134, 20, 128],⟨areaIndex (3,5,9),true,(328927/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 142, 44, 12, 111],⟨areaIndex (0,2,7),true,(19403/200000)⟩⟩, .regular ⟨.polynomial 49,[30, 141, 4, 143, 29],⟨areaIndex (1,2,7),true,(97763/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 142, 12, 144, 30],⟨areaIndex (2,3,7),true,(74169/500000)⟩⟩, .regular ⟨.polynomial 4,[10, 143, 39, 145, 31],⟨areaIndex (2,4,7),true,(32689/250000)⟩⟩,
   .regular ⟨.polynomial 50,[10, 151, 170, 8, 127],⟨areaIndex (1,3,4),true,(164133/1000000)⟩⟩, .regular ⟨.polynomial 37,[178, 13, 10, 34, 121],⟨areaIndex (0,2,5),true,(34629/200000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 141, 11, 37, 89],⟨areaIndex (0,5,8),true,(65899/500000)⟩⟩, .regular ⟨.polynomial 8,[14, 142, 38, 145, 90],⟨areaIndex (4,5,8),true,(105467/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[150, 45, 148, 160, 39, 159, 127],⟨areaIndex (5,7,8),true,(74103/500000)⟩⟩, .regular ⟨.polynomial 40,[15, 40, 158, 3, 170, 38, 120],⟨areaIndex (0,1,8),true,(39037/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(39037/200000)⟩, ⟨areaIndex (5,7,8),true,(74103/500000)⟩, ⟨areaIndex (4,5,8),true,(105467/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(65899/500000)⟩, ⟨areaIndex (0,2,5),true,(34629/200000)⟩, ⟨areaIndex (1,3,4),true,(164133/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(32689/250000)⟩, ⟨areaIndex (2,3,7),true,(74169/500000)⟩, ⟨areaIndex (1,2,7),true,(97763/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(19403/200000)⟩, ⟨areaIndex (3,5,9),true,(328927/1000000)⟩, ⟨areaIndex (3,5,7),false,(133493/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 41,[5, 152, 87, 39, 161, 17, 93],⟨areaIndex (1,4,7),true,(67667/500000)⟩⟩, .regular ⟨.polynomial 42,[6, 42, 148, 40, 160, 19, 122],⟨areaIndex (1,3,8),true,(173473/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[8, 147, 36, 20, 152, 150, 13],⟨areaIndex (2,4,8),true,(139461/1000000)⟩⟩, .regular ⟨.polynomial 16,[3, 174, 162],⟨areaIndex (0,1,4),true,(76237/200000)⟩⟩,
   .regular ⟨.polynomial 51,[13, 39, 154],⟨areaIndex (0,2,8),true,(329973/1000000)⟩⟩, .regular ⟨.polynomial 44,[179, 8, 150],⟨areaIndex (0,3,5),true,(158899/500000)⟩⟩,
   .regular ⟨.polynomial 17,[14, 167, 13],⟨areaIndex (1,2,3),true,(339101/1000000)⟩⟩, .regular ⟨.polynomial 52,[15, 43, 157],⟨areaIndex (1,2,8),true,(295819/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[129, 14, 160],⟨areaIndex (4,5,7),false,(657821/1000000)⟩⟩, .regular ⟨.polynomial 19,[161, 159, 10],⟨areaIndex (2,5,8),true,(167103/500000)⟩⟩,
   .regular ⟨.polynomial 21,[12, 44, 11],⟨areaIndex (4,5,7),true,(352359/1000000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (1,2,5),true,(339101/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(339101/1000000)⟩, ⟨areaIndex (4,5,7),true,(352359/1000000)⟩, ⟨areaIndex (2,5,8),true,(167103/500000)⟩,
   ⟨areaIndex (4,5,7),false,(657821/1000000)⟩, ⟨areaIndex (1,2,8),true,(295819/1000000)⟩, ⟨areaIndex (1,2,3),true,(339101/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(158899/500000)⟩, ⟨areaIndex (0,2,8),true,(329973/1000000)⟩, ⟨areaIndex (0,1,4),true,(76237/200000)⟩,
   ⟨areaIndex (2,4,8),true,(139461/1000000)⟩, ⟨areaIndex (1,3,8),true,(173473/1000000)⟩, ⟨areaIndex (1,4,7),true,(67667/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[148, 171, 183, 12, 16, 0, 133],⟨areaIndex (2,5,8),false,(147479/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[148, 171, 182, 39, 189, 18, 159],⟨areaIndex (3,4,7),true,(129199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[146, 163, 183, 23, 8, 32, 24],⟨areaIndex (3,5,7),true,(383727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[145, 160, 18, 189, 41, 176, 45],⟨areaIndex (1,7,8),true,(107589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[145, 23, 177, 24, 16, 11, 190],⟨areaIndex (0,7,8),true,(146597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[146, 24, 178, 25, 176, 14, 164],⟨areaIndex (4,7,8),true,(49613/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[142, 20, 46, 177, 179, 4, 3],⟨areaIndex (3,7,8),true,(134151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[143, 21, 47, 178, 31, 165, 29],⟨areaIndex (3,8,9),true,(4541/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[113, 5, 172, 27, 8, 182],⟨areaIndex (1,5,7),true,(20587/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[114, 166, 11, 41, 25, 15],⟨areaIndex (0,5,8),true,(134853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[115, 167, 12, 42, 10, 184],⟨areaIndex (1,5,8),true,(51807/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[116, 168, 13, 43, 40, 171],⟨areaIndex (4,5,8),true,(105893/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(105893/1000000)⟩, ⟨areaIndex (1,5,8),true,(51807/200000)⟩, ⟨areaIndex (0,5,8),true,(134853/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(20587/100000)⟩, ⟨areaIndex (3,8,9),true,(4541/31250)⟩, ⟨areaIndex (3,7,8),true,(134151/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(49613/500000)⟩, ⟨areaIndex (0,7,8),true,(146597/1000000)⟩, ⟨areaIndex (1,7,8),true,(107589/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(383727/1000000)⟩, ⟨areaIndex (3,4,7),true,(129199/1000000)⟩, ⟨areaIndex (2,5,8),false,(147479/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[145, 13, 176, 30, 209, 20, 207],⟨areaIndex (0,1,7),true,(123401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[146, 1, 15, 22, 210, 21, 208],⟨areaIndex (0,1,8),true,(809/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[13, 27, 176, 178, 14, 18],⟨areaIndex (1,2,7),true,(50047/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[14, 28, 177, 179, 45, 47],⟨areaIndex (2,3,7),true,(74577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[15, 29, 178, 180, 45, 25],⟨areaIndex (2,4,7),true,(132109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[16, 30, 179, 181, 184, 39, 9],⟨areaIndex (3,7,9),true,(3461/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[21, 31, 12, 6, 187, 48, 2],⟨areaIndex (2,3,8),true,(10799/50000)⟩⟩, .regular ⟨.polynomial 46,[181, 13],⟨areaIndex (0,2,4),true,(174769/250000)⟩⟩,
   .regular ⟨.polynomial 26,[182, 13],⟨areaIndex (2,3,5),true,(734001/1000000)⟩⟩, .regular ⟨.polynomial 27,[183, 15],⟨areaIndex (2,4,5),true,(174769/250000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 205, 193],⟨areaIndex (0,1,4),true,(1553/4000)⟩⟩, .regular ⟨.polynomial 30,[209, 13, 180],⟨areaIndex (0,3,5),true,(320853/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(320853/1000000)⟩, ⟨areaIndex (0,1,4),true,(1553/4000)⟩, ⟨areaIndex (2,4,5),true,(174769/250000)⟩,
   ⟨areaIndex (2,3,5),true,(734001/1000000)⟩, ⟨areaIndex (0,2,4),true,(174769/250000)⟩, ⟨areaIndex (2,3,8),true,(10799/50000)⟩,
   ⟨areaIndex (3,7,9),true,(3461/25000)⟩, ⟨areaIndex (2,4,7),true,(132109/1000000)⟩, ⟨areaIndex (2,3,7),true,(74577/500000)⟩,
   ⟨areaIndex (1,2,7),true,(50047/500000)⟩, ⟨areaIndex (0,1,8),true,(809/4000)⟩, ⟨areaIndex (0,1,7),true,(123401/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 47,[9, 35, 7],⟨areaIndex (1,2,4),true,(367537/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 21, 187],⟨areaIndex (1,2,8),true,(300683/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[199, 196, 8],⟨areaIndex (1,3,9),true,(8111/25000)⟩⟩, .regular ⟨.polynomial 33,[132, 11, 191],⟨areaIndex (3,5,7),false,(332423/500000)⟩⟩,
   .regular ⟨.polynomial 35,[185, 20, 179],⟨areaIndex (3,5,9),true,(20707/62500)⟩⟩, .regular ⟨.polynomial 48,[9, 193, 45, 12, 162],⟨areaIndex (0,2,7),true,(49847/500000)⟩⟩,
   .regular ⟨.polynomial 49,[30, 192, 4, 194, 29],⟨areaIndex (1,2,7),true,(100861/1000000)⟩⟩, .regular ⟨.polynomial 36,[10, 193, 12, 195, 30],⟨areaIndex (2,3,7),true,(37441/250000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 194, 41, 196, 31],⟨areaIndex (2,4,7),true,(66097/500000)⟩⟩, .regular ⟨.polynomial 50,[10, 202, 221, 8, 178],⟨areaIndex (1,3,4),true,(168471/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[229, 13, 10, 34, 172],⟨areaIndex (0,2,5),true,(44721/250000)⟩⟩, .regular ⟨.polynomial 38,[0, 192, 11, 37, 140],⟨areaIndex (0,5,8),true,(17071/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(17071/125000)⟩, ⟨areaIndex (0,2,5),true,(44721/250000)⟩, ⟨areaIndex (1,3,4),true,(168471/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(66097/500000)⟩, ⟨areaIndex (2,3,7),true,(37441/250000)⟩, ⟨areaIndex (1,2,7),true,(100861/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(49847/500000)⟩, ⟨areaIndex (3,5,9),true,(20707/62500)⟩, ⟨areaIndex (3,5,7),false,(332423/500000)⟩,
   ⟨areaIndex (1,3,9),true,(8111/25000)⟩, ⟨areaIndex (1,2,8),true,(300683/1000000)⟩, ⟨areaIndex (1,2,4),true,(367537/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 8,[14, 193, 38, 196, 141],⟨areaIndex (4,5,8),true,(26487/250000)⟩⟩, .regular ⟨.polynomial 11,[201, 47, 199, 211, 39, 210, 178],⟨areaIndex (5,7,8),true,(18699/125000)⟩⟩,
   .regular ⟨.polynomial 41,[4, 202, 36, 38, 211, 16, 143],⟨areaIndex (1,4,7),true,(68629/500000)⟩⟩, .regular ⟨.polynomial 42,[5, 41, 198, 39, 210, 18, 172],⟨areaIndex (1,3,8),true,(177071/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 197, 34, 19, 202, 200, 12],⟨areaIndex (2,4,8),true,(141047/1000000)⟩⟩, .regular ⟨.polynomial 51,[11, 36, 203],⟨areaIndex (0,2,8),true,(339291/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[228, 6, 199],⟨areaIndex (0,3,5),true,(40321/125000)⟩⟩, .regular ⟨.polynomial 17,[12, 216, 11],⟨areaIndex (1,2,3),true,(2749/8000)⟩⟩,
   .regular ⟨.polynomial 52,[13, 40, 206],⟨areaIndex (1,2,8),true,(6029/20000)⟩⟩, .regular ⟨.polynomial 45,[178, 12, 209],⟨areaIndex (4,5,7),false,(656383/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[210, 208, 8],⟨areaIndex (2,5,8),true,(41949/125000)⟩⟩, .regular ⟨.polynomial 21,[10, 41, 9],⟨areaIndex (4,5,7),true,(177383/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(177383/500000)⟩, ⟨areaIndex (2,5,8),true,(41949/125000)⟩, ⟨areaIndex (4,5,7),false,(656383/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(6029/20000)⟩, ⟨areaIndex (1,2,3),true,(2749/8000)⟩, ⟨areaIndex (0,3,5),true,(40321/125000)⟩,
   ⟨areaIndex (0,2,8),true,(339291/1000000)⟩, ⟨areaIndex (2,4,8),true,(141047/1000000)⟩, ⟨areaIndex (1,3,8),true,(177071/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(68629/500000)⟩, ⟨areaIndex (5,7,8),true,(18699/125000)⟩, ⟨areaIndex (4,5,8),true,(26487/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 24,[4],⟨areaIndex (1,2,5),true,(2749/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[197, 220, 232, 35, 14, 0, 182],⟨areaIndex (2,5,8),false,(2943/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[197, 220, 231, 37, 238, 16, 208],⟨areaIndex (3,4,7),true,(12981/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[195, 212, 232, 21, 8, 30, 22],⟨areaIndex (3,5,7),true,(193831/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[194, 209, 16, 238, 39, 225, 43],⟨areaIndex (1,7,8),true,(27171/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[194, 21, 226, 22, 39, 11, 239],⟨areaIndex (0,7,8),true,(7479/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[195, 22, 227, 23, 225, 13, 213],⟨areaIndex (4,7,8),true,(49719/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[191, 18, 44, 226, 228, 4, 3],⟨areaIndex (3,7,8),true,(1349/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[192, 19, 45, 227, 29, 214, 27],⟨areaIndex (3,8,9),true,(72977/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[162, 5, 221, 25, 8, 231],⟨areaIndex (1,5,7),true,(8371/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[163, 215, 11, 39, 23, 15],⟨areaIndex (0,5,8),true,(34423/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[164, 216, 12, 40, 10, 233],⟨areaIndex (1,5,8),true,(260429/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(260429/1000000)⟩, ⟨areaIndex (0,5,8),true,(34423/250000)⟩, ⟨areaIndex (1,5,7),true,(8371/40000)⟩,
   ⟨areaIndex (3,8,9),true,(72977/500000)⟩, ⟨areaIndex (3,7,8),true,(1349/10000)⟩, ⟨areaIndex (4,7,8),true,(49719/500000)⟩,
   ⟨areaIndex (0,7,8),true,(7479/50000)⟩, ⟨areaIndex (1,7,8),true,(27171/250000)⟩, ⟨areaIndex (3,5,7),true,(193831/500000)⟩,
   ⟨areaIndex (3,4,7),true,(12981/100000)⟩, ⟨areaIndex (2,5,8),false,(2943/5000)⟩, ⟨areaIndex (1,2,5),true,(2749/8000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[165, 217, 13, 41, 38, 220],⟨areaIndex (4,5,8),true,(10609/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[194, 13, 225, 28, 258, 38, 256],⟨areaIndex (0,1,7),true,(62073/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[195, 1, 15, 21, 259, 39, 257],⟨areaIndex (0,1,8),true,(205393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[13, 25, 225, 227, 14, 18],⟨areaIndex (1,2,7),true,(101923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[14, 26, 226, 228, 43, 45],⟨areaIndex (2,3,7),true,(75049/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[15, 27, 227, 229, 43, 24],⟨areaIndex (2,4,7),true,(132741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[16, 28, 228, 230, 233, 37, 9],⟨areaIndex (3,7,9),true,(6951/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[21, 29, 12, 6, 236, 46, 2],⟨areaIndex (2,3,8),true,(108399/500000)⟩⟩,
   .regular ⟨.polynomial 46,[230, 13],⟨areaIndex (0,2,4),true,(87411/125000)⟩⟩, .regular ⟨.polynomial 26,[231, 13],⟨areaIndex (2,3,5),true,(2939/4000)⟩⟩,
   .regular ⟨.polynomial 27,[232, 15],⟨areaIndex (2,4,5),true,(87411/125000)⟩⟩, .regular ⟨.polynomial 28,[8, 254, 242],⟨areaIndex (0,1,4),true,(391393/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(391393/1000000)⟩, ⟨areaIndex (2,4,5),true,(87411/125000)⟩, ⟨areaIndex (2,3,5),true,(2939/4000)⟩,
   ⟨areaIndex (0,2,4),true,(87411/125000)⟩, ⟨areaIndex (2,3,8),true,(108399/500000)⟩, ⟨areaIndex (3,7,9),true,(6951/50000)⟩,
   ⟨areaIndex (2,4,7),true,(132741/1000000)⟩, ⟨areaIndex (2,3,7),true,(75049/500000)⟩, ⟨areaIndex (1,2,7),true,(101923/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(205393/1000000)⟩, ⟨areaIndex (0,1,7),true,(62073/500000)⟩, ⟨areaIndex (4,5,8),true,(10609/100000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 30,[258, 13, 229],⟨areaIndex (0,3,5),true,(80923/250000)⟩⟩, .regular ⟨.polynomial 47,[9, 34, 7],⟨areaIndex (1,2,4),true,(185961/500000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 21, 236],⟨areaIndex (1,2,8),true,(303607/1000000)⟩⟩, .regular ⟨.polynomial 32,[248, 245, 8],⟨areaIndex (1,3,9),true,(16251/50000)⟩⟩,
   .regular ⟨.polynomial 33,[181, 11, 240],⟨areaIndex (3,5,7),false,(331951/500000)⟩⟩, .regular ⟨.polynomial 35,[234, 20, 228],⟨areaIndex (3,5,9),true,(165977/500000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 242, 43, 12, 211],⟨areaIndex (0,2,7),true,(3147/31250)⟩⟩, .regular ⟨.polynomial 49,[30, 241, 4, 243, 29],⟨areaIndex (1,2,7),true,(102263/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 242, 12, 244, 30],⟨areaIndex (2,3,7),true,(75173/500000)⟩⟩, .regular ⟨.polynomial 4,[10, 243, 40, 245, 31],⟨areaIndex (2,4,7),true,(66387/500000)⟩⟩,
   .regular ⟨.polynomial 50,[10, 251, 270, 8, 227],⟨areaIndex (1,3,4),true,(170281/1000000)⟩⟩, .regular ⟨.polynomial 37,[278, 13, 10, 34, 221],⟨areaIndex (0,2,5),true,(181407/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(181407/1000000)⟩, ⟨areaIndex (1,3,4),true,(170281/1000000)⟩, ⟨areaIndex (2,4,7),true,(66387/500000)⟩,
   ⟨areaIndex (2,3,7),true,(75173/500000)⟩, ⟨areaIndex (1,2,7),true,(102263/1000000)⟩, ⟨areaIndex (0,2,7),true,(3147/31250)⟩,
   ⟨areaIndex (3,5,9),true,(165977/500000)⟩, ⟨areaIndex (3,5,7),false,(331951/500000)⟩, ⟨areaIndex (1,3,9),true,(16251/50000)⟩,
   ⟨areaIndex (1,2,8),true,(303607/1000000)⟩, ⟨areaIndex (1,2,4),true,(185961/500000)⟩, ⟨areaIndex (0,3,5),true,(80923/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 38,[0, 241, 11, 37, 189],⟨areaIndex (0,5,8),true,(138367/1000000)⟩⟩, .regular ⟨.polynomial 8,[14, 242, 38, 245, 190],⟨areaIndex (4,5,8),true,(1658/15625)⟩⟩,
   .regular ⟨.polynomial 11,[250, 46, 248, 260, 39, 259, 227],⟨areaIndex (5,7,8),true,(150259/1000000)⟩⟩, .regular ⟨.polynomial 41,[4, 251, 36, 38, 260, 16, 192],⟨areaIndex (1,4,7),true,(138341/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[5, 41, 247, 39, 259, 18, 221],⟨areaIndex (1,3,8),true,(89291/500000)⟩⟩, .regular ⟨.polynomial 43,[7, 246, 34, 19, 251, 249, 12],⟨areaIndex (2,4,8),true,(35419/250000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 36, 252],⟨areaIndex (0,2,8),true,(85821/250000)⟩⟩, .regular ⟨.polynomial 44,[277, 6, 248],⟨areaIndex (0,3,5),true,(324367/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 265, 11],⟨areaIndex (1,2,3),true,(345609/1000000)⟩⟩, .regular ⟨.polynomial 52,[13, 40, 255],⟨areaIndex (1,2,8),true,(303947/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[227, 12, 258],⟨areaIndex (4,5,7),false,(655803/1000000)⟩⟩, .regular ⟨.polynomial 19,[259, 257, 8],⟨areaIndex (2,5,8),true,(336259/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(336259/1000000)⟩, ⟨areaIndex (4,5,7),false,(655803/1000000)⟩, ⟨areaIndex (1,2,8),true,(303947/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(345609/1000000)⟩, ⟨areaIndex (0,3,5),true,(324367/1000000)⟩, ⟨areaIndex (0,2,8),true,(85821/250000)⟩,
   ⟨areaIndex (2,4,8),true,(35419/250000)⟩, ⟨areaIndex (1,3,8),true,(89291/500000)⟩, ⟨areaIndex (1,4,7),true,(138341/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(150259/1000000)⟩, ⟨areaIndex (4,5,8),true,(1658/15625)⟩, ⟨areaIndex (0,5,8),true,(138367/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 21,[10, 41, 9],⟨areaIndex (4,5,7),true,(355809/1000000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (1,2,5),true,(345609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[246, 269, 281, 35, 14, 0, 231],⟨areaIndex (2,5,8),false,(588023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[246, 269, 280, 37, 287, 16, 257],⟨areaIndex (3,4,7),true,(26013/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[244, 261, 281, 21, 8, 30, 22],⟨areaIndex (3,5,7),true,(1216/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[243, 258, 16, 287, 39, 274, 43],⟨areaIndex (1,7,8),true,(54569/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[243, 21, 275, 22, 39, 11, 288],⟨areaIndex (0,7,8),true,(150887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[244, 22, 276, 23, 274, 13, 262],⟨areaIndex (4,7,8),true,(49761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[240, 18, 44, 275, 277, 4, 3],⟨areaIndex (3,7,8),true,(135187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[241, 19, 45, 276, 29, 263, 27],⟨areaIndex (3,8,9),true,(29227/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[211, 5, 270, 25, 8, 280],⟨areaIndex (1,5,7),true,(210679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[212, 264, 11, 39, 23, 15],⟨areaIndex (0,5,8),true,(27771/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(27771/200000)⟩, ⟨areaIndex (1,5,7),true,(210679/1000000)⟩, ⟨areaIndex (3,8,9),true,(29227/200000)⟩,
   ⟨areaIndex (3,7,8),true,(135187/1000000)⟩, ⟨areaIndex (4,7,8),true,(49761/500000)⟩, ⟨areaIndex (0,7,8),true,(150887/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(54569/500000)⟩, ⟨areaIndex (3,5,7),true,(1216/3125)⟩, ⟨areaIndex (3,4,7),true,(26013/200000)⟩,
   ⟨areaIndex (2,5,8),false,(588023/1000000)⟩, ⟨areaIndex (1,2,5),true,(345609/1000000)⟩, ⟨areaIndex (4,5,7),true,(355809/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[213, 265, 12, 40, 10, 282],⟨areaIndex (1,5,8),true,(6527/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[214, 266, 13, 41, 38, 269],⟨areaIndex (4,5,8),true,(5309/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[243, 13, 274, 28, 307, 38, 305],⟨areaIndex (0,1,7),true,(62239/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[244, 1, 15, 21, 308, 39, 306],⟨areaIndex (0,1,8),true,(41363/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[13, 25, 274, 276, 14, 18],⟨areaIndex (1,2,7),true,(102731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[14, 26, 275, 277, 43, 45],⟨areaIndex (2,3,7),true,(75247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[15, 27, 276, 278, 43, 24],⟨areaIndex (2,4,7),true,(33251/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[16, 28, 277, 279, 282, 37, 9],⟨areaIndex (3,7,9),true,(27839/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[21, 29, 12, 6, 285, 46, 2],⟨areaIndex (2,3,8),true,(108573/500000)⟩⟩, .regular ⟨.polynomial 46,[279, 13],⟨areaIndex (0,2,4),true,(174843/250000)⟩⟩,
   .regular ⟨.polynomial 26,[280, 13],⟨areaIndex (2,3,5),true,(735037/1000000)⟩⟩, .regular ⟨.polynomial 27,[281, 15],⟨areaIndex (2,4,5),true,(174843/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(174843/250000)⟩, ⟨areaIndex (2,3,5),true,(735037/1000000)⟩, ⟨areaIndex (0,2,4),true,(174843/250000)⟩,
   ⟨areaIndex (2,3,8),true,(108573/500000)⟩, ⟨areaIndex (3,7,9),true,(27839/200000)⟩, ⟨areaIndex (2,4,7),true,(33251/250000)⟩,
   ⟨areaIndex (2,3,7),true,(75247/500000)⟩, ⟨areaIndex (1,2,7),true,(102731/1000000)⟩, ⟨areaIndex (0,1,8),true,(41363/200000)⟩,
   ⟨areaIndex (0,1,7),true,(62239/500000)⟩, ⟨areaIndex (4,5,8),true,(5309/50000)⟩, ⟨areaIndex (1,5,8),true,(6527/25000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 28,[8, 303, 291],⟨areaIndex (0,1,4),true,(78563/200000)⟩⟩, .regular ⟨.polynomial 30,[307, 13, 278],⟨areaIndex (0,3,5),true,(64971/200000)⟩⟩,
   .regular ⟨.polynomial 47,[9, 34, 7],⟨areaIndex (1,2,4),true,(93519/250000)⟩⟩, .regular ⟨.polynomial 31,[10, 21, 285],⟨areaIndex (1,2,8),true,(304869/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[297, 294, 8],⟨areaIndex (1,3,9),true,(65039/200000)⟩⟩, .regular ⟨.polynomial 33,[230, 11, 289],⟨areaIndex (3,5,7),false,(331753/500000)⟩⟩,
   .regular ⟨.polynomial 35,[283, 20, 277],⟨areaIndex (3,5,9),true,(66427/200000)⟩⟩, .regular ⟨.polynomial 48,[9, 291, 43, 12, 260],⟨areaIndex (0,2,7),true,(101147/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[30, 290, 4, 292, 29],⟨areaIndex (1,2,7),true,(102877/1000000)⟩⟩, .regular ⟨.polynomial 36,[10, 291, 12, 293, 30],⟨areaIndex (2,3,7),true,(75297/500000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 292, 40, 294, 31],⟨areaIndex (2,4,7),true,(133017/1000000)⟩⟩, .regular ⟨.polynomial 50,[10, 300, 319, 8, 276],⟨areaIndex (1,3,4),true,(85577/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(85577/500000)⟩, ⟨areaIndex (2,4,7),true,(133017/1000000)⟩, ⟨areaIndex (2,3,7),true,(75297/500000)⟩,
   ⟨areaIndex (1,2,7),true,(102877/1000000)⟩, ⟨areaIndex (0,2,7),true,(101147/1000000)⟩, ⟨areaIndex (3,5,9),true,(66427/200000)⟩,
   ⟨areaIndex (3,5,7),false,(331753/500000)⟩, ⟨areaIndex (1,3,9),true,(65039/200000)⟩, ⟨areaIndex (1,2,8),true,(304869/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(93519/250000)⟩, ⟨areaIndex (0,3,5),true,(64971/200000)⟩, ⟨areaIndex (0,1,4),true,(78563/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 37,[327, 13, 10, 34, 270],⟨areaIndex (0,2,5),true,(182489/1000000)⟩⟩, .regular ⟨.polynomial 38,[0, 290, 11, 37, 238],⟨areaIndex (0,5,8),true,(139147/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[14, 291, 38, 294, 239],⟨areaIndex (4,5,8),true,(106189/1000000)⟩⟩, .regular ⟨.polynomial 11,[299, 46, 297, 309, 39, 308, 276],⟨areaIndex (5,7,8),true,(150551/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[4, 300, 36, 38, 309, 16, 241],⟨areaIndex (1,4,7),true,(6941/50000)⟩⟩, .regular ⟨.polynomial 42,[5, 41, 296, 39, 308, 18, 270],⟨areaIndex (1,3,8),true,(179283/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 295, 34, 19, 300, 298, 12],⟨areaIndex (2,4,8),true,(14193/100000)⟩⟩, .regular ⟨.polynomial 51,[11, 36, 301],⟨areaIndex (0,2,8),true,(172517/500000)⟩⟩,
   .regular ⟨.polynomial 44,[326, 6, 297],⟨areaIndex (0,3,5),true,(325147/1000000)⟩⟩, .regular ⟨.polynomial 17,[12, 314, 11],⟨areaIndex (1,2,3),true,(346471/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[13, 40, 304],⟨areaIndex (1,2,8),true,(61003/200000)⟩⟩, .regular ⟨.polynomial 45,[276, 12, 307],⟨areaIndex (4,5,7),false,(16389/25000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(16389/25000)⟩, ⟨areaIndex (1,2,8),true,(61003/200000)⟩, ⟨areaIndex (1,2,3),true,(346471/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(325147/1000000)⟩, ⟨areaIndex (0,2,8),true,(172517/500000)⟩, ⟨areaIndex (2,4,8),true,(14193/100000)⟩,
   ⟨areaIndex (1,3,8),true,(179283/1000000)⟩, ⟨areaIndex (1,4,7),true,(6941/50000)⟩, ⟨areaIndex (5,7,8),true,(150551/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(106189/1000000)⟩, ⟨areaIndex (0,5,8),true,(139147/1000000)⟩, ⟨areaIndex (0,2,5),true,(182489/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 19,[308, 306, 8],⟨areaIndex (2,5,8),true,(336551/1000000)⟩⟩, .regular ⟨.polynomial 21,[10, 41, 9],⟨areaIndex (4,5,7),true,(178131/500000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (1,2,5),true,(346471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[295, 318, 330, 35, 14, 0, 280],⟨areaIndex (2,5,8),false,(293887/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[295, 318, 329, 37, 336, 16, 306],⟨areaIndex (3,4,7),true,(32547/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[293, 310, 330, 21, 8, 30, 22],⟨areaIndex (3,5,7),true,(12179/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[292, 307, 16, 336, 39, 323, 43],⟨areaIndex (1,7,8),true,(6833/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[292, 21, 324, 22, 39, 11, 337],⟨areaIndex (0,7,8),true,(151471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[293, 22, 325, 23, 323, 13, 311],⟨areaIndex (4,7,8),true,(24889/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[289, 18, 44, 324, 326, 4, 3],⟨areaIndex (3,7,8),true,(27063/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[290, 19, 45, 325, 29, 312, 27],⟨areaIndex (3,8,9),true,(29239/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[260, 5, 319, 25, 8, 329],⟨areaIndex (1,5,7),true,(211281/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(211281/1000000)⟩, ⟨areaIndex (3,8,9),true,(29239/200000)⟩, ⟨areaIndex (3,7,8),true,(27063/200000)⟩,
   ⟨areaIndex (4,7,8),true,(24889/250000)⟩, ⟨areaIndex (0,7,8),true,(151471/1000000)⟩, ⟨areaIndex (1,7,8),true,(6833/62500)⟩,
   ⟨areaIndex (3,5,7),true,(12179/31250)⟩, ⟨areaIndex (3,4,7),true,(32547/250000)⟩, ⟨areaIndex (2,5,8),false,(293887/500000)⟩,
   ⟨areaIndex (1,2,5),true,(346471/1000000)⟩, ⟨areaIndex (4,5,7),true,(178131/500000)⟩, ⟨areaIndex (2,5,8),true,(336551/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[261, 313, 11, 39, 23, 15],⟨areaIndex (0,5,8),true,(871/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[262, 314, 12, 40, 10, 331],⟨areaIndex (1,5,8),true,(65341/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[263, 315, 13, 41, 38, 318],⟨areaIndex (4,5,8),true,(106219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[292, 13, 323, 28, 356, 38, 354],⟨areaIndex (0,1,7),true,(31157/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[293, 1, 15, 21, 357, 39, 355],⟨areaIndex (0,1,8),true,(207457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[13, 25, 323, 325, 14, 18],⟨areaIndex (1,2,7),true,(2577/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[14, 26, 324, 326, 43, 45],⟨areaIndex (2,3,7),true,(75329/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[15, 27, 325, 327, 43, 24],⟨areaIndex (2,4,7),true,(66557/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[16, 28, 326, 328, 331, 37, 9],⟨areaIndex (3,7,9),true,(139253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[21, 29, 12, 6, 334, 46, 2],⟨areaIndex (2,3,8),true,(217287/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[328, 13],⟨areaIndex (0,2,4),true,(349703/500000)⟩⟩, .regular ⟨.polynomial 26,[329, 13],⟨areaIndex (2,3,5),true,(147033/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(147033/200000)⟩, ⟨areaIndex (0,2,4),true,(349703/500000)⟩, ⟨areaIndex (2,3,8),true,(217287/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(139253/1000000)⟩, ⟨areaIndex (2,4,7),true,(66557/500000)⟩, ⟨areaIndex (2,3,7),true,(75329/500000)⟩,
   ⟨areaIndex (1,2,7),true,(2577/25000)⟩, ⟨areaIndex (0,1,8),true,(207457/1000000)⟩, ⟨areaIndex (0,1,7),true,(31157/250000)⟩,
   ⟨areaIndex (4,5,8),true,(106219/1000000)⟩, ⟨areaIndex (1,5,8),true,(65341/250000)⟩, ⟨areaIndex (0,5,8),true,(871/6250)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 27,[330, 15],⟨areaIndex (2,4,5),true,(349703/500000)⟩⟩, .regular ⟨.polynomial 28,[8, 352, 340],⟨areaIndex (0,1,4),true,(393457/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[356, 13, 327],⟨areaIndex (0,3,5),true,(4067/12500)⟩⟩, .regular ⟨.polynomial 47,[9, 34, 7],⟨areaIndex (1,2,4),true,(187507/500000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 21, 334],⟨areaIndex (1,2,8),true,(4772/15625)⟩⟩, .regular ⟨.polynomial 32,[346, 343, 8],⟨areaIndex (1,3,9),true,(325253/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[279, 11, 338],⟨areaIndex (3,5,7),false,(331671/500000)⟩⟩, .regular ⟨.polynomial 35,[332, 20, 326],⟨areaIndex (3,5,9),true,(66439/200000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 340, 43, 12, 309],⟨areaIndex (0,2,7),true,(101337/1000000)⟩⟩, .regular ⟨.polynomial 49,[30, 339, 4, 341, 29],⟨areaIndex (1,2,7),true,(51571/500000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 340, 12, 342, 30],⟨areaIndex (2,3,7),true,(1507/10000)⟩⟩, .regular ⟨.polynomial 4,[10, 341, 40, 343, 31],⟨areaIndex (2,4,7),true,(133119/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(133119/1000000)⟩, ⟨areaIndex (2,3,7),true,(1507/10000)⟩, ⟨areaIndex (1,2,7),true,(51571/500000)⟩,
   ⟨areaIndex (0,2,7),true,(101337/1000000)⟩, ⟨areaIndex (3,5,9),true,(66439/200000)⟩, ⟨areaIndex (3,5,7),false,(331671/500000)⟩,
   ⟨areaIndex (1,3,9),true,(325253/1000000)⟩, ⟨areaIndex (1,2,8),true,(4772/15625)⟩, ⟨areaIndex (1,2,4),true,(187507/500000)⟩,
   ⟨areaIndex (0,3,5),true,(4067/12500)⟩, ⟨areaIndex (0,1,4),true,(393457/1000000)⟩, ⟨areaIndex (2,4,5),true,(349703/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 50,[10, 349, 368, 8, 325],⟨areaIndex (1,3,4),true,(171537/1000000)⟩⟩, .regular ⟨.polynomial 37,[376, 13, 10, 34, 319],⟨areaIndex (0,2,5),true,(2287/12500)⟩⟩,
   .regular ⟨.polynomial 38,[0, 339, 11, 37, 287],⟨areaIndex (0,5,8),true,(139487/1000000)⟩⟩, .regular ⟨.polynomial 8,[14, 340, 38, 343, 288],⟨areaIndex (4,5,8),true,(53111/500000)⟩⟩,
   .regular ⟨.polynomial 11,[348, 46, 346, 358, 39, 357, 325],⟨areaIndex (5,7,8),true,(37671/250000)⟩⟩, .regular ⟨.polynomial 41,[4, 349, 36, 38, 358, 16, 290],⟨areaIndex (1,4,7),true,(69517/500000)⟩⟩,
   .regular ⟨.polynomial 42,[5, 41, 345, 39, 357, 18, 319],⟨areaIndex (1,3,8),true,(17959/100000)⟩⟩, .regular ⟨.polynomial 43,[7, 344, 34, 19, 349, 347, 12],⟨areaIndex (2,4,8),true,(142037/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 36, 350],⟨areaIndex (0,2,8),true,(21613/62500)⟩⟩, .regular ⟨.polynomial 44,[375, 6, 346],⟨areaIndex (0,3,5),true,(325487/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 363, 11],⟨areaIndex (1,2,3),true,(173421/500000)⟩⟩, .regular ⟨.polynomial 52,[13, 40, 353],⟨areaIndex (1,2,8),true,(30547/100000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(30547/100000)⟩, ⟨areaIndex (1,2,3),true,(173421/500000)⟩, ⟨areaIndex (0,3,5),true,(325487/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(21613/62500)⟩, ⟨areaIndex (2,4,8),true,(142037/1000000)⟩, ⟨areaIndex (1,3,8),true,(17959/100000)⟩,
   ⟨areaIndex (1,4,7),true,(69517/500000)⟩, ⟨areaIndex (5,7,8),true,(37671/250000)⟩, ⟨areaIndex (4,5,8),true,(53111/500000)⟩,
   ⟨areaIndex (0,5,8),true,(139487/1000000)⟩, ⟨areaIndex (0,2,5),true,(2287/12500)⟩, ⟨areaIndex (1,3,4),true,(171537/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 45,[325, 12, 356],⟨areaIndex (4,5,7),false,(327729/500000)⟩⟩, .regular ⟨.polynomial 19,[357, 355, 8],⟨areaIndex (2,5,8),true,(84171/250000)⟩⟩,
   .regular ⟨.polynomial 21,[10, 41, 9],⟨areaIndex (4,5,7),true,(178231/500000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (1,2,5),true,(173421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[344, 367, 379, 35, 14, 0, 329],⟨areaIndex (2,5,8),false,(293833/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[344, 367, 378, 37, 385, 16, 355],⟨areaIndex (3,4,7),true,(65121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[342, 359, 379, 21, 8, 30, 22],⟨areaIndex (3,5,7),true,(389991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[341, 356, 16, 385, 39, 372, 43],⟨areaIndex (1,7,8),true,(10941/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[341, 21, 373, 22, 39, 11, 386],⟨areaIndex (0,7,8),true,(151731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[342, 22, 374, 23, 372, 13, 360],⟨areaIndex (4,7,8),true,(99571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[338, 18, 44, 373, 375, 4, 3],⟨areaIndex (3,7,8),true,(135371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[339, 19, 45, 374, 29, 361, 27],⟨areaIndex (3,8,9),true,(146217/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(146217/1000000)⟩, ⟨areaIndex (3,7,8),true,(135371/1000000)⟩, ⟨areaIndex (4,7,8),true,(99571/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(151731/1000000)⟩, ⟨areaIndex (1,7,8),true,(10941/100000)⟩, ⟨areaIndex (3,5,7),true,(389991/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(65121/500000)⟩, ⟨areaIndex (2,5,8),false,(293833/500000)⟩, ⟨areaIndex (1,2,5),true,(173421/500000)⟩,
   ⟨areaIndex (4,5,7),true,(178231/500000)⟩, ⟨areaIndex (2,5,8),true,(84171/250000)⟩, ⟨areaIndex (4,5,7),false,(327729/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[309, 5, 368, 25, 8, 378],⟨areaIndex (1,5,7),true,(211541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[310, 362, 11, 39, 23, 15],⟨areaIndex (0,5,8),true,(69791/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[311, 363, 12, 40, 10, 380],⟨areaIndex (1,5,8),true,(261491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[312, 364, 13, 41, 38, 367],⟨areaIndex (4,5,8),true,(26559/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[341, 13, 372, 28, 405, 38, 403],⟨areaIndex (0,1,7),true,(15587/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[342, 1, 15, 21, 406, 39, 404],⟨areaIndex (0,1,8),true,(207747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[13, 25, 372, 374, 14, 18],⟨areaIndex (1,2,7),true,(10323/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[14, 26, 373, 375, 43, 45],⟨areaIndex (2,3,7),true,(18841/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[15, 27, 374, 376, 43, 24],⟨areaIndex (2,4,7),true,(133161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[16, 28, 375, 377, 380, 37, 9],⟨areaIndex (3,7,9),true,(5571/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[21, 29, 12, 6, 383, 46, 2],⟨areaIndex (2,3,8),true,(54337/250000)⟩⟩, .regular ⟨.polynomial 46,[377, 13],⟨areaIndex (0,2,4),true,(699421/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(699421/1000000)⟩, ⟨areaIndex (2,3,8),true,(54337/250000)⟩, ⟨areaIndex (3,7,9),true,(5571/40000)⟩,
   ⟨areaIndex (2,4,7),true,(133161/1000000)⟩, ⟨areaIndex (2,3,7),true,(18841/125000)⟩, ⟨areaIndex (1,2,7),true,(10323/100000)⟩,
   ⟨areaIndex (0,1,8),true,(207747/1000000)⟩, ⟨areaIndex (0,1,7),true,(15587/125000)⟩, ⟨areaIndex (4,5,8),true,(26559/250000)⟩,
   ⟨areaIndex (1,5,8),true,(261491/1000000)⟩, ⟨areaIndex (0,5,8),true,(69791/500000)⟩, ⟨areaIndex (1,5,7),true,(211541/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 26,[378, 13],⟨areaIndex (2,3,5),true,(735221/1000000)⟩⟩, .regular ⟨.polynomial 27,[379, 15],⟨areaIndex (2,4,5),true,(699421/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 401, 389],⟨areaIndex (0,1,4),true,(393747/1000000)⟩⟩, .regular ⟨.polynomial 30,[405, 13, 376],⟨areaIndex (0,3,5),true,(162791/500000)⟩⟩,
   .regular ⟨.polynomial 47,[9, 34, 7],⟨areaIndex (1,2,4),true,(15017/40000)⟩⟩, .regular ⟨.polynomial 31,[10, 21, 383],⟨areaIndex (1,2,8),true,(7641/25000)⟩⟩,
   .regular ⟨.polynomial 32,[395, 392, 8],⟨areaIndex (1,3,9),true,(13011/40000)⟩⟩, .regular ⟨.polynomial 33,[328, 11, 387],⟨areaIndex (3,5,7),false,(82909/125000)⟩⟩,
   .regular ⟨.polynomial 35,[381, 20, 375],⟨areaIndex (3,5,9),true,(332217/1000000)⟩⟩, .regular ⟨.polynomial 48,[9, 389, 43, 12, 358],⟨areaIndex (0,2,7),true,(101419/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[30, 388, 4, 390, 29],⟨areaIndex (1,2,7),true,(103257/1000000)⟩⟩, .regular ⟨.polynomial 36,[10, 389, 12, 391, 30],⟨areaIndex (2,3,7),true,(150747/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(150747/1000000)⟩, ⟨areaIndex (1,2,7),true,(103257/1000000)⟩, ⟨areaIndex (0,2,7),true,(101419/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(332217/1000000)⟩, ⟨areaIndex (3,5,7),false,(82909/125000)⟩, ⟨areaIndex (1,3,9),true,(13011/40000)⟩,
   ⟨areaIndex (1,2,8),true,(7641/25000)⟩, ⟨areaIndex (1,2,4),true,(15017/40000)⟩, ⟨areaIndex (0,3,5),true,(162791/500000)⟩,
   ⟨areaIndex (0,1,4),true,(393747/1000000)⟩, ⟨areaIndex (2,4,5),true,(699421/1000000)⟩, ⟨areaIndex (2,3,5),true,(735221/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 4,[10, 390, 40, 392, 31],⟨areaIndex (2,4,7),true,(133163/1000000)⟩⟩, .regular ⟨.polynomial 50,[10, 398, 417, 8, 374],⟨areaIndex (1,3,4),true,(85853/500000)⟩⟩,
   .regular ⟨.polynomial 37,[425, 13, 10, 34, 368],⟨areaIndex (0,2,5),true,(36633/200000)⟩⟩, .regular ⟨.polynomial 38,[0, 388, 11, 37, 336],⟨areaIndex (0,5,8),true,(139639/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[14, 389, 38, 392, 337],⟨areaIndex (4,5,8),true,(106237/1000000)⟩⟩, .regular ⟨.polynomial 11,[397, 46, 395, 407, 39, 406, 374],⟨areaIndex (5,7,8),true,(150743/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[4, 398, 36, 38, 407, 16, 339],⟨areaIndex (1,4,7),true,(139127/1000000)⟩⟩, .regular ⟨.polynomial 42,[5, 41, 394, 39, 406, 18, 368],⟨areaIndex (1,3,8),true,(89863/500000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 393, 34, 19, 398, 396, 12],⟨areaIndex (2,4,8),true,(142083/1000000)⟩⟩, .regular ⟨.polynomial 51,[11, 36, 399],⟨areaIndex (0,2,8),true,(6923/20000)⟩⟩,
   .regular ⟨.polynomial 44,[424, 6, 395],⟨areaIndex (0,3,5),true,(325639/1000000)⟩⟩, .regular ⟨.polynomial 17,[12, 412, 11],⟨areaIndex (1,2,3),true,(86751/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(86751/250000)⟩, ⟨areaIndex (0,3,5),true,(325639/1000000)⟩, ⟨areaIndex (0,2,8),true,(6923/20000)⟩,
   ⟨areaIndex (2,4,8),true,(142083/1000000)⟩, ⟨areaIndex (1,3,8),true,(89863/500000)⟩, ⟨areaIndex (1,4,7),true,(139127/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(150743/1000000)⟩, ⟨areaIndex (4,5,8),true,(106237/1000000)⟩, ⟨areaIndex (0,5,8),true,(139639/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(36633/200000)⟩, ⟨areaIndex (1,3,4),true,(85853/500000)⟩, ⟨areaIndex (2,4,7),true,(133163/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 52,[13, 40, 402],⟨areaIndex (1,2,8),true,(305667/1000000)⟩⟩, .regular ⟨.polynomial 45,[374, 12, 405],⟨areaIndex (4,5,7),false,(327707/500000)⟩⟩,
   .regular ⟨.polynomial 19,[406, 404, 8],⟨areaIndex (2,5,8),true,(336743/1000000)⟩⟩, .regular ⟨.polynomial 21,[10, 41, 9],⟨areaIndex (4,5,7),true,(356551/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (1,2,5),true,(86751/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[393, 416, 428, 35, 14, 0, 378],⟨areaIndex (2,5,8),false,(587619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[393, 416, 427, 37, 434, 16, 404],⟨areaIndex (3,4,7),true,(26053/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[391, 408, 428, 21, 8, 30, 22],⟨areaIndex (3,5,7),true,(390107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[390, 405, 16, 434, 39, 421, 43],⟨areaIndex (1,7,8),true,(54723/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[390, 21, 422, 22, 39, 11, 435],⟨areaIndex (0,7,8),true,(18981/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[391, 22, 423, 23, 421, 13, 409],⟨areaIndex (4,7,8),true,(99577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[387, 18, 44, 422, 424, 4, 3],⟨areaIndex (3,7,8),true,(33849/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(33849/250000)⟩, ⟨areaIndex (4,7,8),true,(99577/1000000)⟩, ⟨areaIndex (0,7,8),true,(18981/125000)⟩,
   ⟨areaIndex (1,7,8),true,(54723/500000)⟩, ⟨areaIndex (3,5,7),true,(390107/1000000)⟩, ⟨areaIndex (3,4,7),true,(26053/200000)⟩,
   ⟨areaIndex (2,5,8),false,(587619/1000000)⟩, ⟨areaIndex (1,2,5),true,(86751/250000)⟩, ⟨areaIndex (4,5,7),true,(356551/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(336743/1000000)⟩, ⟨areaIndex (4,5,7),false,(327707/500000)⟩, ⟨areaIndex (1,2,8),true,(305667/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[388, 19, 45, 423, 29, 410, 27],⟨areaIndex (3,8,9),true,(73113/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[358, 5, 417, 25, 8, 427],⟨areaIndex (1,5,7),true,(42331/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[359, 411, 11, 39, 23, 15],⟨areaIndex (0,5,8),true,(139681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[360, 412, 12, 40, 10, 429],⟨areaIndex (1,5,8),true,(261547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[361, 413, 13, 41, 38, 416],⟨areaIndex (4,5,8),true,(106243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[390, 13, 421, 28, 454, 38, 452],⟨areaIndex (0,1,7),true,(62363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[391, 1, 15, 21, 455, 39, 453],⟨areaIndex (0,1,8),true,(103939/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[13, 25, 421, 423, 14, 18],⟨areaIndex (1,2,7),true,(20659/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[14, 26, 422, 424, 43, 45],⟨areaIndex (2,3,7),true,(150759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[15, 27, 423, 425, 43, 24],⟨areaIndex (2,4,7),true,(133181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[16, 28, 424, 426, 429, 37, 9],⟨areaIndex (3,7,9),true,(139283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[21, 29, 12, 6, 432, 46, 2],⟨areaIndex (2,3,8),true,(108687/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(108687/500000)⟩, ⟨areaIndex (3,7,9),true,(139283/1000000)⟩, ⟨areaIndex (2,4,7),true,(133181/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(150759/1000000)⟩, ⟨areaIndex (1,2,7),true,(20659/200000)⟩, ⟨areaIndex (0,1,8),true,(103939/500000)⟩,
   ⟨areaIndex (0,1,7),true,(62363/500000)⟩, ⟨areaIndex (4,5,8),true,(106243/1000000)⟩, ⟨areaIndex (1,5,8),true,(261547/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(139681/1000000)⟩, ⟨areaIndex (1,5,7),true,(42331/200000)⟩, ⟨areaIndex (3,8,9),true,(73113/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 46,[426, 13],⟨areaIndex (0,2,4),true,(699427/1000000)⟩⟩, .regular ⟨.polynomial 26,[427, 13],⟨areaIndex (2,3,5),true,(367623/500000)⟩⟩,
   .regular ⟨.polynomial 27,[428, 15],⟨areaIndex (2,4,5),true,(699427/1000000)⟩⟩, .regular ⟨.polynomial 28,[8, 450, 438],⟨areaIndex (0,1,4),true,(196939/500000)⟩⟩,
   .regular ⟨.polynomial 30,[454, 13, 425],⟨areaIndex (0,3,5),true,(325681/1000000)⟩⟩, .regular ⟨.polynomial 47,[9, 34, 7],⟨areaIndex (1,2,4),true,(375603/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 21, 432],⟨areaIndex (1,2,8),true,(305741/1000000)⟩⟩, .regular ⟨.polynomial 32,[444, 441, 8],⟨areaIndex (1,3,9),true,(325283/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[377, 11, 436],⟨areaIndex (3,5,7),false,(663241/1000000)⟩⟩, .regular ⟨.polynomial 35,[430, 20, 424],⟨areaIndex (3,5,9),true,(166113/500000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 438, 43, 12, 407],⟨areaIndex (0,2,7),true,(20291/200000)⟩⟩, .regular ⟨.polynomial 49,[30, 437, 4, 439, 29],⟨areaIndex (1,2,7),true,(103307/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(103307/1000000)⟩, ⟨areaIndex (0,2,7),true,(20291/200000)⟩, ⟨areaIndex (3,5,9),true,(166113/500000)⟩,
   ⟨areaIndex (3,5,7),false,(663241/1000000)⟩, ⟨areaIndex (1,3,9),true,(325283/1000000)⟩, ⟨areaIndex (1,2,8),true,(305741/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(375603/1000000)⟩, ⟨areaIndex (0,3,5),true,(325681/1000000)⟩, ⟨areaIndex (0,1,4),true,(196939/500000)⟩,
   ⟨areaIndex (2,4,5),true,(699427/1000000)⟩, ⟨areaIndex (2,3,5),true,(367623/500000)⟩, ⟨areaIndex (0,2,4),true,(699427/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 36,[10, 438, 12, 440, 30],⟨areaIndex (2,3,7),true,(150767/1000000)⟩⟩, .regular ⟨.polynomial 4,[10, 439, 40, 441, 31],⟨areaIndex (2,4,7),true,(66591/500000)⟩⟩,
   .regular ⟨.polynomial 50,[10, 447, 466, 8, 423],⟨areaIndex (1,3,4),true,(8589/50000)⟩⟩, .regular ⟨.polynomial 37,[474, 13, 10, 34, 417],⟨areaIndex (0,2,5),true,(22907/125000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 437, 11, 37, 385],⟨areaIndex (0,5,8),true,(69853/500000)⟩⟩, .regular ⟨.polynomial 8,[14, 438, 38, 441, 386],⟨areaIndex (4,5,8),true,(26561/250000)⟩⟩,
   .regular ⟨.polynomial 11,[446, 46, 444, 456, 39, 455, 423],⟨areaIndex (5,7,8),true,(15077/100000)⟩⟩, .regular ⟨.polynomial 42,[4, 40, 442, 38, 454, 17, 416],⟨areaIndex (1,3,8),true,(35957/200000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 441, 33, 18, 446, 444, 11],⟨areaIndex (2,4,8),true,(71051/500000)⟩⟩, .regular ⟨.polynomial 51,[10, 35, 447],⟨areaIndex (0,2,8),true,(346303/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[472, 5, 443],⟨areaIndex (0,3,5),true,(162853/500000)⟩⟩, .regular ⟨.polynomial 17,[11, 460, 10],⟨areaIndex (1,2,3),true,(173537/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(173537/500000)⟩, ⟨areaIndex (0,3,5),true,(162853/500000)⟩, ⟨areaIndex (0,2,8),true,(346303/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(71051/500000)⟩, ⟨areaIndex (1,3,8),true,(35957/200000)⟩, ⟨areaIndex (5,7,8),true,(15077/100000)⟩,
   ⟨areaIndex (4,5,8),true,(26561/250000)⟩, ⟨areaIndex (0,5,8),true,(69853/500000)⟩, ⟨areaIndex (0,2,5),true,(22907/125000)⟩,
   ⟨areaIndex (1,3,4),true,(8589/50000)⟩, ⟨areaIndex (2,4,7),true,(66591/500000)⟩, ⟨areaIndex (2,3,7),true,(150767/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 52,[12, 39, 450],⟨areaIndex (1,2,8),true,(305753/1000000)⟩⟩, .regular ⟨.polynomial 45,[422, 11, 453],⟨areaIndex (4,5,7),false,(131079/200000)⟩⟩,
   .regular ⟨.polynomial 19,[454, 452, 7],⟨areaIndex (2,5,8),true,(33677/100000)⟩⟩, .regular ⟨.polynomial 21,[9, 40, 8],⟨areaIndex (4,5,7),true,(356591/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (1,2,5),true,(173537/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[441, 464, 476, 34, 13, 0, 426],⟨areaIndex (2,5,8),false,(293799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[441, 464, 475, 36, 482, 15, 452],⟨areaIndex (3,4,7),true,(32569/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[439, 456, 476, 20, 8, 29, 21],⟨areaIndex (3,5,7),true,(195079/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[438, 453, 15, 482, 38, 469, 42],⟨areaIndex (1,7,8),true,(54731/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[438, 20, 470, 21, 38, 11, 483],⟨areaIndex (0,7,8),true,(1519/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[439, 21, 471, 22, 469, 13, 457],⟨areaIndex (4,7,8),true,(99579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[435, 17, 43, 470, 472, 4, 3],⟨areaIndex (3,7,8),true,(135407/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(135407/1000000)⟩, ⟨areaIndex (4,7,8),true,(99579/1000000)⟩, ⟨areaIndex (0,7,8),true,(1519/10000)⟩,
   ⟨areaIndex (1,7,8),true,(54731/500000)⟩, ⟨areaIndex (3,5,7),true,(195079/500000)⟩, ⟨areaIndex (3,4,7),true,(32569/250000)⟩,
   ⟨areaIndex (2,5,8),false,(293799/500000)⟩, ⟨areaIndex (1,2,5),true,(173537/500000)⟩, ⟨areaIndex (4,5,7),true,(356591/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(33677/100000)⟩, ⟨areaIndex (4,5,7),false,(131079/200000)⟩, ⟨areaIndex (1,2,8),true,(305753/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[436, 18, 44, 471, 28, 458, 26],⟨areaIndex (3,8,9),true,(14623/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[406, 458, 10, 37, 21, 14],⟨areaIndex (0,5,8),true,(5589/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[407, 459, 11, 38, 35, 462],⟨areaIndex (4,5,8),true,(106247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[436, 11, 467, 25, 500, 35, 498],⟨areaIndex (0,1,7),true,(6237/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[437, 1, 13, 19, 501, 36, 499],⟨areaIndex (0,1,8),true,(207937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[11, 22, 467, 469, 12, 16],⟨areaIndex (1,2,7),true,(103323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[12, 23, 468, 470, 40, 42],⟨areaIndex (2,3,7),true,(37693/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[13, 24, 469, 471, 40, 22],⟨areaIndex (2,4,7),true,(13319/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[14, 25, 470, 472, 475, 34, 7],⟨areaIndex (3,7,9),true,(139287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[19, 26, 10, 6, 478, 43, 2],⟨areaIndex (2,3,8),true,(43477/200000)⟩⟩,
   .regular ⟨.polynomial 46,[472, 11],⟨areaIndex (0,2,4),true,(699429/1000000)⟩⟩, .regular ⟨.polynomial 26,[473, 11],⟨areaIndex (2,3,5),true,(735257/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(735257/1000000)⟩, ⟨areaIndex (0,2,4),true,(699429/1000000)⟩, ⟨areaIndex (2,3,8),true,(43477/200000)⟩,
   ⟨areaIndex (3,7,9),true,(139287/1000000)⟩, ⟨areaIndex (2,4,7),true,(13319/100000)⟩, ⟨areaIndex (2,3,7),true,(37693/250000)⟩,
   ⟨areaIndex (1,2,7),true,(103323/1000000)⟩, ⟨areaIndex (0,1,8),true,(207937/1000000)⟩, ⟨areaIndex (0,1,7),true,(6237/50000)⟩,
   ⟨areaIndex (4,5,8),true,(106247/1000000)⟩, ⟨areaIndex (0,5,8),true,(5589/40000)⟩, ⟨areaIndex (3,8,9),true,(14623/100000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 27,[474, 13],⟨areaIndex (2,4,5),true,(699429/1000000)⟩⟩, .regular ⟨.polynomial 53,[9, 494, 483],⟨areaIndex (0,1,9),true,(15537/50000)⟩⟩,
   .regular ⟨.polynomial 30,[500, 12, 471],⟨areaIndex (0,3,5),true,(13029/40000)⟩⟩, .regular ⟨.polynomial 31,[9, 18, 477],⟨areaIndex (1,2,8),true,(61157/200000)⟩⟩,
   .regular ⟨.polynomial 32,[489, 486, 7],⟨areaIndex (1,3,9),true,(325287/1000000)⟩⟩, .regular ⟨.polynomial 33,[422, 10, 481],⟨areaIndex (3,5,7),false,(165807/250000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 482, 38, 10, 451],⟨areaIndex (0,2,7),true,(101471/1000000)⟩⟩, .regular ⟨.polynomial 49,[26, 481, 3, 483, 25],⟨areaIndex (1,2,7),true,(3229/31250)⟩⟩,
   .regular ⟨.polynomial 36,[8, 482, 10, 484, 26],⟨areaIndex (2,3,7),true,(18847/125000)⟩⟩, .regular ⟨.polynomial 37,[516, 9, 6, 28, 459],⟨areaIndex (0,2,5),true,(36659/200000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 479, 7, 31, 427],⟨areaIndex (0,5,8),true,(17467/125000)⟩⟩, .regular ⟨.polynomial 11,[487, 39, 485, 497, 32, 496, 464],⟨areaIndex (5,7,8),true,(150781/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(150781/1000000)⟩, ⟨areaIndex (0,5,8),true,(17467/125000)⟩, ⟨areaIndex (0,2,5),true,(36659/200000)⟩,
   ⟨areaIndex (2,3,7),true,(18847/125000)⟩, ⟨areaIndex (1,2,7),true,(3229/31250)⟩, ⟨areaIndex (0,2,7),true,(101471/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(165807/250000)⟩, ⟨areaIndex (1,3,9),true,(325287/1000000)⟩, ⟨areaIndex (1,2,8),true,(61157/200000)⟩,
   ⟨areaIndex (0,3,5),true,(13029/40000)⟩, ⟨areaIndex (0,1,9),true,(15537/50000)⟩, ⟨areaIndex (2,4,5),true,(699429/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 43,[16, 481, 25, 12, 486, 484, 6],⟨areaIndex (2,4,8),true,(14211/100000)⟩⟩, .regular ⟨.polynomial 51,[6, 27, 487],⟨areaIndex (0,2,8),true,(346371/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[512, 3, 483],⟨areaIndex (0,3,5),true,(40717/125000)⟩⟩, .regular ⟨.polynomial 17,[7, 500, 6],⟨areaIndex (1,2,3),true,(10847/31250)⟩⟩,
   .regular ⟨.polynomial 52,[8, 31, 490],⟨areaIndex (1,2,8),true,(30579/100000)⟩⟩, .regular ⟨.polynomial 19,[493, 491, 5],⟨areaIndex (2,5,8),true,(336781/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (1,2,5),true,(10847/31250)⟩⟩, .regular ⟨.polynomial 54,[18],⟨areaIndex (2,3,4),false,(300571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[480, 503, 515, 27, 10, 1, 465],⟨areaIndex (2,5,8),false,(587589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[438, 490, 3, 23, 2, 507],⟨areaIndex (1,5,8),true,(261583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 10, 496, 498, 3, 5],⟨areaIndex (1,2,7),true,(12917/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 11, 497, 499, 22, 10],⟨areaIndex (2,4,7),true,(133193/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(133193/1000000)⟩, ⟨areaIndex (1,2,7),true,(12917/125000)⟩, ⟨areaIndex (1,5,8),true,(261583/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(587589/1000000)⟩, ⟨areaIndex (2,3,4),false,(300571/1000000)⟩, ⟨areaIndex (1,2,5),true,(10847/31250)⟩,
   ⟨areaIndex (2,5,8),true,(336781/1000000)⟩, ⟨areaIndex (1,2,8),true,(30579/100000)⟩, ⟨areaIndex (1,2,3),true,(10847/31250)⟩,
   ⟨areaIndex (0,3,5),true,(40717/125000)⟩, ⟨areaIndex (0,2,8),true,(346371/1000000)⟩, ⟨areaIndex (2,4,8),true,(14211/100000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(15537/50000)⟩, ⟨areaIndex (0,2,8),true,(346371/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(40717/125000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(12917/125000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(325287/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(261583/1000000)⟩, ⟨areaIndex (2,3,4),false,(300571/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(133193/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state38.contains) = true := by decide +kernel
  intro e he
  exact hb39 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmpppmmStage0
