module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmppmpmH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((379167/1000000),(638471/1000000)), ((21139/200000),(201211/500000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(907/1000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((16467/40000),(788577/1000000)), ((206333/1000000),(117717/200000)), ((21133/200000),(143449/250000)), ((89497/200000),(223627/250000)), ((365581/500000),(1)), ((119863/1000000),(276621/500000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (1,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(406069467/500000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(37871881/40000000)⟩,
   ⟨areaIndex (1,8,9),false,(3999897871/5000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(620833/1000000)⟩, ⟨areaIndex (0,4,5),false,(547312093641/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(620833/1000000)⟩, ⟨areaIndex (0,2,3),false,(875199990233/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(141669714401/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(300468981671/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(124800009767/1000000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(22883/40000)⟩, ⟨areaIndex (0,2,3),true,(10179347701/20000000000)⟩, ⟨areaIndex (0,1,9),true,(86441433883/500000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(40314856133/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (406069467/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (37871881/40000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (3999897871/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (620833/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (547312093641/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (620833/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (875199990233/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (141669714401/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (300468981671/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (124800009767/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (22883/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (10179347701/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (86441433883/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (40314856133/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 4 3 5 8 9

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 9 1 3 5 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 3 0 2 7 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 3 0 5 7 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 7 2 3 4 5

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 5 0 3 4 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 3 5 0 4 8 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 4 8 0 1 3 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,5,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,5,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,5,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def terms19 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (2,4,8) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,5,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (3,5,7) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (3,5,9) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 4 8 2 3 5 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (4,5,7) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,3,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   clause19_holds S hbox hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 29, 17],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[61, 51, 59, 55, 13],⟨areaIndex (0,2,5),true,(55869/500000)⟩⟩,
   .regular ⟨.polynomial 2,[38, 30, 35, 34, 4],⟨areaIndex (2,4,9),true,(20613/200000)⟩⟩, .regular ⟨.polynomial 3,[35, 30, 34, 32, 2],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[63, 25, 55, 42, 9],⟨areaIndex (0,3,7),true,(139799/1000000)⟩⟩, .regular ⟨.polynomial 5,[40, 19, 33, 25, 5],⟨areaIndex (2,5,8),true,(5571/50000)⟩⟩,
   .regular ⟨.polynomial 6,[26, 54, 20, 58, 25, 55, 14],⟨areaIndex (3,8,9),true,(11967/100000)⟩⟩, .regular ⟨.polynomial 7,[46, 52, 28, 63, 45, 53, 16],⟨areaIndex (1,5,7),true,(165847/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[34, 67, 53, 51, 61, 46, 12],⟨areaIndex (0,2,7),true,(102407/1000000)⟩⟩, .regular ⟨.polynomial 9,[24, 68, 54, 48, 55, 47, 13],⟨areaIndex (0,5,7),true,(170189/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[46, 2, 35, 52, 42, 48, 12],⟨areaIndex (1,4,7),true,(98047/1000000)⟩⟩, .regular ⟨.polynomial 11,[63, 5, 34, 9, 60, 46, 12],⟨areaIndex (0,3,8),true,(25193/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(25193/250000)⟩, ⟨areaIndex (1,4,7),true,(98047/1000000)⟩, ⟨areaIndex (0,5,7),true,(170189/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(102407/1000000)⟩, ⟨areaIndex (1,5,7),true,(165847/1000000)⟩, ⟨areaIndex (3,8,9),true,(11967/100000)⟩,
   ⟨areaIndex (2,5,8),true,(5571/50000)⟩, ⟨areaIndex (0,3,7),true,(139799/1000000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(20613/200000)⟩, ⟨areaIndex (0,2,5),true,(55869/500000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[61, 31, 56, 37, 60, 32, 22],⟨areaIndex (4,8,9),true,(128597/1000000)⟩⟩, .regular ⟨.polynomial 13,[72, 30, 52, 62, 71, 36, 23],⟨areaIndex (1,4,8),true,(165109/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 61, 34],⟨areaIndex (0,3,5),true,(71693/250000)⟩⟩, .regular ⟨.polynomial 15,[10, 60, 33],⟨areaIndex (0,3,9),true,(325799/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 61, 31],⟨areaIndex (0,5,9),true,(356189/1000000)⟩⟩, .regular ⟨.polynomial 17,[13, 43, 32],⟨areaIndex (2,5,9),true,(291223/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[38, 11, 32],⟨areaIndex (3,5,9),true,(30567/100000)⟩⟩, .regular ⟨.polynomial 19,[1],⟨areaIndex (4,5,9),false,(708777/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[63],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 21,[71],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 22,[47],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 23,[55],⟨areaIndex (2,3,4),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (4,5,9),false,(708777/1000000)⟩, ⟨areaIndex (3,5,9),true,(30567/100000)⟩,
   ⟨areaIndex (2,5,9),true,(291223/1000000)⟩, ⟨areaIndex (0,5,9),true,(356189/1000000)⟩, ⟨areaIndex (0,3,9),true,(325799/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(71693/250000)⟩, ⟨areaIndex (1,4,8),true,(165109/1000000)⟩, ⟨areaIndex (4,8,9),true,(128597/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[32, 41, 71, 73, 81, 13, 16],⟨areaIndex (1,7,8),true,(21247/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[33, 42, 72, 74, 80, 61, 60],⟨areaIndex (2,3,8),true,(282587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[34, 43, 73, 75, 21, 50, 47],⟨areaIndex (3,7,8),true,(132557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[35, 44, 74, 76, 11, 49, 8],⟨areaIndex (3,8,9),true,(84347/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[35, 43, 73, 18, 88, 7, 69],⟨areaIndex (1,2,7),true,(60431/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,5, true⟩,[36, 44, 74, 19, 37, 9],⟨areaIndex (4,5,7),false,(36151/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[36, 64, 68, 1, 16, 60, 53],⟨areaIndex (4,7,8),true,(31897/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[34, 44, 68, 6, 71, 54, 53],⟨areaIndex (3,4,7),true,(20227/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[9, 52, 26, 6, 68, 33],⟨areaIndex (2,4,8),false,(33417/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[0, 2, 60, 64, 65, 27],⟨areaIndex (2,5,7),true,(56037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 50, 3, 51, 88, 12, 25],⟨areaIndex (0,2,8),true,(347/1600)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[5, 51, 4, 52, 67, 1],⟨areaIndex (2,5,8),true,(129603/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(129603/1000000)⟩, ⟨areaIndex (0,2,8),true,(347/1600)⟩, ⟨areaIndex (2,5,7),true,(56037/500000)⟩,
   ⟨areaIndex (2,4,8),false,(33417/50000)⟩, ⟨areaIndex (3,4,7),true,(20227/200000)⟩, ⟨areaIndex (4,7,8),true,(31897/250000)⟩,
   ⟨areaIndex (4,5,7),false,(36151/62500)⟩, ⟨areaIndex (1,2,7),true,(60431/500000)⟩, ⟨areaIndex (3,8,9),true,(84347/500000)⟩,
   ⟨areaIndex (3,7,8),true,(132557/1000000)⟩, ⟨areaIndex (2,3,8),true,(282587/1000000)⟩, ⟨areaIndex (1,7,8),true,(21247/200000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[16, 50, 23, 53, 37, 33],⟨areaIndex (2,4,8),false,(636707/1000000)⟩⟩, .regular ⟨.polynomial 24,[68, 64, 6],⟨areaIndex (2,4,8),true,(78397/250000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 64, 53],⟨areaIndex (2,5,9),true,(149037/500000)⟩⟩, .regular ⟨.polynomial 26,[59, 12, 55],⟨areaIndex (3,5,7),true,(318557/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[60, 12, 54],⟨areaIndex (3,5,9),true,(177347/500000)⟩⟩, .regular ⟨.polynomial 28,[95, 68, 6, 72, 4],⟨areaIndex (0,2,7),true,(115237/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[78, 3, 75, 74, 19],⟨areaIndex (2,4,9),true,(55039/500000)⟩⟩, .regular ⟨.polynomial 3,[75, 70, 74, 7, 6],⟨areaIndex (2,5,7),true,(60149/500000)⟩⟩,
   .regular ⟨.polynomial 4,[103, 4, 29, 82, 49],⟨areaIndex (0,3,7),true,(31327/200000)⟩⟩, .regular ⟨.polynomial 29,[77, 61, 1, 62, 15],⟨areaIndex (2,5,8),true,(65463/500000)⟩⟩,
   .regular ⟨.polynomial 9,[61, 105, 91, 85, 29, 84, 50],⟨areaIndex (0,5,7),true,(180387/1000000)⟩⟩, .regular ⟨.polynomial 11,[99, 1, 70, 25, 96, 82, 48],⟨areaIndex (0,3,8),true,(60589/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(60589/500000)⟩, ⟨areaIndex (0,5,7),true,(180387/1000000)⟩, ⟨areaIndex (2,5,8),true,(65463/500000)⟩,
   ⟨areaIndex (0,3,7),true,(31327/200000)⟩, ⟨areaIndex (2,5,7),true,(60149/500000)⟩, ⟨areaIndex (2,4,9),true,(55039/500000)⟩,
   ⟨areaIndex (0,2,7),true,(115237/1000000)⟩, ⟨areaIndex (3,5,9),true,(177347/500000)⟩, ⟨areaIndex (3,5,7),true,(318557/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(149037/500000)⟩, ⟨areaIndex (2,4,8),true,(78397/250000)⟩, ⟨areaIndex (2,4,8),false,(636707/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[7, 10, 9, 71, 81, 65, 25],⟨areaIndex (4,8,9),true,(162731/1000000)⟩⟩, .regular ⟨.polynomial 14,[1, 96, 69],⟨areaIndex (0,3,5),true,(153589/500000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 95, 65],⟨areaIndex (0,5,9),true,(366387/1000000)⟩⟩, .regular ⟨.polynomial 17,[7, 77, 66],⟨areaIndex (2,5,9),true,(153149/500000)⟩⟩,
   .regular ⟨.polynomial 19,[0],⟨areaIndex (4,5,9),false,(346851/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[64, 87, 8, 11, 102, 15, 76],⟨areaIndex (4,7,8),true,(66239/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[62, 71, 101, 103, 9, 22, 14],⟨areaIndex (3,7,8),true,(14751/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,5, true⟩,[62, 70, 100, 8, 63, 2],⟨areaIndex (4,5,7),false,(283929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[57, 73, 10, 18, 89, 78, 15],⟨areaIndex (3,8,9),true,(186087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[20, 3, 84, 88, 89, 11],⟨areaIndex (2,5,7),true,(30123/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 74, 4, 75, 112, 36, 16],⟨areaIndex (0,2,8),true,(228259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[6, 73, 10, 76, 60, 16],⟨areaIndex (2,4,8),false,(315223/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(315223/500000)⟩, ⟨areaIndex (0,2,8),true,(228259/1000000)⟩, ⟨areaIndex (2,5,7),true,(30123/250000)⟩,
   ⟨areaIndex (3,8,9),true,(186087/1000000)⟩, ⟨areaIndex (4,5,7),false,(283929/500000)⟩, ⟨areaIndex (3,7,8),true,(14751/100000)⟩,
   ⟨areaIndex (4,7,8),true,(66239/500000)⟩, ⟨areaIndex (4,5,9),false,(346851/500000)⟩, ⟨areaIndex (2,5,9),true,(153149/500000)⟩,
   ⟨areaIndex (0,5,9),true,(366387/1000000)⟩, ⟨areaIndex (0,3,5),true,(153589/500000)⟩, ⟨areaIndex (4,8,9),true,(162731/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[7, 74, 11, 77, 92, 8],⟨areaIndex (2,5,8),true,(134103/1000000)⟩⟩, .regular ⟨.polynomial 24,[92, 88, 7],⟨areaIndex (2,4,8),true,(159239/500000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 88, 77],⟨areaIndex (2,5,9),true,(76623/250000)⟩⟩, .regular ⟨.polynomial 26,[83, 8, 79],⟨areaIndex (3,5,7),true,(33351/100000)⟩⟩,
   .regular ⟨.polynomial 27,[84, 7, 78],⟨areaIndex (3,5,9),true,(372087/1000000)⟩⟩, .regular ⟨.polynomial 28,[119, 92, 6, 96, 5],⟨areaIndex (0,2,7),true,(5903/50000)⟩⟩,
   .regular ⟨.polynomial 2,[102, 3, 99, 98, 43],⟨areaIndex (2,4,9),true,(111177/1000000)⟩⟩, .regular ⟨.polynomial 3,[99, 94, 98, 6, 7],⟨areaIndex (2,5,7),true,(122157/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[127, 4, 18, 106, 73],⟨areaIndex (0,3,7),true,(164639/1000000)⟩⟩, .regular ⟨.polynomial 31,[101, 83, 6, 86, 16],⟨areaIndex (2,5,8),true,(134129/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[85, 129, 115, 109, 19, 108, 74],⟨areaIndex (0,5,7),true,(90867/500000)⟩⟩, .regular ⟨.polynomial 11,[123, 1, 94, 49, 120, 106, 72],⟨areaIndex (0,3,8),true,(3801/31250)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(3801/31250)⟩, ⟨areaIndex (0,5,7),true,(90867/500000)⟩, ⟨areaIndex (2,5,8),true,(134129/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(164639/1000000)⟩, ⟨areaIndex (2,5,7),true,(122157/1000000)⟩, ⟨areaIndex (2,4,9),true,(111177/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(5903/50000)⟩, ⟨areaIndex (3,5,9),true,(372087/1000000)⟩, ⟨areaIndex (3,5,7),true,(33351/100000)⟩,
   ⟨areaIndex (2,5,9),true,(76623/250000)⟩, ⟨areaIndex (2,4,8),true,(159239/500000)⟩, ⟨areaIndex (2,5,8),true,(134103/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 30,[7, 10, 9, 95, 105, 89, 49],⟨areaIndex (4,8,9),true,(85807/500000)⟩⟩, .regular ⟨.polynomial 14,[1, 120, 93],⟨areaIndex (0,3,5),true,(19227/62500)⟩⟩,
   .regular ⟨.polynomial 16,[3, 119, 89],⟨areaIndex (0,5,9),true,(183867/500000)⟩⟩, .regular ⟨.polynomial 17,[7, 101, 90],⟨areaIndex (2,5,9),true,(308157/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[0],⟨areaIndex (4,5,9),false,(691843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[88, 111, 8, 11, 126, 15, 100],⟨areaIndex (4,7,8),true,(27083/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[86, 95, 125, 127, 9, 46, 14],⟨areaIndex (3,7,8),true,(151411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,5, true⟩,[86, 94, 124, 8, 87, 2],⟨areaIndex (4,5,7),false,(141639/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[81, 97, 10, 18, 113, 102, 15],⟨areaIndex (3,8,9),true,(96911/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[21, 3, 108, 112, 113, 11],⟨areaIndex (2,5,7),true,(122161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 98, 4, 99, 136, 60, 16],⟨areaIndex (0,2,8),true,(231053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[6, 97, 10, 100, 84, 16],⟨areaIndex (2,4,8),false,(629623/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(629623/1000000)⟩, ⟨areaIndex (0,2,8),true,(231053/1000000)⟩, ⟨areaIndex (2,5,7),true,(122161/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(96911/500000)⟩, ⟨areaIndex (4,5,7),false,(141639/250000)⟩, ⟨areaIndex (3,7,8),true,(151411/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(27083/200000)⟩, ⟨areaIndex (4,5,9),false,(691843/1000000)⟩, ⟨areaIndex (2,5,9),true,(308157/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(183867/500000)⟩, ⟨areaIndex (0,3,5),true,(19227/62500)⟩, ⟨areaIndex (4,8,9),true,(85807/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[7, 98, 11, 101, 116, 8],⟨areaIndex (2,5,8),true,(134713/1000000)⟩⟩, .regular ⟨.polynomial 24,[116, 112, 7],⟨areaIndex (2,4,8),true,(64283/200000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 112, 101],⟨areaIndex (2,5,9),true,(308161/1000000)⟩⟩, .regular ⟨.polynomial 26,[107, 8, 103],⟨areaIndex (3,5,7),true,(337411/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[108, 7, 102],⟨areaIndex (3,5,9),true,(189911/500000)⟩⟩, .regular ⟨.polynomial 28,[143, 116, 6, 120, 5],⟨areaIndex (0,2,7),true,(118627/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[126, 3, 123, 122, 67],⟨areaIndex (2,4,9),true,(22279/200000)⟩⟩, .regular ⟨.polynomial 3,[123, 118, 122, 6, 7],⟨areaIndex (2,5,7),true,(122407/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[151, 4, 18, 130, 97],⟨areaIndex (0,3,7),true,(16627/100000)⟩⟩, .regular ⟨.polynomial 31,[125, 107, 6, 110, 16],⟨areaIndex (2,5,8),true,(67357/500000)⟩⟩,
   .regular ⟨.polynomial 9,[109, 153, 139, 133, 19, 132, 98],⟨areaIndex (0,5,7),true,(22739/125000)⟩⟩, .regular ⟨.polynomial 11,[147, 1, 118, 73, 144, 130, 96],⟨areaIndex (0,3,8),true,(24343/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(24343/200000)⟩, ⟨areaIndex (0,5,7),true,(22739/125000)⟩, ⟨areaIndex (2,5,8),true,(67357/500000)⟩,
   ⟨areaIndex (0,3,7),true,(16627/100000)⟩, ⟨areaIndex (2,5,7),true,(122407/1000000)⟩, ⟨areaIndex (2,4,9),true,(22279/200000)⟩,
   ⟨areaIndex (0,2,7),true,(118627/1000000)⟩, ⟨areaIndex (3,5,9),true,(189911/500000)⟩, ⟨areaIndex (3,5,7),true,(337411/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(308161/1000000)⟩, ⟨areaIndex (2,4,8),true,(64283/200000)⟩, ⟨areaIndex (2,5,8),true,(134713/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 30,[7, 10, 9, 119, 129, 113, 73],⟨areaIndex (4,8,9),true,(175731/1000000)⟩⟩, .regular ⟨.polynomial 14,[1, 144, 117],⟨areaIndex (0,3,5),true,(61543/200000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 143, 113],⟨areaIndex (0,5,9),true,(45989/125000)⟩⟩, .regular ⟨.polynomial 17,[7, 125, 114],⟨areaIndex (2,5,9),true,(308407/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[0],⟨areaIndex (4,5,9),false,(691593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[112, 135, 8, 11, 150, 15, 124],⟨areaIndex (4,7,8),true,(68197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[110, 119, 149, 151, 9, 70, 14],⟨areaIndex (3,7,8),true,(152351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,5, true⟩,[110, 118, 148, 8, 111, 2],⟨areaIndex (4,5,7),false,(566381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[105, 121, 10, 18, 137, 126, 15],⟨areaIndex (3,8,9),true,(49393/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[1, 121, 3, 122, 159, 83, 15],⟨areaIndex (0,2,8),true,(231703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[5, 120, 9, 123, 107, 15],⟨areaIndex (2,4,8),false,(629503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[6, 121, 10, 124, 139, 7],⟨areaIndex (2,5,8),true,(26959/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(26959/200000)⟩, ⟨areaIndex (2,4,8),false,(629503/1000000)⟩, ⟨areaIndex (0,2,8),true,(231703/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(49393/250000)⟩, ⟨areaIndex (4,5,7),false,(566381/1000000)⟩, ⟨areaIndex (3,7,8),true,(152351/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(68197/500000)⟩, ⟨areaIndex (4,5,9),false,(691593/1000000)⟩, ⟨areaIndex (2,5,9),true,(308407/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(45989/125000)⟩, ⟨areaIndex (0,3,5),true,(61543/200000)⟩, ⟨areaIndex (4,8,9),true,(175731/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 24,[139, 135, 6],⟨areaIndex (2,4,8),true,(161197/500000)⟩⟩, .regular ⟨.polynomial 26,[129, 6, 125],⟨areaIndex (3,5,7),true,(338351/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[130, 5, 124],⟨areaIndex (3,5,9),true,(95893/250000)⟩⟩, .regular ⟨.polynomial 28,[165, 138, 5, 142, 4],⟨areaIndex (0,2,7),true,(59373/500000)⟩⟩,
   .regular ⟨.polynomial 2,[148, 12, 145, 144, 89],⟨areaIndex (2,4,9),true,(111427/1000000)⟩⟩, .regular ⟨.polynomial 3,[145, 140, 144, 5, 6],⟨areaIndex (2,5,7),true,(61221/500000)⟩⟩,
   .regular ⟨.polynomial 4,[173, 4, 16, 152, 119],⟨areaIndex (0,3,7),true,(166661/1000000)⟩⟩, .regular ⟨.polynomial 9,[130, 174, 160, 154, 16, 153, 119],⟨areaIndex (0,5,7),true,(11371/62500)⟩⟩,
   .regular ⟨.polynomial 11,[168, 8, 139, 94, 165, 151, 117],⟨areaIndex (0,3,8),true,(60863/500000)⟩⟩, .regular ⟨.polynomial 30,[6, 8, 17, 140, 150, 134, 94],⟨areaIndex (4,8,9),true,(177499/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[1, 165, 138],⟨areaIndex (0,3,5),true,(153863/500000)⟩⟩, .regular ⟨.polynomial 16,[3, 164, 134],⟨areaIndex (0,5,9),true,(5749/15625)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(5749/15625)⟩, ⟨areaIndex (0,3,5),true,(153863/500000)⟩, ⟨areaIndex (4,8,9),true,(177499/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(60863/500000)⟩, ⟨areaIndex (0,5,7),true,(11371/62500)⟩, ⟨areaIndex (0,3,7),true,(166661/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(61221/500000)⟩, ⟨areaIndex (2,4,9),true,(111427/1000000)⟩, ⟨areaIndex (0,2,7),true,(59373/500000)⟩,
   ⟨areaIndex (3,5,9),true,(95893/250000)⟩, ⟨areaIndex (3,5,7),true,(338351/1000000)⟩, ⟨areaIndex (2,4,8),true,(161197/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 17,[6, 146, 135],⟨areaIndex (2,5,9),true,(154221/500000)⟩⟩, .regular ⟨.polynomial 19,[0],⟨areaIndex (4,5,9),false,(345779/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[133, 156, 7, 10, 171, 13, 145],⟨areaIndex (4,7,8),true,(68341/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[131, 140, 170, 172, 8, 91, 13],⟨areaIndex (3,7,8),true,(152577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,5, true⟩,[131, 139, 169, 8, 132, 2],⟨areaIndex (4,5,7),false,(141589/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[126, 142, 17, 16, 158, 147, 14],⟨areaIndex (3,8,9),true,(99631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[1, 142, 3, 143, 180, 104, 14],⟨areaIndex (0,2,8),true,(231861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[5, 141, 9, 144, 128, 14],⟨areaIndex (2,4,8),false,(314743/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[6, 142, 10, 145, 160, 7],⟨areaIndex (2,5,8),true,(134807/1000000)⟩⟩, .regular ⟨.polynomial 24,[160, 156, 6],⟨areaIndex (2,4,8),true,(161341/500000)⟩⟩,
   .regular ⟨.polynomial 26,[150, 6, 146],⟨areaIndex (3,5,7),true,(338577/1000000)⟩⟩, .regular ⟨.polynomial 27,[151, 5, 145],⟨areaIndex (3,5,9),true,(192631/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(192631/500000)⟩, ⟨areaIndex (3,5,7),true,(338577/1000000)⟩, ⟨areaIndex (2,4,8),true,(161341/500000)⟩,
   ⟨areaIndex (2,5,8),true,(134807/1000000)⟩, ⟨areaIndex (2,4,8),false,(314743/500000)⟩, ⟨areaIndex (0,2,8),true,(231861/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(99631/500000)⟩, ⟨areaIndex (4,5,7),false,(141589/250000)⟩, ⟨areaIndex (3,7,8),true,(152577/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(68341/500000)⟩, ⟨areaIndex (4,5,9),false,(345779/500000)⟩, ⟨areaIndex (2,5,9),true,(154221/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 28,[186, 159, 5, 163, 4],⟨areaIndex (0,2,7),true,(118773/1000000)⟩⟩, .regular ⟨.polynomial 2,[169, 12, 166, 165, 110],⟨areaIndex (2,4,9),true,(111431/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[166, 161, 165, 5, 6],⟨areaIndex (2,5,7),true,(122447/1000000)⟩⟩, .regular ⟨.polynomial 4,[194, 4, 16, 173, 140],⟨areaIndex (0,3,7),true,(83377/500000)⟩⟩,
   .regular ⟨.polynomial 9,[151, 195, 181, 175, 16, 174, 140],⟨areaIndex (0,5,7),true,(181939/1000000)⟩⟩, .regular ⟨.polynomial 11,[189, 8, 160, 115, 186, 172, 138],⟨areaIndex (0,3,8),true,(1902/15625)⟩⟩,
   .regular ⟨.polynomial 30,[6, 8, 17, 161, 171, 155, 115],⟨areaIndex (4,8,9),true,(89113/500000)⟩⟩, .regular ⟨.polynomial 14,[1, 186, 159],⟨areaIndex (0,3,5),true,(19233/62500)⟩⟩,
   .regular ⟨.polynomial 16,[3, 185, 155],⟨areaIndex (0,5,9),true,(367939/1000000)⟩⟩, .regular ⟨.polynomial 17,[6, 167, 156],⟨areaIndex (2,5,9),true,(308447/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[0],⟨areaIndex (4,5,9),false,(691553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[154, 177, 7, 10, 192, 13, 166],⟨areaIndex (4,7,8),true,(136761/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(136761/1000000)⟩, ⟨areaIndex (4,5,9),false,(691553/1000000)⟩, ⟨areaIndex (2,5,9),true,(308447/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(367939/1000000)⟩, ⟨areaIndex (0,3,5),true,(19233/62500)⟩, ⟨areaIndex (4,8,9),true,(89113/500000)⟩,
   ⟨areaIndex (0,3,8),true,(1902/15625)⟩, ⟨areaIndex (0,5,7),true,(181939/1000000)⟩, ⟨areaIndex (0,3,7),true,(83377/500000)⟩,
   ⟨areaIndex (2,5,7),true,(122447/1000000)⟩, ⟨areaIndex (2,4,9),true,(111431/1000000)⟩, ⟨areaIndex (0,2,7),true,(118773/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[152, 161, 191, 193, 8, 112, 13],⟨areaIndex (3,7,8),true,(152631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,5, true⟩,[152, 160, 190, 8, 153, 2],⟨areaIndex (4,5,7),false,(566353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[147, 163, 17, 16, 179, 168, 14],⟨areaIndex (3,8,9),true,(24997/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[1, 163, 3, 164, 201, 125, 14],⟨areaIndex (0,2,8),true,(2319/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[5, 162, 9, 165, 149, 14],⟨areaIndex (2,4,8),false,(629483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[6, 163, 10, 166, 181, 7],⟨areaIndex (2,5,8),true,(134809/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[181, 177, 6],⟨areaIndex (2,4,8),true,(322761/1000000)⟩⟩, .regular ⟨.polynomial 26,[171, 6, 167],⟨areaIndex (3,5,7),true,(338631/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[172, 5, 166],⟨areaIndex (3,5,9),true,(48247/125000)⟩⟩, .regular ⟨.polynomial 28,[207, 180, 5, 184, 4],⟨areaIndex (0,2,7),true,(118779/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[186, 181, 185, 4, 5],⟨areaIndex (2,5,7),true,(7653/62500)⟩⟩, .regular ⟨.polynomial 4,[214, 3, 15, 193, 160],⟨areaIndex (0,3,7),true,(20847/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(20847/125000)⟩, ⟨areaIndex (2,5,7),true,(7653/62500)⟩, ⟨areaIndex (0,2,7),true,(118779/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(48247/125000)⟩, ⟨areaIndex (3,5,7),true,(338631/1000000)⟩, ⟨areaIndex (2,4,8),true,(322761/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(134809/1000000)⟩, ⟨areaIndex (2,4,8),false,(629483/1000000)⟩, ⟨areaIndex (0,2,8),true,(2319/10000)⟩,
   ⟨areaIndex (3,8,9),true,(24997/125000)⟩, ⟨areaIndex (4,5,7),false,(566353/1000000)⟩, ⟨areaIndex (3,7,8),true,(152631/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 17,[1, 182, 171],⟨areaIndex (2,5,9),true,(9639/31250)⟩⟩, .regular ⟨.polynomial 19,[0],⟨areaIndex (4,5,9),false,(21611/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[169, 192, 2, 4, 207, 7, 181],⟨areaIndex (4,7,8),true,(68391/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[167, 176, 206, 208, 3, 127, 7],⟨areaIndex (3,7,8),true,(38161/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,5, true⟩,[167, 175, 205, 23, 168, 2],⟨areaIndex (4,5,7),false,(35397/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[162, 178, 11, 10, 194, 183, 8],⟨areaIndex (3,8,9),true,(200263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[1, 178, 3, 179, 216, 140, 8],⟨areaIndex (0,2,8),true,(231909/1000000)⟩⟩, .regular ⟨.polynomial 24,[194, 190, 4],⟨areaIndex (2,4,8),true,(161391/500000)⟩⟩,
   .regular ⟨.polynomial 26,[184, 4, 180],⟨areaIndex (3,5,7),true,(84661/250000)⟩⟩, .regular ⟨.polynomial 27,[185, 3, 179],⟨areaIndex (3,5,9),true,(386263/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[220, 193, 3, 197, 17],⟨areaIndex (0,2,7),true,(5939/50000)⟩⟩, .regular ⟨.polynomial 4,[226, 2, 27, 205, 172],⟨areaIndex (0,3,7),true,(166781/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(166781/1000000)⟩, ⟨areaIndex (0,2,7),true,(5939/50000)⟩, ⟨areaIndex (3,5,9),true,(386263/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(84661/250000)⟩, ⟨areaIndex (2,4,8),true,(161391/500000)⟩, ⟨areaIndex (0,2,8),true,(231909/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(200263/1000000)⟩, ⟨areaIndex (4,5,7),false,(35397/62500)⟩, ⟨areaIndex (3,7,8),true,(38161/250000)⟩,
   ⟨areaIndex (4,7,8),true,(68391/500000)⟩, ⟨areaIndex (4,5,9),false,(21611/31250)⟩, ⟨areaIndex (2,5,9),true,(9639/31250)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[179, 202, 0, 1, 217, 4, 191],⟨areaIndex (4,7,8),true,(34197/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[177, 186, 216, 218, 1, 137, 4],⟨areaIndex (3,7,8),true,(152647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[171, 187, 20, 6, 203, 192, 4],⟨areaIndex (3,8,9),true,(1603/8000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[10, 187, 2, 188, 225, 149, 4],⟨areaIndex (0,2,8),true,(28989/125000)⟩⟩,
   .regular ⟨.polynomial 24,[203, 199, 3],⟨areaIndex (2,4,8),true,(80697/250000)⟩⟩, .regular ⟨.polynomial 26,[193, 3, 189],⟨areaIndex (3,5,7),true,(338647/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[194, 3, 188],⟨areaIndex (3,5,9),true,(3091/8000)⟩⟩, .regular ⟨.polynomial 32,[192, 6, 191],⟨areaIndex (4,5,7),true,(80697/250000)⟩⟩,
   .regular ⟨.polynomial 28,[230, 203, 4, 207, 27],⟨areaIndex (0,2,7),true,(118781/1000000)⟩⟩, .regular ⟨.polynomial 4,[236, 3, 37, 215, 182],⟨areaIndex (0,3,7),true,(166783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[189, 212, 0, 1, 227, 5, 201],⟨areaIndex (4,7,8),true,(136789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[180, 3, 24, 210, 212, 201, 4],⟨areaIndex (3,7,9),true,(30987/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(30987/250000)⟩, ⟨areaIndex (4,7,8),true,(136789/1000000)⟩, ⟨areaIndex (0,3,7),true,(166783/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(118781/1000000)⟩, ⟨areaIndex (4,5,7),true,(80697/250000)⟩, ⟨areaIndex (3,5,9),true,(3091/8000)⟩,
   ⟨areaIndex (3,5,7),true,(338647/1000000)⟩, ⟨areaIndex (2,4,8),true,(80697/250000)⟩, ⟨areaIndex (0,2,8),true,(28989/125000)⟩,
   ⟨areaIndex (3,8,9),true,(1603/8000)⟩, ⟨areaIndex (3,7,8),true,(152647/1000000)⟩, ⟨areaIndex (4,7,8),true,(34197/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 33,[2, 225, 0],⟨areaIndex (0,3,9),true,(383731/1000000)⟩⟩, .regular ⟨.polynomial 24,[212, 208, 2],⟨areaIndex (2,4,8),true,(322789/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(322789/1000000)⟩, ⟨areaIndex (0,3,9),true,(383731/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(1902/15625)⟩, ⟨areaIndex (0,3,9),true,(383731/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(367939/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(322789/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hsub : exported.all (state15.contains) = true := by decide +kernel
  intro e he
  exact hb16 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhStage0
