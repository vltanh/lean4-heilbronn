module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmpppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmpppmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((148759/1000000),(341761/500000)), ((27313/250000),(201211/500000)), ((573301/1000000),(881577/1000000)), ((608481/1000000),(907/1000)), ((573301/1000000),(881577/1000000)), ((608481/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((330043/1000000),(788577/1000000)), ((120413/1000000),(275737/500000)), ((27313/250000),(561247/1000000)), ((5621/15625),(223627/250000)), ((2289/3125),(1)), ((120413/1000000),(141301/250000))]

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
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(187682754601/250000000000)⟩, ⟨areaIndex (2,4,9),false,(426699/1000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(946683007/1000000000)⟩, ⟨areaIndex (2,3,4),false,(426699/1000000)⟩, ⟨areaIndex (1,5,9),false,(59531104213/62500000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(175162699269/250000000000)⟩, ⟨areaIndex (1,2,9),false,(4365211793/10000000000)⟩,
   ⟨areaIndex (1,2,4),false,(30893/40000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(851241/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(750434487057/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(851241/1000000)⟩, ⟨areaIndex (0,2,9),false,(307845086141/500000000000)⟩,
   ⟨areaIndex (0,1,9),false,(83824440233/125000000000)⟩, ⟨areaIndex (0,1,4),false,(72993498391/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(62317245399/250000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(608481/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(51277734783/200000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(59732467597/500000000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(573301/1000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (187682754601/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (426699/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (946683007/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (426699/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (59531104213/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (175162699269/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (4365211793/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (30893/40000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5, 12]), ((-1),[0, 12])] (851241/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (750434487057/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (851241/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (307845086141/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (83824440233/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (72993498391/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (62317245399/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (608481/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (51277734783/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (59732467597/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (573301/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (2,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,5,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (2,5,9) 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,3,5,7,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,5,7,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,1,7,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨5,2,4,7,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨9,0,1,3,5⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨9,1,2,5,7⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨9,1,3,5,7⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 0 1 2 5 7 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 0 1 2 5 8 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 0 8 1 4 5 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 0 9 2 4 7 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 2 5 0 3 7 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 2 5 1 3 4 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 2 5 1 3 4 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 4 7 2 3 5 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 4 8 2 3 5 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 7 8 1 2 5 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,1,7,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (0,4,5,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,5,8,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,3,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,3,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (2,4,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (2,5,8,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,7,8,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (3,5,7,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def terms43 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation50 : Relation := .fan (0,1,9) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,4,5) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (1,3,9) 7

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (2,4,8) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (2,8,9) 7

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (5,7,9) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨4,0,3,5,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨9,1,3,4,5⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨9,1,4,5,7⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨9,2,3,5,7⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨9,3,4,5,7⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 0 4 2 3 5 9

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 0 8 2 3 4 5

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 0 8 2 3 5 9

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 0 8 3 4 5 9

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 1 7 2 3 5 9

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 1 7 3 4 5 9

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 2 5 0 1 7 9

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 2 7 0 1 5 9

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 2 7 3 4 5 9

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 3 5 2 4 8 9

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 4 8 0 1 5 9

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 5 8 1 4 7 9

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 5 8 2 3 4 9

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 7 8 3 4 5 9

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (1,2,3,7)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .affine (1,2,4,9)

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .affine (1,4,5,8)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (1,4,7,9)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (1,4,8,9)

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .affine (1,5,8,9)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .affine (2,3,5,9)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (2,4,7,9)

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .affine (3,4,5,9)

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .affine (4,5,7,8)

def clause90 : Clause := [(relation90.index facts true).getD []]

def terms91 : SignedPoly := [((1),[(1,3,9),(1,8,9)]), ((1023/1000),[(1,3,9)]), ((1023/1000),[(3,8,9)])]

def clause91 : Clause := [(terms91.index facts).getD []]

theorem clause91_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause91).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms91 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 3) (c := 4) (d := 8) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms91,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   clause43_holds S hbox hs,
   clause44_holds S hbox hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   clause91_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 42, 19],⟨areaIndex (1,5,7),false,(290249/500000)⟩⟩, .regular ⟨.polynomial 1,[4, 40, 34],⟨areaIndex (3,5,7),false,(190171/250000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 37, 35],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 36, 32],⟨areaIndex (5,7,9),false,(141183/250000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 32, 22],⟨areaIndex (2,5,8),false,(94683/250000)⟩⟩, .regular ⟨.polynomial 4,[5, 37, 23],⟨areaIndex (2,8,9),false,(141183/250000)⟩⟩,
   .regular ⟨.polynomial 5,[69, 63, 68, 66, 22],⟨areaIndex (0,2,5),true,(10859/100000)⟩⟩, .regular ⟨.polynomial 6,[54, 49, 53, 50, 14],⟨areaIndex (1,5,7),true,(172883/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[71, 39, 1, 57, 22],⟨areaIndex (1,2,5),true,(121231/1000000)⟩⟩, .regular ⟨.polynomial 8,[50, 40, 46, 45, 12],⟨areaIndex (2,4,9),true,(154991/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[42, 39, 41, 40, 4],⟨areaIndex (2,5,7),true,(129603/1000000)⟩⟩, .regular ⟨.polynomial 10,[51, 35, 48, 38, 15],⟨areaIndex (3,5,9),true,(21441/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(21441/125000)⟩, ⟨areaIndex (2,5,7),true,(129603/1000000)⟩, ⟨areaIndex (2,4,9),true,(154991/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(121231/1000000)⟩, ⟨areaIndex (1,5,7),true,(172883/1000000)⟩, ⟨areaIndex (0,2,5),true,(10859/100000)⟩,
   ⟨areaIndex (2,8,9),false,(141183/250000)⟩, ⟨areaIndex (2,5,8),false,(94683/250000)⟩, ⟨areaIndex (5,7,9),false,(141183/250000)⟩,
   ⟨areaIndex (4,5,7),false,(695577/1000000)⟩, ⟨areaIndex (3,5,7),false,(190171/250000)⟩, ⟨areaIndex (1,5,7),false,(290249/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[74, 48, 69, 3, 18],⟨areaIndex (0,2,5),true,(55789/500000)⟩⟩, .regular ⟨.polynomial 12,[5, 31, 56, 33, 9],⟨areaIndex (1,5,8),true,(71379/500000)⟩⟩,
   .regular ⟨.polynomial 13,[54, 34, 3, 37, 12],⟨areaIndex (2,5,8),true,(25173/250000)⟩⟩, .regular ⟨.polynomial 14,[55, 33, 0, 3, 15],⟨areaIndex (3,5,8),true,(54489/500000)⟩⟩,
   .regular ⟨.polynomial 15,[52, 36, 5, 38, 13],⟨areaIndex (2,5,8),true,(110117/1000000)⟩⟩, .regular ⟨.polynomial 16,[53, 36, 6, 38, 17],⟨areaIndex (4,5,7),true,(300949/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[54, 36, 1, 39, 18],⟨areaIndex (4,5,8),true,(61267/500000)⟩⟩, .regular ⟨.polynomial 18,[8, 37, 50, 39, 15],⟨areaIndex (2,5,8),true,(13563/100000)⟩⟩,
   .regular ⟨.polynomial 19,[58, 40, 50, 4, 15],⟨areaIndex (3,7,8),true,(9527/100000)⟩⟩, .regular ⟨.polynomial 20,[82, 9, 74, 66, 26],⟨areaIndex (0,3,9),true,(65983/500000)⟩⟩,
   .regular ⟨.polynomial 21,[71, 41, 64, 53, 27],⟨areaIndex (2,7,9),true,(95001/1000000)⟩⟩, .regular ⟨.polynomial 22,[68, 42, 65, 11, 28],⟨areaIndex (3,7,9),true,(9847/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(9847/100000)⟩, ⟨areaIndex (2,7,9),true,(95001/1000000)⟩, ⟨areaIndex (0,3,9),true,(65983/500000)⟩,
   ⟨areaIndex (3,7,8),true,(9527/100000)⟩, ⟨areaIndex (2,5,8),true,(13563/100000)⟩, ⟨areaIndex (4,5,8),true,(61267/500000)⟩,
   ⟨areaIndex (4,5,7),true,(300949/1000000)⟩, ⟨areaIndex (2,5,8),true,(110117/1000000)⟩, ⟨areaIndex (3,5,8),true,(54489/500000)⟩,
   ⟨areaIndex (2,5,8),true,(25173/250000)⟩, ⟨areaIndex (1,5,8),true,(71379/500000)⟩, ⟨areaIndex (0,2,5),true,(55789/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[61, 45, 55, 48, 25],⟨areaIndex (3,5,9),true,(205587/1000000)⟩⟩, .regular ⟨.polynomial 24,[14, 86, 44, 88, 2, 87, 25],⟨areaIndex (0,1,7),true,(2953/31250)⟩⟩,
   .regular ⟨.polynomial 25,[6, 87, 44, 89, 54, 88, 26],⟨areaIndex (0,1,8),true,(12061/125000)⟩⟩, .regular ⟨.polynomial 26,[48, 0, 70, 83, 71, 81, 33],⟨areaIndex (0,8,9),true,(64963/500000)⟩⟩,
   .regular ⟨.polynomial 27,[63, 0, 58, 83, 62, 80, 42],⟨areaIndex (4,7,8),true,(20099/200000)⟩⟩, .regular ⟨.polynomial 28,[5, 16, 81, 69, 7, 18, 29],⟨areaIndex (0,3,7),true,(123389/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[78, 19, 56, 21, 76, 66, 33],⟨areaIndex (1,4,7),true,(102399/1000000)⟩⟩, .regular ⟨.polynomial 30,[79, 62, 55, 22, 76, 67, 34],⟨areaIndex (1,4,9),true,(167961/500000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 67, 63, 58, 69, 14, 35],⟨areaIndex (4,7,9),true,(117937/1000000)⟩⟩, .regular ⟨.polynomial 32,[8, 67, 64, 58, 70, 14, 36],⟨areaIndex (4,8,9),true,(140803/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[25, 51, 77, 64, 83, 54, 34],⟨areaIndex (1,7,8),true,(11251/100000)⟩⟩, .regular ⟨.polynomial 34,[9, 87, 77],⟨areaIndex (0,1,9),true,(17531/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(17531/62500)⟩, ⟨areaIndex (1,7,8),true,(11251/100000)⟩, ⟨areaIndex (4,8,9),true,(140803/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(117937/1000000)⟩, ⟨areaIndex (1,4,9),true,(167961/500000)⟩, ⟨areaIndex (1,4,7),true,(102399/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(123389/1000000)⟩, ⟨areaIndex (4,7,8),true,(20099/200000)⟩, ⟨areaIndex (0,8,9),true,(64963/500000)⟩,
   ⟨areaIndex (0,1,8),true,(12061/125000)⟩, ⟨areaIndex (0,1,7),true,(2953/31250)⟩, ⟨areaIndex (3,5,9),true,(205587/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[92, 90, 17],⟨areaIndex (0,4,5),true,(154267/500000)⟩⟩, .regular ⟨.polynomial 36,[91, 9, 55],⟨areaIndex (0,5,9),true,(157963/500000)⟩⟩,
   .regular ⟨.polynomial 37,[84, 80, 14],⟨areaIndex (1,3,9),true,(28447/100000)⟩⟩, .regular ⟨.polynomial 38,[78, 69, 18],⟨areaIndex (2,3,8),true,(28127/100000)⟩⟩,
   .regular ⟨.polynomial 39,[75, 70, 11],⟨areaIndex (2,4,8),true,(57299/200000)⟩⟩, .regular ⟨.polynomial 40,[21, 41, 59],⟨areaIndex (2,8,9),false,(261051/500000)⟩⟩,
   .regular ⟨.polynomial 41,[72, 19, 59],⟨areaIndex (2,8,9),true,(281001/1000000)⟩⟩, .regular ⟨.polynomial 42,[27, 22, 63],⟨areaIndex (3,5,7),true,(9289/31250)⟩⟩,
   .regular ⟨.polynomial 43,[80],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 43,[35],⟨areaIndex (2,4,5),false,(845009/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[77],⟨areaIndex (4,5,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 45,[98],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (4,5,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(845009/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (3,5,7),true,(9289/31250)⟩, ⟨areaIndex (2,8,9),true,(281001/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(261051/500000)⟩, ⟨areaIndex (2,4,8),true,(57299/200000)⟩, ⟨areaIndex (2,3,8),true,(28127/100000)⟩,
   ⟨areaIndex (1,3,9),true,(28447/100000)⟩, ⟨areaIndex (0,5,9),true,(157963/500000)⟩, ⟨areaIndex (0,4,5),true,(154267/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[11],⟨areaIndex (0,2,5),true,(154267/500000)⟩⟩, .regular ⟨.polynomial 47,[76],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 48,[86],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[66, 93, 103, 25, 109, 99, 75],⟨areaIndex (3,4,7),true,(851/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[66, 29, 104, 111, 15, 88, 73],⟨areaIndex (4,5,7),true,(32559/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[67, 30, 105, 112, 109, 12, 19],⟨areaIndex (4,7,8),true,(16181/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,9, false⟩,[66, 35, 108, 110, 18, 22, 97],⟨areaIndex (1,8,9),true,(338609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[67, 36, 109, 111, 25, 3, 11],⟨areaIndex (3,7,8),true,(132807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, false⟩,[68, 37, 110, 112, 108, 23, 75],⟨areaIndex (7,8,9),true,(119141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[66, 92, 26, 107, 18, 94, 81],⟨areaIndex (3,7,9),true,(23211/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[63, 76, 3, 44, 106, 85, 82],⟨areaIndex (3,4,8),true,(99833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[9, 43, 39, 19, 14, 83, 12],⟨areaIndex (4,8,9),false,(49267/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(49267/200000)⟩, ⟨areaIndex (3,4,8),true,(99833/1000000)⟩, ⟨areaIndex (3,7,9),true,(23211/200000)⟩,
   ⟨areaIndex (7,8,9),true,(119141/1000000)⟩, ⟨areaIndex (3,7,8),true,(132807/1000000)⟩, ⟨areaIndex (1,8,9),true,(338609/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(16181/125000)⟩, ⟨areaIndex (4,5,7),true,(32559/100000)⟩, ⟨areaIndex (3,4,7),true,(851/8000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(154267/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[14, 7, 49, 95, 50, 91],⟨areaIndex (2,7,9),true,(100151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[15, 8, 50, 96, 11, 88],⟨areaIndex (3,5,7),false,(653803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[16, 9, 51, 97, 16],⟨areaIndex (4,5,7),false,(311203/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[17, 10, 52, 98, 63, 84],⟨areaIndex (5,7,9),false,(514733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,2, false⟩,[18, 45, 44, 23, 124, 15],⟨areaIndex (0,2,8),true,(1573/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[19, 46, 45, 24, 19],⟨areaIndex (2,4,8),false,(117369/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[0, 12, 96, 101, 126, 1],⟨areaIndex (0,2,7),true,(122013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[67, 85, 24, 47, 130, 129, 31],⟨areaIndex (0,1,8),true,(126873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[68, 86, 25, 48, 19, 30],⟨areaIndex (0,5,8),true,(95297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[69, 87, 26, 49, 21, 112],⟨areaIndex (1,5,8),true,(159943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[70, 88, 27, 50, 110, 45],⟨areaIndex (3,5,8),true,(61557/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[71, 89, 28, 51, 107, 92],⟨areaIndex (4,5,8),true,(65503/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(65503/500000)⟩, ⟨areaIndex (3,5,8),true,(61557/500000)⟩, ⟨areaIndex (1,5,8),true,(159943/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(95297/1000000)⟩, ⟨areaIndex (0,1,8),true,(126873/1000000)⟩, ⟨areaIndex (0,2,7),true,(122013/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(117369/200000)⟩, ⟨areaIndex (0,2,8),true,(1573/8000)⟩, ⟨areaIndex (5,7,9),false,(514733/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(311203/500000)⟩, ⟨areaIndex (3,5,7),false,(653803/1000000)⟩, ⟨areaIndex (2,7,9),true,(100151/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[30, 15, 11, 102, 135, 4, 36],⟨areaIndex (0,1,7),true,(26579/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,5, true⟩,[31, 16, 12, 103, 25, 3, 116],⟨areaIndex (1,5,7),true,(882/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[32, 17, 13, 104, 54, 105],⟨areaIndex (2,5,7),true,(37409/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, false⟩,[33, 18, 14, 105, 30, 15],⟨areaIndex (4,7,9),false,(240049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,4,9, false⟩,[14, 96, 20, 5, 100, 29, 0],⟨areaIndex (4,8,9),false,(118413/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[14, 97, 23, 5, 137, 28, 10],⟨areaIndex (0,2,8),true,(228237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[14, 21, 96, 98, 3, 109],⟨areaIndex (2,5,8),true,(19053/125000)⟩⟩, .regular ⟨.polynomial 49,[44, 99],⟨areaIndex (1,5,9),true,(17809/25000)⟩⟩,
   .regular ⟨.polynomial 50,[7, 132, 122],⟨areaIndex (0,1,9),true,(63779/200000)⟩⟩, .regular ⟨.polynomial 51,[137, 12, 9],⟨areaIndex (0,4,5),true,(319303/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[128, 124, 24],⟨areaIndex (1,3,9),true,(60411/200000)⟩⟩, .regular ⟨.polynomial 53,[118, 113, 29],⟨areaIndex (2,4,8),true,(39431/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(39431/125000)⟩, ⟨areaIndex (1,3,9),true,(60411/200000)⟩, ⟨areaIndex (0,4,5),true,(319303/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(63779/200000)⟩, ⟨areaIndex (1,5,9),true,(17809/25000)⟩, ⟨areaIndex (2,5,8),true,(19053/125000)⟩,
   ⟨areaIndex (0,2,8),true,(228237/1000000)⟩, ⟨areaIndex (4,8,9),false,(118413/500000)⟩, ⟨areaIndex (4,7,9),false,(240049/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(37409/250000)⟩, ⟨areaIndex (1,5,7),true,(882/3125)⟩, ⟨areaIndex (0,1,7),true,(26579/200000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 3,[84, 9, 23],⟨areaIndex (5,7,9),false,(100189/200000)⟩⟩, .regular ⟨.polynomial 4,[85, 6, 103],⟨areaIndex (2,8,9),false,(126327/250000)⟩⟩,
   .regular ⟨.polynomial 54,[116, 25, 29],⟨areaIndex (2,8,9),true,(78073/250000)⟩⟩, .regular ⟨.polynomial 55,[107, 105, 30],⟨areaIndex (5,7,9),true,(305141/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[129, 119, 125, 124, 38],⟨areaIndex (2,4,9),true,(40443/250000)⟩⟩, .regular ⟨.polynomial 56,[124, 120, 0, 14, 43],⟨areaIndex (2,7,9),true,(105027/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[11, 0, 121, 120, 4],⟨areaIndex (2,5,7),true,(9963/62500)⟩⟩, .regular ⟨.polynomial 10,[131, 115, 128, 118, 40],⟨areaIndex (3,5,9),true,(119593/500000)⟩⟩,
   .regular ⟨.polynomial 57,[10, 116, 147, 119, 45],⟨areaIndex (0,3,4),true,(34993/200000)⟩⟩, .regular ⟨.polynomial 58,[129, 117, 4, 120, 46],⟨areaIndex (2,3,4),true,(260087/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[130, 118, 5, 121, 43],⟨areaIndex (4,5,9),true,(260087/1000000)⟩⟩, .regular ⟨.polynomial 59,[46, 0, 13, 126, 49],⟨areaIndex (0,5,9),true,(71441/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(71441/200000)⟩, ⟨areaIndex (4,5,9),true,(260087/1000000)⟩, ⟨areaIndex (2,3,4),true,(260087/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(34993/200000)⟩, ⟨areaIndex (3,5,9),true,(119593/500000)⟩, ⟨areaIndex (2,5,7),true,(9963/62500)⟩,
   ⟨areaIndex (2,7,9),true,(105027/1000000)⟩, ⟨areaIndex (2,4,9),true,(40443/250000)⟩, ⟨areaIndex (5,7,9),true,(305141/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(78073/250000)⟩, ⟨areaIndex (2,8,9),false,(126327/250000)⟩, ⟨areaIndex (5,7,9),false,(100189/200000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 60,[47, 114, 0, 17, 96],⟨areaIndex (0,5,8),true,(22149/200000)⟩⟩, .regular ⟨.polynomial 61,[133, 5, 128, 124, 50],⟨areaIndex (2,3,5),true,(753389/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[48, 51, 129, 125, 134],⟨areaIndex (3,5,9),false,(306917/1000000)⟩⟩, .regular ⟨.polynomial 14,[1, 117, 20, 7, 99],⟨areaIndex (3,5,8),true,(35473/250000)⟩⟩,
   .regular ⟨.polynomial 17,[136, 118, 21, 5, 100],⟨areaIndex (4,5,8),true,(69389/500000)⟩⟩, .regular ⟨.polynomial 18,[10, 119, 132, 121, 16],⟨areaIndex (2,5,8),true,(79217/500000)⟩⟩,
   .regular ⟨.polynomial 62,[110, 55, 107, 57, 133],⟨areaIndex (1,4,9),false,(12249/20000)⟩⟩, .regular ⟨.polynomial 63,[20, 8, 23, 127, 4],⟨areaIndex (1,4,9),true,(471821/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[21, 16, 146, 12, 109],⟨areaIndex (3,7,9),true,(120119/1000000)⟩⟩, .regular ⟨.polynomial 64,[110, 29, 147, 10, 1],⟨areaIndex (5,7,9),false,(433339/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[143, 11, 137, 130, 7],⟨areaIndex (2,4,9),true,(289101/1000000)⟩⟩, .regular ⟨.polynomial 23,[144, 12, 138, 131, 62],⟨areaIndex (3,5,9),true,(289967/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(289967/1000000)⟩, ⟨areaIndex (2,4,9),true,(289101/1000000)⟩, ⟨areaIndex (5,7,9),false,(433339/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(120119/1000000)⟩, ⟨areaIndex (1,4,9),true,(471821/1000000)⟩, ⟨areaIndex (1,4,9),false,(12249/20000)⟩,
   ⟨areaIndex (2,5,8),true,(79217/500000)⟩, ⟨areaIndex (4,5,8),true,(69389/500000)⟩, ⟨areaIndex (3,5,8),true,(35473/250000)⟩,
   ⟨areaIndex (3,5,9),false,(306917/1000000)⟩, ⟨areaIndex (2,3,5),true,(753389/1000000)⟩, ⟨areaIndex (0,5,8),true,(22149/200000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 23,[63, 9, 139, 132, 13],⟨areaIndex (2,3,9),false,(56471/500000)⟩⟩, .regular ⟨.polynomial 23,[64, 10, 146, 14, 133],⟨areaIndex (2,5,9),false,(749769/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[65, 11, 147, 15, 141],⟨areaIndex (3,4,9),false,(50237/500000)⟩⟩, .regular ⟨.polynomial 65,[142, 6, 2, 5, 12],⟨areaIndex (2,7,9),true,(28037/250000)⟩⟩,
   .regular ⟨.polynomial 66,[136, 24, 7, 17, 13],⟨areaIndex (4,7,9),true,(48563/250000)⟩⟩, .regular ⟨.polynomial 67,[5, 173, 144, 20, 150, 31, 63],⟨areaIndex (0,4,9),true,(349899/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[20, 17, 141, 36, 16, 170, 68],⟨areaIndex (0,3,8),true,(71061/500000)⟩⟩, .regular ⟨.polynomial 69,[7, 37, 146, 0, 152, 18, 65],⟨areaIndex (0,8,9),true,(48267/250000)⟩⟩,
   .regular ⟨.polynomial 70,[143, 0, 8, 172, 140, 19, 69],⟨areaIndex (0,3,8),true,(90231/500000)⟩⟩, .regular ⟨.polynomial 27,[152, 1, 147, 3, 33, 169, 131],⟨areaIndex (4,7,8),true,(129663/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[20, 160, 149, 164, 9, 117, 19],⟨areaIndex (1,2,7),true,(224961/1000000)⟩⟩, .regular ⟨.polynomial 72,[146, 161, 24, 165, 143, 45, 20],⟨areaIndex (1,4,7),true,(3008/15625)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(3008/15625)⟩, ⟨areaIndex (1,2,7),true,(224961/1000000)⟩, ⟨areaIndex (4,7,8),true,(129663/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(90231/500000)⟩, ⟨areaIndex (0,8,9),true,(48267/250000)⟩, ⟨areaIndex (0,3,8),true,(71061/500000)⟩,
   ⟨areaIndex (0,4,9),true,(349899/1000000)⟩, ⟨areaIndex (4,7,9),true,(48563/250000)⟩, ⟨areaIndex (2,7,9),true,(28037/250000)⟩,
   ⟨areaIndex (3,4,9),false,(50237/500000)⟩, ⟨areaIndex (2,5,9),false,(749769/1000000)⟩, ⟨areaIndex (2,3,9),false,(56471/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 73,[162, 71, 172, 72, 39, 29, 10],⟨areaIndex (0,1,7),true,(35169/250000)⟩⟩, .regular ⟨.polynomial 74,[183, 9, 25, 2, 40, 30, 126],⟨areaIndex (0,2,7),true,(37171/250000)⟩⟩,
   .regular ⟨.polynomial 75,[149, 10, 14, 157, 146, 31, 75],⟨areaIndex (2,3,7),true,(85329/500000)⟩⟩, .regular ⟨.polynomial 76,[39, 15, 36, 150, 16, 23, 73],⟨areaIndex (4,8,9),true,(11131/62500)⟩⟩,
   .regular ⟨.polynomial 77,[186, 0, 44, 180, 43, 23, 135],⟨areaIndex (1,4,8),true,(149273/1000000)⟩⟩, .regular ⟨.polynomial 32,[17, 41, 156, 66, 162, 24, 75],⟨areaIndex (4,8,9),true,(95733/500000)⟩⟩,
   .regular ⟨.polynomial 78,[6, 144, 168, 25, 22, 146, 50],⟨areaIndex (1,5,8),true,(311141/1000000)⟩⟩, .regular ⟨.polynomial 79,[33, 145, 151, 25, 164, 26, 82],⟨areaIndex (3,5,8),true,(271/1600)⟩⟩,
   .regular ⟨.polynomial 80,[155, 71, 20, 10, 152, 148, 81],⟨areaIndex (3,7,8),true,(187343/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 181, 171],⟨areaIndex (0,1,9),true,(81669/250000)⟩⟩,
   .regular ⟨.polynomial 81,[11, 176, 7],⟨areaIndex (1,2,3),true,(488619/1000000)⟩⟩, .regular ⟨.polynomial 82,[139, 28, 24],⟨areaIndex (1,2,4),false,(759871/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(759871/1000000)⟩, ⟨areaIndex (1,2,3),true,(488619/1000000)⟩, ⟨areaIndex (0,1,9),true,(81669/250000)⟩,
   ⟨areaIndex (3,7,8),true,(187343/1000000)⟩, ⟨areaIndex (3,5,8),true,(271/1600)⟩, ⟨areaIndex (1,5,8),true,(311141/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(95733/500000)⟩, ⟨areaIndex (1,4,8),true,(149273/1000000)⟩, ⟨areaIndex (4,8,9),true,(11131/62500)⟩,
   ⟨areaIndex (2,3,7),true,(85329/500000)⟩, ⟨areaIndex (0,2,7),true,(37171/250000)⟩, ⟨areaIndex (0,1,7),true,(35169/250000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 37,[178, 174, 27],⟨areaIndex (1,3,9),true,(306119/1000000)⟩⟩, .regular ⟨.polynomial 83,[8, 6, 32],⟨areaIndex (1,4,5),true,(74899/125000)⟩⟩,
   .regular ⟨.polynomial 84,[14, 176, 21],⟨areaIndex (1,4,9),true,(119941/250000)⟩⟩, .regular ⟨.polynomial 85,[10, 0, 58],⟨areaIndex (1,8,9),true,(392211/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[9, 141, 154],⟨areaIndex (1,8,9),false,(548357/1000000)⟩⟩, .regular ⟨.polynomial 86,[10, 1, 155],⟨areaIndex (1,5,9),true,(12443/15625)⟩⟩,
   .regular ⟨.polynomial 87,[29, 169, 30],⟨areaIndex (2,3,5),true,(34841/40000)⟩⟩, .regular ⟨.polynomial 38,[16, 169, 10],⟨areaIndex (2,3,8),true,(451001/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[175, 170, 22],⟨areaIndex (2,4,8),true,(315663/1000000)⟩⟩, .regular ⟨.polynomial 88,[176, 34, 65],⟨areaIndex (2,7,9),true,(35513/250000)⟩⟩,
   .regular ⟨.polynomial 89,[169, 31, 34],⟨areaIndex (4,5,9),true,(282493/1000000)⟩⟩, .regular ⟨.polynomial 90,[42, 25, 163],⟨areaIndex (4,5,7),true,(361441/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(361441/1000000)⟩, ⟨areaIndex (4,5,9),true,(282493/1000000)⟩, ⟨areaIndex (2,7,9),true,(35513/250000)⟩,
   ⟨areaIndex (2,4,8),true,(315663/1000000)⟩, ⟨areaIndex (2,3,8),true,(451001/1000000)⟩, ⟨areaIndex (2,3,5),true,(34841/40000)⟩,
   ⟨areaIndex (1,5,9),true,(12443/15625)⟩, ⟨areaIndex (1,8,9),false,(548357/1000000)⟩, ⟨areaIndex (1,8,9),true,(392211/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(119941/250000)⟩, ⟨areaIndex (1,4,5),true,(74899/125000)⟩, ⟨areaIndex (1,3,9),true,(306119/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 43,[37],⟨areaIndex (2,4,5),false,(710899/1000000)⟩⟩, .regular ⟨.polynomial 44,[2],⟨areaIndex (2,5,9),false,(717507/1000000)⟩⟩,
   .support 91 ⟨areaIndex (1,3,9), areaIndex (1,8,9), areaIndex (3,8,9), (1023/1000)⟩ [13, 9] ⟨areaIndex (3,8,9),true,(14203/100000)⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[161, 5, 199, 25, 30, 7, 0],⟨areaIndex (3,7,8),true,(197567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[162, 6, 200, 26, 204, 7, 22],⟨areaIndex (4,7,8),true,(150411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[162, 21, 52, 32, 19, 16, 11],⟨areaIndex (1,8,9),true,(207069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,1,5, true⟩,[47, 37, 192, 30, 16, 12],⟨areaIndex (1,5,7),true,(42663/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,2,3, false⟩,[156, 63, 193, 0, 20, 12, 42],⟨areaIndex (2,3,7),true,(35169/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,2,3, true⟩,[157, 170, 2, 25, 162, 102, 189],⟨areaIndex (2,3,8),false,(279773/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,2,4, true⟩,[158, 171, 3, 26, 21, 8, 46],⟨areaIndex (2,4,8),false,(98981/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,5, false⟩,[159, 172, 4, 27, 20, 11],⟨areaIndex (4,5,8),true,(75391/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[2, 7, 185, 3, 16, 53],⟨areaIndex (2,5,7),true,(194559/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(194559/1000000)⟩, ⟨areaIndex (4,5,8),true,(75391/500000)⟩, ⟨areaIndex (2,4,8),false,(98981/250000)⟩,
   ⟨areaIndex (2,3,8),false,(279773/500000)⟩, ⟨areaIndex (2,3,7),true,(35169/200000)⟩, ⟨areaIndex (1,5,7),true,(42663/125000)⟩,
   ⟨areaIndex (1,8,9),true,(207069/500000)⟩, ⟨areaIndex (4,7,8),true,(150411/1000000)⟩, ⟨areaIndex (3,7,8),true,(197567/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(14203/100000)⟩, ⟨areaIndex (2,5,9),false,(717507/1000000)⟩, ⟨areaIndex (2,4,5),false,(710899/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[11, 12, 0, 191, 49, 187],⟨areaIndex (2,7,9),true,(16991/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[12, 2, 55, 16, 12],⟨areaIndex (2,5,8),false,(122227/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[4, 9, 188, 193, 194, 56],⟨areaIndex (2,5,7),true,(200231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,5,8, false⟩,[13, 71, 2, 0, 1, 177],⟨areaIndex (5,7,8),false,(18479/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(18479/200000)⟩, ⟨areaIndex (2,5,7),true,(200231/1000000)⟩, ⟨areaIndex (2,5,8),false,(122227/500000)⟩,
   ⟨areaIndex (2,7,9),true,(16991/100000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 180) (u := 0)
    (index := areaIndex (5,7,8)) (low := (93/1000))
    (high := (18479/200000)) hb14
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmpppmpStage0
