module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_FH/rmpmmmppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmmppmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(174477/250000)), ((21139/200000),(201211/500000)), ((27969/50000),(881577/1000000)), ((92691/125000),(907/1000)), ((4443/25000),(96493/125000)), ((92691/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((7639/15625),(173171/200000)), ((251463/1000000),(166217/250000)), ((229399/1000000),(318477/500000)), ((426303/1000000),(885673/1000000)), ((144029/200000),(1)), ((119863/1000000),(239027/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,8) true, Bracket.fact (1,4,8) false,
   Bracket.fact (4,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(162632703/200000000)⟩, ⟨areaIndex (2,3,5),false,(47398883/50000000)⟩, ⟨areaIndex (2,3,4),false,(39339281/50000000)⟩,
   ⟨areaIndex (1,5,9),false,(183913791753/200000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(4204482229/5000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(3848273481/5000000000)⟩, ⟨areaIndex (0,2,4),false,(868436059721/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(92691/125000)⟩,
   ⟨areaIndex (1,5,9),true,(28383600893/100000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(795517771/5000000000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(92691/125000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(4676099677/10000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(4573125303/40000000000)⟩, ⟨areaIndex (0,1,3),true,(7422795287/40000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (162632703/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (47398883/50000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (39339281/50000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (183913791753/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (4204482229/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (3848273481/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (868436059721/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (92691/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (28383600893/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (795517771/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (92691/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (4676099677/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (4573125303/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (7422795287/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,5,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,0,1,8,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,2,5,7,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨7,3,4,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 3 1 2 4 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 3 4 5 7 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 4 7 2 3 5 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 5 9 1 2 3 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 8 2 3 5 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (1,2,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,2,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,3,4,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,3,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (2,4,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,4,7,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (3,7,8,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (4,5,8,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def terms21 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((-1),[(5,7,8)]), ((-1),[(7,8,9)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,3,5) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,2,3) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (1,2,4) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,3,4) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,4,5) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (3,4,9) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (4,5,9) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨9,2,4,5,7⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 2 4 0 1 3 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 4 8 2 3 5 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 4 9 3 5 7 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 5 7 1 2 4 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (3,5,7,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def terms41 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .fan (2,3,8) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 7 9 1 2 3 5

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (1,3,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 3 5 2 4 7 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 3 5 2 4 8 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨2,1,4,7,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 7 9 1 2 3 4

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 7 8 1 2 3 5

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (1,3,7,9)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (1,4,5,8)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (1,4,7,8)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (3,5,7,9)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (1,4,7) 8

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .fan (2,3,5) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨7,1,2,4,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (1,3,4,8)

def clause63 : Clause := [(relation63.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   clause21_holds S hbox hs,
   clause22_holds S hbox hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 24, 15],⟨areaIndex (3,5,7),false,(156791/250000)⟩⟩, .regular ⟨.polynomial 0,[1, 29, 25],⟨areaIndex (5,7,9),false,(110291/250000)⟩⟩,
   .regular ⟨.polynomial 1,[40, 36, 39, 37, 4],⟨areaIndex (2,5,7),true,(30157/250000)⟩⟩, .regular ⟨.polynomial 2,[59, 26, 53, 45, 13],⟨areaIndex (1,3,8),true,(49369/500000)⟩⟩,
   .regular ⟨.polynomial 3,[41, 30, 40, 32, 5],⟨areaIndex (3,7,9),true,(47727/500000)⟩⟩, .regular ⟨.polynomial 4,[43, 21, 2, 32, 4],⟨areaIndex (2,5,8),true,(63923/500000)⟩⟩,
   .regular ⟨.polynomial 5,[33, 21, 32, 22, 5],⟨areaIndex (5,8,9),true,(116701/1000000)⟩⟩, .regular ⟨.polynomial 6,[35, 25, 2, 29, 5],⟨areaIndex (3,4,7),true,(119181/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[53, 34, 47, 44, 12],⟨areaIndex (2,5,9),true,(25837/200000)⟩⟩, .regular ⟨.polynomial 8,[55, 59, 42, 65, 49, 62, 21],⟨areaIndex (1,2,8),true,(56319/500000)⟩⟩,
   .regular ⟨.polynomial 9,[32, 46, 28, 48, 30, 47, 12],⟨areaIndex (5,7,9),true,(153607/1000000)⟩⟩, .regular ⟨.polynomial 10,[49, 29, 2, 3, 47, 33, 11],⟨areaIndex (2,4,7),true,(135649/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(135649/1000000)⟩, ⟨areaIndex (5,7,9),true,(153607/1000000)⟩, ⟨areaIndex (1,2,8),true,(56319/500000)⟩,
   ⟨areaIndex (2,5,9),true,(25837/200000)⟩, ⟨areaIndex (3,4,7),true,(119181/1000000)⟩, ⟨areaIndex (5,8,9),true,(116701/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(63923/500000)⟩, ⟨areaIndex (3,7,9),true,(47727/500000)⟩, ⟨areaIndex (1,3,8),true,(49369/500000)⟩,
   ⟨areaIndex (2,5,7),true,(30157/250000)⟩, ⟨areaIndex (5,7,9),false,(110291/250000)⟩, ⟨areaIndex (3,5,7),false,(156791/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[59, 1, 49, 51, 55, 3, 12],⟨areaIndex (1,2,7),true,(99939/1000000)⟩⟩, .regular ⟨.polynomial 12,[51, 27, 4, 38, 49, 29, 13],⟨areaIndex (2,7,8),true,(55109/500000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 57, 51],⟨areaIndex (1,2,3),true,(285939/1000000)⟩⟩, .regular ⟨.polynomial 14,[5, 55, 48],⟨areaIndex (1,2,4),true,(149319/500000)⟩⟩,
   .regular ⟨.polynomial 15,[53, 4, 8],⟨areaIndex (2,3,4),true,(34783/100000)⟩⟩, .regular ⟨.polynomial 16,[54, 3, 42],⟨areaIndex (2,3,8),true,(148109/500000)⟩⟩,
   .regular ⟨.polynomial 17,[51, 12, 39],⟨areaIndex (2,4,5),true,(156923/500000)⟩⟩, .regular ⟨.polynomial 18,[11, 14, 37],⟨areaIndex (3,4,9),true,(61527/200000)⟩⟩,
   .regular ⟨.polynomial 19,[45, 15, 34],⟨areaIndex (3,8,9),true,(140727/500000)⟩⟩, .regular ⟨.polynomial 20,[42, 38, 14],⟨areaIndex (4,5,9),true,(302701/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (3,4,9),false,(144359/250000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (4,5,9),false,(286251/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(286251/500000)⟩, ⟨areaIndex (3,4,9),false,(144359/250000)⟩, ⟨areaIndex (4,5,9),true,(302701/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(140727/500000)⟩, ⟨areaIndex (3,4,9),true,(61527/200000)⟩, ⟨areaIndex (2,4,5),true,(156923/500000)⟩,
   ⟨areaIndex (2,3,8),true,(148109/500000)⟩, ⟨areaIndex (2,3,4),true,(34783/100000)⟩, ⟨areaIndex (1,2,4),true,(149319/500000)⟩,
   ⟨areaIndex (1,2,3),true,(285939/1000000)⟩, ⟨areaIndex (2,7,8),true,(55109/500000)⟩, ⟨areaIndex (1,2,7),true,(99939/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[54],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 22,[51],⟨areaIndex (3,4,5),false,(186137/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[11],⟨areaIndex (1,2,5),true,(285939/1000000)⟩⟩, .regular ⟨.polynomial 24,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 25,[11],⟨areaIndex (2,4,5),false,(65217/100000)⟩⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (2,3,4),false,(343077/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[41, 57, 78, 80, 82, 66, 21],⟨areaIndex (2,8,9),true,(96823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[37, 60, 71, 27, 85, 82, 80],⟨areaIndex (0,5,8),true,(11357/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[2, 24, 20, 69, 89, 88, 87],⟨areaIndex (0,1,7),true,(114191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[3, 25, 21, 70, 6, 77, 74],⟨areaIndex (1,5,7),true,(74069/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[4, 26, 22, 71, 72, 15],⟨areaIndex (2,5,7),true,(94567/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[7, 63, 0, 72, 71, 61],⟨areaIndex (3,7,9),true,(99767/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(99767/1000000)⟩, ⟨areaIndex (2,5,7),true,(94567/500000)⟩, ⟨areaIndex (1,5,7),true,(74069/250000)⟩,
   ⟨areaIndex (0,1,7),true,(114191/1000000)⟩, ⟨areaIndex (0,5,8),true,(11357/100000)⟩, ⟨areaIndex (2,8,9),true,(96823/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(343077/500000)⟩, ⟨areaIndex (2,4,5),false,(65217/100000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(285939/1000000)⟩, ⟨areaIndex (3,4,5),false,(186137/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[7, 57, 30, 69, 67, 54, 25],⟨areaIndex (7,8,9),true,(50821/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[14, 55, 1, 29, 22, 21, 82],⟨areaIndex (1,2,7),true,(159603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[15, 56, 2, 30, 76, 19, 29],⟨areaIndex (2,5,7),true,(259711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[16, 57, 3, 31, 21, 72, 8],⟨areaIndex (2,7,8),true,(63259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,3,5, true⟩,[17, 58, 4, 32, 70, 15],⟨areaIndex (3,5,7),false,(508297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,4,5, true⟩,[18, 59, 5, 33, 15, 17],⟨areaIndex (4,5,7),false,(411361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,9, false⟩,[19, 60, 6, 34, 68, 20],⟨areaIndex (5,7,9),true,(20509/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 59, 68, 70, 99, 97, 10],⟨areaIndex (0,1,8),true,(56907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 60, 69, 71, 88, 10],⟨areaIndex (1,5,8),true,(4747/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 61, 70, 72, 83, 6],⟨areaIndex (2,5,8),true,(18319/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[5, 62, 71, 73, 72, 3],⟨areaIndex (5,8,9),true,(39249/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, false⟩,[22, 4, 11, 75, 77, 27],⟨areaIndex (3,4,7),true,(30207/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(30207/250000)⟩, ⟨areaIndex (5,8,9),true,(39249/250000)⟩, ⟨areaIndex (2,5,8),true,(18319/100000)⟩,
   ⟨areaIndex (1,5,8),true,(4747/25000)⟩, ⟨areaIndex (0,1,8),true,(56907/500000)⟩, ⟨areaIndex (5,7,9),true,(20509/125000)⟩,
   ⟨areaIndex (4,5,7),false,(411361/1000000)⟩, ⟨areaIndex (3,5,7),false,(508297/1000000)⟩, ⟨areaIndex (2,7,8),true,(63259/500000)⟩,
   ⟨areaIndex (2,5,7),true,(259711/1000000)⟩, ⟨areaIndex (1,2,7),true,(159603/1000000)⟩, ⟨areaIndex (7,8,9),true,(50821/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[23, 5, 12, 76, 23],⟨areaIndex (5,7,9),false,(40837/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[24, 2, 28, 76, 24],⟨areaIndex (3,8,9),false,(537141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[0, 13, 14, 75, 94, 5, 89],⟨areaIndex (1,5,7),true,(155267/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[9, 67, 70, 72, 35, 24, 13],⟨areaIndex (1,2,8),true,(219597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[10, 68, 71, 73, 84, 43, 83],⟨areaIndex (2,8,9),true,(5059/50000)⟩⟩, .regular ⟨.polynomial 26,[69, 16],⟨areaIndex (3,5,9),true,(175373/250000)⟩⟩,
   .regular ⟨.polynomial 27,[104, 22, 81],⟨areaIndex (0,3,5),true,(29957/100000)⟩⟩, .regular ⟨.polynomial 28,[17, 98, 92],⟨areaIndex (1,2,3),true,(345603/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 96, 89],⟨areaIndex (1,2,4),true,(405597/1000000)⟩⟩, .regular ⟨.polynomial 30,[94, 45, 9],⟨areaIndex (2,3,4),true,(349477/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[91, 12, 79],⟨areaIndex (2,4,5),true,(36919/100000)⟩⟩, .regular ⟨.polynomial 32,[11, 23, 77],⟨areaIndex (3,4,9),true,(62719/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(62719/200000)⟩, ⟨areaIndex (2,4,5),true,(36919/100000)⟩, ⟨areaIndex (2,3,4),true,(349477/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(405597/1000000)⟩, ⟨areaIndex (1,2,3),true,(345603/1000000)⟩, ⟨areaIndex (0,3,5),true,(29957/100000)⟩,
   ⟨areaIndex (3,5,9),true,(175373/250000)⟩, ⟨areaIndex (2,8,9),true,(5059/50000)⟩, ⟨areaIndex (1,2,8),true,(219597/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(155267/500000)⟩, ⟨areaIndex (3,8,9),false,(537141/1000000)⟩, ⟨areaIndex (5,7,9),false,(40837/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[81, 77, 13],⟨areaIndex (4,5,9),true,(85749/250000)⟩⟩, .regular ⟨.polynomial 34,[34, 97, 106, 99, 70],⟨areaIndex (2,5,9),true,(68843/500000)⟩⟩,
   .regular ⟨.polynomial 3,[99, 8, 98, 90, 34],⟨areaIndex (3,7,9),true,(20107/200000)⟩⟩, .regular ⟨.polynomial 5,[90, 20, 9, 79, 22],⟨areaIndex (5,8,9),true,(79183/500000)⟩⟩,
   .regular ⟨.polynomial 6,[92, 82, 1, 86, 15],⟨areaIndex (3,4,7),true,(132223/1000000)⟩⟩, .regular ⟨.polynomial 35,[3, 83, 96, 4, 16],⟨areaIndex (2,4,9),true,(109467/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[88, 102, 84, 104, 5, 103, 36],⟨areaIndex (5,7,9),true,(184809/1000000)⟩⟩, .regular ⟨.polynomial 36,[123, 100, 117, 10, 23, 9, 80],⟨areaIndex (1,3,8),true,(27277/250000)⟩⟩,
   .regular ⟨.polynomial 10,[106, 86, 6, 3, 104, 90, 43],⟨areaIndex (2,4,7),true,(143703/1000000)⟩⟩, .regular ⟨.polynomial 37,[15, 102, 7, 98, 105, 90, 41],⟨areaIndex (4,8,9),true,(95581/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[98, 0, 86, 10, 97, 88, 46],⟨areaIndex (3,7,8),true,(112629/1000000)⟩⟩, .regular ⟨.polynomial 39,[14, 87, 104, 20, 111, 32, 29],⟨areaIndex (1,2,8),true,(220617/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(220617/1000000)⟩, ⟨areaIndex (3,7,8),true,(112629/1000000)⟩, ⟨areaIndex (4,8,9),true,(95581/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(143703/1000000)⟩, ⟨areaIndex (1,3,8),true,(27277/250000)⟩, ⟨areaIndex (5,7,9),true,(184809/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(109467/1000000)⟩, ⟨areaIndex (3,4,7),true,(132223/1000000)⟩, ⟨areaIndex (5,8,9),true,(79183/500000)⟩,
   ⟨areaIndex (3,7,9),true,(20107/200000)⟩, ⟨areaIndex (2,5,9),true,(68843/500000)⟩, ⟨areaIndex (4,5,9),true,(85749/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 14,[0, 112, 105],⟨areaIndex (1,2,4),true,(406617/1000000)⟩⟩, .regular ⟨.polynomial 15,[110, 4, 8],⟨areaIndex (2,3,4),true,(184463/500000)⟩⟩,
   .regular ⟨.polynomial 16,[111, 34, 3],⟨areaIndex (2,3,8),true,(332147/1000000)⟩⟩, .regular ⟨.polynomial 18,[10, 12, 93],⟨areaIndex (3,4,9),true,(162879/500000)⟩⟩,
   .regular ⟨.polynomial 40,[103, 5, 92],⟨areaIndex (3,5,7),true,(298629/1000000)⟩⟩, .regular ⟨.polynomial 20,[98, 7, 13],⟨areaIndex (4,5,9),true,(346947/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (3,4,9),false,(53319/100000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (4,5,9),false,(554379/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[26],⟨areaIndex (3,4,5),false,(35729/200000)⟩⟩, .regular ⟨.polynomial 23,[25],⟨areaIndex (1,2,5),true,(345603/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[8],⟨areaIndex (2,4,5),false,(315537/500000)⟩⟩, .regular ⟨.polynomial 25,[24],⟨areaIndex (2,3,4),false,(63081/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(63081/100000)⟩, ⟨areaIndex (2,4,5),false,(315537/500000)⟩, ⟨areaIndex (1,2,5),true,(345603/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(35729/200000)⟩, ⟨areaIndex (4,5,9),false,(554379/1000000)⟩, ⟨areaIndex (3,4,9),false,(53319/100000)⟩,
   ⟨areaIndex (4,5,9),true,(346947/1000000)⟩, ⟨areaIndex (3,5,7),true,(298629/1000000)⟩, ⟨areaIndex (3,4,9),true,(162879/500000)⟩,
   ⟨areaIndex (2,3,8),true,(332147/1000000)⟩, ⟨areaIndex (2,3,4),true,(184463/500000)⟩, ⟨areaIndex (1,2,4),true,(406617/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[90, 113, 124, 16, 138, 29, 133],⟨areaIndex (0,5,8),true,(23169/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[57, 8, 46, 122, 142, 141, 139],⟨areaIndex (0,1,7),true,(59753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[58, 9, 47, 123, 122, 32],⟨areaIndex (3,7,9),true,(25637/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[4, 108, 41, 120, 118, 105, 20],⟨areaIndex (7,8,9),true,(106529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[9, 106, 1, 23, 32, 15, 133],⟨areaIndex (1,2,7),true,(197377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[10, 107, 2, 24, 127, 30, 27],⟨areaIndex (2,5,7),true,(143767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[11, 108, 3, 25, 15, 123, 37],⟨areaIndex (2,7,8),true,(6837/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,3,5, true⟩,[12, 109, 4, 26, 121, 66],⟨areaIndex (3,5,7),false,(60071/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,4,5, true⟩,[13, 110, 5, 27, 11, 12],⟨areaIndex (4,5,7),false,(19111/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,9, false⟩,[14, 111, 6, 28, 39, 15],⟨areaIndex (5,7,9),true,(189083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 110, 23, 121, 150, 148, 8],⟨areaIndex (0,1,8),true,(116043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 111, 24, 122, 133, 5],⟨areaIndex (2,5,8),true,(39829/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(39829/200000)⟩, ⟨areaIndex (0,1,8),true,(116043/1000000)⟩, ⟨areaIndex (5,7,9),true,(189083/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(19111/50000)⟩, ⟨areaIndex (3,5,7),false,(60071/125000)⟩, ⟨areaIndex (2,7,8),true,(6837/50000)⟩,
   ⟨areaIndex (2,5,7),true,(143767/500000)⟩, ⟨areaIndex (1,2,7),true,(197377/1000000)⟩, ⟨areaIndex (7,8,9),true,(106529/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(25637/250000)⟩, ⟨areaIndex (0,1,7),true,(59753/500000)⟩, ⟨areaIndex (0,5,8),true,(23169/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[4, 112, 25, 123, 42, 2],⟨areaIndex (5,8,9),true,(21543/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, false⟩,[72, 3, 10, 20, 127, 21],⟨areaIndex (3,4,7),true,(16963/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[73, 4, 11, 21, 73],⟨areaIndex (5,7,9),false,(9649/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[6, 115, 118, 120, 26, 17, 10],⟨areaIndex (1,2,8),true,(284353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[7, 116, 119, 121, 34, 38, 131],⟨areaIndex (2,8,9),true,(107879/1000000)⟩⟩, .regular ⟨.polynomial 26,[117, 13],⟨areaIndex (3,5,9),true,(706379/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[152, 17, 129],⟨areaIndex (0,3,5),true,(60369/200000)⟩⟩, .regular ⟨.polynomial 28,[14, 146, 140],⟨areaIndex (1,2,3),true,(383377/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 144, 137],⟨areaIndex (1,2,4),true,(470353/1000000)⟩⟩, .regular ⟨.polynomial 30,[142, 36, 7],⟨areaIndex (2,3,4),true,(372407/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[139, 10, 127],⟨areaIndex (2,4,5),true,(77029/200000)⟩⟩, .regular ⟨.polynomial 32,[9, 20, 125],⟨areaIndex (3,4,9),true,(82813/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(82813/250000)⟩, ⟨areaIndex (2,4,5),true,(77029/200000)⟩, ⟨areaIndex (2,3,4),true,(372407/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(470353/1000000)⟩, ⟨areaIndex (1,2,3),true,(383377/1000000)⟩, ⟨areaIndex (0,3,5),true,(60369/200000)⟩,
   ⟨areaIndex (3,5,9),true,(706379/1000000)⟩, ⟨areaIndex (2,8,9),true,(107879/1000000)⟩, ⟨areaIndex (1,2,8),true,(284353/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(9649/25000)⟩, ⟨areaIndex (3,4,7),true,(16963/125000)⟩, ⟨areaIndex (5,8,9),true,(21543/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 33,[129, 38, 11],⟨areaIndex (4,5,9),true,(14437/40000)⟩⟩, .regular ⟨.polynomial 34,[27, 145, 154, 147, 118],⟨areaIndex (2,5,9),true,(145681/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[147, 8, 146, 33, 82],⟨areaIndex (3,7,9),true,(103049/1000000)⟩⟩, .regular ⟨.polynomial 5,[138, 17, 9, 127, 19],⟨areaIndex (5,8,9),true,(17329/100000)⟩⟩,
   .regular ⟨.polynomial 6,[35, 130, 1, 134, 13],⟨areaIndex (3,4,7),true,(9153/62500)⟩⟩, .regular ⟨.polynomial 35,[3, 131, 144, 4, 14],⟨areaIndex (2,4,9),true,(12207/100000)⟩⟩,
   .regular ⟨.polynomial 9,[136, 150, 132, 152, 5, 151, 30],⟨areaIndex (5,7,9),true,(101833/500000)⟩⟩, .regular ⟨.polynomial 36,[171, 148, 165, 10, 20, 9, 128],⟨areaIndex (1,3,8),true,(30001/250000)⟩⟩,
   .regular ⟨.polynomial 10,[154, 134, 6, 3, 152, 138, 91],⟨areaIndex (2,4,7),true,(147679/1000000)⟩⟩, .regular ⟨.polynomial 37,[15, 150, 7, 146, 153, 138, 89],⟨areaIndex (4,8,9),true,(48451/500000)⟩⟩,
   .regular ⟨.polynomial 38,[41, 0, 134, 10, 145, 136, 38],⟨areaIndex (3,7,8),true,(123369/1000000)⟩⟩, .regular ⟨.polynomial 15,[156, 2, 6],⟨areaIndex (2,3,4),true,(387127/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(387127/1000000)⟩, ⟨areaIndex (3,7,8),true,(123369/1000000)⟩, ⟨areaIndex (4,8,9),true,(48451/500000)⟩,
   ⟨areaIndex (2,4,7),true,(147679/1000000)⟩, ⟨areaIndex (1,3,8),true,(30001/250000)⟩, ⟨areaIndex (5,7,9),true,(101833/500000)⟩,
   ⟨areaIndex (2,4,9),true,(12207/100000)⟩, ⟨areaIndex (3,4,7),true,(9153/62500)⟩, ⟨areaIndex (5,8,9),true,(17329/100000)⟩,
   ⟨areaIndex (3,7,9),true,(103049/1000000)⟩, ⟨areaIndex (2,5,9),true,(145681/1000000)⟩, ⟨areaIndex (4,5,9),true,(14437/40000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 16,[157, 29, 1],⟨areaIndex (2,3,8),true,(353109/1000000)⟩⟩, .regular ⟨.polynomial 18,[8, 10, 139],⟨areaIndex (3,4,9),true,(342497/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[149, 3, 138],⟨areaIndex (3,5,7),true,(309369/1000000)⟩⟩, .regular ⟨.polynomial 20,[144, 5, 11],⟨areaIndex (4,5,9),true,(45399/125000)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (3,4,9),false,(103389/200000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (4,5,9),false,(13441/25000)⟩⟩,
   .regular ⟨.polynomial 22,[24],⟨areaIndex (3,4,5),false,(86879/500000)⟩⟩, .regular ⟨.polynomial 23,[23],⟨areaIndex (1,2,5),true,(383377/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[8],⟨areaIndex (2,4,5),false,(612873/1000000)⟩⟩, .regular ⟨.polynomial 25,[22],⟨areaIndex (2,3,4),false,(122971/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[136, 159, 170, 14, 184, 27, 179],⟨areaIndex (0,5,8),true,(116097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[103, 8, 41, 168, 167, 29],⟨areaIndex (3,7,9),true,(2083/20000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(2083/20000)⟩, ⟨areaIndex (0,5,8),true,(116097/1000000)⟩, ⟨areaIndex (2,3,4),false,(122971/200000)⟩,
   ⟨areaIndex (2,4,5),false,(612873/1000000)⟩, ⟨areaIndex (1,2,5),true,(383377/1000000)⟩, ⟨areaIndex (3,4,5),false,(86879/500000)⟩,
   ⟨areaIndex (4,5,9),false,(13441/25000)⟩, ⟨areaIndex (3,4,9),false,(103389/200000)⟩, ⟨areaIndex (4,5,9),true,(45399/125000)⟩,
   ⟨areaIndex (3,5,7),true,(309369/1000000)⟩, ⟨areaIndex (3,4,9),true,(342497/1000000)⟩, ⟨areaIndex (2,3,8),true,(353109/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[3, 153, 36, 165, 163, 150, 17],⟨areaIndex (7,8,9),true,(3431/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[8, 151, 1, 20, 29, 28, 178],⟨areaIndex (1,2,7),true,(44253/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[9, 152, 2, 21, 172, 27, 24],⟨areaIndex (2,5,7),true,(301121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[10, 153, 3, 22, 14, 168, 34],⟨areaIndex (2,7,8),true,(144009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,3,5, true⟩,[11, 154, 4, 23, 166, 111],⟨areaIndex (3,5,7),false,(234103/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,4,5, true⟩,[12, 155, 5, 24, 10, 11],⟨areaIndex (4,5,7),false,(181929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[1, 154, 19, 165, 36, 23],⟨areaIndex (5,8,9),true,(90381/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, false⟩,[114, 24, 7, 16, 169, 17],⟨areaIndex (3,4,7),true,(146917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[115, 25, 8, 17, 115],⟨areaIndex (5,7,9),false,(186809/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 157, 160, 162, 36, 13, 7],⟨areaIndex (1,2,8),true,(65273/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[4, 158, 161, 163, 28, 32, 173],⟨areaIndex (2,8,9),true,(22779/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,5, true⟩,[5, 159, 162, 164, 173, 6],⟨areaIndex (3,5,8),false,(41019/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(41019/200000)⟩, ⟨areaIndex (2,8,9),true,(22779/200000)⟩, ⟨areaIndex (1,2,8),true,(65273/200000)⟩,
   ⟨areaIndex (5,7,9),false,(186809/500000)⟩, ⟨areaIndex (3,4,7),true,(146917/1000000)⟩, ⟨areaIndex (5,8,9),true,(90381/500000)⟩,
   ⟨areaIndex (4,5,7),false,(181929/500000)⟩, ⟨areaIndex (3,5,7),false,(234103/500000)⟩, ⟨areaIndex (2,7,8),true,(144009/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(301121/1000000)⟩, ⟨areaIndex (1,2,7),true,(44253/200000)⟩, ⟨areaIndex (7,8,9),true,(3431/31250)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 41,[8, 160],⟨areaIndex (2,3,5),true,(743859/1000000)⟩⟩, .regular ⟨.polynomial 26,[161, 12],⟨areaIndex (3,5,9),true,(354821/500000)⟩⟩,
   .regular ⟨.polynomial 27,[196, 15, 173],⟨areaIndex (0,3,5),true,(302097/1000000)⟩⟩, .regular ⟨.polynomial 28,[13, 190, 184],⟨areaIndex (1,2,3),true,(81453/200000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 188, 181],⟨areaIndex (1,2,4),true,(102473/200000)⟩⟩, .regular ⟨.polynomial 42,[186, 13, 30],⟨areaIndex (2,3,8),true,(180189/500000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 18, 168],⟨areaIndex (3,4,9),true,(344067/1000000)⟩⟩, .regular ⟨.polynomial 33,[172, 33, 12],⟨areaIndex (4,5,9),true,(46333/125000)⟩⟩,
   .regular ⟨.polynomial 34,[24, 188, 197, 7, 161],⟨areaIndex (2,5,9),true,(9441/62500)⟩⟩, .regular ⟨.polynomial 43,[197, 3, 162, 9, 125],⟨areaIndex (1,3,8),true,(1377/10000)⟩⟩,
   .regular ⟨.polynomial 3,[191, 8, 190, 31, 126],⟨areaIndex (3,7,9),true,(20897/200000)⟩⟩, .regular ⟨.polynomial 4,[10, 171, 20, 182, 18],⟨areaIndex (2,5,8),true,(51891/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(51891/250000)⟩, ⟨areaIndex (3,7,9),true,(20897/200000)⟩, ⟨areaIndex (1,3,8),true,(1377/10000)⟩,
   ⟨areaIndex (2,5,9),true,(9441/62500)⟩, ⟨areaIndex (4,5,9),true,(46333/125000)⟩, ⟨areaIndex (3,4,9),true,(344067/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(180189/500000)⟩, ⟨areaIndex (1,2,4),true,(102473/200000)⟩, ⟨areaIndex (1,2,3),true,(81453/200000)⟩,
   ⟨areaIndex (0,3,5),true,(302097/1000000)⟩, ⟨areaIndex (3,5,9),true,(354821/500000)⟩, ⟨areaIndex (2,3,5),true,(743859/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 5,[183, 41, 10, 172, 19],⟨areaIndex (5,8,9),true,(18141/100000)⟩⟩, .regular ⟨.polynomial 6,[34, 175, 2, 179, 16],⟨areaIndex (3,4,7),true,(155031/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 176, 189, 6, 17],⟨areaIndex (2,4,9),true,(25973/200000)⟩⟩, .regular ⟨.polynomial 9,[181, 195, 177, 14, 7, 196, 29],⟨areaIndex (5,7,9),true,(210777/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 178, 7, 2, 196, 182, 135],⟨areaIndex (2,4,7),true,(150601/1000000)⟩⟩, .regular ⟨.polynomial 37,[15, 194, 8, 190, 197, 182, 133],⟨areaIndex (4,8,9),true,(24447/250000)⟩⟩,
   .regular ⟨.polynomial 38,[39, 0, 178, 11, 189, 180, 36],⟨areaIndex (3,7,8),true,(4121/31250)⟩⟩, .regular ⟨.polynomial 44,[15, 3, 207, 194, 35, 8, 135],⟨areaIndex (1,7,9),true,(214841/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[201, 3, 6],⟨areaIndex (2,3,4),true,(49829/125000)⟩⟩, .regular ⟨.polynomial 16,[202, 29, 2],⟨areaIndex (2,3,8),true,(368881/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[199, 10, 187],⟨areaIndex (2,4,5),true,(98391/250000)⟩⟩, .regular ⟨.polynomial 18,[9, 12, 185],⟨areaIndex (3,4,9),true,(88129/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(88129/250000)⟩, ⟨areaIndex (2,4,5),true,(98391/250000)⟩, ⟨areaIndex (2,3,8),true,(368881/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(49829/125000)⟩, ⟨areaIndex (1,7,9),true,(214841/1000000)⟩, ⟨areaIndex (3,7,8),true,(4121/31250)⟩,
   ⟨areaIndex (4,8,9),true,(24447/250000)⟩, ⟨areaIndex (2,4,7),true,(150601/1000000)⟩, ⟨areaIndex (5,7,9),true,(210777/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(25973/200000)⟩, ⟨areaIndex (3,4,7),true,(155031/1000000)⟩, ⟨areaIndex (5,8,9),true,(18141/100000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 40,[195, 5, 184],⟨areaIndex (3,5,7),true,(19867/62500)⟩⟩, .regular ⟨.polynomial 20,[190, 7, 12],⟨areaIndex (4,5,9),true,(186099/500000)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (3,4,9),false,(507939/1000000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (4,5,9),false,(527621/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[26],⟨areaIndex (3,4,5),false,(34099/200000)⟩⟩, .regular ⟨.polynomial 23,[25],⟨areaIndex (1,2,5),true,(81453/200000)⟩⟩,
   .regular ⟨.polynomial 25,[9],⟨areaIndex (2,4,5),false,(75171/125000)⟩⟩, .regular ⟨.polynomial 25,[8],⟨areaIndex (2,3,4),false,(151609/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[182, 205, 216, 22, 230, 29, 225],⟨areaIndex (0,5,8),true,(929/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[149, 8, 42, 214, 213, 31],⟨areaIndex (3,7,9),true,(105357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[3, 199, 22, 211, 209, 196, 18],⟨areaIndex (7,8,9),true,(111213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[8, 197, 1, 21, 31, 30, 224],⟨areaIndex (1,2,7),true,(59381/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(59381/250000)⟩, ⟨areaIndex (7,8,9),true,(111213/1000000)⟩, ⟨areaIndex (3,7,9),true,(105357/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(929/8000)⟩, ⟨areaIndex (2,3,4),false,(151609/250000)⟩, ⟨areaIndex (2,4,5),false,(75171/125000)⟩,
   ⟨areaIndex (1,2,5),true,(81453/200000)⟩, ⟨areaIndex (3,4,5),false,(34099/200000)⟩, ⟨areaIndex (4,5,9),false,(527621/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(507939/1000000)⟩, ⟨areaIndex (4,5,9),true,(186099/500000)⟩, ⟨areaIndex (3,5,7),true,(19867/62500)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[9, 198, 2, 22, 35, 13, 27],⟨areaIndex (2,5,7),true,(61979/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[10, 199, 3, 23, 15, 214, 38],⟨areaIndex (2,7,8),true,(149889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,3,5, true⟩,[11, 200, 4, 24, 212, 157],⟨areaIndex (3,5,7),false,(23023/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,4,5, true⟩,[12, 201, 5, 25, 10, 11],⟨areaIndex (4,5,7),false,(70559/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[1, 200, 21, 211, 38, 24],⟨areaIndex (5,8,9),true,(92949/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[160, 25, 7, 16, 160],⟨areaIndex (5,7,9),false,(90977/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 202, 205, 207, 37, 12, 6],⟨areaIndex (1,2,8),true,(354719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[3, 203, 206, 208, 28, 34, 218],⟨areaIndex (2,8,9),true,(59011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,5, true⟩,[4, 204, 207, 209, 218, 5],⟨areaIndex (3,5,8),false,(96591/500000)⟩⟩, .regular ⟨.polynomial 41,[7, 205],⟨areaIndex (2,3,5),true,(749739/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[206, 11],⟨areaIndex (3,5,9),true,(711063/1000000)⟩⟩, .regular ⟨.polynomial 27,[241, 14, 218],⟨areaIndex (0,3,5),true,(2417/8000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(2417/8000)⟩, ⟨areaIndex (3,5,9),true,(711063/1000000)⟩, ⟨areaIndex (2,3,5),true,(749739/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(96591/500000)⟩, ⟨areaIndex (2,8,9),true,(59011/500000)⟩, ⟨areaIndex (1,2,8),true,(354719/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(90977/250000)⟩, ⟨areaIndex (5,8,9),true,(92949/500000)⟩, ⟨areaIndex (4,5,7),false,(70559/200000)⟩,
   ⟨areaIndex (3,5,7),false,(23023/50000)⟩, ⟨areaIndex (2,7,8),true,(149889/1000000)⟩, ⟨areaIndex (2,5,7),true,(61979/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 28,[12, 235, 229],⟨areaIndex (1,2,3),true,(105881/250000)⟩⟩, .regular ⟨.polynomial 29,[6, 233, 226],⟨areaIndex (1,2,4),true,(540719/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[237, 30, 16],⟨areaIndex (1,3,9),true,(206599/500000)⟩⟩, .regular ⟨.polynomial 42,[232, 13, 32],⟨areaIndex (2,3,8),true,(374761/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[38, 18, 214],⟨areaIndex (3,4,9),true,(88347/250000)⟩⟩, .regular ⟨.polynomial 33,[218, 35, 12],⟨areaIndex (4,5,9),true,(188343/500000)⟩⟩,
   .regular ⟨.polynomial 34,[24, 234, 243, 8, 207],⟨areaIndex (2,5,9),true,(31009/200000)⟩⟩, .regular ⟨.polynomial 43,[243, 3, 208, 10, 171],⟨areaIndex (1,3,8),true,(79287/500000)⟩⟩,
   .regular ⟨.polynomial 46,[244, 3, 5, 230, 175],⟨areaIndex (1,3,4),true,(38173/100000)⟩⟩, .regular ⟨.polynomial 3,[238, 10, 237, 32, 173],⟨areaIndex (3,7,9),true,(52751/500000)⟩⟩,
   .regular ⟨.polynomial 47,[28, 33, 246, 21, 174],⟨areaIndex (1,5,7),true,(39609/100000)⟩⟩, .regular ⟨.polynomial 48,[247, 219, 0, 230, 20],⟨areaIndex (1,5,8),true,(114883/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(114883/500000)⟩, ⟨areaIndex (1,5,7),true,(39609/100000)⟩, ⟨areaIndex (3,7,9),true,(52751/500000)⟩,
   ⟨areaIndex (1,3,4),true,(38173/100000)⟩, ⟨areaIndex (1,3,8),true,(79287/500000)⟩, ⟨areaIndex (2,5,9),true,(31009/200000)⟩,
   ⟨areaIndex (4,5,9),true,(188343/500000)⟩, ⟨areaIndex (3,4,9),true,(88347/250000)⟩, ⟨areaIndex (2,3,8),true,(374761/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(206599/500000)⟩, ⟨areaIndex (1,2,4),true,(540719/1000000)⟩, ⟨areaIndex (1,2,3),true,(105881/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 4,[14, 220, 23, 231, 21],⟨areaIndex (2,5,8),true,(3344/15625)⟩⟩, .regular ⟨.polynomial 5,[232, 45, 14, 221, 22],⟨areaIndex (5,8,9),true,(37237/200000)⟩⟩,
   .regular ⟨.polynomial 6,[37, 224, 4, 228, 20],⟨areaIndex (3,4,7),true,(162121/1000000)⟩⟩, .regular ⟨.polynomial 35,[8, 225, 238, 9, 21],⟨areaIndex (2,4,9),true,(8493/62500)⟩⟩,
   .regular ⟨.polynomial 9,[230, 244, 226, 18, 10, 245, 32],⟨areaIndex (5,7,9),true,(26941/125000)⟩⟩, .regular ⟨.polynomial 49,[227, 19, 240, 239, 1, 40, 184],⟨areaIndex (2,4,7),true,(30889/200000)⟩⟩,
   .regular ⟨.polynomial 50,[243, 19, 22, 240, 2, 237, 182],⟨areaIndex (4,8,9),true,(1546/15625)⟩⟩, .regular ⟨.polynomial 38,[42, 0, 227, 14, 238, 229, 39],⟨areaIndex (3,7,8),true,(138291/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[249, 2, 5],⟨areaIndex (2,3,4),true,(204783/500000)⟩⟩, .regular ⟨.polynomial 16,[250, 31, 1],⟨areaIndex (2,3,8),true,(19059/50000)⟩⟩,
   .regular ⟨.polynomial 17,[247, 9, 235],⟨areaIndex (2,4,5),true,(25001/62500)⟩⟩, .regular ⟨.polynomial 18,[8, 13, 233],⟨areaIndex (3,4,9),true,(360623/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(360623/1000000)⟩, ⟨areaIndex (2,4,5),true,(25001/62500)⟩, ⟨areaIndex (2,3,8),true,(19059/50000)⟩,
   ⟨areaIndex (2,3,4),true,(204783/500000)⟩, ⟨areaIndex (3,7,8),true,(138291/1000000)⟩, ⟨areaIndex (4,8,9),true,(1546/15625)⟩,
   ⟨areaIndex (2,4,7),true,(30889/200000)⟩, ⟨areaIndex (5,7,9),true,(26941/125000)⟩, ⟨areaIndex (2,4,9),true,(8493/62500)⟩,
   ⟨areaIndex (3,4,7),true,(162121/1000000)⟩, ⟨areaIndex (5,8,9),true,(37237/200000)⟩, ⟨areaIndex (2,5,8),true,(3344/15625)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 40,[243, 4, 232],⟨areaIndex (3,5,7),true,(324291/1000000)⟩⟩, .regular ⟨.polynomial 20,[238, 6, 11],⟨areaIndex (4,5,9),true,(378129/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (3,4,9),false,(62751/125000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (4,5,9),false,(259757/500000)⟩⟩,
   .regular ⟨.polynomial 22,[29],⟨areaIndex (3,4,5),false,(84537/500000)⟩⟩, .regular ⟨.polynomial 23,[28],⟨areaIndex (1,2,5),true,(105881/250000)⟩⟩,
   .regular ⟨.polynomial 25,[9],⟨areaIndex (2,4,5),false,(295217/500000)⟩⟩, .regular ⟨.polynomial 25,[8],⟨areaIndex (2,3,4),false,(37499/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[232, 257, 264, 37, 233, 0],⟨areaIndex (2,3,8),false,(567833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[233, 258, 265, 38, 24, 12],⟨areaIndex (3,4,8),true,(94847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[232, 0, 266, 26, 280, 34, 275],⟨areaIndex (0,5,8),true,(3629/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, true⟩,[199, 10, 46, 264, 236, 234],⟨areaIndex (1,2,7),false,(94099/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,7),false,(94099/200000)⟩, ⟨areaIndex (0,5,8),true,(3629/31250)⟩, ⟨areaIndex (3,4,8),true,(94847/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(567833/1000000)⟩, ⟨areaIndex (2,3,4),false,(37499/62500)⟩, ⟨areaIndex (2,4,5),false,(295217/500000)⟩,
   ⟨areaIndex (1,2,5),true,(105881/250000)⟩, ⟨areaIndex (3,4,5),false,(84537/500000)⟩, ⟨areaIndex (4,5,9),false,(259757/500000)⟩,
   ⟨areaIndex (3,4,9),false,(62751/125000)⟩, ⟨areaIndex (4,5,9),true,(378129/1000000)⟩, ⟨areaIndex (3,5,7),true,(324291/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[200, 11, 47, 265, 264, 37],⟨areaIndex (3,7,9),true,(1327/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[4, 17, 47, 266, 7, 273, 25],⟨areaIndex (1,5,7),true,(206021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[7, 251, 25, 263, 261, 248, 21],⟨areaIndex (7,8,9),true,(112299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[12, 249, 2, 24, 38, 37, 276],⟨areaIndex (1,2,7),true,(248911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[13, 250, 3, 25, 42, 17, 33],⟨areaIndex (2,5,7),true,(317019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[14, 251, 4, 26, 19, 266, 45],⟨areaIndex (2,7,8),true,(154467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,3,5, true⟩,[15, 252, 5, 27, 264, 209],⟨areaIndex (3,5,7),false,(56899/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,4,5, true⟩,[16, 253, 6, 28, 14, 15],⟨areaIndex (4,5,7),false,(344731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 252, 24, 263, 280, 6],⟨areaIndex (1,5,8),true,(47137/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[2, 253, 25, 264, 46, 28],⟨areaIndex (5,8,9),true,(189311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[213, 29, 9, 21, 213],⟨areaIndex (5,7,9),false,(178343/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 255, 258, 260, 45, 17, 7],⟨areaIndex (1,2,8),true,(374739/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(374739/1000000)⟩, ⟨areaIndex (5,7,9),false,(178343/500000)⟩, ⟨areaIndex (5,8,9),true,(189311/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(47137/200000)⟩, ⟨areaIndex (4,5,7),false,(344731/1000000)⟩, ⟨areaIndex (3,5,7),false,(56899/125000)⟩,
   ⟨areaIndex (2,7,8),true,(154467/1000000)⟩, ⟨areaIndex (2,5,7),true,(317019/1000000)⟩, ⟨areaIndex (1,2,7),true,(248911/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(112299/1000000)⟩, ⟨areaIndex (1,5,7),true,(206021/500000)⟩, ⟨areaIndex (3,7,9),true,(1327/12500)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[4, 256, 259, 261, 32, 41, 271],⟨areaIndex (2,8,9),true,(30327/250000)⟩⟩, .regular ⟨.polynomial 41,[7, 257],⟨areaIndex (2,3,5),true,(754317/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[258, 11],⟨areaIndex (3,5,9),true,(712149/1000000)⟩⟩, .regular ⟨.polynomial 27,[293, 16, 270],⟨areaIndex (0,3,5),true,(18883/62500)⟩⟩,
   .regular ⟨.polynomial 28,[12, 287, 281],⟨areaIndex (1,2,3),true,(434911/1000000)⟩⟩, .regular ⟨.polynomial 29,[5, 285, 278],⟨areaIndex (1,2,4),true,(560739/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[39, 17, 264],⟨areaIndex (3,4,9),true,(361281/1000000)⟩⟩, .regular ⟨.polynomial 33,[268, 36, 9],⟨areaIndex (4,5,9),true,(76251/200000)⟩⟩,
   .regular ⟨.polynomial 34,[26, 284, 293, 6, 257],⟨areaIndex (2,5,9),true,(157837/1000000)⟩⟩, .regular ⟨.polynomial 51,[3, 280, 294, 39, 21],⟨areaIndex (2,4,9),true,(70683/500000)⟩⟩,
   .regular ⟨.polynomial 3,[287, 7, 286, 33, 222],⟨areaIndex (3,7,9),true,(3321/31250)⟩⟩, .regular ⟨.polynomial 4,[9, 267, 18, 278, 16],⟨areaIndex (2,5,8),true,(54721/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(54721/250000)⟩, ⟨areaIndex (3,7,9),true,(3321/31250)⟩, ⟨areaIndex (2,4,9),true,(70683/500000)⟩,
   ⟨areaIndex (2,5,9),true,(157837/1000000)⟩, ⟨areaIndex (4,5,9),true,(76251/200000)⟩, ⟨areaIndex (3,4,9),true,(361281/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(560739/1000000)⟩, ⟨areaIndex (1,2,3),true,(434911/1000000)⟩, ⟨areaIndex (0,3,5),true,(18883/62500)⟩,
   ⟨areaIndex (3,5,9),true,(712149/1000000)⟩, ⟨areaIndex (2,3,5),true,(754317/1000000)⟩, ⟨areaIndex (2,8,9),true,(30327/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 5,[279, 43, 9, 268, 17],⟨areaIndex (5,8,9),true,(189533/1000000)⟩⟩, .regular ⟨.polynomial 6,[36, 271, 2, 275, 14],⟨areaIndex (3,4,7),true,(167679/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[276, 290, 272, 12, 6, 291, 30],⟨areaIndex (5,7,9),true,(3426/15625)⟩⟩, .regular ⟨.polynomial 49,[273, 13, 286, 285, 5, 38, 230],⟨areaIndex (2,4,7),true,(158351/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[289, 13, 15, 286, 6, 283, 228],⟨areaIndex (4,8,9),true,(49977/500000)⟩⟩, .regular ⟨.polynomial 38,[40, 0, 273, 10, 284, 275, 37],⟨areaIndex (3,7,8),true,(28743/200000)⟩⟩,
   .regular ⟨.polynomial 15,[295, 2, 4],⟨areaIndex (2,3,4),true,(41903/100000)⟩⟩, .regular ⟨.polynomial 16,[296, 25, 1],⟨areaIndex (2,3,8),true,(195591/500000)⟩⟩,
   .regular ⟨.polynomial 17,[293, 8, 281],⟨areaIndex (2,4,5),true,(101221/250000)⟩⟩, .regular ⟨.polynomial 18,[7, 10, 279],⟨areaIndex (3,4,9),true,(366951/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[289, 4, 278],⟨areaIndex (3,5,7),true,(65943/200000)⟩⟩, .regular ⟨.polynomial 20,[284, 6, 10],⟨areaIndex (4,5,9),true,(382487/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(382487/1000000)⟩, ⟨areaIndex (3,5,7),true,(65943/200000)⟩, ⟨areaIndex (3,4,9),true,(366951/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(101221/250000)⟩, ⟨areaIndex (2,3,8),true,(195591/500000)⟩, ⟨areaIndex (2,3,4),true,(41903/100000)⟩,
   ⟨areaIndex (3,7,8),true,(28743/200000)⟩, ⟨areaIndex (4,8,9),true,(49977/500000)⟩, ⟨areaIndex (2,4,7),true,(158351/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(3426/15625)⟩, ⟨areaIndex (3,4,7),true,(167679/1000000)⟩, ⟨areaIndex (5,8,9),true,(189533/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 21,[0],⟨areaIndex (3,4,9),false,(9953/20000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (4,5,9),false,(256593/500000)⟩⟩,
   .regular ⟨.polynomial 22,[23],⟨areaIndex (3,4,5),false,(41997/250000)⟩⟩, .regular ⟨.polynomial 23,[22],⟨areaIndex (1,2,5),true,(434911/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[9],⟨areaIndex (2,4,5),false,(58097/100000)⟩⟩, .regular ⟨.polynomial 25,[8],⟨areaIndex (2,3,4),false,(148779/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[278, 303, 310, 30, 279, 0],⟨areaIndex (2,3,8),false,(35191/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, true⟩,[243, 8, 38, 308, 280, 278],⟨areaIndex (1,2,7),false,(116303/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[244, 9, 39, 309, 308, 29],⟨areaIndex (3,7,9),true,(26707/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[2, 15, 39, 310, 5, 317, 36],⟨areaIndex (1,5,7),true,(425307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[5, 295, 22, 307, 305, 292, 19],⟨areaIndex (7,8,9),true,(113211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[10, 293, 2, 21, 30, 29, 320],⟨areaIndex (1,2,7),true,(128651/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(128651/500000)⟩, ⟨areaIndex (7,8,9),true,(113211/1000000)⟩, ⟨areaIndex (1,5,7),true,(425307/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(26707/250000)⟩, ⟨areaIndex (1,2,7),false,(116303/250000)⟩, ⟨areaIndex (2,3,8),false,(35191/62500)⟩,
   ⟨areaIndex (2,3,4),false,(148779/250000)⟩, ⟨areaIndex (2,4,5),false,(58097/100000)⟩, ⟨areaIndex (1,2,5),true,(434911/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(41997/250000)⟩, ⟨areaIndex (4,5,9),false,(256593/500000)⟩, ⟨areaIndex (3,4,9),false,(9953/20000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[11, 294, 3, 22, 34, 15, 27],⟨areaIndex (2,5,7),true,(161169/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[12, 295, 4, 23, 17, 310, 36],⟨areaIndex (2,7,8),true,(158261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,3,5, true⟩,[13, 296, 5, 24, 308, 253],⟨areaIndex (3,5,7),false,(14097/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,4,5, true⟩,[14, 297, 6, 25, 12, 13],⟨areaIndex (4,5,7),false,(338513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 296, 22, 307, 324, 6],⟨areaIndex (1,5,8),true,(48111/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[2, 297, 23, 308, 38, 26],⟨areaIndex (5,8,9),true,(9601/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[257, 27, 9, 19, 257],⟨areaIndex (5,7,9),false,(175297/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 299, 302, 304, 37, 15, 7],⟨areaIndex (1,2,8),true,(19473/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[4, 300, 303, 305, 34, 35, 315],⟨areaIndex (2,8,9),true,(1241/10000)⟩⟩, .regular ⟨.polynomial 41,[7, 301],⟨areaIndex (2,3,5),true,(758111/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[302, 11],⟨areaIndex (3,5,9),true,(713061/1000000)⟩⟩, .regular ⟨.polynomial 28,[11, 330, 324],⟨areaIndex (1,2,3),true,(221651/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(221651/500000)⟩, ⟨areaIndex (3,5,9),true,(713061/1000000)⟩, ⟨areaIndex (2,3,5),true,(758111/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(1241/10000)⟩, ⟨areaIndex (1,2,8),true,(19473/50000)⟩, ⟨areaIndex (5,7,9),false,(175297/500000)⟩,
   ⟨areaIndex (5,8,9),true,(9601/50000)⟩, ⟨areaIndex (1,5,8),true,(48111/200000)⟩, ⟨areaIndex (4,5,7),false,(338513/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(14097/31250)⟩, ⟨areaIndex (2,7,8),true,(158261/1000000)⟩, ⟨areaIndex (2,5,7),true,(161169/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 29,[4, 328, 321],⟨areaIndex (1,2,4),true,(28773/50000)⟩⟩, .regular ⟨.polynomial 32,[35, 16, 307],⟨areaIndex (3,4,9),true,(367507/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[311, 33, 8],⟨areaIndex (4,5,9),true,(192487/500000)⟩⟩, .regular ⟨.polynomial 34,[23, 327, 336, 5, 300],⟨areaIndex (2,5,9),true,(159871/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[3, 323, 337, 36, 20],⟨areaIndex (2,4,9),true,(29339/200000)⟩⟩, .regular ⟨.polynomial 3,[330, 6, 329, 30, 265],⟨areaIndex (3,7,9),true,(106921/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[8, 310, 17, 321, 15],⟨areaIndex (2,5,8),true,(111373/500000)⟩⟩, .regular ⟨.polynomial 5,[322, 40, 8, 311, 16],⟨areaIndex (5,8,9),true,(12013/62500)⟩⟩,
   .regular ⟨.polynomial 6,[33, 314, 2, 318, 13],⟨areaIndex (3,4,7),true,(43137/250000)⟩⟩, .regular ⟨.polynomial 9,[319, 333, 315, 11, 6, 334, 27],⟨areaIndex (5,7,9),true,(27779/125000)⟩⟩,
   .regular ⟨.polynomial 49,[316, 12, 329, 328, 5, 35, 273],⟨areaIndex (2,4,7),true,(32401/200000)⟩⟩, .regular ⟨.polynomial 50,[332, 12, 14, 329, 6, 326, 271],⟨areaIndex (4,8,9),true,(1261/12500)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(1261/12500)⟩, ⟨areaIndex (2,4,7),true,(32401/200000)⟩, ⟨areaIndex (5,7,9),true,(27779/125000)⟩,
   ⟨areaIndex (3,4,7),true,(43137/250000)⟩, ⟨areaIndex (5,8,9),true,(12013/62500)⟩, ⟨areaIndex (2,5,8),true,(111373/500000)⟩,
   ⟨areaIndex (3,7,9),true,(106921/1000000)⟩, ⟨areaIndex (2,4,9),true,(29339/200000)⟩, ⟨areaIndex (2,5,9),true,(159871/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(192487/500000)⟩, ⟨areaIndex (3,4,9),true,(367507/1000000)⟩, ⟨areaIndex (1,2,4),true,(28773/50000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 38,[37, 0, 316, 10, 327, 318, 34],⟨areaIndex (3,7,8),true,(148267/1000000)⟩⟩, .regular ⟨.polynomial 44,[13, 3, 345, 332, 33, 7, 273],⟨areaIndex (1,7,9),true,(235919/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[339, 3, 5],⟨areaIndex (2,3,4),true,(427553/1000000)⟩⟩, .regular ⟨.polynomial 16,[340, 25, 2],⟨areaIndex (2,3,8),true,(49941/125000)⟩⟩,
   .regular ⟨.polynomial 17,[337, 9, 325],⟨areaIndex (2,4,5),true,(204373/500000)⟩⟩, .regular ⟨.polynomial 18,[8, 11, 323],⟨areaIndex (3,4,9),true,(372469/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[333, 5, 322],⟨areaIndex (3,5,7),true,(334267/1000000)⟩⟩, .regular ⟨.polynomial 20,[328, 7, 11],⟨areaIndex (4,5,9),true,(48261/125000)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (3,4,9),false,(494049/1000000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (4,5,9),false,(126917/250000)⟩⟩,
   .regular ⟨.polynomial 22,[23],⟨areaIndex (3,4,5),false,(41769/250000)⟩⟩, .regular ⟨.polynomial 23,[23],⟨areaIndex (1,2,5),true,(221651/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(221651/500000)⟩, ⟨areaIndex (3,4,5),false,(41769/250000)⟩, ⟨areaIndex (4,5,9),false,(126917/250000)⟩,
   ⟨areaIndex (3,4,9),false,(494049/1000000)⟩, ⟨areaIndex (4,5,9),true,(48261/125000)⟩, ⟨areaIndex (3,5,7),true,(334267/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(372469/1000000)⟩, ⟨areaIndex (2,4,5),true,(204373/500000)⟩, ⟨areaIndex (2,3,8),true,(49941/125000)⟩,
   ⟨areaIndex (2,3,4),true,(427553/1000000)⟩, ⟨areaIndex (1,7,9),true,(235919/1000000)⟩, ⟨areaIndex (3,7,8),true,(148267/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 25,[9],⟨areaIndex (2,4,5),false,(572447/1000000)⟩⟩, .regular ⟨.polynomial 25,[8],⟨areaIndex (2,3,4),false,(295627/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[322, 347, 354, 30, 323, 0],⟨areaIndex (2,3,8),false,(559241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, true⟩,[287, 8, 38, 352, 324, 322],⟨areaIndex (1,2,7),false,(230419/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[288, 9, 39, 353, 288],⟨areaIndex (2,5,7),false,(479733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[289, 10, 40, 354, 353, 30],⟨areaIndex (3,7,9),true,(26847/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[3, 17, 40, 355, 6, 362, 37],⟨areaIndex (1,5,7),true,(436079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[6, 340, 24, 352, 350, 337, 21],⟨areaIndex (7,8,9),true,(22799/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[11, 338, 2, 23, 32, 31, 365],⟨areaIndex (1,2,7),true,(263809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[12, 339, 3, 24, 35, 16, 29],⟨areaIndex (2,5,7),true,(16329/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[13, 340, 4, 25, 18, 355, 37],⟨areaIndex (2,7,8),true,(80781/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,3,5, true⟩,[14, 341, 5, 26, 353, 298],⟨areaIndex (3,5,7),false,(447657/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(447657/1000000)⟩, ⟨areaIndex (2,7,8),true,(80781/500000)⟩, ⟨areaIndex (2,5,7),true,(16329/50000)⟩,
   ⟨areaIndex (1,2,7),true,(263809/1000000)⟩, ⟨areaIndex (7,8,9),true,(22799/200000)⟩, ⟨areaIndex (1,5,7),true,(436079/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(26847/250000)⟩, ⟨areaIndex (2,5,7),false,(479733/1000000)⟩, ⟨areaIndex (1,2,7),false,(230419/500000)⟩,
   ⟨areaIndex (2,3,8),false,(559241/1000000)⟩, ⟨areaIndex (2,3,4),false,(295627/500000)⟩, ⟨areaIndex (2,4,5),false,(572447/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,4,5, true⟩,[15, 342, 6, 27, 13, 14],⟨areaIndex (4,5,7),false,(333207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 341, 24, 352, 369, 6],⟨areaIndex (1,5,8),true,(48929/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[2, 342, 25, 353, 39, 28],⟨areaIndex (5,8,9),true,(38861/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[302, 29, 9, 20, 302],⟨areaIndex (5,7,9),false,(172741/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 344, 347, 349, 39, 16, 7],⟨areaIndex (1,2,8),true,(40089/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[4, 345, 348, 350, 36, 37, 360],⟨areaIndex (2,8,9),true,(2533/20000)⟩⟩,
   .regular ⟨.polynomial 41,[7, 346],⟨areaIndex (2,3,5),true,(190353/250000)⟩⟩, .regular ⟨.polynomial 26,[347, 11],⟨areaIndex (3,5,9),true,(142769/200000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 375, 369],⟨areaIndex (1,2,3),true,(449809/1000000)⟩⟩, .regular ⟨.polynomial 29,[4, 373, 366],⟨areaIndex (1,2,4),true,(58689/100000)⟩⟩,
   .regular ⟨.polynomial 45,[377, 32, 16],⟨areaIndex (1,3,9),true,(436307/1000000)⟩⟩, .regular ⟨.polynomial 32,[38, 17, 353],⟨areaIndex (3,4,9),true,(46617/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(46617/125000)⟩, ⟨areaIndex (1,3,9),true,(436307/1000000)⟩, ⟨areaIndex (1,2,4),true,(58689/100000)⟩,
   ⟨areaIndex (1,2,3),true,(449809/1000000)⟩, ⟨areaIndex (3,5,9),true,(142769/200000)⟩, ⟨areaIndex (2,3,5),true,(190353/250000)⟩,
   ⟨areaIndex (2,8,9),true,(2533/20000)⟩, ⟨areaIndex (1,2,8),true,(40089/100000)⟩, ⟨areaIndex (5,7,9),false,(172741/500000)⟩,
   ⟨areaIndex (5,8,9),true,(38861/200000)⟩, ⟨areaIndex (1,5,8),true,(48929/200000)⟩, ⟨areaIndex (4,5,7),false,(333207/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 33,[357, 36, 9],⟨areaIndex (4,5,9),true,(77637/200000)⟩⟩, .regular ⟨.polynomial 34,[25, 373, 382, 6, 346],⟨areaIndex (2,5,9),true,(80719/500000)⟩⟩,
   .regular ⟨.polynomial 51,[4, 369, 383, 39, 22],⟨areaIndex (2,4,9),true,(151131/1000000)⟩⟩, .regular ⟨.polynomial 46,[383, 3, 4, 369, 314],⟨areaIndex (1,3,4),true,(100719/250000)⟩⟩,
   .regular ⟨.polynomial 4,[9, 356, 18, 367, 16],⟨areaIndex (2,5,8),true,(56507/250000)⟩⟩, .regular ⟨.polynomial 5,[368, 43, 9, 357, 17],⟨areaIndex (5,8,9),true,(48617/250000)⟩⟩,
   .regular ⟨.polynomial 52,[379, 44, 373, 35, 25],⟨areaIndex (3,7,9),true,(107881/1000000)⟩⟩, .regular ⟨.polynomial 6,[36, 361, 0, 365, 15],⟨areaIndex (3,4,7),true,(88551/500000)⟩⟩,
   .regular ⟨.polynomial 9,[366, 380, 362, 13, 7, 381, 30],⟨areaIndex (5,7,9),true,(56177/250000)⟩⟩, .regular ⟨.polynomial 49,[363, 14, 376, 375, 6, 38, 320],⟨areaIndex (2,4,7),true,(20641/125000)⟩⟩,
   .regular ⟨.polynomial 50,[379, 14, 16, 376, 7, 373, 318],⟨areaIndex (4,8,9),true,(101677/1000000)⟩⟩, .regular ⟨.polynomial 38,[40, 0, 363, 11, 374, 365, 37],⟨areaIndex (3,7,8),true,(76151/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(76151/500000)⟩, ⟨areaIndex (4,8,9),true,(101677/1000000)⟩, ⟨areaIndex (2,4,7),true,(20641/125000)⟩,
   ⟨areaIndex (5,7,9),true,(56177/250000)⟩, ⟨areaIndex (3,4,7),true,(88551/500000)⟩, ⟨areaIndex (3,7,9),true,(107881/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(48617/250000)⟩, ⟨areaIndex (2,5,8),true,(56507/250000)⟩, ⟨areaIndex (1,3,4),true,(100719/250000)⟩,
   ⟨areaIndex (2,4,9),true,(151131/1000000)⟩, ⟨areaIndex (2,5,9),true,(80719/500000)⟩, ⟨areaIndex (4,5,9),true,(77637/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 53,[15, 366, 8, 379, 14, 5, 34],⟨areaIndex (1,7,9),true,(48241/200000)⟩⟩, .regular ⟨.polynomial 15,[386, 3, 5],⟨areaIndex (2,3,4),true,(43523/100000)⟩⟩,
   .regular ⟨.polynomial 16,[387, 27, 2],⟨areaIndex (2,3,8),true,(25429/62500)⟩⟩, .regular ⟨.polynomial 17,[384, 10, 372],⟨areaIndex (2,4,5),true,(103007/250000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 9, 370],⟨areaIndex (3,4,9),true,(377983/1000000)⟩⟩, .regular ⟨.polynomial 40,[380, 5, 369],⟨areaIndex (3,5,7),true,(169151/500000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 11, 34],⟨areaIndex (3,8,9),true,(187089/500000)⟩⟩, .regular ⟨.polynomial 20,[376, 8, 13],⟨areaIndex (4,5,9),true,(77829/200000)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (3,4,9),false,(30687/62500)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(251077/500000)⟩⟩,
   .regular ⟨.polynomial 22,[26],⟨areaIndex (3,4,5),false,(41573/250000)⟩⟩, .regular ⟨.polynomial 23,[26],⟨areaIndex (1,2,5),true,(449809/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(449809/1000000)⟩, ⟨areaIndex (3,4,5),false,(41573/250000)⟩, ⟨areaIndex (4,5,9),false,(251077/500000)⟩,
   ⟨areaIndex (3,4,9),false,(30687/62500)⟩, ⟨areaIndex (4,5,9),true,(77829/200000)⟩, ⟨areaIndex (3,8,9),true,(187089/500000)⟩,
   ⟨areaIndex (3,5,7),true,(169151/500000)⟩, ⟨areaIndex (3,4,9),true,(377983/1000000)⟩, ⟨areaIndex (2,4,5),true,(103007/250000)⟩,
   ⟨areaIndex (2,3,8),true,(25429/62500)⟩, ⟨areaIndex (2,3,4),true,(43523/100000)⟩, ⟨areaIndex (1,7,9),true,(48241/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 25,[10],⟨areaIndex (2,4,5),false,(56477/100000)⟩⟩, .regular ⟨.polynomial 25,[9],⟨areaIndex (2,3,4),false,(146993/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[370, 395, 402, 33, 371, 0],⟨areaIndex (2,3,8),false,(8688/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, true⟩,[335, 9, 41, 400, 372, 370],⟨areaIndex (1,2,7),false,(457003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[336, 10, 42, 401, 336],⟨areaIndex (2,5,7),false,(237849/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[337, 11, 43, 402, 401, 33],⟨areaIndex (3,7,9),true,(53941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[3, 18, 43, 403, 6, 410, 40],⟨areaIndex (1,5,7),true,(13913/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[6, 388, 26, 400, 398, 385, 22],⟨areaIndex (7,8,9),true,(1792/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[11, 386, 2, 24, 35, 34, 413],⟨areaIndex (1,2,7),true,(134551/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[12, 387, 3, 25, 38, 17, 31],⟨areaIndex (2,5,7),true,(16507/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[13, 388, 4, 26, 19, 403, 40],⟨areaIndex (2,7,8),true,(164587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,3,5, true⟩,[14, 389, 5, 27, 401, 346],⟨areaIndex (3,5,7),false,(222329/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(222329/500000)⟩, ⟨areaIndex (2,7,8),true,(164587/1000000)⟩, ⟨areaIndex (2,5,7),true,(16507/50000)⟩,
   ⟨areaIndex (1,2,7),true,(134551/500000)⟩, ⟨areaIndex (7,8,9),true,(1792/15625)⟩, ⟨areaIndex (1,5,7),true,(13913/31250)⟩,
   ⟨areaIndex (3,7,9),true,(53941/500000)⟩, ⟨areaIndex (2,5,7),false,(237849/500000)⟩, ⟨areaIndex (1,2,7),false,(457003/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(8688/15625)⟩, ⟨areaIndex (2,3,4),false,(146993/250000)⟩, ⟨areaIndex (2,4,5),false,(56477/100000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,4,5, true⟩,[15, 390, 6, 28, 13, 14],⟨areaIndex (4,5,7),false,(82051/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 389, 25, 400, 417, 6],⟨areaIndex (1,5,8),true,(124103/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[2, 390, 26, 401, 42, 29],⟨areaIndex (5,8,9),true,(196297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[350, 30, 9, 21, 350],⟨areaIndex (5,7,9),false,(340953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, false⟩,[351, 1, 21, 403, 381, 379],⟨areaIndex (1,5,8),false,(15973/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 393, 396, 398, 43, 17, 8],⟨areaIndex (1,2,8),true,(82071/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[5, 394, 397, 399, 39, 40, 409],⟨areaIndex (2,8,9),true,(4027/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[6, 395, 398, 400, 6],⟨areaIndex (4,5,8),false,(35551/250000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 396],⟨areaIndex (2,3,5),true,(764437/1000000)⟩⟩, .regular ⟨.polynomial 26,[397, 13],⟨areaIndex (3,5,9),true,(357269/500000)⟩⟩,
   .regular ⟨.polynomial 28,[13, 425, 419],⟨areaIndex (1,2,3),true,(227551/500000)⟩⟩, .regular ⟨.polynomial 29,[5, 423, 416],⟨areaIndex (1,2,4),true,(119271/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(119271/200000)⟩, ⟨areaIndex (1,2,3),true,(227551/500000)⟩, ⟨areaIndex (3,5,9),true,(357269/500000)⟩,
   ⟨areaIndex (2,3,5),true,(764437/1000000)⟩, ⟨areaIndex (4,5,8),false,(35551/250000)⟩, ⟨areaIndex (2,8,9),true,(4027/31250)⟩,
   ⟨areaIndex (1,2,8),true,(82071/200000)⟩, ⟨areaIndex (1,5,8),false,(15973/31250)⟩, ⟨areaIndex (5,7,9),false,(340953/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(196297/1000000)⟩, ⟨areaIndex (1,5,8),true,(124103/500000)⟩, ⟨areaIndex (4,5,7),false,(82051/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 45,[427, 35, 18],⟨areaIndex (1,3,9),true,(442087/1000000)⟩⟩, .regular ⟨.polynomial 32,[41, 19, 403],⟨areaIndex (3,4,9),true,(5906/15625)⟩⟩,
   .regular ⟨.polynomial 33,[407, 39, 11],⟨areaIndex (4,5,9),true,(195487/500000)⟩⟩, .regular ⟨.polynomial 34,[27, 423, 432, 6, 396],⟨areaIndex (2,5,9),true,(32543/200000)⟩⟩,
   .regular ⟨.polynomial 51,[4, 419, 433, 42, 24],⟨areaIndex (2,4,9),true,(154961/1000000)⟩⟩, .regular ⟨.polynomial 46,[433, 3, 4, 419, 364],⟨areaIndex (1,3,4),true,(204157/500000)⟩⟩,
   .regular ⟨.polynomial 4,[9, 406, 20, 417, 18],⟨areaIndex (2,5,8),true,(22893/100000)⟩⟩, .regular ⟨.polynomial 5,[418, 46, 9, 407, 19],⟨areaIndex (5,8,9),true,(98221/500000)⟩⟩,
   .regular ⟨.polynomial 52,[429, 47, 423, 38, 27],⟨areaIndex (3,7,9),true,(110069/1000000)⟩⟩, .regular ⟨.polynomial 6,[39, 411, 0, 415, 17],⟨areaIndex (3,4,7),true,(36469/200000)⟩⟩,
   .regular ⟨.polynomial 9,[416, 430, 412, 13, 7, 431, 32],⟨areaIndex (5,7,9),true,(226881/1000000)⟩⟩, .regular ⟨.polynomial 49,[413, 14, 426, 425, 6, 41, 370],⟨areaIndex (2,4,7),true,(83953/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(83953/500000)⟩, ⟨areaIndex (5,7,9),true,(226881/1000000)⟩, ⟨areaIndex (3,4,7),true,(36469/200000)⟩,
   ⟨areaIndex (3,7,9),true,(110069/1000000)⟩, ⟨areaIndex (5,8,9),true,(98221/500000)⟩, ⟨areaIndex (2,5,8),true,(22893/100000)⟩,
   ⟨areaIndex (1,3,4),true,(204157/500000)⟩, ⟨areaIndex (2,4,9),true,(154961/1000000)⟩, ⟨areaIndex (2,5,9),true,(32543/200000)⟩,
   ⟨areaIndex (4,5,9),true,(195487/500000)⟩, ⟨areaIndex (3,4,9),true,(5906/15625)⟩, ⟨areaIndex (1,3,9),true,(442087/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 50,[429, 14, 17, 426, 7, 423, 368],⟨areaIndex (4,8,9),true,(102367/1000000)⟩⟩, .regular ⟨.polynomial 38,[43, 0, 413, 11, 424, 415, 39],⟨areaIndex (3,7,8),true,(4881/31250)⟩⟩,
   .regular ⟨.polynomial 54,[15, 414, 442, 27, 38, 0, 370],⟨areaIndex (1,7,8),true,(64671/250000)⟩⟩, .regular ⟨.polynomial 53,[16, 417, 9, 430, 15, 6, 37],⟨areaIndex (1,7,9),true,(49641/200000)⟩⟩,
   .regular ⟨.polynomial 55,[443, 0, 7],⟨areaIndex (1,3,9),true,(225637/500000)⟩⟩, .regular ⟨.polynomial 56,[441, 24, 21],⟨areaIndex (1,4,5),false,(28017/50000)⟩⟩,
   .regular ⟨.polynomial 57,[442, 3, 421],⟨areaIndex (1,4,7),true,(111171/250000)⟩⟩, .regular ⟨.polynomial 15,[440, 7, 9],⟨areaIndex (2,3,4),true,(443251/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[441, 33, 6],⟨areaIndex (2,3,8),true,(413779/1000000)⟩⟩, .regular ⟨.polynomial 17,[438, 14, 426],⟨areaIndex (2,4,5),true,(41493/100000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 13, 424],⟨areaIndex (3,4,9),true,(192707/500000)⟩⟩, .regular ⟨.polynomial 40,[434, 9, 423],⟨areaIndex (3,5,7),true,(21387/62500)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(21387/62500)⟩, ⟨areaIndex (3,4,9),true,(192707/500000)⟩, ⟨areaIndex (2,4,5),true,(41493/100000)⟩,
   ⟨areaIndex (2,3,8),true,(413779/1000000)⟩, ⟨areaIndex (2,3,4),true,(443251/1000000)⟩, ⟨areaIndex (1,4,7),true,(111171/250000)⟩,
   ⟨areaIndex (1,4,5),false,(28017/50000)⟩, ⟨areaIndex (1,3,9),true,(225637/500000)⟩, ⟨areaIndex (1,7,9),true,(49641/200000)⟩,
   ⟨areaIndex (1,7,8),true,(64671/250000)⟩, ⟨areaIndex (3,7,8),true,(4881/31250)⟩, ⟨areaIndex (4,8,9),true,(102367/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 58,[0, 383, 15],⟨areaIndex (5,7,9),false,(83719/250000)⟩⟩, .regular ⟨.polynomial 20,[430, 12, 17],⟨areaIndex (4,5,9),true,(391809/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (3,4,9),false,(61041/125000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(494723/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[30],⟨areaIndex (3,4,5),false,(165599/1000000)⟩⟩, .regular ⟨.polynomial 23,[30],⟨areaIndex (1,2,5),true,(227551/500000)⟩⟩,
   .regular ⟨.polynomial 25,[10],⟨areaIndex (2,4,5),false,(556749/1000000)⟩⟩, .regular ⟨.polynomial 25,[9],⟨areaIndex (2,3,4),false,(58507/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[424, 449, 456, 38, 425, 0],⟨areaIndex (2,3,8),false,(553203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, true⟩,[389, 9, 47, 454, 426, 424],⟨areaIndex (1,2,7),false,(226677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, false⟩,[390, 10, 48, 455, 425, 423],⟨areaIndex (1,5,7),false,(201949/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[391, 11, 49, 456, 3, 13],⟨areaIndex (2,4,7),false,(1309/5000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(1309/5000)⟩, ⟨areaIndex (1,5,7),false,(201949/250000)⟩, ⟨areaIndex (1,2,7),false,(226677/500000)⟩,
   ⟨areaIndex (2,3,8),false,(553203/1000000)⟩, ⟨areaIndex (2,3,4),false,(58507/100000)⟩, ⟨areaIndex (2,4,5),false,(556749/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(227551/500000)⟩, ⟨areaIndex (3,4,5),false,(165599/1000000)⟩, ⟨areaIndex (4,5,9),false,(494723/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(61041/125000)⟩, ⟨areaIndex (4,5,9),true,(391809/1000000)⟩, ⟨areaIndex (5,7,9),false,(83719/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[392, 12, 50, 457, 392],⟨areaIndex (2,5,7),false,(7372/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[4, 23, 50, 458, 7, 465, 47],⟨areaIndex (1,5,7),true,(28337/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[7, 443, 31, 455, 453, 440, 27],⟨areaIndex (7,8,9),true,(115363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[12, 441, 30, 29, 40, 39, 468],⟨areaIndex (1,2,7),true,(34427/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[13, 442, 31, 30, 43, 18, 36],⟨areaIndex (2,5,7),true,(334159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[14, 443, 32, 31, 20, 458, 46],⟨areaIndex (2,7,8),true,(83741/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,3,5, true⟩,[15, 444, 33, 32, 456, 401],⟨areaIndex (3,5,7),false,(6857/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,4,5, true⟩,[16, 445, 34, 33, 14, 15],⟨areaIndex (4,5,7),false,(320533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 444, 30, 455, 472, 6],⟨areaIndex (1,5,8),true,(10129/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[2, 445, 31, 456, 47, 34],⟨areaIndex (5,8,9),true,(12469/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 446, 449, 451, 46, 16, 6],⟨areaIndex (1,2,8),true,(105167/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[3, 447, 450, 452, 29, 12],⟨areaIndex (1,5,8),false,(62703/125000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(62703/125000)⟩, ⟨areaIndex (1,2,8),true,(105167/250000)⟩, ⟨areaIndex (5,8,9),true,(12469/62500)⟩,
   ⟨areaIndex (1,5,8),true,(10129/40000)⟩, ⟨areaIndex (4,5,7),false,(320533/1000000)⟩, ⟨areaIndex (3,5,7),false,(6857/15625)⟩,
   ⟨areaIndex (2,7,8),true,(83741/500000)⟩, ⟨areaIndex (2,5,7),true,(334159/1000000)⟩, ⟨areaIndex (1,2,7),true,(34427/125000)⟩,
   ⟨areaIndex (7,8,9),true,(115363/1000000)⟩, ⟨areaIndex (1,5,7),true,(28337/62500)⟩, ⟨areaIndex (2,5,7),false,(7372/15625)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[4, 448, 451, 453, 29, 10],⟨areaIndex (1,7,8),true,(260569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[5, 449, 452, 454, 44, 45, 464],⟨areaIndex (2,8,9),true,(32801/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,5, true⟩,[6, 450, 453, 455, 464, 7],⟨areaIndex (3,5,8),false,(157209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[7, 451, 454, 456, 7],⟨areaIndex (4,5,8),false,(134533/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[452, 13],⟨areaIndex (3,5,9),true,(715213/1000000)⟩⟩, .regular ⟨.polynomial 28,[13, 480, 474],⟨areaIndex (1,2,3),true,(57677/125000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 478, 471],⟨areaIndex (1,2,4),true,(151667/250000)⟩⟩, .regular ⟨.polynomial 59,[479, 6, 458],⟨areaIndex (1,4,7),true,(446569/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[477, 15, 32],⟨areaIndex (2,3,5),true,(769351/1000000)⟩⟩, .regular ⟨.polynomial 42,[478, 15, 43],⟨areaIndex (2,3,8),true,(208337/500000)⟩⟩,
   .regular ⟨.polynomial 33,[463, 45, 12],⟨areaIndex (4,5,9),true,(394871/1000000)⟩⟩, .regular ⟨.polynomial 34,[29, 479, 488, 2, 452],⟨areaIndex (2,5,9),true,(164083/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(164083/1000000)⟩, ⟨areaIndex (4,5,9),true,(394871/1000000)⟩, ⟨areaIndex (2,3,8),true,(208337/500000)⟩,
   ⟨areaIndex (2,3,5),true,(769351/1000000)⟩, ⟨areaIndex (1,4,7),true,(446569/1000000)⟩, ⟨areaIndex (1,2,4),true,(151667/250000)⟩,
   ⟨areaIndex (1,2,3),true,(57677/125000)⟩, ⟨areaIndex (3,5,9),true,(715213/1000000)⟩, ⟨areaIndex (4,5,8),false,(134533/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(157209/1000000)⟩, ⟨areaIndex (2,8,9),true,(32801/250000)⟩, ⟨areaIndex (1,7,8),true,(260569/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 51,[5, 475, 489, 48, 26],⟨areaIndex (2,4,9),true,(79447/500000)⟩⟩, .regular ⟨.polynomial 43,[489, 3, 454, 10, 417],⟨areaIndex (1,3,8),true,(110183/500000)⟩⟩,
   .regular ⟨.polynomial 46,[490, 39, 45, 476, 421],⟨areaIndex (1,3,4),true,(416399/1000000)⟩⟩, .regular ⟨.polynomial 61,[0, 480, 487, 43, 455],⟨areaIndex (3,4,8),true,(322/3125)⟩⟩,
   .regular ⟨.polynomial 4,[7, 464, 23, 475, 21],⟨areaIndex (2,5,8),true,(116927/500000)⟩⟩, .regular ⟨.polynomial 5,[476, 54, 12, 465, 22],⟨areaIndex (5,8,9),true,(199647/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[26, 468, 10, 481, 30],⟨areaIndex (1,7,9),true,(32059/125000)⟩⟩, .regular ⟨.polynomial 52,[488, 56, 482, 43, 30],⟨areaIndex (3,7,9),true,(28043/250000)⟩⟩,
   .regular ⟨.polynomial 6,[44, 470, 0, 474, 43],⟨areaIndex (3,4,7),true,(188487/1000000)⟩⟩, .regular ⟨.polynomial 9,[475, 489, 471, 12, 10, 490, 37],⟨areaIndex (5,7,9),true,(229407/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[472, 13, 485, 484, 9, 46, 429],⟨areaIndex (2,4,7),true,(85481/500000)⟩⟩, .regular ⟨.polynomial 50,[488, 18, 21, 485, 10, 482, 427],⟨areaIndex (4,8,9),true,(2577/25000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(2577/25000)⟩, ⟨areaIndex (2,4,7),true,(85481/500000)⟩, ⟨areaIndex (5,7,9),true,(229407/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(188487/1000000)⟩, ⟨areaIndex (3,7,9),true,(28043/250000)⟩, ⟨areaIndex (1,7,9),true,(32059/125000)⟩,
   ⟨areaIndex (5,8,9),true,(199647/1000000)⟩, ⟨areaIndex (2,5,8),true,(116927/500000)⟩, ⟨areaIndex (3,4,8),true,(322/3125)⟩,
   ⟨areaIndex (1,3,4),true,(416399/1000000)⟩, ⟨areaIndex (1,3,8),true,(110183/500000)⟩, ⟨areaIndex (2,4,9),true,(79447/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 38,[48, 0, 472, 49, 483, 474, 44],⟨areaIndex (3,7,8),true,(10077/62500)⟩⟩, .regular ⟨.polynomial 63,[11, 497, 9],⟨areaIndex (1,3,4),true,(208203/500000)⟩⟩,
   .regular ⟨.polynomial 55,[501, 7, 6],⟨areaIndex (1,3,9),true,(115411/250000)⟩⟩, .regular ⟨.polynomial 56,[499, 27, 23],⟨areaIndex (1,4,5),false,(543157/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[497, 5, 7],⟨areaIndex (2,3,4),true,(452449/1000000)⟩⟩, .regular ⟨.polynomial 17,[494, 12, 482],⟨areaIndex (2,4,5),true,(209927/500000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 10, 480],⟨areaIndex (3,4,9),true,(393659/1000000)⟩⟩, .regular ⟨.polynomial 40,[490, 6, 479],⟨areaIndex (3,5,7),true,(10851/31250)⟩⟩,
   .regular ⟨.polynomial 19,[7, 12, 41],⟨areaIndex (3,8,9),true,(388767/1000000)⟩⟩, .regular ⟨.polynomial 20,[486, 9, 15],⟨areaIndex (4,5,9),true,(395727/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (3,4,9),false,(48441/100000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(243239/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(243239/500000)⟩, ⟨areaIndex (3,4,9),false,(48441/100000)⟩, ⟨areaIndex (4,5,9),true,(395727/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(388767/1000000)⟩, ⟨areaIndex (3,5,7),true,(10851/31250)⟩, ⟨areaIndex (3,4,9),true,(393659/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(209927/500000)⟩, ⟨areaIndex (2,3,4),true,(452449/1000000)⟩, ⟨areaIndex (1,4,5),false,(543157/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(115411/250000)⟩, ⟨areaIndex (1,3,4),true,(208203/500000)⟩, ⟨areaIndex (3,7,8),true,(10077/62500)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 22,[31],⟨areaIndex (3,4,5),false,(41231/250000)⟩⟩, .regular ⟨.polynomial 23,[31],⟨areaIndex (1,2,5),true,(57677/125000)⟩⟩,
   .regular ⟨.polynomial 25,[8],⟨areaIndex (2,3,4),false,(290073/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[479, 504, 511, 40, 480, 0],⟨areaIndex (2,3,8),false,(274543/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[480, 505, 512, 41, 14, 11],⟨areaIndex (3,4,8),true,(6509/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[1, 16, 47, 510, 3, 517, 44],⟨areaIndex (1,5,7),true,(463299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[7, 492, 22, 21, 36, 35, 519],⟨areaIndex (1,2,7),true,(282677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[8, 493, 23, 22, 34, 13, 31],⟨areaIndex (2,5,7),true,(339513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,3,4, true⟩,[9, 494, 24, 23, 9],⟨areaIndex (3,4,7),false,(139619/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,3,5, true⟩,[10, 495, 25, 24, 507, 452],⟨areaIndex (3,5,7),false,(43221/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,3,9, false⟩,[11, 496, 26, 25, 11],⟨areaIndex (3,7,9),false,(202923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,4,5, true⟩,[12, 497, 27, 26, 10, 11],⟨areaIndex (4,5,7),false,(156047/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(156047/500000)⟩, ⟨areaIndex (3,7,9),false,(202923/1000000)⟩, ⟨areaIndex (3,5,7),false,(43221/100000)⟩,
   ⟨areaIndex (3,4,7),false,(139619/500000)⟩, ⟨areaIndex (2,5,7),true,(339513/1000000)⟩, ⟨areaIndex (1,2,7),true,(282677/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(463299/1000000)⟩, ⟨areaIndex (3,4,8),true,(6509/62500)⟩, ⟨areaIndex (2,3,8),false,(274543/500000)⟩,
   ⟨areaIndex (2,3,4),false,(290073/500000)⟩, ⟨areaIndex (1,2,5),true,(57677/125000)⟩, ⟨areaIndex (3,4,5),false,(41231/250000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 496, 23, 507, 524, 6],⟨areaIndex (1,5,8),true,(129623/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,3, true⟩,[456, 27, 29, 17, 453, 517],⟨areaIndex (2,3,7),false,(201527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 498, 501, 503, 43, 12, 7],⟨areaIndex (1,2,8),true,(108121/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[3, 499, 502, 504, 14, 6],⟨areaIndex (3,4,8),false,(32393/200000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(32393/200000)⟩, ⟨areaIndex (1,2,8),true,(108121/250000)⟩, ⟨areaIndex (2,3,7),false,(201527/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(129623/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(18883/62500)⟩, ⟨areaIndex (1,2,3),true,(57677/125000)⟩, ⟨areaIndex (1,2,4),true,(151667/250000)⟩,
   ⟨areaIndex (1,2,7),true,(282677/1000000)⟩, ⟨areaIndex (1,2,8),true,(108121/250000)⟩, ⟨areaIndex (1,3,4),true,(208203/500000)⟩,
   ⟨areaIndex (1,3,9),true,(115411/250000)⟩, ⟨areaIndex (1,4,5),false,(543157/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(129623/500000)⟩, ⟨areaIndex (2,3,4),true,(452449/1000000)⟩, ⟨areaIndex (2,3,4),false,(290073/500000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,7),false,(201527/1000000)⟩, ⟨areaIndex (2,3,8),false,(274543/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(85481/500000)⟩, ⟨areaIndex (2,5,7),true,(339513/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(41231/250000)⟩, ⟨areaIndex (3,4,8),true,(6509/62500)⟩,
   ⟨areaIndex (3,4,8),false,(32393/200000)⟩, ⟨areaIndex (3,4,9),true,(393659/1000000)⟩, ⟨areaIndex (3,5,7),true,(10851/31250)⟩,
   ⟨areaIndex (3,5,9),true,(715213/1000000)⟩, ⟨areaIndex (3,7,9),true,(28043/250000)⟩, ⟨areaIndex (3,7,9),false,(202923/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(388767/1000000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(229407/1000000)⟩]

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
  have hsub : exported.all (state40.contains) = true := by decide +kernel
  intro e he
  exact hb41 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmmppmmStage0
