module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpppmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(614759/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((337299/1000000),(881577/1000000)), ((514471/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((221749/500000),(221343/250000)), ((119863/1000000),(309807/500000)), ((3939/31250),(671019/1000000)), ((351197/1000000),(447639/500000)), ((71/100),(1)), ((119863/1000000),(73989/100000))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(22580977/25000000)⟩, ⟨areaIndex (2,4,9),false,(65367492289/100000000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(659473807/1000000000)⟩, ⟨areaIndex (1,5,9),false,(19450153471/20000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(39898292107/50000000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,1,9),false,(688568396267/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(787139399537/1000000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(337299/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(127608055943/1000000000000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(350667247941/1000000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (22580977/25000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (65367492289/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (659473807/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (19450153471/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (39898292107/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (688568396267/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (787139399537/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (337299/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (127608055943/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (350667247941/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,1,2,7,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,1,7,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 8 1 4 5 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 2 4 5 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 3 2 5 7 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 4 5 7 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 5 2 4 7 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 7 2 3 5 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 3 4 5 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 4 0 1 7 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 4 0 3 7 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 4 1 5 7 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 9 1 3 5 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 3 4 2 5 7 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 4 7 1 2 5 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 4 8 0 1 3 5

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 5 9 0 2 4 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 5 9 1 2 3 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 7 9 2 3 4 5

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,1,7,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,2,3,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,2,7,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,5,8,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,3,4,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,4,5,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,4,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,3,4,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,4,7,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def terms35 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .fan (0,1,3) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,2,3) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (0,2,9) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (0,4,5) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,3,4) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (2,4,5) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (2,4,9) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (3,5,7) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (4,5,7) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (5,7,9) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨2,0,4,7,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨5,0,4,7,8⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 0 8 2 4 5 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 2 5 0 3 4 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 2 5 0 3 7 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 3 7 1 2 5 9

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 4 8 0 2 3 5

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 4 8 2 3 5 9

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (0,4,5,8)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (2,4,5,8)

def clause64 : Clause := [(relation64.index facts true).getD []]

def terms65 : SignedPoly := [((1),[(4,5,7),(5,7,9)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(4,5,9)])]

def clause65 : Clause := [(terms65.index facts).getD []]

theorem clause65_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause65).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms65 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 4) (c := 3) (d := 9) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms65,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms66 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause66 : Clause := [(terms66.index facts).getD []]

theorem clause66_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause66).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms66 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms66,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation67 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨9,0,3,5,7⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 2 4 3 5 7 8

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 2 4 5 7 8 9

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 5 8 2 3 4 9

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 8 9 2 3 4 5

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .affine (3,5,7,8)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (5,7,8,9)

def clause76 : Clause := [(relation76.index facts false).getD []]

def terms77 : SignedPoly := [((1),[(5,7,9),(4,5,7)]), ((-1023/1000),[(5,7,9)]), ((1023/1000),[(4,7,9)])]

def clause77 : Clause := [(terms77.index facts).getD []]

theorem clause77_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause77).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms77 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 9) (c := 3) (d := 4) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms77,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation78 : Relation := .fan (0,1,9) 7

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .fan (2,3,5) 8

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .fan (2,5,9) 8

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨7,0,2,5,9⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .plucker ⟨9,0,3,7,8⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .six 4 8 0 2 5 9

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .six 5 8 2 4 7 9

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .affine (0,1,3,7)

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .affine (0,4,8,9)

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .affine (2,5,7,9)

def clause93 : Clause := [(relation93.index facts true).getD []]

def terms94 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause94 : Clause := [(terms94.index facts).getD []]

theorem clause94_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause94).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms94 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms94,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation95 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause95 : Clause := [(relation95.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   clause35_holds S hbox hs,
   clause36_holds S hbox hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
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
   clause65_holds S hs,
   clause66_holds S hs,
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   clause77_holds S hs,
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   clause94_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 28, 26],⟨areaIndex (5,7,9),false,(17931/25000)⟩⟩, .regular ⟨.polynomial 1,[60, 36, 58, 43, 13],⟨areaIndex (1,2,5),true,(53147/500000)⟩⟩,
   .regular ⟨.polynomial 2,[32, 28, 31, 29, 3],⟨areaIndex (2,5,7),true,(5869/40000)⟩⟩, .regular ⟨.polynomial 3,[36, 26, 34, 28, 6],⟨areaIndex (3,5,9),true,(110983/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 19, 39, 1, 4],⟨areaIndex (1,5,7),true,(4549/31250)⟩⟩, .regular ⟨.polynomial 5,[0, 19, 40, 21, 4],⟨areaIndex (1,5,8),true,(108861/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[36, 2, 33, 31, 8],⟨areaIndex (4,5,9),true,(10563/100000)⟩⟩, .regular ⟨.polynomial 7,[4, 21, 34, 23, 6],⟨areaIndex (2,5,8),true,(109011/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[39, 1, 35, 31, 9],⟨areaIndex (3,5,9),true,(22753/200000)⟩⟩, .regular ⟨.polynomial 9,[2, 65, 44, 57, 45, 56, 14],⟨areaIndex (0,8,9),true,(113787/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[40, 49, 29, 55, 39, 50, 17],⟨areaIndex (2,5,7),true,(15271/100000)⟩⟩, .regular ⟨.polynomial 11,[0, 49, 26, 56, 38, 50, 17],⟨areaIndex (2,7,9),true,(10573/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(10573/100000)⟩, ⟨areaIndex (2,5,7),true,(15271/100000)⟩, ⟨areaIndex (0,8,9),true,(113787/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(22753/200000)⟩, ⟨areaIndex (2,5,8),true,(109011/1000000)⟩, ⟨areaIndex (4,5,9),true,(10563/100000)⟩,
   ⟨areaIndex (1,5,8),true,(108861/1000000)⟩, ⟨areaIndex (1,5,7),true,(4549/31250)⟩, ⟨areaIndex (3,5,9),true,(110983/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(5869/40000)⟩, ⟨areaIndex (1,2,5),true,(53147/500000)⟩, ⟨areaIndex (5,7,9),false,(17931/25000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[31, 50, 27, 53, 5, 51, 18],⟨areaIndex (4,7,9),true,(114739/1000000)⟩⟩, .regular ⟨.polynomial 13,[42, 48, 0, 11, 1, 50, 14],⟨areaIndex (1,5,7),true,(81261/500000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 57, 41, 53, 45, 0, 16],⟨areaIndex (1,7,9),true,(9347/100000)⟩⟩, .regular ⟨.polynomial 15,[34, 46, 30, 49, 8, 47, 17],⟨areaIndex (4,7,9),true,(58841/500000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 70, 62, 60, 71, 45, 17],⟨areaIndex (0,1,7),true,(103067/1000000)⟩⟩, .regular ⟨.polynomial 17,[37, 71, 63, 51, 67, 46, 18],⟨areaIndex (0,3,7),true,(20563/200000)⟩⟩,
   .regular ⟨.polynomial 18,[33, 62, 3, 48, 53, 47, 19],⟨areaIndex (1,5,7),true,(93331/500000)⟩⟩, .regular ⟨.polynomial 19,[41, 61, 0, 50, 58, 46, 25],⟨areaIndex (2,7,9),true,(108919/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 43, 35, 54, 0, 45, 20],⟨areaIndex (3,4,7),true,(113117/1000000)⟩⟩, .regular ⟨.polynomial 21,[19, 5, 56, 50, 63, 40, 21],⟨areaIndex (1,4,7),true,(114031/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[80, 40, 62, 70, 79, 46, 32],⟨areaIndex (1,4,8),true,(112639/1000000)⟩⟩, .regular ⟨.polynomial 23,[77, 37, 71, 50, 75, 16, 31],⟨areaIndex (2,4,8),true,(60773/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(60773/500000)⟩, ⟨areaIndex (1,4,8),true,(112639/1000000)⟩, ⟨areaIndex (1,4,7),true,(114031/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(113117/1000000)⟩, ⟨areaIndex (2,7,9),true,(108919/1000000)⟩, ⟨areaIndex (1,5,7),true,(93331/500000)⟩,
   ⟨areaIndex (0,3,7),true,(20563/200000)⟩, ⟨areaIndex (0,1,7),true,(103067/1000000)⟩, ⟨areaIndex (4,7,9),true,(58841/500000)⟩,
   ⟨areaIndex (1,7,9),true,(9347/100000)⟩, ⟨areaIndex (1,5,7),true,(81261/500000)⟩, ⟨areaIndex (4,7,9),true,(114739/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[69, 39, 63, 51, 67, 15, 28],⟨areaIndex (2,3,7),true,(51963/500000)⟩⟩, .regular ⟨.polynomial 25,[59, 40, 50, 5, 55, 45, 27],⟨areaIndex (4,7,9),true,(24723/200000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 72, 11],⟨areaIndex (0,1,9),true,(289537/1000000)⟩⟩, .regular ⟨.polynomial 27,[80, 9, 2],⟨areaIndex (0,2,3),true,(299741/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[81, 74, 8],⟨areaIndex (0,2,9),true,(294919/1000000)⟩⟩, .regular ⟨.polynomial 29,[76, 19, 43],⟨areaIndex (0,5,9),true,(299787/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[69, 8, 9],⟨areaIndex (1,3,4),true,(80037/250000)⟩⟩, .regular ⟨.polynomial 31,[8, 25, 49],⟨areaIndex (1,4,5),true,(629/2000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 17, 6],⟨areaIndex (1,4,9),true,(82779/250000)⟩⟩, .regular ⟨.polynomial 33,[8, 62, 12],⟨areaIndex (2,3,4),true,(310043/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[63, 14, 8],⟨areaIndex (2,4,9),true,(162767/500000)⟩⟩, .regular ⟨.polynomial 35,[0],⟨areaIndex (2,4,5),false,(337233/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(337233/500000)⟩, ⟨areaIndex (2,4,9),true,(162767/500000)⟩, ⟨areaIndex (2,3,4),true,(310043/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(82779/250000)⟩, ⟨areaIndex (1,4,5),true,(629/2000)⟩, ⟨areaIndex (1,3,4),true,(80037/250000)⟩,
   ⟨areaIndex (0,5,9),true,(299787/1000000)⟩, ⟨areaIndex (0,2,9),true,(294919/1000000)⟩, ⟨areaIndex (0,2,3),true,(299741/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(289537/1000000)⟩, ⟨areaIndex (4,7,9),true,(24723/200000)⟩, ⟨areaIndex (2,3,7),true,(51963/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[29],⟨areaIndex (2,5,9),false,(89437/100000)⟩⟩, .regular ⟨.polynomial 36,[64],⟨areaIndex (4,5,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 37,[87],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 38,[64],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[53, 79, 22, 23, 11, 82, 71],⟨areaIndex (2,7,9),true,(14607/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[53, 26, 87, 24, 92, 10, 64],⟨areaIndex (3,4,7),true,(128377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[53, 1, 88, 95, 90, 18, 59],⟨areaIndex (4,7,8),true,(3873/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,9, false⟩,[52, 61, 90, 91, 16, 10, 78],⟨areaIndex (1,8,9),true,(342999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[53, 62, 91, 92, 16, 10, 77],⟨areaIndex (2,3,8),true,(348231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[54, 63, 92, 93, 16, 10, 72],⟨areaIndex (2,8,9),true,(173211/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[55, 64, 93, 94, 28, 4, 68],⟨areaIndex (3,7,8),true,(31749/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, false⟩,[56, 65, 94, 95, 93, 21, 62],⟨areaIndex (7,8,9),true,(118963/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(118963/1000000)⟩, ⟨areaIndex (3,7,8),true,(31749/250000)⟩, ⟨areaIndex (2,8,9),true,(173211/500000)⟩,
   ⟨areaIndex (2,3,8),true,(348231/1000000)⟩, ⟨areaIndex (1,8,9),true,(342999/1000000)⟩, ⟨areaIndex (4,7,8),true,(3873/40000)⟩,
   ⟨areaIndex (3,4,7),true,(128377/1000000)⟩, ⟨areaIndex (2,7,9),true,(14607/125000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (4,5,9),false,(153/500)⟩, ⟨areaIndex (2,5,9),false,(89437/100000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[56, 62, 38, 95, 107, 46, 90],⟨areaIndex (1,2,8),true,(47359/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[55, 71, 30, 88, 91, 80, 76],⟨areaIndex (2,7,9),true,(149447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[55, 68, 44, 27, 93, 79, 39],⟨areaIndex (2,7,8),true,(100629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, false⟩,[52, 25, 1, 80, 105, 22],⟨areaIndex (0,2,7),true,(12213/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[53, 26, 2, 81, 13, 101, 22],⟨areaIndex (0,5,7),true,(281957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[54, 27, 3, 82, 51, 21, 88],⟨areaIndex (1,5,7),true,(237509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[55, 28, 4, 83, 5, 31, 10],⟨areaIndex (1,7,8),true,(67069/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[56, 29, 5, 84, 85, 82],⟨areaIndex (2,5,7),true,(43963/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[57, 30, 6, 85, 20, 18],⟨areaIndex (4,5,7),false,(116961/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[58, 31, 7, 86, 20, 50],⟨areaIndex (5,7,9),false,(1077/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[21, 73, 8, 2, 117, 115, 31],⟨areaIndex (0,1,7),true,(131643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[22, 74, 9, 3, 25, 84, 82],⟨areaIndex (3,4,7),true,(80353/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(80353/500000)⟩, ⟨areaIndex (0,1,7),true,(131643/1000000)⟩, ⟨areaIndex (5,7,9),false,(1077/2000)⟩,
   ⟨areaIndex (4,5,7),false,(116961/250000)⟩, ⟨areaIndex (2,5,7),true,(43963/250000)⟩, ⟨areaIndex (1,7,8),true,(67069/500000)⟩,
   ⟨areaIndex (1,5,7),true,(237509/1000000)⟩, ⟨areaIndex (0,5,7),true,(281957/1000000)⟩, ⟨areaIndex (0,2,7),true,(12213/100000)⟩,
   ⟨areaIndex (2,7,8),true,(100629/1000000)⟩, ⟨areaIndex (2,7,9),true,(149447/1000000)⟩, ⟨areaIndex (1,2,8),true,(47359/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[23, 74, 14, 52, 26, 85, 83],⟨areaIndex (3,4,8),true,(7223/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 77, 18, 79, 115, 22, 9],⟨areaIndex (0,2,8),true,(8001/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[5, 78, 19, 80, 111, 9],⟨areaIndex (0,5,8),true,(111509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[6, 79, 20, 81, 86, 54, 83],⟨areaIndex (3,8,9),true,(97297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[6, 16, 78, 80, 8, 91],⟨areaIndex (2,5,8),true,(6009/40000)⟩⟩, .regular ⟨.polynomial 39,[10, 81],⟨areaIndex (1,3,5),true,(183497/250000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 82],⟨areaIndex (1,5,9),true,(183497/250000)⟩⟩, .regular ⟨.polynomial 41,[16, 83],⟨areaIndex (2,3,5),true,(700479/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[17, 84],⟨areaIndex (2,5,9),true,(700479/1000000)⟩⟩, .regular ⟨.polynomial 43,[10, 51, 108],⟨areaIndex (0,1,3),true,(163729/500000)⟩⟩,
   .regular ⟨.polynomial 44,[18, 52, 45],⟨areaIndex (0,2,3),true,(328871/1000000)⟩⟩, .regular ⟨.polynomial 45,[19, 117, 21],⟨areaIndex (0,2,9),true,(364577/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(364577/1000000)⟩, ⟨areaIndex (0,2,3),true,(328871/1000000)⟩, ⟨areaIndex (0,1,3),true,(163729/500000)⟩,
   ⟨areaIndex (2,5,9),true,(700479/1000000)⟩, ⟨areaIndex (2,3,5),true,(700479/1000000)⟩, ⟨areaIndex (1,5,9),true,(183497/250000)⟩,
   ⟨areaIndex (1,3,5),true,(183497/250000)⟩, ⟨areaIndex (2,5,8),true,(6009/40000)⟩, ⟨areaIndex (3,8,9),true,(97297/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(111509/1000000)⟩, ⟨areaIndex (0,2,8),true,(8001/40000)⟩, ⟨areaIndex (3,4,8),true,(7223/62500)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[120, 9, 90],⟨areaIndex (0,4,5),true,(297509/1000000)⟩⟩, .regular ⟨.polynomial 47,[48, 102, 13],⟨areaIndex (2,3,4),true,(5588/15625)⟩⟩,
   .regular ⟨.polynomial 48,[50, 9, 92],⟨areaIndex (2,4,5),true,(364771/1000000)⟩⟩, .regular ⟨.polynomial 49,[104, 25, 49],⟨areaIndex (2,4,9),true,(183031/500000)⟩⟩,
   .regular ⟨.polynomial 50,[97, 29, 92],⟨areaIndex (3,5,7),true,(78249/250000)⟩⟩, .regular ⟨.polynomial 51,[95, 34, 93],⟨areaIndex (4,5,7),true,(11313/40000)⟩⟩,
   .regular ⟨.polynomial 52,[94, 92, 30],⟨areaIndex (5,7,9),true,(304963/1000000)⟩⟩, .regular ⟨.polynomial 53,[138, 10, 40, 121, 90],⟨areaIndex (1,2,5),true,(26251/200000)⟩⟩,
   .regular ⟨.polynomial 54,[134, 30, 8, 109, 81],⟨areaIndex (0,2,7),true,(3301/25000)⟩⟩, .regular ⟨.polynomial 2,[6, 31, 110, 12, 82],⟨areaIndex (2,5,7),true,(36611/200000)⟩⟩,
   .regular ⟨.polynomial 55,[136, 107, 9, 8, 46],⟨areaIndex (0,3,4),true,(25763/125000)⟩⟩, .regular ⟨.polynomial 56,[10, 99, 30, 101, 26],⟨areaIndex (0,5,8),true,(28797/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(28797/250000)⟩, ⟨areaIndex (0,3,4),true,(25763/125000)⟩, ⟨areaIndex (2,5,7),true,(36611/200000)⟩,
   ⟨areaIndex (0,2,7),true,(3301/25000)⟩, ⟨areaIndex (1,2,5),true,(26251/200000)⟩, ⟨areaIndex (5,7,9),true,(304963/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(11313/40000)⟩, ⟨areaIndex (3,5,7),true,(78249/250000)⟩, ⟨areaIndex (2,4,9),true,(183031/500000)⟩,
   ⟨areaIndex (2,4,5),true,(364771/1000000)⟩, ⟨areaIndex (2,3,4),true,(5588/15625)⟩, ⟨areaIndex (0,4,5),true,(297509/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 5,[30, 98, 17, 100, 26],⟨areaIndex (1,5,8),true,(167779/1000000)⟩⟩, .regular ⟨.polynomial 6,[10, 76, 16, 110, 45],⟨areaIndex (4,5,9),true,(117577/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 100, 17, 102, 28],⟨areaIndex (2,5,8),true,(38147/250000)⟩⟩, .regular ⟨.polynomial 8,[118, 1, 18, 110, 88],⟨areaIndex (3,5,9),true,(58193/500000)⟩⟩,
   .regular ⟨.polynomial 57,[2, 26, 19, 136, 12, 4, 52],⟨areaIndex (0,8,9),true,(193973/1000000)⟩⟩, .regular ⟨.polynomial 14,[1, 132, 20, 128, 120, 35, 49],⟨areaIndex (1,7,9),true,(108111/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 121, 11, 16, 4, 65, 50],⟨areaIndex (4,7,9),true,(162719/1000000)⟩⟩, .regular ⟨.polynomial 58,[8, 4, 30, 52, 139, 23, 55],⟨areaIndex (0,3,8),true,(9551/50000)⟩⟩,
   .regular ⟨.polynomial 59,[112, 53, 138, 24, 142, 10, 55],⟨areaIndex (0,3,7),true,(30221/250000)⟩⟩, .regular ⟨.polynomial 60,[13, 113, 24, 132, 135, 16, 97],⟨areaIndex (2,3,7),true,(109469/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[14, 3, 27, 123, 136, 16, 57],⟨areaIndex (1,4,7),true,(32403/250000)⟩⟩, .regular ⟨.polynomial 22,[25, 113, 29, 143, 152, 34, 105],⟨areaIndex (1,4,8),true,(124369/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(124369/1000000)⟩, ⟨areaIndex (1,4,7),true,(32403/250000)⟩, ⟨areaIndex (2,3,7),true,(109469/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(30221/250000)⟩, ⟨areaIndex (0,3,8),true,(9551/50000)⟩, ⟨areaIndex (4,7,9),true,(162719/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(108111/1000000)⟩, ⟨areaIndex (0,8,9),true,(193973/1000000)⟩, ⟨areaIndex (3,5,9),true,(58193/500000)⟩,
   ⟨areaIndex (2,5,8),true,(38147/250000)⟩, ⟨areaIndex (4,5,9),true,(117577/1000000)⟩, ⟨areaIndex (1,5,8),true,(167779/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 61,[25, 114, 28, 144, 57, 35, 106],⟨areaIndex (2,4,8),true,(145401/1000000)⟩⟩, .regular ⟨.polynomial 62,[9, 0, 28, 36, 128, 115, 57],⟨areaIndex (4,8,9),true,(117447/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[24, 19, 123, 48, 23, 118, 58],⟨areaIndex (4,7,9),true,(172973/1000000)⟩⟩, .regular ⟨.polynomial 26,[40, 145, 9],⟨areaIndex (0,1,9),true,(166377/500000)⟩⟩,
   .regular ⟨.polynomial 28,[19, 146, 50],⟨areaIndex (0,2,9),true,(374487/1000000)⟩⟩, .regular ⟨.polynomial 63,[149, 17, 119],⟨areaIndex (0,4,5),true,(75297/250000)⟩⟩,
   .regular ⟨.polynomial 29,[18, 13, 116],⟨areaIndex (0,5,9),true,(402161/1000000)⟩⟩, .regular ⟨.polynomial 31,[7, 18, 121],⟨areaIndex (1,4,5),true,(96287/250000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 14, 5],⟨areaIndex (1,4,9),true,(51337/125000)⟩⟩, .regular ⟨.polynomial 33,[11, 134, 45],⟨areaIndex (2,3,4),true,(14527/40000)⟩⟩,
   .regular ⟨.polynomial 64,[9, 19, 124],⟨areaIndex (2,4,5),true,(390989/1000000)⟩⟩, .regular ⟨.polynomial 34,[136, 57, 8],⟨areaIndex (2,4,9),true,(20771/50000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(20771/50000)⟩, ⟨areaIndex (2,4,5),true,(390989/1000000)⟩, ⟨areaIndex (2,3,4),true,(14527/40000)⟩,
   ⟨areaIndex (1,4,9),true,(51337/125000)⟩, ⟨areaIndex (1,4,5),true,(96287/250000)⟩, ⟨areaIndex (0,5,9),true,(402161/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(75297/250000)⟩, ⟨areaIndex (0,2,9),true,(374487/1000000)⟩, ⟨areaIndex (0,1,9),true,(166377/500000)⟩,
   ⟨areaIndex (4,7,9),true,(172973/1000000)⟩, ⟨areaIndex (4,8,9),true,(117447/1000000)⟩, ⟨areaIndex (2,4,8),true,(145401/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 35,[1],⟨areaIndex (2,4,9),false,(609011/1000000)⟩⟩, .regular ⟨.polynomial 35,[1],⟨areaIndex (2,4,5),false,(29229/50000)⟩⟩,
   .regular ⟨.polynomial 36,[24],⟨areaIndex (2,5,9),false,(882423/1000000)⟩⟩, .regular ⟨.polynomial 36,[42],⟨areaIndex (4,5,9),false,(299521/1000000)⟩⟩,
   .support 65 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [34, 54] ⟨areaIndex (4,5,9),true,(133947/1000000)⟩, .regular ⟨.polynomial 37,[11],⟨areaIndex (0,2,5),true,(75297/250000)⟩⟩,
   .regular ⟨.polynomial 66,[7],⟨areaIndex (2,3,4),false,(609011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[126, 65, 161, 34, 23, 70, 51],⟨areaIndex (3,7,8),true,(75553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[127, 66, 162, 35, 164, 19, 18],⟨areaIndex (4,7,8),true,(104673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[127, 138, 33, 25, 163, 137, 38],⟨areaIndex (7,8,9),true,(139003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,9, false⟩,[127, 136, 34, 166, 18, 13, 51],⟨areaIndex (1,8,9),true,(12263/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[128, 137, 35, 167, 38, 148, 37],⟨areaIndex (2,7,8),true,(108473/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(108473/1000000)⟩, ⟨areaIndex (1,8,9),true,(12263/31250)⟩, ⟨areaIndex (7,8,9),true,(139003/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(104673/1000000)⟩, ⟨areaIndex (3,7,8),true,(75553/500000)⟩, ⟨areaIndex (2,3,4),false,(609011/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(75297/250000)⟩, ⟨areaIndex (4,5,9),true,(133947/1000000)⟩, ⟨areaIndex (4,5,9),false,(299521/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(882423/1000000)⟩, ⟨areaIndex (2,4,5),false,(29229/50000)⟩, ⟨areaIndex (2,4,9),false,(609011/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[129, 138, 36, 168, 19, 12, 51],⟨areaIndex (2,8,9),true,(104909/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[129, 135, 32, 37, 180, 41, 163],⟨areaIndex (1,2,8),true,(101431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[128, 45, 68, 161, 164, 153, 53],⟨areaIndex (2,7,9),true,(18757/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, false⟩,[14, 24, 0, 152, 177, 22],⟨areaIndex (0,2,7),true,(35897/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[15, 25, 1, 153, 10, 22, 21],⟨areaIndex (0,5,7),true,(316607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[16, 26, 2, 154, 45, 21, 58],⟨areaIndex (1,5,7),true,(285853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[17, 27, 3, 155, 4, 30, 7],⟨areaIndex (1,7,8),true,(75759/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[18, 28, 4, 156, 20, 58],⟨areaIndex (2,5,7),true,(25413/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[19, 29, 5, 157, 18, 16],⟨areaIndex (4,5,7),false,(198507/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[20, 30, 6, 158, 18, 16],⟨areaIndex (5,7,9),false,(99449/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[19, 51, 7, 2, 189, 187, 30],⟨areaIndex (0,1,7),true,(148237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[20, 52, 8, 3, 25, 156, 154],⟨areaIndex (3,4,7),true,(186371/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(186371/1000000)⟩, ⟨areaIndex (0,1,7),true,(148237/1000000)⟩, ⟨areaIndex (5,7,9),false,(99449/200000)⟩,
   ⟨areaIndex (4,5,7),false,(198507/500000)⟩, ⟨areaIndex (2,5,7),true,(25413/125000)⟩, ⟨areaIndex (1,7,8),true,(75759/500000)⟩,
   ⟨areaIndex (1,5,7),true,(285853/1000000)⟩, ⟨areaIndex (0,5,7),true,(316607/1000000)⟩, ⟨areaIndex (0,2,7),true,(35897/250000)⟩,
   ⟨areaIndex (2,7,9),true,(18757/125000)⟩, ⟨areaIndex (1,2,8),true,(101431/1000000)⟩, ⟨areaIndex (2,8,9),true,(104909/250000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[21, 146, 11, 45, 26, 157, 155],⟨areaIndex (3,4,8),true,(60737/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[22, 147, 12, 46, 65, 45],⟨areaIndex (3,5,8),true,(1879/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 150, 17, 152, 188, 20, 10],⟨areaIndex (0,2,8),true,(233647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[6, 151, 18, 153, 33, 10],⟨areaIndex (0,5,8),true,(144717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[7, 152, 19, 154, 159, 48, 156],⟨areaIndex (3,8,9),true,(19833/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[7, 19, 151, 153, 27, 166, 29],⟨areaIndex (2,4,8),false,(135411/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[8, 20, 152, 154, 10, 69],⟨areaIndex (2,5,8),true,(33807/200000)⟩⟩, .regular ⟨.polynomial 39,[12, 155],⟨areaIndex (1,3,5),true,(93921/125000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 156],⟨areaIndex (1,5,9),true,(93921/125000)⟩⟩, .regular ⟨.polynomial 41,[21, 157],⟨areaIndex (2,3,5),true,(708323/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[22, 158],⟨areaIndex (2,5,9),true,(708323/1000000)⟩⟩, .regular ⟨.polynomial 43,[12, 50, 182],⟨areaIndex (0,1,3),true,(362121/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(362121/1000000)⟩, ⟨areaIndex (2,5,9),true,(708323/1000000)⟩, ⟨areaIndex (2,3,5),true,(708323/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(93921/125000)⟩, ⟨areaIndex (1,3,5),true,(93921/125000)⟩, ⟨areaIndex (2,5,8),true,(33807/200000)⟩,
   ⟨areaIndex (2,4,8),false,(135411/500000)⟩, ⟨areaIndex (3,8,9),true,(19833/200000)⟩, ⟨areaIndex (0,5,8),true,(144717/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(233647/1000000)⟩, ⟨areaIndex (3,5,8),true,(1879/20000)⟩, ⟨areaIndex (3,4,8),true,(60737/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 44,[20, 51, 50],⟨areaIndex (0,2,3),true,(373941/1000000)⟩⟩, .regular ⟨.polynomial 45,[21, 191, 22],⟨areaIndex (0,2,9),true,(96661/250000)⟩⟩,
   .regular ⟨.polynomial 46,[194, 10, 164],⟨areaIndex (0,4,5),true,(330717/1000000)⟩⟩, .regular ⟨.polynomial 47,[53, 176, 15],⟨areaIndex (2,3,4),true,(9721/25000)⟩⟩,
   .regular ⟨.polynomial 48,[51, 9, 166],⟨areaIndex (2,4,5),true,(101859/250000)⟩⟩, .regular ⟨.polynomial 49,[178, 26, 50],⟨areaIndex (2,4,9),true,(416029/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[16, 34, 166],⟨areaIndex (3,5,7),true,(42257/125000)⟩⟩, .regular ⟨.polynomial 51,[169, 34, 167],⟨areaIndex (4,5,7),true,(290673/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[168, 166, 34],⟨areaIndex (5,7,9),true,(325003/1000000)⟩⟩, .regular ⟨.polynomial 53,[212, 10, 39, 195, 164],⟨areaIndex (1,2,5),true,(1691/12500)⟩⟩,
   .regular ⟨.polynomial 54,[208, 31, 8, 183, 45],⟨areaIndex (0,2,7),true,(29089/200000)⟩⟩, .regular ⟨.polynomial 2,[6, 32, 184, 12, 46],⟨areaIndex (2,5,7),true,(104277/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(104277/500000)⟩, ⟨areaIndex (0,2,7),true,(29089/200000)⟩, ⟨areaIndex (1,2,5),true,(1691/12500)⟩,
   ⟨areaIndex (5,7,9),true,(325003/1000000)⟩, ⟨areaIndex (4,5,7),true,(290673/1000000)⟩, ⟨areaIndex (3,5,7),true,(42257/125000)⟩,
   ⟨areaIndex (2,4,9),true,(416029/1000000)⟩, ⟨areaIndex (2,4,5),true,(101859/250000)⟩, ⟨areaIndex (2,3,4),true,(9721/25000)⟩,
   ⟨areaIndex (0,4,5),true,(330717/1000000)⟩, ⟨areaIndex (0,2,9),true,(96661/250000)⟩, ⟨areaIndex (0,2,3),true,(373941/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 3,[14, 179, 187, 181, 41],⟨areaIndex (3,5,9),true,(122367/1000000)⟩⟩, .regular ⟨.polynomial 67,[211, 24, 205, 9, 19],⟨areaIndex (0,3,4),true,(145407/500000)⟩⟩,
   .regular ⟨.polynomial 68,[44, 45, 11, 15, 48],⟨areaIndex (0,5,9),true,(93947/200000)⟩⟩, .regular ⟨.polynomial 68,[167, 49, 45, 46, 16],⟨areaIndex (0,4,5),false,(669423/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[13, 176, 35, 178, 31],⟨areaIndex (0,5,8),true,(75817/500000)⟩⟩, .regular ⟨.polynomial 5,[35, 175, 20, 177, 31],⟨areaIndex (1,5,8),true,(24249/125000)⟩⟩,
   .regular ⟨.polynomial 69,[20, 176, 23, 5, 51],⟨areaIndex (3,5,8),true,(98091/1000000)⟩⟩, .regular ⟨.polynomial 7,[7, 177, 20, 179, 33],⟨areaIndex (2,5,8),true,(171483/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[5, 184, 210, 7, 34],⟨areaIndex (0,3,9),true,(110741/1000000)⟩⟩, .regular ⟨.polynomial 8,[196, 52, 22, 188, 56],⟨areaIndex (3,5,9),true,(6431/50000)⟩⟩,
   .regular ⟨.polynomial 57,[53, 31, 23, 214, 16, 5, 56],⟨areaIndex (0,8,9),true,(34267/125000)⟩⟩, .regular ⟨.polynomial 14,[1, 210, 24, 206, 198, 41, 127],⟨areaIndex (1,7,9),true,(57563/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(57563/500000)⟩, ⟨areaIndex (0,8,9),true,(34267/125000)⟩, ⟨areaIndex (3,5,9),true,(6431/50000)⟩,
   ⟨areaIndex (0,3,9),true,(110741/1000000)⟩, ⟨areaIndex (2,5,8),true,(171483/1000000)⟩, ⟨areaIndex (3,5,8),true,(98091/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(24249/125000)⟩, ⟨areaIndex (0,5,8),true,(75817/500000)⟩, ⟨areaIndex (0,4,5),false,(669423/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(93947/200000)⟩, ⟨areaIndex (0,3,4),true,(145407/500000)⟩, ⟨areaIndex (3,5,9),true,(122367/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 71,[17, 71, 184, 20, 5, 197, 58],⟨areaIndex (3,7,8),true,(40387/250000)⟩⟩, .regular ⟨.polynomial 72,[185, 19, 183, 198, 16, 72, 59],⟨areaIndex (7,8,9),true,(161817/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[12, 6, 37, 56, 218, 28, 60],⟨areaIndex (0,3,8),true,(13029/50000)⟩⟩, .regular ⟨.polynomial 59,[191, 57, 217, 29, 6, 15, 60],⟨areaIndex (0,3,7),true,(66283/500000)⟩⟩,
   .regular ⟨.polynomial 60,[18, 192, 29, 211, 214, 21, 176],⟨areaIndex (2,3,7),true,(113/1000)⟩⟩, .regular ⟨.polynomial 22,[29, 191, 33, 221, 230, 40, 183],⟨areaIndex (1,4,8),true,(32623/250000)⟩⟩,
   .regular ⟨.polynomial 61,[29, 192, 32, 222, 60, 41, 184],⟨areaIndex (2,4,8),true,(77963/500000)⟩⟩, .regular ⟨.polynomial 73,[27, 189, 198, 11, 206, 193, 66],⟨areaIndex (3,5,8),true,(49883/500000)⟩⟩,
   .regular ⟨.polynomial 25,[28, 23, 201, 53, 27, 196, 136],⟨areaIndex (4,7,9),true,(98247/500000)⟩⟩, .regular ⟨.polynomial 74,[29, 191, 202, 56, 28, 40, 137],⟨areaIndex (4,8,9),true,(127443/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[47, 224, 10],⟨areaIndex (0,1,9),true,(356363/1000000)⟩⟩, .regular ⟨.polynomial 27,[24, 7, 6],⟨areaIndex (0,2,3),true,(391011/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(391011/1000000)⟩, ⟨areaIndex (0,1,9),true,(356363/1000000)⟩, ⟨areaIndex (4,8,9),true,(127443/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(98247/500000)⟩, ⟨areaIndex (3,5,8),true,(49883/500000)⟩, ⟨areaIndex (2,4,8),true,(77963/500000)⟩,
   ⟨areaIndex (1,4,8),true,(32623/250000)⟩, ⟨areaIndex (2,3,7),true,(113/1000)⟩, ⟨areaIndex (0,3,7),true,(66283/500000)⟩,
   ⟨areaIndex (0,3,8),true,(13029/50000)⟩, ⟨areaIndex (7,8,9),true,(161817/1000000)⟩, ⟨areaIndex (3,7,8),true,(40387/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 28,[25, 226, 57],⟨areaIndex (0,2,9),true,(388501/1000000)⟩⟩, .regular ⟨.polynomial 63,[229, 20, 199],⟨areaIndex (0,4,5),true,(168817/500000)⟩⟩,
   .regular ⟨.polynomial 29,[21, 15, 196],⟨areaIndex (0,5,9),true,(51877/100000)⟩⟩, .regular ⟨.polynomial 31,[9, 21, 201],⟨areaIndex (1,4,5),true,(104371/250000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 213, 52],⟨areaIndex (2,3,4),true,(392371/1000000)⟩⟩, .regular ⟨.polynomial 64,[10, 21, 203],⟨areaIndex (2,4,5),true,(420409/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[215, 63, 9],⟨areaIndex (2,4,9),true,(8791/20000)⟩⟩, .regular ⟨.polynomial 75,[11, 18, 203],⟨areaIndex (3,5,7),true,(177157/500000)⟩⟩,
   .regular ⟨.polynomial 76,[204, 202, 18],⟨areaIndex (5,7,9),true,(347817/1000000)⟩⟩, .regular ⟨.polynomial 35,[3],⟨areaIndex (2,4,9),false,(579591/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[3],⟨areaIndex (2,4,5),false,(11209/20000)⟩⟩, .regular ⟨.polynomial 36,[78],⟨areaIndex (2,5,9),false,(866053/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(866053/1000000)⟩, ⟨areaIndex (2,4,5),false,(11209/20000)⟩, ⟨areaIndex (2,4,9),false,(579591/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(347817/1000000)⟩, ⟨areaIndex (3,5,7),true,(177157/500000)⟩, ⟨areaIndex (2,4,9),true,(8791/20000)⟩,
   ⟨areaIndex (2,4,5),true,(420409/1000000)⟩, ⟨areaIndex (2,3,4),true,(392371/1000000)⟩, ⟨areaIndex (1,4,5),true,(104371/250000)⟩,
   ⟨areaIndex (0,5,9),true,(51877/100000)⟩, ⟨areaIndex (0,4,5),true,(168817/500000)⟩, ⟨areaIndex (0,2,9),true,(388501/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 36,[49],⟨areaIndex (4,5,9),false,(291677/1000000)⟩⟩, .support 77 ⟨areaIndex (5,7,9), areaIndex (4,5,7), areaIndex (4,7,9), (1023/1000)⟩ [4, 64] ⟨areaIndex (4,7,9),true,(212833/1000000)⟩,
   .support 65 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [42, 64] ⟨areaIndex (4,5,9),true,(74693/500000)⟩, .regular ⟨.polynomial 37,[13],⟨areaIndex (0,2,5),true,(168817/500000)⟩⟩,
   .regular ⟨.polynomial 66,[10],⟨areaIndex (2,3,4),false,(579591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[208, 74, 243, 42, 245, 22, 19],⟨areaIndex (4,7,8),true,(2173/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[208, 22, 37, 27, 244, 218, 9],⟨areaIndex (7,8,9),true,(168443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[39, 217, 38, 247, 19, 14, 57],⟨areaIndex (2,3,8),true,(435401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[40, 218, 39, 248, 19, 13, 57],⟨areaIndex (2,8,9),true,(88899/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[41, 219, 40, 249, 29, 69, 13],⟨areaIndex (3,7,8),true,(4389/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[208, 14, 76, 241, 244, 233, 59],⟨areaIndex (2,7,9),true,(150793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[13, 9, 0, 232, 7, 21, 20],⟨areaIndex (0,5,7),true,(183349/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(183349/500000)⟩, ⟨areaIndex (2,7,9),true,(150793/1000000)⟩, ⟨areaIndex (3,7,8),true,(4389/25000)⟩,
   ⟨areaIndex (2,8,9),true,(88899/200000)⟩, ⟨areaIndex (2,3,8),true,(435401/1000000)⟩, ⟨areaIndex (7,8,9),true,(168443/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(2173/20000)⟩, ⟨areaIndex (2,3,4),false,(579591/1000000)⟩, ⟨areaIndex (0,2,5),true,(168817/500000)⟩,
   ⟨areaIndex (4,5,9),true,(74693/500000)⟩, ⟨areaIndex (4,7,9),true,(212833/1000000)⟩, ⟨areaIndex (4,5,9),false,(291677/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[14, 10, 1, 233, 50, 20, 63],⟨areaIndex (1,5,7),true,(307557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[15, 11, 2, 234, 19, 62],⟨areaIndex (2,5,7),true,(111517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[16, 12, 3, 235, 15, 13],⟨areaIndex (4,5,7),false,(371511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[17, 13, 4, 236, 17],⟨areaIndex (4,7,9),false,(167899/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[18, 14, 5, 237, 16, 13],⟨areaIndex (5,7,9),false,(4629/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[17, 20, 6, 3, 268, 266, 30],⟨areaIndex (0,1,7),true,(160823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,2, false⟩,[18, 21, 7, 4, 14, 29],⟨areaIndex (0,2,7),true,(158837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[19, 22, 8, 5, 19],⟨areaIndex (2,5,7),false,(367443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[20, 23, 9, 6, 27, 237, 235],⟨areaIndex (3,4,7),true,(21323/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[21, 227, 12, 49, 28, 238, 236],⟨areaIndex (3,4,8),true,(125147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[22, 228, 13, 50, 72, 48],⟨areaIndex (3,5,8),true,(101529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[8, 231, 17, 233, 238, 49, 235],⟨areaIndex (3,8,9),true,(103417/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(103417/1000000)⟩, ⟨areaIndex (3,5,8),true,(101529/1000000)⟩, ⟨areaIndex (3,4,8),true,(125147/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(21323/100000)⟩, ⟨areaIndex (2,5,7),false,(367443/1000000)⟩, ⟨areaIndex (0,2,7),true,(158837/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(160823/1000000)⟩, ⟨areaIndex (5,7,9),false,(4629/10000)⟩, ⟨areaIndex (4,7,9),false,(167899/500000)⟩,
   ⟨areaIndex (4,5,7),false,(371511/1000000)⟩, ⟨areaIndex (2,5,7),true,(111517/500000)⟩, ⟨areaIndex (1,5,7),true,(307557/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,4,9, false⟩,[9, 232, 18, 234, 23, 8],⟨areaIndex (4,8,9),false,(47767/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,0,2, false⟩,[8, 18, 231, 233, 21, 6, 36],⟨areaIndex (0,2,8),true,(270039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,0,9, true⟩,[9, 19, 232, 234, 226, 264],⟨areaIndex (0,8,9),false,(507801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[10, 20, 233, 235, 28, 248, 32],⟨areaIndex (2,4,8),false,(11413/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[11, 21, 234, 236, 14, 77],⟨areaIndex (2,5,8),true,(46779/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,7,9, true⟩,[12, 22, 235, 237, 12],⟨areaIndex (7,8,9),false,(2769/10000)⟩⟩,
   .regular ⟨.polynomial 78,[12, 268, 54],⟨areaIndex (0,1,9),true,(368949/1000000)⟩⟩, .regular ⟨.polynomial 45,[12, 269, 20],⟨areaIndex (0,2,9),true,(40263/100000)⟩⟩,
   .regular ⟨.polynomial 47,[51, 253, 11],⟨areaIndex (2,3,4),true,(41923/100000)⟩⟩, .regular ⟨.polynomial 79,[25, 4, 10],⟨areaIndex (2,3,5),true,(362023/500000)⟩⟩,
   .regular ⟨.polynomial 48,[51, 5, 244],⟨areaIndex (2,4,5),true,(218021/500000)⟩⟩, .regular ⟨.polynomial 49,[256, 24, 33],⟨areaIndex (2,4,9),true,(228313/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(228313/500000)⟩, ⟨areaIndex (2,4,5),true,(218021/500000)⟩, ⟨areaIndex (2,3,5),true,(362023/500000)⟩,
   ⟨areaIndex (2,3,4),true,(41923/100000)⟩, ⟨areaIndex (0,2,9),true,(40263/100000)⟩, ⟨areaIndex (0,1,9),true,(368949/1000000)⟩,
   ⟨areaIndex (7,8,9),false,(2769/10000)⟩, ⟨areaIndex (2,5,8),true,(46779/250000)⟩, ⟨areaIndex (2,4,8),false,(11413/50000)⟩,
   ⟨areaIndex (0,8,9),false,(507801/1000000)⟩, ⟨areaIndex (0,2,8),true,(270039/1000000)⟩, ⟨areaIndex (4,8,9),false,(47767/200000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 80,[7, 27, 242],⟨areaIndex (2,5,9),true,(724611/1000000)⟩⟩, .regular ⟨.polynomial 50,[14, 27, 245],⟨areaIndex (3,5,7),true,(370089/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[248, 32, 246],⟨areaIndex (4,5,7),true,(5893/20000)⟩⟩, .regular ⟨.polynomial 52,[247, 245, 32],⟨areaIndex (5,7,9),true,(354443/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[291, 3, 36, 274, 243],⟨areaIndex (1,2,5),true,(71173/500000)⟩⟩, .regular ⟨.polynomial 81,[37, 5, 9, 6, 41],⟨areaIndex (0,2,4),true,(190367/500000)⟩⟩,
   .regular ⟨.polynomial 82,[1, 263, 277, 7, 22],⟨areaIndex (1,2,4),true,(14639/100000)⟩⟩, .regular ⟨.polynomial 2,[8, 32, 264, 6, 45],⟨areaIndex (2,5,7),true,(45943/200000)⟩⟩,
   .regular ⟨.polynomial 3,[10, 259, 267, 261, 39],⟨areaIndex (3,5,9),true,(131101/1000000)⟩⟩, .regular ⟨.polynomial 68,[245, 46, 41, 42, 8],⟨areaIndex (0,4,5),false,(122227/200000)⟩⟩,
   .regular ⟨.polynomial 69,[12, 252, 17, 1, 46],⟨areaIndex (3,5,8),true,(4243/40000)⟩⟩, .regular ⟨.polynomial 7,[3, 253, 10, 255, 30],⟨areaIndex (2,5,8),true,(191731/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(191731/1000000)⟩, ⟨areaIndex (3,5,8),true,(4243/40000)⟩, ⟨areaIndex (0,4,5),false,(122227/200000)⟩,
   ⟨areaIndex (3,5,9),true,(131101/1000000)⟩, ⟨areaIndex (2,5,7),true,(45943/200000)⟩, ⟨areaIndex (1,2,4),true,(14639/100000)⟩,
   ⟨areaIndex (0,2,4),true,(190367/500000)⟩, ⟨areaIndex (1,2,5),true,(71173/500000)⟩, ⟨areaIndex (5,7,9),true,(354443/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(5893/20000)⟩, ⟨areaIndex (3,5,7),true,(370089/1000000)⟩, ⟨areaIndex (2,5,9),true,(724611/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 83,[36, 37, 286, 4, 31],⟨areaIndex (0,2,7),true,(33121/200000)⟩⟩, .regular ⟨.polynomial 84,[270, 9, 38, 10, 33],⟨areaIndex (2,5,7),true,(115239/500000)⟩⟩,
   .regular ⟨.polynomial 85,[24, 28, 290, 42, 22],⟨areaIndex (0,3,8),true,(40681/125000)⟩⟩, .regular ⟨.polynomial 86,[25, 261, 291, 3, 23],⟨areaIndex (0,5,8),true,(188139/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[26, 66, 292, 43, 24],⟨areaIndex (0,8,9),true,(331869/1000000)⟩⟩, .regular ⟨.polynomial 88,[291, 29, 0, 265, 23],⟨areaIndex (0,3,9),true,(29239/200000)⟩⟩,
   .regular ⟨.polynomial 8,[277, 51, 17, 269, 56],⟨areaIndex (3,5,9),true,(140239/1000000)⟩⟩, .regular ⟨.polynomial 14,[0, 290, 18, 286, 278, 42, 207],⟨areaIndex (1,7,9),true,(120213/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[0, 14, 294, 13, 25, 277, 58],⟨areaIndex (0,1,7),true,(80829/500000)⟩⟩, .regular ⟨.polynomial 71,[19, 74, 265, 24, 10, 278, 58],⟨areaIndex (3,7,8),true,(47533/250000)⟩⟩,
   .regular ⟨.polynomial 72,[266, 22, 264, 279, 18, 75, 59],⟨areaIndex (7,8,9),true,(37963/200000)⟩⟩, .regular ⟨.polynomial 59,[271, 55, 297, 25, 5, 9, 59],⟨areaIndex (0,3,7),true,(152913/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(152913/1000000)⟩, ⟨areaIndex (7,8,9),true,(37963/200000)⟩, ⟨areaIndex (3,7,8),true,(47533/250000)⟩,
   ⟨areaIndex (0,1,7),true,(80829/500000)⟩, ⟨areaIndex (1,7,9),true,(120213/1000000)⟩, ⟨areaIndex (3,5,9),true,(140239/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(29239/200000)⟩, ⟨areaIndex (0,8,9),true,(331869/1000000)⟩, ⟨areaIndex (0,5,8),true,(188139/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(40681/125000)⟩, ⟨areaIndex (2,5,7),true,(115239/500000)⟩, ⟨areaIndex (0,2,7),true,(33121/200000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 60,[19, 272, 23, 291, 294, 22, 256],⟨areaIndex (2,3,7),true,(118297/1000000)⟩⟩, .regular ⟨.polynomial 89,[57, 75, 24, 301, 29, 271, 261],⟨areaIndex (2,4,8),true,(167999/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[29, 268, 277, 14, 285, 272, 64],⟨areaIndex (3,5,8),true,(28239/250000)⟩⟩, .regular ⟨.polynomial 90,[284, 269, 52, 273, 27, 271, 47],⟨areaIndex (2,5,8),true,(96991/500000)⟩⟩,
   .regular ⟨.polynomial 25,[31, 24, 281, 53, 29, 276, 216],⟨areaIndex (4,7,9),true,(28/125)⟩⟩, .regular ⟨.polynomial 91,[8, 5, 296],⟨areaIndex (0,1,3),true,(407571/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[17, 304, 55],⟨areaIndex (0,2,9),true,(204699/500000)⟩⟩, .regular ⟨.polynomial 63,[307, 15, 277],⟨areaIndex (0,4,5),true,(374139/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[308, 41, 43],⟨areaIndex (0,4,9),false,(163409/250000)⟩⟩, .regular ⟨.polynomial 33,[8, 290, 48],⟨areaIndex (2,3,4),true,(424527/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[8, 6, 280],⟨areaIndex (2,4,5),true,(454981/1000000)⟩⟩, .regular ⟨.polynomial 34,[292, 60, 6],⟨areaIndex (2,4,9),true,(467793/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(467793/1000000)⟩, ⟨areaIndex (2,4,5),true,(454981/1000000)⟩, ⟨areaIndex (2,3,4),true,(424527/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(163409/250000)⟩, ⟨areaIndex (0,4,5),true,(374139/1000000)⟩, ⟨areaIndex (0,2,9),true,(204699/500000)⟩,
   ⟨areaIndex (0,1,3),true,(407571/1000000)⟩, ⟨areaIndex (4,7,9),true,(28/125)⟩, ⟨areaIndex (2,5,8),true,(96991/500000)⟩,
   ⟨areaIndex (3,5,8),true,(28239/250000)⟩, ⟨areaIndex (2,4,8),true,(167999/1000000)⟩, ⟨areaIndex (2,3,7),true,(118297/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 93,[22, 61, 32],⟨areaIndex (2,5,9),true,(367857/500000)⟩⟩, .regular ⟨.polynomial 75,[10, 15, 281],⟨areaIndex (3,5,7),true,(49511/125000)⟩⟩,
   .regular ⟨.polynomial 76,[282, 280, 15],⟨areaIndex (5,7,9),true,(75163/200000)⟩⟩, .regular ⟨.polynomial 94,[9],⟨areaIndex (0,3,4),false,(592429/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[5],⟨areaIndex (2,4,9),false,(545019/1000000)⟩⟩, .regular ⟨.polynomial 35,[5],⟨areaIndex (2,4,5),false,(532207/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[75],⟨areaIndex (2,5,9),false,(425307/500000)⟩⟩, .support 77 ⟨areaIndex (5,7,9), areaIndex (4,5,7), areaIndex (4,7,9), (1023/1000)⟩ [4, 64] ⟨areaIndex (4,7,9),true,(119667/500000)⟩,
   .support 65 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [41, 63] ⟨areaIndex (4,5,9),true,(161323/1000000)⟩, .regular ⟨.polynomial 37,[13],⟨areaIndex (0,2,5),true,(374139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[284, 19, 30, 31, 320, 294, 7],⟨areaIndex (7,8,9),true,(24697/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[37, 293, 31, 323, 16, 11, 10],⟨areaIndex (2,8,9),true,(59629/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(59629/125000)⟩, ⟨areaIndex (7,8,9),true,(24697/125000)⟩, ⟨areaIndex (0,2,5),true,(374139/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(161323/1000000)⟩, ⟨areaIndex (4,7,9),true,(119667/500000)⟩, ⟨areaIndex (2,5,9),false,(425307/500000)⟩,
   ⟨areaIndex (2,4,5),false,(532207/1000000)⟩, ⟨areaIndex (2,4,9),false,(545019/1000000)⟩, ⟨areaIndex (0,3,4),false,(592429/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(75163/200000)⟩, ⟨areaIndex (3,5,7),true,(49511/125000)⟩, ⟨areaIndex (2,5,9),true,(367857/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[282, 10, 71, 315, 318, 307, 11],⟨areaIndex (2,7,9),true,(30673/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[8, 5, 0, 306, 14, 12],⟨areaIndex (2,5,7),true,(3962/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[9, 6, 1, 307, 7, 5],⟨areaIndex (5,7,9),false,(105179/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,2, false⟩,[8, 12, 2, 1, 5, 20],⟨areaIndex (0,2,7),true,(94749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[9, 13, 3, 2, 18, 305, 303],⟨areaIndex (3,4,7),true,(239473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[10, 295, 5, 25, 19, 306, 304],⟨areaIndex (3,4,8),true,(64623/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[3, 7, 296, 298, 12, 311, 18],⟨areaIndex (2,4,8),false,(172953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[4, 8, 297, 299, 5, 18],⟨areaIndex (2,5,8),true,(109341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,4,5, false⟩,[5, 9, 298, 300, 53, 11],⟨areaIndex (4,5,8),true,(100793/1000000)⟩⟩, .regular ⟨.polynomial 45,[5, 331, 8],⟨areaIndex (0,2,9),true,(435863/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[33, 315, 5],⟨areaIndex (2,3,4),true,(45077/100000)⟩⟩, .regular ⟨.polynomial 48,[33, 3, 2],⟨areaIndex (2,4,5),true,(243737/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(243737/500000)⟩, ⟨areaIndex (2,3,4),true,(45077/100000)⟩, ⟨areaIndex (0,2,9),true,(435863/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(100793/1000000)⟩, ⟨areaIndex (2,5,8),true,(109341/500000)⟩, ⟨areaIndex (2,4,8),false,(172953/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(64623/500000)⟩, ⟨areaIndex (3,4,7),true,(239473/1000000)⟩, ⟨areaIndex (0,2,7),true,(94749/500000)⟩,
   ⟨areaIndex (5,7,9),false,(105179/250000)⟩, ⟨areaIndex (2,5,7),true,(3962/15625)⟩, ⟨areaIndex (2,7,9),true,(30673/200000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 49,[317, 11, 16],⟨areaIndex (2,4,9),true,(485699/1000000)⟩⟩, .regular ⟨.polynomial 81,[15, 0, 3, 1, 18],⟨areaIndex (0,2,4),true,(463419/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[0, 8, 338, 3, 7],⟨areaIndex (0,3,4),true,(117739/200000)⟩⟩, .regular ⟨.polynomial 67,[23, 8, 1, 9, 339],⟨areaIndex (2,3,4),false,(228857/500000)⟩⟩,
   .regular ⟨.polynomial 95,[2, 315, 1, 3, 0],⟨areaIndex (0,4,9),true,(718847/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(718847/1000000)⟩, ⟨areaIndex (2,3,4),false,(228857/500000)⟩, ⟨areaIndex (0,3,4),true,(117739/200000)⟩,
   ⟨areaIndex (0,2,4),true,(463419/1000000)⟩, ⟨areaIndex (2,4,9),true,(485699/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 32)
    (index := areaIndex (0,4,9)) (low := (718847/1000000))
    (high := (163409/250000)) hb25
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppmpppStage0
