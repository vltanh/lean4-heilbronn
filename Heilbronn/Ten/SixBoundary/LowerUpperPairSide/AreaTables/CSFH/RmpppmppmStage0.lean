module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpppmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppmppmStage0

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
   Bracket.fact (0,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,5,9),false,(22580977/25000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(659473807/1000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(39898292107/50000000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(872391944057/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(688568396267/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(787139399537/1000000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(337299/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(127608055943/1000000000000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(350667247941/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (22580977/25000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (872391944057/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (337299/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (127608055943/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (350667247941/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .six 0 7 2 3 5 9

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .six 0 8 1 3 4 5

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .six 1 3 2 4 5 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .six 2 4 0 1 3 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 2 4 1 3 5 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 3 5 0 2 4 8

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 3 5 1 2 4 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 4 8 0 1 3 5

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 7 9 0 1 3 5

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,1,3,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,1,7,9)

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (0,3,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,3,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,4,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,5,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def terms16 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (0,1,3) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,2,9) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,4,5) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,4,5) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,3,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,4,5) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,4,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (2,5,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (2,8,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (3,5,9) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨2,0,5,7,9⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨5,0,4,7,8⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 0 8 2 3 4 5

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 1 3 0 5 7 9

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 1 7 2 3 5 9

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 2 3 4 5 7 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 2 4 3 5 8 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 3 5 2 4 8 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 4 7 1 2 3 5

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 5 9 2 3 4 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 7 9 0 1 4 5

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,2,3,7)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,2,7,9)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (0,4,5,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (2,3,4,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (2,4,5,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (2,4,7,9)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (3,5,8,9)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (4,5,8,9)

def clause59 : Clause := [(relation59.index facts false).getD []]

def terms60 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation61 : Relation := .fan (0,2,3) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (1,3,8) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (4,5,7) 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨7,0,2,5,9⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 4 8 0 2 3 5

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .fan (1,5,9) 7

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .fan (4,5,9) 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 5 9 1 2 4 7

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (1,3,5,7)

def clause76 : Clause := [(relation76.index facts true).getD []]

def terms77 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause77 : Clause := [(terms77.index facts).getD []]

theorem clause77_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause77).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms77 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms77,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms78 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause78 : Clause := [(terms78.index facts).getD []]

theorem clause78_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause78).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms78 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms78,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation79 : Relation := .fan (1,3,5) 7

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .fan (2,3,5) 7

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .fan (2,3,8) 7

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 0 7 2 4 5 9

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .six 1 5 2 3 4 7

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .six 2 3 0 5 7 9

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .six 2 7 0 3 4 5

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .six 2 7 0 3 4 8

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .six 2 7 3 4 5 8

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .six 3 7 0 2 4 5

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .six 4 7 0 2 5 9

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .six 5 8 0 2 4 7

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .affine (2,3,5,7)

def clause96 : Clause := [(relation96.index facts true).getD []]

def terms97 : SignedPoly := [((-1),[(0,4,7),(0,1,4)]), ((1023/1000),[(0,4,7)]), ((-1023/1000),[(1,4,7)])]

def clause97 : Clause := [(terms97.index facts).getD []]

theorem clause97_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause97).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms97 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms97,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   clause16_holds S hbox hs,
   clause17_holds S hbox hs,
   clause18_holds S hbox hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   clause60_holds S hs,
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   clause77_holds S hbox hs,
   clause78_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   clause97_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[36, 13, 34, 20, 0],⟨areaIndex (1,5,8),true,(111151/1000000)⟩⟩, .regular ⟨.polynomial 1,[32, 45, 20, 54, 31, 47, 2],⟨areaIndex (0,3,7),true,(54879/500000)⟩⟩,
   .regular ⟨.polynomial 2,[39, 47, 27, 57, 38, 49, 6],⟨areaIndex (0,3,8),true,(22491/200000)⟩⟩, .regular ⟨.polynomial 3,[32, 38, 20, 46, 31, 39, 9],⟨areaIndex (2,5,7),true,(15271/100000)⟩⟩,
   .regular ⟨.polynomial 4,[61, 32, 39, 58, 2, 46, 7],⟨areaIndex (0,1,7),true,(52137/500000)⟩⟩, .regular ⟨.polynomial 5,[41, 33, 26, 47, 40, 34, 8],⟨areaIndex (1,5,7),true,(9239/50000)⟩⟩,
   .regular ⟨.polynomial 6,[60, 26, 53, 37, 58, 31, 14],⟨areaIndex (2,4,8),true,(30053/250000)⟩⟩, .regular ⟨.polynomial 7,[49, 28, 35, 43, 47, 32, 9],⟨areaIndex (1,4,7),true,(10269/100000)⟩⟩,
   .regular ⟨.polynomial 8,[65, 24, 44, 55, 64, 31, 16],⟨areaIndex (1,4,8),true,(112639/1000000)⟩⟩, .regular ⟨.polynomial 9,[45, 53, 58, 42, 65, 27, 21],⟨areaIndex (5,7,9),true,(125947/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 8, 45],⟨areaIndex (0,1,3),true,(38379/125000)⟩⟩, .regular ⟨.polynomial 11,[6, 55, 44],⟨areaIndex (0,1,9),true,(145137/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(145137/500000)⟩, ⟨areaIndex (0,1,3),true,(38379/125000)⟩, ⟨areaIndex (5,7,9),true,(125947/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(112639/1000000)⟩, ⟨areaIndex (1,4,7),true,(10269/100000)⟩, ⟨areaIndex (2,4,8),true,(30053/250000)⟩,
   ⟨areaIndex (1,5,7),true,(9239/50000)⟩, ⟨areaIndex (0,1,7),true,(52137/500000)⟩, ⟨areaIndex (2,5,7),true,(15271/100000)⟩,
   ⟨areaIndex (0,3,8),true,(22491/200000)⟩, ⟨areaIndex (0,3,7),true,(54879/500000)⟩, ⟨areaIndex (1,5,8),true,(111151/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[9, 57, 32],⟨areaIndex (0,3,5),true,(59691/200000)⟩⟩, .regular ⟨.polynomial 13,[48, 5, 37],⟨areaIndex (1,3,4),true,(28869/100000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 13, 30],⟨areaIndex (1,4,5),true,(31679/100000)⟩⟩, .regular ⟨.polynomial 15,[11, 41, 5],⟨areaIndex (2,5,9),true,(371657/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[43],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 17,[32],⟨areaIndex (2,5,9),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (4,5,9),false,(628343/1000000)⟩⟩, .regular ⟨.polynomial 18,[44],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[68],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 20,[46],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 20,[53],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[35, 58, 21, 18, 74, 61, 53],⟨areaIndex (2,7,9),true,(4599/40000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(4599/40000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(628343/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,5,9),true,(371657/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(31679/100000)⟩, ⟨areaIndex (1,3,4),true,(28869/100000)⟩, ⟨areaIndex (0,3,5),true,(59691/200000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[35, 57, 68, 19, 74, 10, 46],⟨areaIndex (3,4,7),true,(15513/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[36, 58, 69, 20, 70, 24, 38],⟨areaIndex (5,7,8),true,(95451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,2,5, false⟩,[35, 2, 70, 79, 5, 8],⟨areaIndex (2,5,7),false,(57339/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[36, 3, 71, 80, 14, 58, 46],⟨areaIndex (3,5,7),true,(67567/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[37, 4, 72, 81, 76, 57, 43],⟨areaIndex (4,5,7),true,(71703/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[38, 5, 73, 82, 76, 22, 43],⟨areaIndex (4,7,8),true,(48323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[38, 50, 75, 27, 74, 48, 20],⟨areaIndex (7,8,9),true,(97209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[38, 47, 76, 78, 20, 17, 67],⟨areaIndex (1,3,8),true,(84867/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[39, 48, 77, 79, 30, 7, 4],⟨areaIndex (3,7,8),true,(69407/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[38, 5, 27, 68, 76, 64],⟨areaIndex (2,3,7),true,(96913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[39, 6, 28, 69, 72, 64, 18],⟨areaIndex (2,7,9),true,(29793/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[39, 51, 34, 26, 75, 63, 31],⟨areaIndex (2,7,8),true,(100629/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(100629/1000000)⟩, ⟨areaIndex (2,7,9),true,(29793/250000)⟩, ⟨areaIndex (2,3,7),true,(96913/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(69407/500000)⟩, ⟨areaIndex (1,3,8),true,(84867/250000)⟩, ⟨areaIndex (7,8,9),true,(97209/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(48323/500000)⟩, ⟨areaIndex (4,5,7),true,(71703/250000)⟩, ⟨areaIndex (3,5,7),true,(67567/200000)⟩,
   ⟨areaIndex (2,5,7),false,(57339/125000)⟩, ⟨areaIndex (5,7,8),true,(95451/1000000)⟩, ⟨areaIndex (3,4,7),true,(15513/125000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[39, 11, 64, 2, 15, 23, 84],⟨areaIndex (0,5,7),true,(281743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[40, 12, 65, 3, 78, 73, 22],⟨areaIndex (1,5,7),true,(210641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[41, 13, 66, 4, 77, 6, 29],⟨areaIndex (1,7,8),true,(130643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[42, 14, 67, 5, 17, 64],⟨areaIndex (3,5,7),false,(632139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[43, 15, 68, 6, 23, 17],⟨areaIndex (4,5,7),false,(278261/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[44, 16, 69, 7, 23, 60, 56],⟨areaIndex (5,7,9),false,(6766/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[24, 32, 7, 38, 100, 98, 30],⟨areaIndex (0,1,7),true,(134783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,2, false⟩,[25, 33, 8, 39, 22, 94],⟨areaIndex (0,2,7),true,(13151/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[26, 34, 9, 40, 76, 69, 66],⟨areaIndex (3,4,7),true,(125491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,9, true⟩,[27, 35, 10, 41, 72, 60],⟨areaIndex (4,7,9),true,(94851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 20, 13, 66, 82, 8],⟨areaIndex (1,5,8),true,(135781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[7, 21, 14, 67, 78, 43],⟨areaIndex (2,5,8),true,(63629/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(63629/500000)⟩, ⟨areaIndex (1,5,8),true,(135781/1000000)⟩, ⟨areaIndex (4,7,9),true,(94851/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(125491/1000000)⟩, ⟨areaIndex (0,2,7),true,(13151/125000)⟩, ⟨areaIndex (0,1,7),true,(134783/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(6766/15625)⟩, ⟨areaIndex (4,5,7),false,(278261/500000)⟩, ⟨areaIndex (3,5,7),false,(632139/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(130643/1000000)⟩, ⟨areaIndex (1,5,7),true,(210641/1000000)⟩, ⟨areaIndex (0,5,7),true,(281743/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[7, 22, 18, 64, 96, 11],⟨areaIndex (0,5,8),true,(47467/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[8, 23, 19, 65, 71, 68, 67],⟨areaIndex (3,8,9),true,(1253/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[31, 63, 64, 66, 104, 29, 101],⟨areaIndex (0,2,8),true,(289607/1000000)⟩⟩, .regular ⟨.polynomial 21,[12, 25],⟨areaIndex (1,3,5),true,(45809/62500)⟩⟩,
   .regular ⟨.polynomial 22,[16, 26],⟨areaIndex (2,3,5),true,(70293/100000)⟩⟩, .regular ⟨.polynomial 23,[10, 51, 88],⟨areaIndex (0,1,3),true,(337541/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 98, 19],⟨areaIndex (0,2,9),true,(15869/50000)⟩⟩, .regular ⟨.polynomial 25,[102, 6, 71],⟨areaIndex (0,4,5),true,(140467/500000)⟩⟩,
   .regular ⟨.polynomial 26,[47, 9, 72],⟨areaIndex (1,4,5),true,(17071/50000)⟩⟩, .regular ⟨.polynomial 27,[23, 85, 12],⟨areaIndex (2,3,4),true,(78851/250000)⟩⟩,
   .regular ⟨.polynomial 28,[51, 10, 74],⟨areaIndex (2,4,5),true,(34047/100000)⟩⟩, .regular ⟨.polynomial 29,[87, 24, 13],⟨areaIndex (2,4,9),true,(307023/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(307023/1000000)⟩, ⟨areaIndex (2,4,5),true,(34047/100000)⟩, ⟨areaIndex (2,3,4),true,(78851/250000)⟩,
   ⟨areaIndex (1,4,5),true,(17071/50000)⟩, ⟨areaIndex (0,4,5),true,(140467/500000)⟩, ⟨areaIndex (0,2,9),true,(15869/50000)⟩,
   ⟨areaIndex (0,1,3),true,(337541/1000000)⟩, ⟨areaIndex (2,3,5),true,(70293/100000)⟩, ⟨areaIndex (1,3,5),true,(45809/62500)⟩,
   ⟨areaIndex (0,2,8),true,(289607/1000000)⟩, ⟨areaIndex (3,8,9),true,(1253/10000)⟩, ⟨areaIndex (0,5,8),true,(47467/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 30,[56, 25, 50],⟨areaIndex (2,5,9),true,(397829/1000000)⟩⟩, .regular ⟨.polynomial 31,[25, 26, 30],⟨areaIndex (2,8,9),true,(31701/100000)⟩⟩,
   .regular ⟨.polynomial 32,[82, 12, 75],⟨areaIndex (3,5,9),true,(3113/10000)⟩⟩, .regular ⟨.polynomial 33,[121, 10, 42, 106, 73],⟨areaIndex (1,2,5),true,(104677/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[43, 29, 9, 60, 46],⟨areaIndex (0,2,7),true,(113337/1000000)⟩⟩, .regular ⟨.polynomial 35,[1, 95, 103, 12, 47],⟨areaIndex (1,2,3),true,(104171/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 38, 101, 13, 71],⟨areaIndex (2,3,7),true,(101563/1000000)⟩⟩, .regular ⟨.polynomial 37,[1, 4, 15, 97, 45],⟨areaIndex (1,3,9),true,(55453/500000)⟩⟩,
   .regular ⟨.polynomial 38,[47, 83, 12, 7, 51],⟨areaIndex (0,5,9),true,(131487/500000)⟩⟩, .regular ⟨.polynomial 39,[13, 43, 32, 85, 28],⟨areaIndex (0,5,8),true,(19053/200000)⟩⟩,
   .regular ⟨.polynomial 40,[18, 44, 32, 90, 30],⟨areaIndex (1,5,8),true,(141661/1000000)⟩⟩, .regular ⟨.polynomial 41,[18, 84, 10, 91, 51],⟨areaIndex (2,5,8),true,(65027/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(65027/500000)⟩, ⟨areaIndex (1,5,8),true,(141661/1000000)⟩, ⟨areaIndex (0,5,8),true,(19053/200000)⟩,
   ⟨areaIndex (0,5,9),true,(131487/500000)⟩, ⟨areaIndex (1,3,9),true,(55453/500000)⟩, ⟨areaIndex (2,3,7),true,(101563/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(104171/1000000)⟩, ⟨areaIndex (0,2,7),true,(113337/1000000)⟩, ⟨areaIndex (1,2,5),true,(104677/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(3113/10000)⟩, ⟨areaIndex (2,8,9),true,(31701/100000)⟩, ⟨areaIndex (2,5,9),true,(397829/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 42,[5, 43, 100, 44, 45],⟨areaIndex (3,4,7),true,(26399/200000)⟩⟩, .regular ⟨.polynomial 1,[20, 117, 10, 8, 103, 36, 55],⟨areaIndex (0,3,7),true,(35189/200000)⟩⟩,
   .regular ⟨.polynomial 43,[16, 4, 99, 23, 21, 121, 57],⟨areaIndex (0,3,8),true,(84849/500000)⟩⟩, .regular ⟨.polynomial 44,[38, 7, 119, 23, 6, 110, 87],⟨areaIndex (5,7,9),true,(157363/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[17, 111, 47, 10, 104, 24, 82],⟨areaIndex (2,5,7),true,(10159/62500)⟩⟩, .regular ⟨.polynomial 45,[14, 117, 16, 112, 107, 39, 55],⟨areaIndex (1,7,9),true,(94309/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[49, 108, 2, 20, 93, 11, 56],⟨areaIndex (4,7,9),true,(28843/250000)⟩⟩, .regular ⟨.polynomial 47,[99, 19, 92, 21, 16, 72, 62],⟨areaIndex (3,8,9),true,(33047/250000)⟩⟩,
   .regular ⟨.polynomial 6,[134, 100, 127, 27, 29, 105, 88],⟨areaIndex (2,4,8),true,(14193/100000)⟩⟩, .regular ⟨.polynomial 48,[0, 18, 19, 106, 21, 101, 59],⟨areaIndex (4,8,9),true,(56349/500000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 53, 30, 110, 18, 9, 60],⟨areaIndex (1,4,7),true,(123327/1000000)⟩⟩, .regular ⟨.polynomial 8,[29, 99, 31, 130, 139, 106, 91],⟨areaIndex (1,4,8),true,(6147/50000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(6147/50000)⟩, ⟨areaIndex (1,4,7),true,(123327/1000000)⟩, ⟨areaIndex (4,8,9),true,(56349/500000)⟩,
   ⟨areaIndex (2,4,8),true,(14193/100000)⟩, ⟨areaIndex (3,8,9),true,(33047/250000)⟩, ⟨areaIndex (4,7,9),true,(28843/250000)⟩,
   ⟨areaIndex (1,7,9),true,(94309/1000000)⟩, ⟨areaIndex (2,5,7),true,(10159/62500)⟩, ⟨areaIndex (5,7,9),true,(157363/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(84849/500000)⟩, ⟨areaIndex (0,3,7),true,(35189/200000)⟩, ⟨areaIndex (3,4,7),true,(26399/200000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 50,[26, 8, 112, 21, 17, 99, 66],⟨areaIndex (3,4,7),true,(148293/1000000)⟩⟩, .regular ⟨.polynomial 51,[28, 129, 29, 7, 141, 6, 43],⟨areaIndex (0,1,4),true,(159289/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[43, 12, 121],⟨areaIndex (0,1,3),true,(25233/62500)⟩⟩, .regular ⟨.polynomial 52,[22, 13, 20],⟨areaIndex (0,2,3),true,(78169/200000)⟩⟩,
   .regular ⟨.polynomial 53,[23, 132, 53],⟨areaIndex (0,2,9),true,(325509/1000000)⟩⟩, .regular ⟨.polynomial 12,[14, 19, 109],⟨areaIndex (0,3,5),true,(357963/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[137, 20, 106],⟨areaIndex (0,4,5),true,(56253/200000)⟩⟩, .regular ⟨.polynomial 13,[126, 8, 6],⟨areaIndex (1,3,4),true,(18231/50000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 21, 108],⟨areaIndex (1,4,5),true,(357601/1000000)⟩⟩, .regular ⟨.polynomial 55,[26, 121, 8],⟨areaIndex (2,3,4),true,(42857/125000)⟩⟩,
   .regular ⟨.polynomial 56,[13, 22, 110],⟨areaIndex (2,4,5),true,(45623/125000)⟩⟩, .regular ⟨.polynomial 57,[123, 60, 16],⟨areaIndex (2,4,9),true,(40943/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(40943/125000)⟩, ⟨areaIndex (2,4,5),true,(45623/125000)⟩, ⟨areaIndex (2,3,4),true,(42857/125000)⟩,
   ⟨areaIndex (1,4,5),true,(357601/1000000)⟩, ⟨areaIndex (1,3,4),true,(18231/50000)⟩, ⟨areaIndex (0,4,5),true,(56253/200000)⟩,
   ⟨areaIndex (0,3,5),true,(357963/1000000)⟩, ⟨areaIndex (0,2,9),true,(325509/1000000)⟩, ⟨areaIndex (0,2,3),true,(78169/200000)⟩,
   ⟨areaIndex (0,1,3),true,(25233/62500)⟩, ⟨areaIndex (0,1,4),true,(159289/1000000)⟩, ⟨areaIndex (3,4,7),true,(148293/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 15,[19, 61, 20],⟨areaIndex (2,5,9),true,(439079/1000000)⟩⟩, .regular ⟨.polynomial 58,[117, 17, 110],⟨areaIndex (3,5,9),true,(79547/250000)⟩⟩,
   .regular ⟨.polynomial 59,[114, 16, 111],⟨areaIndex (4,5,9),true,(149349/500000)⟩⟩, .regular ⟨.polynomial 17,[0],⟨areaIndex (2,5,9),false,(350651/500000)⟩⟩,
   .regular ⟨.polynomial 17,[3],⟨areaIndex (4,5,9),false,(560921/1000000)⟩⟩, .regular ⟨.polynomial 19,[10],⟨areaIndex (0,2,5),true,(56253/200000)⟩⟩,
   .regular ⟨.polynomial 20,[49],⟨areaIndex (3,4,5),false,(29707/100000)⟩⟩, .regular ⟨.polynomial 60,[9],⟨areaIndex (2,4,5),false,(82143/125000)⟩⟩,
   .regular ⟨.polynomial 60,[9],⟨areaIndex (2,3,4),false,(79377/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[116, 27, 149, 62, 15, 53, 7],⟨areaIndex (3,5,7),true,(379653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[117, 28, 150, 63, 36, 35, 119],⟨areaIndex (5,7,8),true,(49941/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[117, 40, 33, 42, 154, 26, 130],⟨areaIndex (4,7,8),true,(25717/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(25717/250000)⟩, ⟨areaIndex (5,7,8),true,(49941/500000)⟩, ⟨areaIndex (3,5,7),true,(379653/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(79377/125000)⟩, ⟨areaIndex (2,4,5),false,(82143/125000)⟩, ⟨areaIndex (3,4,5),false,(29707/100000)⟩,
   ⟨areaIndex (0,2,5),true,(56253/200000)⟩, ⟨areaIndex (4,5,9),false,(560921/1000000)⟩, ⟨areaIndex (2,5,9),false,(350651/500000)⟩,
   ⟨areaIndex (4,5,9),true,(149349/500000)⟩, ⟨areaIndex (3,5,9),true,(79547/250000)⟩, ⟨areaIndex (2,5,9),true,(439079/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[116, 128, 38, 33, 166, 42, 44],⟨areaIndex (1,2,8),true,(4823/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[116, 125, 39, 156, 22, 17, 57],⟨areaIndex (1,3,8),true,(206727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[117, 126, 40, 157, 22, 16, 57],⟨areaIndex (2,3,8),true,(195883/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[118, 127, 41, 158, 46, 139, 34],⟨areaIndex (2,7,8),true,(103773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[119, 128, 42, 159, 23, 16, 15],⟨areaIndex (2,8,9),true,(339371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[120, 129, 43, 160, 39, 28, 7],⟨areaIndex (3,7,8),true,(89669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[119, 8, 76, 149, 48, 61],⟨areaIndex (2,3,7),true,(52981/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[120, 9, 77, 150, 153, 145, 18],⟨areaIndex (2,7,9),true,(1961/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[121, 10, 78, 151, 24, 141],⟨areaIndex (3,4,7),true,(74269/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[12, 0, 145, 2, 175, 30, 31],⟨areaIndex (0,1,7),true,(2337/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[13, 1, 146, 3, 16, 28, 27],⟨areaIndex (0,5,7),true,(292497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[14, 2, 147, 4, 55, 67, 26],⟨areaIndex (1,5,7),true,(59723/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(59723/250000)⟩, ⟨areaIndex (0,5,7),true,(292497/1000000)⟩, ⟨areaIndex (0,1,7),true,(2337/15625)⟩,
   ⟨areaIndex (3,4,7),true,(74269/500000)⟩, ⟨areaIndex (2,7,9),true,(1961/15625)⟩, ⟨areaIndex (2,3,7),true,(52981/500000)⟩,
   ⟨areaIndex (3,7,8),true,(89669/500000)⟩, ⟨areaIndex (2,8,9),true,(339371/1000000)⟩, ⟨areaIndex (2,7,8),true,(103773/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(195883/500000)⟩, ⟨areaIndex (1,3,8),true,(206727/500000)⟩, ⟨areaIndex (1,2,8),true,(4823/50000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[15, 3, 148, 5, 11, 10, 36],⟨areaIndex (1,7,8),true,(147303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[16, 4, 149, 6, 68, 26],⟨areaIndex (2,5,7),true,(163849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[17, 5, 150, 7, 100, 147],⟨areaIndex (3,5,7),false,(607303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[18, 6, 151, 8, 19, 20],⟨areaIndex (4,5,7),false,(123689/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[19, 7, 152, 9, 24, 26, 25],⟨areaIndex (5,7,9),false,(38513/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[103, 19, 3, 10, 31, 150],⟨areaIndex (3,4,7),true,(154377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[104, 146, 54, 15, 156, 28],⟨areaIndex (3,8,9),true,(36743/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,2, false⟩,[27, 51, 11, 5, 25, 38],⟨areaIndex (0,2,7),true,(25277/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[28, 52, 12, 6, 28],⟨areaIndex (2,5,7),false,(83687/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,9, true⟩,[29, 53, 13, 7, 33, 30],⟨areaIndex (4,7,9),true,(126951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[7, 23, 16, 150, 78, 10],⟨areaIndex (1,5,8),true,(19641/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[8, 24, 17, 151, 78, 9],⟨areaIndex (2,5,8),true,(1407/10000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(1407/10000)⟩, ⟨areaIndex (1,5,8),true,(19641/125000)⟩, ⟨areaIndex (4,7,9),true,(126951/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(83687/200000)⟩, ⟨areaIndex (0,2,7),true,(25277/200000)⟩, ⟨areaIndex (3,8,9),true,(36743/250000)⟩,
   ⟨areaIndex (3,4,7),true,(154377/1000000)⟩, ⟨areaIndex (5,7,9),false,(38513/100000)⟩, ⟨areaIndex (4,5,7),false,(123689/250000)⟩,
   ⟨areaIndex (3,5,7),false,(607303/1000000)⟩, ⟨areaIndex (2,5,7),true,(163849/1000000)⟩, ⟨areaIndex (1,7,8),true,(147303/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[8, 25, 24, 148, 41, 13],⟨areaIndex (0,5,8),true,(111763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[32, 146, 51, 149, 187, 31, 44],⟨areaIndex (0,2,8),true,(300107/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 27],⟨areaIndex (1,3,5),true,(150807/200000)⟩⟩, .regular ⟨.polynomial 22,[23, 28],⟨areaIndex (2,3,5),true,(142101/200000)⟩⟩,
   .regular ⟨.polynomial 23,[18, 62, 171],⟨areaIndex (0,1,3),true,(418513/1000000)⟩⟩, .regular ⟨.polynomial 61,[9, 63, 22],⟨areaIndex (0,2,3),true,(102073/250000)⟩⟩,
   .regular ⟨.polynomial 25,[185, 5, 154],⟨areaIndex (0,4,5),true,(297763/1000000)⟩⟩, .regular ⟨.polynomial 62,[174, 18, 25],⟨areaIndex (1,3,8),true,(419641/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[56, 9, 156],⟨areaIndex (1,4,5),true,(93267/250000)⟩⟩, .regular ⟨.polynomial 27,[26, 169, 15],⟨areaIndex (2,3,4),true,(353339/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[61, 10, 158],⟨areaIndex (2,4,5),true,(37563/100000)⟩⟩, .regular ⟨.polynomial 29,[171, 27, 13],⟨areaIndex (2,4,9),true,(69091/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(69091/200000)⟩, ⟨areaIndex (2,4,5),true,(37563/100000)⟩, ⟨areaIndex (2,3,4),true,(353339/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(93267/250000)⟩, ⟨areaIndex (1,3,8),true,(419641/1000000)⟩, ⟨areaIndex (0,4,5),true,(297763/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(102073/250000)⟩, ⟨areaIndex (0,1,3),true,(418513/1000000)⟩, ⟨areaIndex (2,3,5),true,(142101/200000)⟩,
   ⟨areaIndex (1,3,5),true,(150807/200000)⟩, ⟨areaIndex (0,2,8),true,(300107/1000000)⟩, ⟨areaIndex (0,5,8),true,(111763/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 30,[22, 28, 68],⟨areaIndex (2,5,9),true,(111679/250000)⟩⟩, .regular ⟨.polynomial 32,[165, 18, 158],⟨areaIndex (3,5,9),true,(83243/250000)⟩⟩,
   .regular ⟨.polynomial 63,[162, 38, 39],⟨areaIndex (4,5,7),true,(1183/4000)⟩⟩, .regular ⟨.polynomial 33,[205, 11, 45, 81, 157],⟨areaIndex (1,2,5),true,(109327/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[0, 178, 186, 12, 48],⟨areaIndex (1,2,3),true,(54359/500000)⟩⟩, .regular ⟨.polynomial 64,[13, 177, 34, 6, 44],⟨areaIndex (2,5,7),true,(33347/200000)⟩⟩,
   .regular ⟨.polynomial 36,[1, 44, 185, 14, 155],⟨areaIndex (2,3,7),true,(108417/1000000)⟩⟩, .regular ⟨.polynomial 37,[2, 5, 16, 181, 129],⟨areaIndex (1,3,9),true,(117227/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[50, 53, 13, 7, 48],⟨areaIndex (0,5,9),true,(16513/50000)⟩⟩, .regular ⟨.polynomial 39,[14, 46, 34, 169, 29],⟨areaIndex (0,5,8),true,(115093/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[19, 47, 34, 174, 31],⟨areaIndex (1,5,8),true,(160597/1000000)⟩⟩, .regular ⟨.polynomial 65,[19, 48, 5, 175, 32],⟨areaIndex (2,5,8),true,(35597/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(35597/250000)⟩, ⟨areaIndex (1,5,8),true,(160597/1000000)⟩, ⟨areaIndex (0,5,8),true,(115093/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(16513/50000)⟩, ⟨areaIndex (1,3,9),true,(117227/1000000)⟩, ⟨areaIndex (2,3,7),true,(108417/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(33347/200000)⟩, ⟨areaIndex (1,2,3),true,(54359/500000)⟩, ⟨areaIndex (1,2,5),true,(109327/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(1183/4000)⟩, ⟨areaIndex (3,5,9),true,(83243/250000)⟩, ⟨areaIndex (2,5,9),true,(111679/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 66,[37, 40, 200, 6, 31],⟨areaIndex (0,2,7),true,(135579/1000000)⟩⟩, .regular ⟨.polynomial 42,[6, 10, 185, 51, 28],⟨areaIndex (3,4,7),true,(161009/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[22, 202, 12, 1, 188, 39, 58],⟨areaIndex (0,3,7),true,(9869/50000)⟩⟩, .regular ⟨.polynomial 43,[17, 5, 184, 25, 23, 206, 55],⟨areaIndex (0,3,8),true,(204907/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[41, 8, 204, 25, 7, 195, 172],⟨areaIndex (5,7,9),true,(171669/1000000)⟩⟩, .regular ⟨.polynomial 3,[18, 196, 14, 12, 189, 26, 167],⟨areaIndex (2,5,7),true,(10747/62500)⟩⟩,
   .regular ⟨.polynomial 45,[16, 202, 17, 197, 192, 42, 140],⟨areaIndex (1,7,9),true,(2611/25000)⟩⟩, .regular ⟨.polynomial 46,[16, 193, 2, 21, 64, 12, 141],⟨areaIndex (4,7,9),true,(66453/500000)⟩⟩,
   .regular ⟨.polynomial 47,[184, 20, 177, 22, 18, 83, 60],⟨areaIndex (3,8,9),true,(170809/1000000)⟩⟩, .regular ⟨.polynomial 6,[219, 185, 212, 29, 31, 190, 173],⟨areaIndex (2,4,8),true,(899/6250)⟩⟩,
   .regular ⟨.polynomial 48,[0, 20, 53, 191, 22, 186, 144],⟨areaIndex (4,8,9),true,(7689/62500)⟩⟩, .regular ⟨.polynomial 49,[18, 20, 32, 195, 19, 9, 145],⟨areaIndex (1,4,7),true,(132173/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(132173/1000000)⟩, ⟨areaIndex (4,8,9),true,(7689/62500)⟩, ⟨areaIndex (2,4,8),true,(899/6250)⟩,
   ⟨areaIndex (3,8,9),true,(170809/1000000)⟩, ⟨areaIndex (4,7,9),true,(66453/500000)⟩, ⟨areaIndex (1,7,9),true,(2611/25000)⟩,
   ⟨areaIndex (2,5,7),true,(10747/62500)⟩, ⟨areaIndex (5,7,9),true,(171669/1000000)⟩, ⟨areaIndex (0,3,8),true,(204907/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(9869/50000)⟩, ⟨areaIndex (3,4,7),true,(161009/1000000)⟩, ⟨areaIndex (0,2,7),true,(135579/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 8,[31, 184, 33, 215, 224, 191, 176],⟨areaIndex (1,4,8),true,(33431/250000)⟩⟩, .regular ⟨.polynomial 67,[31, 185, 33, 216, 67, 192, 177],⟨areaIndex (2,4,8),true,(73969/500000)⟩⟩,
   .regular ⟨.polynomial 50,[28, 9, 198, 24, 19, 71, 70],⟨areaIndex (3,4,7),true,(22103/125000)⟩⟩, .regular ⟨.polynomial 51,[30, 215, 32, 8, 227, 7, 46],⟨areaIndex (0,1,4),true,(12683/62500)⟩⟩,
   .regular ⟨.polynomial 10,[54, 13, 207],⟨areaIndex (0,1,3),true,(109987/250000)⟩⟩, .regular ⟨.polynomial 52,[16, 14, 22],⟨areaIndex (0,2,3),true,(13793/31250)⟩⟩,
   .regular ⟨.polynomial 53,[17, 218, 58],⟨areaIndex (0,2,9),true,(354083/1000000)⟩⟩, .regular ⟨.polynomial 12,[15, 21, 195],⟨areaIndex (0,3,5),true,(413/1000)⟩⟩,
   .regular ⟨.polynomial 54,[223, 22, 192],⟨areaIndex (0,4,5),true,(301093/1000000)⟩⟩, .regular ⟨.polynomial 13,[212, 9, 6],⟨areaIndex (1,3,4),true,(401997/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 23, 194],⟨areaIndex (1,4,5),true,(387321/1000000)⟩⟩, .regular ⟨.polynomial 55,[28, 207, 8],⟨areaIndex (2,3,4),true,(378241/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(378241/1000000)⟩, ⟨areaIndex (1,4,5),true,(387321/1000000)⟩, ⟨areaIndex (1,3,4),true,(401997/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(301093/1000000)⟩, ⟨areaIndex (0,3,5),true,(413/1000)⟩, ⟨areaIndex (0,2,9),true,(354083/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(13793/31250)⟩, ⟨areaIndex (0,1,3),true,(109987/250000)⟩, ⟨areaIndex (0,1,4),true,(12683/62500)⟩,
   ⟨areaIndex (3,4,7),true,(22103/125000)⟩, ⟨areaIndex (2,4,8),true,(73969/500000)⟩, ⟨areaIndex (1,4,8),true,(33431/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 56,[10, 24, 196],⟨areaIndex (2,4,5),true,(191663/500000)⟩⟩, .regular ⟨.polynomial 57,[209, 65, 17],⟨areaIndex (2,4,9),true,(35141/100000)⟩⟩,
   .regular ⟨.polynomial 15,[20, 66, 21],⟨areaIndex (2,5,9),true,(3753/8000)⟩⟩, .regular ⟨.polynomial 58,[203, 18, 196],⟨areaIndex (3,5,9),true,(356809/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[200, 17, 197],⟨areaIndex (4,5,9),true,(9657/31250)⟩⟩, .regular ⟨.polynomial 17,[0],⟨areaIndex (2,5,9),false,(21593/31250)⟩⟩,
   .regular ⟨.polynomial 19,[9],⟨areaIndex (0,2,5),true,(301093/1000000)⟩⟩, .regular ⟨.polynomial 20,[51],⟨areaIndex (3,4,5),false,(57899/200000)⟩⟩,
   .regular ⟨.polynomial 60,[8],⟨areaIndex (2,4,5),false,(621759/1000000)⟩⟩, .regular ⟨.polynomial 60,[8],⟨areaIndex (2,3,4),false,(308337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[201, 27, 234, 72, 14, 55, 6],⟨areaIndex (3,5,7),true,(209491/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[202, 28, 235, 73, 31, 51, 26],⟨areaIndex (3,7,8),true,(52397/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(52397/250000)⟩, ⟨areaIndex (3,5,7),true,(209491/500000)⟩, ⟨areaIndex (2,3,4),false,(308337/500000)⟩,
   ⟨areaIndex (2,4,5),false,(621759/1000000)⟩, ⟨areaIndex (3,4,5),false,(57899/200000)⟩, ⟨areaIndex (0,2,5),true,(301093/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(21593/31250)⟩, ⟨areaIndex (4,5,9),true,(9657/31250)⟩, ⟨areaIndex (3,5,9),true,(356809/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(3753/8000)⟩, ⟨areaIndex (2,4,9),true,(35141/100000)⟩, ⟨areaIndex (2,4,5),true,(191663/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[203, 29, 236, 74, 15, 13, 7],⟨areaIndex (4,5,7),true,(314461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[204, 30, 237, 75, 39, 38, 206],⟨areaIndex (5,7,8),true,(2637/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[203, 78, 238, 37, 241, 24, 27],⟨areaIndex (4,7,8),true,(106227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[203, 215, 41, 35, 253, 46, 47],⟨areaIndex (1,2,8),true,(12357/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[203, 212, 42, 243, 23, 18, 61],⟨areaIndex (1,3,8),true,(22437/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[204, 213, 43, 244, 23, 17, 61],⟨areaIndex (2,3,8),true,(425633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[205, 214, 44, 245, 41, 226, 36],⟨areaIndex (2,7,8),true,(53783/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[206, 215, 45, 246, 24, 17, 16],⟨areaIndex (2,8,9),true,(365839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[205, 9, 80, 235, 205],⟨areaIndex (1,5,7),false,(478189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[206, 10, 81, 236, 52, 65],⟨areaIndex (2,3,7),true,(3523/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[207, 11, 82, 237, 240, 232, 19],⟨areaIndex (2,7,9),true,(64163/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[208, 12, 83, 238, 25, 228],⟨areaIndex (3,4,7),true,(44709/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(44709/250000)⟩, ⟨areaIndex (2,7,9),true,(64163/500000)⟩, ⟨areaIndex (2,3,7),true,(3523/31250)⟩,
   ⟨areaIndex (1,5,7),false,(478189/1000000)⟩, ⟨areaIndex (2,8,9),true,(365839/1000000)⟩, ⟨areaIndex (2,7,8),true,(53783/500000)⟩,
   ⟨areaIndex (2,3,8),true,(425633/1000000)⟩, ⟨areaIndex (1,3,8),true,(22437/50000)⟩, ⟨areaIndex (1,2,8),true,(12357/125000)⟩,
   ⟨areaIndex (4,7,8),true,(106227/1000000)⟩, ⟨areaIndex (5,7,8),true,(2637/25000)⟩, ⟨areaIndex (4,5,7),true,(314461/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[14, 0, 232, 2, 262, 31, 32],⟨areaIndex (0,1,7),true,(165419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[15, 1, 233, 3, 18, 29, 28],⟨areaIndex (0,5,7),true,(317969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[16, 2, 234, 4, 58, 71, 27],⟨areaIndex (1,5,7),true,(2059/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[17, 3, 235, 5, 11, 10, 38],⟨areaIndex (1,7,8),true,(31599/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[18, 4, 236, 6, 72, 27],⟨areaIndex (2,5,7),true,(177227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[19, 5, 237, 7, 19],⟨areaIndex (3,4,7),false,(205469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[20, 6, 238, 8, 188, 235],⟨areaIndex (3,5,7),false,(146851/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[21, 7, 239, 9, 22, 23],⟨areaIndex (4,5,7),false,(91597/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[22, 8, 240, 10, 26, 28, 27],⟨areaIndex (5,7,9),false,(87537/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, true⟩,[191, 22, 4, 11, 64, 218],⟨areaIndex (1,3,7),false,(289069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[192, 23, 5, 12, 192],⟨areaIndex (2,5,7),false,(187641/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[193, 24, 6, 13, 35, 240],⟨areaIndex (3,4,7),true,(37257/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(37257/200000)⟩, ⟨areaIndex (2,5,7),false,(187641/500000)⟩, ⟨areaIndex (1,3,7),false,(289069/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(87537/250000)⟩, ⟨areaIndex (4,5,7),false,(91597/200000)⟩, ⟨areaIndex (3,5,7),false,(146851/250000)⟩,
   ⟨areaIndex (3,4,7),false,(205469/500000)⟩, ⟨areaIndex (2,5,7),true,(177227/1000000)⟩, ⟨areaIndex (1,7,8),true,(31599/200000)⟩,
   ⟨areaIndex (1,5,7),true,(2059/8000)⟩, ⟨areaIndex (0,5,7),true,(317969/1000000)⟩, ⟨areaIndex (0,1,7),true,(165419/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[194, 236, 60, 18, 246, 32],⟨areaIndex (3,8,9),true,(176977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[28, 233, 61, 47, 35, 32],⟨areaIndex (4,8,9),true,(126089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,2, false⟩,[32, 57, 15, 9, 31, 43],⟨areaIndex (0,2,7),true,(9171/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,9, true⟩,[33, 58, 16, 10, 37, 34],⟨areaIndex (4,7,9),true,(18087/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[9, 26, 28, 240, 225, 6],⟨areaIndex (1,3,8),false,(140273/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[10, 27, 29, 241, 85, 12],⟨areaIndex (2,5,8),true,(38911/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[202, 235, 5, 242, 48, 35, 47],⟨areaIndex (0,2,8),true,(40491/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[11, 29, 28, 239, 46, 17],⟨areaIndex (0,5,8),true,(133913/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[16, 30],⟨areaIndex (1,3,5),true,(30813/40000)⟩⟩, .regular ⟨.polynomial 22,[26, 31],⟨areaIndex (2,3,5),true,(89987/125000)⟩⟩,
   .regular ⟨.polynomial 23,[21, 67, 261],⟨areaIndex (0,1,3),true,(455799/1000000)⟩⟩, .regular ⟨.polynomial 61,[8, 68, 25],⟨areaIndex (0,2,3),true,(114213/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(114213/250000)⟩, ⟨areaIndex (0,1,3),true,(455799/1000000)⟩, ⟨areaIndex (2,3,5),true,(89987/125000)⟩,
   ⟨areaIndex (1,3,5),true,(30813/40000)⟩, ⟨areaIndex (0,5,8),true,(133913/1000000)⟩, ⟨areaIndex (0,2,8),true,(40491/125000)⟩,
   ⟨areaIndex (2,5,8),true,(38911/250000)⟩, ⟨areaIndex (1,3,8),false,(140273/200000)⟩, ⟨areaIndex (4,7,9),true,(18087/125000)⟩,
   ⟨areaIndex (0,2,7),true,(9171/62500)⟩, ⟨areaIndex (4,8,9),true,(126089/1000000)⟩, ⟨areaIndex (3,8,9),true,(176977/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 24,[9, 272, 25],⟨areaIndex (0,2,9),true,(184031/500000)⟩⟩, .regular ⟨.polynomial 25,[276, 5, 245],⟨areaIndex (0,4,5),true,(319913/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[265, 22, 38],⟨areaIndex (1,3,8),true,(460583/1000000)⟩⟩, .regular ⟨.polynomial 68,[24, 68, 70],⟨areaIndex (1,5,9),true,(133371/250000)⟩⟩,
   .regular ⟨.polynomial 27,[30, 260, 16],⟨areaIndex (2,3,4),true,(392021/1000000)⟩⟩, .regular ⟨.polynomial 28,[63, 11, 249],⟨areaIndex (2,4,5),true,(198291/500000)⟩⟩,
   .regular ⟨.polynomial 29,[262, 31, 14],⟨areaIndex (2,4,9),true,(183011/500000)⟩⟩, .regular ⟨.polynomial 30,[26, 32, 74],⟨areaIndex (2,5,9),true,(238611/500000)⟩⟩,
   .regular ⟨.polynomial 32,[256, 19, 249],⟨areaIndex (3,5,9),true,(362977/1000000)⟩⟩, .regular ⟨.polynomial 69,[253, 19, 250],⟨areaIndex (4,5,9),true,(312089/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[296, 12, 51, 89, 248],⟨areaIndex (1,2,5),true,(22853/200000)⟩⟩, .regular ⟨.polynomial 70,[52, 4, 10, 5, 53],⟨areaIndex (0,2,4),true,(370741/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(370741/1000000)⟩, ⟨areaIndex (1,2,5),true,(22853/200000)⟩, ⟨areaIndex (4,5,9),true,(312089/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(362977/1000000)⟩, ⟨areaIndex (2,5,9),true,(238611/500000)⟩, ⟨areaIndex (2,4,9),true,(183011/500000)⟩,
   ⟨areaIndex (2,4,5),true,(198291/500000)⟩, ⟨areaIndex (2,3,4),true,(392021/1000000)⟩, ⟨areaIndex (1,5,9),true,(133371/250000)⟩,
   ⟨areaIndex (1,3,8),true,(460583/1000000)⟩, ⟨areaIndex (0,4,5),true,(319913/1000000)⟩, ⟨areaIndex (0,2,9),true,(184031/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 35,[1, 270, 278, 14, 54],⟨areaIndex (1,2,3),true,(112271/1000000)⟩⟩, .regular ⟨.polynomial 71,[2, 269, 281, 7, 26],⟨areaIndex (1,2,4),true,(63297/500000)⟩⟩,
   .regular ⟨.polynomial 64,[16, 270, 40, 8, 52],⟨areaIndex (2,5,7),true,(181067/1000000)⟩⟩, .regular ⟨.polynomial 37,[2, 6, 18, 273, 221],⟨areaIndex (1,3,9),true,(30979/250000)⟩⟩,
   .regular ⟨.polynomial 72,[4, 269, 14, 11, 55],⟨areaIndex (0,3,4),true,(257159/1000000)⟩⟩, .regular ⟨.polynomial 73,[253, 56, 58, 270, 19],⟨areaIndex (0,4,5),false,(721259/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[59, 8, 16, 10, 57],⟨areaIndex (0,5,9),true,(99169/250000)⟩⟩, .regular ⟨.polynomial 39,[17, 53, 41, 263, 35],⟨areaIndex (0,5,8),true,(17281/125000)⟩⟩,
   .regular ⟨.polynomial 40,[23, 54, 41, 268, 37],⟨areaIndex (1,5,8),true,(7163/40000)⟩⟩, .regular ⟨.polynomial 65,[23, 55, 6, 269, 38],⟨areaIndex (2,5,8),true,(78969/500000)⟩⟩,
   .regular ⟨.polynomial 66,[44, 47, 294, 7, 37],⟨areaIndex (0,2,7),true,(10289/62500)⟩⟩, .regular ⟨.polynomial 74,[291, 60, 286, 8, 50],⟨areaIndex (2,3,7),true,(116699/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(116699/1000000)⟩, ⟨areaIndex (0,2,7),true,(10289/62500)⟩, ⟨areaIndex (2,5,8),true,(78969/500000)⟩,
   ⟨areaIndex (1,5,8),true,(7163/40000)⟩, ⟨areaIndex (0,5,8),true,(17281/125000)⟩, ⟨areaIndex (0,5,9),true,(99169/250000)⟩,
   ⟨areaIndex (0,4,5),false,(721259/1000000)⟩, ⟨areaIndex (0,3,4),true,(257159/1000000)⟩, ⟨areaIndex (1,3,9),true,(30979/250000)⟩,
   ⟨areaIndex (2,5,7),true,(181067/1000000)⟩, ⟨areaIndex (1,2,4),true,(63297/500000)⟩, ⟨areaIndex (1,2,3),true,(112271/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 42,[0, 59, 280, 61, 42],⟨areaIndex (2,5,7),true,(184121/1000000)⟩⟩, .regular ⟨.polynomial 1,[27, 297, 16, 2, 283, 47, 67],⟨areaIndex (0,3,7),true,(226167/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[21, 6, 279, 31, 28, 301, 65],⟨areaIndex (0,3,8),true,(7603/31250)⟩⟩, .regular ⟨.polynomial 44,[49, 11, 299, 30, 8, 290, 267],⟨areaIndex (5,7,9),true,(5873/31250)⟩⟩,
   .regular ⟨.polynomial 45,[19, 296, 20, 291, 286, 49, 234],⟨areaIndex (1,7,9),true,(5627/50000)⟩⟩, .regular ⟨.polynomial 46,[64, 287, 1, 24, 19, 5, 235],⟨areaIndex (4,7,9),true,(153627/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[31, 286, 293, 18, 4, 16, 68],⟨areaIndex (0,1,7),true,(85539/500000)⟩⟩, .regular ⟨.polynomial 5,[34, 287, 68, 17, 294, 25, 69],⟨areaIndex (1,5,7),true,(26199/100000)⟩⟩,
   .regular ⟨.polynomial 47,[280, 25, 273, 27, 23, 90, 71],⟨areaIndex (3,8,9),true,(199749/1000000)⟩⟩, .regular ⟨.polynomial 6,[21, 281, 308, 35, 38, 286, 269],⟨areaIndex (2,4,8),true,(14947/100000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 25, 62, 287, 27, 282, 240],⟨areaIndex (4,8,9),true,(134859/1000000)⟩⟩, .regular ⟨.polynomial 8,[36, 279, 38, 310, 319, 286, 271],⟨areaIndex (1,4,8),true,(27877/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(27877/200000)⟩, ⟨areaIndex (4,8,9),true,(134859/1000000)⟩, ⟨areaIndex (2,4,8),true,(14947/100000)⟩,
   ⟨areaIndex (3,8,9),true,(199749/1000000)⟩, ⟨areaIndex (1,5,7),true,(26199/100000)⟩, ⟨areaIndex (0,1,7),true,(85539/500000)⟩,
   ⟨areaIndex (4,7,9),true,(153627/1000000)⟩, ⟨areaIndex (1,7,9),true,(5627/50000)⟩, ⟨areaIndex (5,7,9),true,(5873/31250)⟩,
   ⟨areaIndex (0,3,8),true,(7603/31250)⟩, ⟨areaIndex (0,3,7),true,(226167/1000000)⟩, ⟨areaIndex (2,5,7),true,(184121/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 67,[36, 280, 38, 311, 77, 287, 272],⟨areaIndex (2,4,8),true,(39039/250000)⟩⟩, .regular ⟨.polynomial 75,[23, 9, 293, 33, 305, 27, 79],⟨areaIndex (1,4,7),true,(148239/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[33, 10, 294, 29, 14, 28, 80],⟨areaIndex (3,4,7),true,(104093/500000)⟩⟩, .regular ⟨.polynomial 10,[8, 13, 302],⟨areaIndex (0,1,3),true,(98049/200000)⟩⟩,
   .regular ⟨.polynomial 52,[17, 14, 16],⟨areaIndex (0,2,3),true,(50749/100000)⟩⟩, .regular ⟨.polynomial 53,[18, 313, 66],⟨areaIndex (0,2,9),true,(7719/20000)⟩⟩,
   .regular ⟨.polynomial 12,[15, 22, 290],⟨areaIndex (0,3,5),true,(29659/62500)⟩⟩, .regular ⟨.polynomial 54,[318, 23, 287],⟨areaIndex (0,4,5),true,(40531/125000)⟩⟩,
   .regular ⟨.polynomial 13,[307, 6, 5],⟨areaIndex (1,3,4),true,(17977/40000)⟩⟩, .regular ⟨.polynomial 76,[308, 13, 82],⟨areaIndex (1,3,5),true,(193493/250000)⟩⟩,
   .regular ⟨.polynomial 14,[10, 25, 290],⟨areaIndex (1,4,5),true,(20573/50000)⟩⟩, .regular ⟨.polynomial 55,[23, 303, 8],⟨areaIndex (2,3,4),true,(83577/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(83577/200000)⟩, ⟨areaIndex (1,4,5),true,(20573/50000)⟩, ⟨areaIndex (1,3,5),true,(193493/250000)⟩,
   ⟨areaIndex (1,3,4),true,(17977/40000)⟩, ⟨areaIndex (0,4,5),true,(40531/125000)⟩, ⟨areaIndex (0,3,5),true,(29659/62500)⟩,
   ⟨areaIndex (0,2,9),true,(7719/20000)⟩, ⟨areaIndex (0,2,3),true,(50749/100000)⟩, ⟨areaIndex (0,1,3),true,(98049/200000)⟩,
   ⟨areaIndex (3,4,7),true,(104093/500000)⟩, ⟨areaIndex (1,4,7),true,(148239/1000000)⟩, ⟨areaIndex (2,4,8),true,(39039/250000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 56,[11, 26, 292],⟨areaIndex (2,4,5),true,(203547/500000)⟩⟩, .regular ⟨.polynomial 57,[305, 74, 19],⟨areaIndex (2,4,9),true,(374953/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[25, 75, 22],⟨areaIndex (2,5,9),true,(500383/1000000)⟩⟩, .regular ⟨.polynomial 58,[299, 18, 292],⟨areaIndex (3,5,9),true,(385749/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[296, 17, 293],⟨areaIndex (4,5,9),true,(320859/1000000)⟩⟩, .regular ⟨.polynomial 77,[36],⟨areaIndex (0,1,3),false,(742841/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[14],⟨areaIndex (0,3,4),false,(101951/200000)⟩⟩, .regular ⟨.polynomial 78,[10],⟨areaIndex (0,1,4),false,(22023/40000)⟩⟩,
   .regular ⟨.polynomial 17,[3],⟨areaIndex (2,5,9),false,(679141/1000000)⟩⟩, .regular ⟨.polynomial 19,[13],⟨areaIndex (0,2,5),true,(40531/125000)⟩⟩,
   .regular ⟨.polynomial 20,[60],⟨areaIndex (3,4,5),false,(35013/125000)⟩⟩, .regular ⟨.polynomial 60,[11],⟨areaIndex (2,4,5),false,(116423/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(116423/200000)⟩, ⟨areaIndex (3,4,5),false,(35013/125000)⟩, ⟨areaIndex (0,2,5),true,(40531/125000)⟩,
   ⟨areaIndex (2,5,9),false,(679141/1000000)⟩, ⟨areaIndex (0,1,4),false,(22023/40000)⟩, ⟨areaIndex (0,3,4),false,(101951/200000)⟩,
   ⟨areaIndex (0,1,3),false,(742841/1000000)⟩, ⟨areaIndex (4,5,9),true,(320859/1000000)⟩, ⟨areaIndex (3,5,9),true,(385749/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(500383/1000000)⟩, ⟨areaIndex (2,4,9),true,(374953/1000000)⟩, ⟨areaIndex (2,4,5),true,(203547/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 60,[11],⟨areaIndex (2,3,4),false,(296453/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[7, 324, 35, 30, 19, 327, 319],⟨areaIndex (2,7,9),true,(5187/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[301, 33, 334, 31, 19, 16, 10],⟨areaIndex (3,5,7),true,(56587/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[302, 34, 335, 32, 36, 60, 30],⟨areaIndex (3,7,8),true,(48419/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[303, 35, 336, 33, 20, 17, 11],⟨areaIndex (4,5,7),true,(333649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[304, 36, 337, 34, 45, 44, 306],⟨areaIndex (5,7,8),true,(5601/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[303, 4, 338, 43, 341, 29, 31],⟨areaIndex (4,7,8),true,(3481/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[49, 311, 47, 342, 36, 29, 35],⟨areaIndex (1,7,8),true,(165851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[50, 312, 48, 343, 27, 20, 70],⟨areaIndex (2,3,8),true,(23419/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[51, 313, 49, 344, 46, 325, 44],⟨areaIndex (2,7,8),true,(1781/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[52, 314, 50, 345, 28, 20, 19],⟨areaIndex (2,8,9),true,(12267/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[304, 8, 39, 334, 304],⟨areaIndex (1,5,7),false,(17779/40000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(17779/40000)⟩, ⟨areaIndex (2,8,9),true,(12267/31250)⟩, ⟨areaIndex (2,7,8),true,(1781/15625)⟩,
   ⟨areaIndex (2,3,8),true,(23419/50000)⟩, ⟨areaIndex (1,7,8),true,(165851/1000000)⟩, ⟨areaIndex (4,7,8),true,(3481/31250)⟩,
   ⟨areaIndex (5,7,8),true,(5601/50000)⟩, ⟨areaIndex (4,5,7),true,(333649/1000000)⟩, ⟨areaIndex (3,7,8),true,(48419/200000)⟩,
   ⟨areaIndex (3,5,7),true,(56587/125000)⟩, ⟨areaIndex (2,7,9),true,(5187/40000)⟩, ⟨areaIndex (2,3,4),false,(296453/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[305, 9, 40, 335, 59, 74],⟨areaIndex (2,3,7),true,(3717/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[306, 10, 41, 336, 28, 326],⟨areaIndex (3,4,7),true,(214207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, false⟩,[81, 10, 6, 337, 18, 19, 349],⟨areaIndex (0,4,7),false,(227793/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[82, 11, 7, 338, 341, 333, 4],⟨areaIndex (2,7,9),true,(132719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[15, 2, 332, 3, 18, 33, 32],⟨areaIndex (0,5,7),true,(173911/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[16, 3, 333, 4, 66, 31, 30],⟨areaIndex (1,5,7),true,(277363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[17, 4, 334, 5, 80, 29],⟨areaIndex (2,5,7),true,(97293/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[18, 5, 335, 6, 18],⟨areaIndex (3,4,7),false,(190481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[19, 6, 336, 7, 286, 333],⟨areaIndex (3,5,7),false,(282061/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[20, 7, 337, 8, 21, 22],⟨areaIndex (4,5,7),false,(83593/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[21, 8, 338, 9, 25, 30, 29],⟨areaIndex (5,7,9),false,(311497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[289, 20, 4, 10, 289],⟨areaIndex (2,5,7),false,(1048/3125)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(1048/3125)⟩, ⟨areaIndex (5,7,9),false,(311497/1000000)⟩, ⟨areaIndex (4,5,7),false,(83593/200000)⟩,
   ⟨areaIndex (3,5,7),false,(282061/500000)⟩, ⟨areaIndex (3,4,7),false,(190481/500000)⟩, ⟨areaIndex (2,5,7),true,(97293/500000)⟩,
   ⟨areaIndex (1,5,7),true,(277363/1000000)⟩, ⟨areaIndex (0,5,7),true,(173911/500000)⟩, ⟨areaIndex (2,7,9),true,(132719/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(227793/500000)⟩, ⟨areaIndex (3,4,7),true,(214207/1000000)⟩, ⟨areaIndex (2,3,7),true,(3717/31250)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[290, 21, 5, 11, 36, 337],⟨areaIndex (3,4,7),true,(6899/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[291, 333, 63, 16, 343, 33],⟨areaIndex (3,8,9),true,(104369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[26, 330, 64, 49, 26],⟨areaIndex (2,5,8),false,(332959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[27, 331, 65, 50, 37, 34],⟨areaIndex (4,8,9),true,(5839/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,2, false⟩,[31, 60, 12, 9, 30, 46],⟨areaIndex (0,2,7),true,(86973/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,9, true⟩,[32, 61, 13, 10, 39, 36],⟨areaIndex (4,7,9),true,(83231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[9, 24, 26, 338, 44, 12],⟨areaIndex (1,5,8),true,(24927/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[10, 25, 27, 339, 43, 31, 347],⟨areaIndex (2,4,8),false,(272243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[11, 26, 28, 340, 94, 13],⟨areaIndex (2,5,8),true,(175031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[301, 334, 7, 341, 52, 35, 51],⟨areaIndex (0,2,8),true,(88297/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[12, 28, 27, 338, 50, 17],⟨areaIndex (0,5,8),true,(32859/200000)⟩⟩, .regular ⟨.polynomial 24,[6, 367, 19],⟨areaIndex (0,2,9),true,(79933/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(79933/200000)⟩, ⟨areaIndex (0,5,8),true,(32859/200000)⟩, ⟨areaIndex (0,2,8),true,(88297/250000)⟩,
   ⟨areaIndex (2,5,8),true,(175031/1000000)⟩, ⟨areaIndex (2,4,8),false,(272243/1000000)⟩, ⟨areaIndex (1,5,8),true,(24927/125000)⟩,
   ⟨areaIndex (4,7,9),true,(83231/500000)⟩, ⟨areaIndex (0,2,7),true,(86973/500000)⟩, ⟨areaIndex (4,8,9),true,(5839/40000)⟩,
   ⟨areaIndex (2,5,8),false,(332959/1000000)⟩, ⟨areaIndex (3,8,9),true,(104369/500000)⟩, ⟨areaIndex (3,4,7),true,(6899/31250)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 25,[371, 1, 340],⟨areaIndex (0,4,5),true,(70059/200000)⟩⟩, .regular ⟨.polynomial 79,[360, 19, 34],⟨areaIndex (1,3,5),true,(823059/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[62, 7, 342],⟨areaIndex (1,4,5),true,(431801/1000000)⟩⟩, .regular ⟨.polynomial 68,[21, 70, 71],⟨areaIndex (1,5,9),true,(577839/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[27, 356, 15],⟨areaIndex (2,3,4),true,(54089/125000)⟩⟩, .regular ⟨.polynomial 80,[28, 22, 38],⟨areaIndex (2,3,5),true,(383113/500000)⟩⟩,
   .regular ⟨.polynomial 81,[29, 32, 38],⟨areaIndex (2,3,8),true,(475023/1000000)⟩⟩, .regular ⟨.polynomial 28,[66, 10, 347],⟨areaIndex (2,4,5),true,(424187/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[360, 28, 14],⟨areaIndex (2,4,9),true,(392181/1000000)⟩⟩, .regular ⟨.polynomial 30,[26, 29, 77],⟨areaIndex (2,5,9),true,(515241/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[354, 20, 347],⟨areaIndex (3,5,9),true,(197369/500000)⟩⟩, .regular ⟨.polynomial 69,[351, 19, 348],⟨areaIndex (4,5,9),true,(13279/40000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(13279/40000)⟩, ⟨areaIndex (3,5,9),true,(197369/500000)⟩, ⟨areaIndex (2,5,9),true,(515241/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(392181/1000000)⟩, ⟨areaIndex (2,4,5),true,(424187/1000000)⟩, ⟨areaIndex (2,3,8),true,(475023/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(383113/500000)⟩, ⟨areaIndex (2,3,4),true,(54089/125000)⟩, ⟨areaIndex (1,5,9),true,(577839/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(431801/1000000)⟩, ⟨areaIndex (1,3,5),true,(823059/1000000)⟩, ⟨areaIndex (0,4,5),true,(70059/200000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 33,[394, 6, 50, 95, 346],⟨areaIndex (1,2,5),true,(12341/100000)⟩⟩, .regular ⟨.polynomial 70,[51, 4, 13, 5, 52],⟨areaIndex (0,2,4),true,(43687/100000)⟩⟩,
   .regular ⟨.polynomial 35,[1, 368, 376, 8, 53],⟨areaIndex (1,2,3),true,(3807/31250)⟩⟩, .regular ⟨.polynomial 71,[2, 367, 379, 7, 27],⟨areaIndex (1,2,4),true,(9491/62500)⟩⟩,
   .regular ⟨.polynomial 64,[10, 368, 39, 8, 51],⟨areaIndex (2,5,7),true,(102641/500000)⟩⟩, .regular ⟨.polynomial 37,[2, 6, 15, 371, 319],⟨areaIndex (1,3,9),true,(34353/250000)⟩⟩,
   .regular ⟨.polynomial 82,[13, 362, 11, 367, 320],⟨areaIndex (3,4,8),true,(3723/40000)⟩⟩, .regular ⟨.polynomial 83,[5, 0, 390, 14, 60],⟨areaIndex (2,4,8),true,(158711/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[15, 360, 0, 369, 56],⟨areaIndex (3,4,8),true,(94487/1000000)⟩⟩, .regular ⟨.polynomial 73,[59, 370, 20, 15, 57],⟨areaIndex (0,3,5),true,(64111/125000)⟩⟩,
   .regular ⟨.polynomial 38,[60, 10, 21, 12, 58],⟨areaIndex (0,5,9),true,(61871/125000)⟩⟩, .regular ⟨.polynomial 40,[21, 53, 41, 367, 38],⟨areaIndex (1,5,8),true,(209163/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(209163/1000000)⟩, ⟨areaIndex (0,5,9),true,(61871/125000)⟩, ⟨areaIndex (0,3,5),true,(64111/125000)⟩,
   ⟨areaIndex (3,4,8),true,(94487/1000000)⟩, ⟨areaIndex (2,4,8),true,(158711/1000000)⟩, ⟨areaIndex (3,4,8),true,(3723/40000)⟩,
   ⟨areaIndex (1,3,9),true,(34353/250000)⟩, ⟨areaIndex (2,5,7),true,(102641/500000)⟩, ⟨areaIndex (1,2,4),true,(9491/62500)⟩,
   ⟨areaIndex (1,2,3),true,(3807/31250)⟩, ⟨areaIndex (0,2,4),true,(43687/100000)⟩, ⟨areaIndex (1,2,5),true,(12341/100000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 65,[18, 54, 7, 368, 39],⟨areaIndex (2,5,8),true,(92997/500000)⟩⟩, .regular ⟨.polynomial 66,[44, 45, 393, 8, 38],⟨areaIndex (0,2,7),true,(52371/250000)⟩⟩,
   .regular ⟨.polynomial 74,[390, 59, 385, 9, 50],⟨areaIndex (2,3,7),true,(17209/125000)⟩⟩, .regular ⟨.polynomial 42,[0, 58, 379, 60, 43],⟨areaIndex (2,5,7),true,(46217/200000)⟩⟩,
   .regular ⟨.polynomial 42,[1, 59, 380, 61, 40],⟨areaIndex (3,4,7),true,(65627/250000)⟩⟩, .regular ⟨.polynomial 85,[31, 369, 400, 4, 33],⟨areaIndex (0,5,8),true,(46047/250000)⟩⟩,
   .regular ⟨.polynomial 86,[23, 367, 55, 374, 39],⟨areaIndex (3,8,9),true,(242323/1000000)⟩⟩, .regular ⟨.polynomial 1,[25, 399, 20, 5, 385, 50, 70],⟨areaIndex (0,3,7),true,(274313/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[24, 400, 20, 6, 23, 51, 53],⟨areaIndex (2,5,9),true,(538651/1000000)⟩⟩, .regular ⟨.polynomial 87,[25, 401, 21, 7, 24, 52, 72],⟨areaIndex (0,4,7),true,(361341/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[29, 4, 383, 36, 28, 405, 70],⟨areaIndex (0,3,8),true,(63151/200000)⟩⟩, .regular ⟨.polynomial 44,[54, 17, 403, 33, 12, 394, 77],⟨areaIndex (5,7,9),true,(229351/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(229351/1000000)⟩, ⟨areaIndex (0,3,8),true,(63151/200000)⟩, ⟨areaIndex (0,4,7),true,(361341/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(538651/1000000)⟩, ⟨areaIndex (0,3,7),true,(274313/1000000)⟩, ⟨areaIndex (3,8,9),true,(242323/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(46047/250000)⟩, ⟨areaIndex (3,4,7),true,(65627/250000)⟩, ⟨areaIndex (2,5,7),true,(46217/200000)⟩,
   ⟨areaIndex (2,3,7),true,(17209/125000)⟩, ⟨areaIndex (0,2,7),true,(52371/250000)⟩, ⟨areaIndex (2,5,8),true,(92997/500000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 44,[55, 18, 404, 34, 13, 395, 49],⟨areaIndex (0,1,3),true,(8546/15625)⟩⟩, .regular ⟨.polynomial 88,[8, 24, 389, 35, 10, 34, 72],⟨areaIndex (1,5,7),true,(284003/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[27, 402, 5, 397, 392, 0, 340],⟨areaIndex (1,7,9),true,(62413/500000)⟩⟩, .regular ⟨.polynomial 89,[58, 393, 407, 33, 16, 12, 52],⟨areaIndex (0,2,3),true,(68921/125000)⟩⟩,
   .regular ⟨.polynomial 46,[71, 394, 4, 35, 28, 13, 342],⟨areaIndex (4,7,9),true,(194019/1000000)⟩⟩, .regular ⟨.polynomial 4,[4, 393, 400, 27, 9, 25, 76],⟨areaIndex (0,1,7),true,(224573/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[40, 394, 75, 26, 401, 34, 77],⟨areaIndex (1,5,7),true,(311581/1000000)⟩⟩, .regular ⟨.polynomial 90,[392, 17, 42, 16, 21, 395, 55],⟨areaIndex (0,3,4),true,(172063/500000)⟩⟩,
   .regular ⟨.polynomial 91,[23, 18, 415, 17, 9, 396, 85],⟨areaIndex (2,7,8),true,(7597/62500)⟩⟩, .regular ⟨.polynomial 92,[394, 0, 385, 18, 389, 397, 57],⟨areaIndex (3,4,8),true,(24419/250000)⟩⟩,
   .regular ⟨.polynomial 93,[38, 14, 45, 19, 84, 17, 61],⟨areaIndex (0,2,4),true,(5533/12500)⟩⟩, .regular ⟨.polynomial 94,[86, 68, 85, 6, 24, 399, 78],⟨areaIndex (0,2,9),false,(300413/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,9),false,(300413/500000)⟩, ⟨areaIndex (0,2,4),true,(5533/12500)⟩, ⟨areaIndex (3,4,8),true,(24419/250000)⟩,
   ⟨areaIndex (2,7,8),true,(7597/62500)⟩, ⟨areaIndex (0,3,4),true,(172063/500000)⟩, ⟨areaIndex (1,5,7),true,(311581/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(224573/1000000)⟩, ⟨areaIndex (4,7,9),true,(194019/1000000)⟩, ⟨areaIndex (0,2,3),true,(68921/125000)⟩,
   ⟨areaIndex (1,7,9),true,(62413/500000)⟩, ⟨areaIndex (1,5,7),true,(284003/1000000)⟩, ⟨areaIndex (0,1,3),true,(8546/15625)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 8,[11, 388, 46, 419, 428, 2, 380],⟨areaIndex (1,4,8),true,(77541/500000)⟩⟩, .regular ⟨.polynomial 67,[9, 389, 43, 420, 87, 3, 381],⟨areaIndex (2,4,8),true,(21901/125000)⟩⟩,
   .regular ⟨.polynomial 95,[3, 80, 402, 20, 24, 390, 71],⟨areaIndex (2,5,8),true,(94599/500000)⟩⟩, .regular ⟨.polynomial 75,[35, 15, 403, 47, 415, 39, 90],⟨areaIndex (1,4,7),true,(17587/100000)⟩⟩,
   .regular ⟨.polynomial 50,[47, 16, 404, 41, 25, 40, 91],⟨areaIndex (3,4,7),true,(6687/25000)⟩⟩, .regular ⟨.polynomial 51,[50, 421, 52, 14, 433, 12, 66],⟨areaIndex (0,1,4),true,(327217/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[28, 422, 74],⟨areaIndex (0,2,9),true,(435203/1000000)⟩⟩, .regular ⟨.polynomial 12,[20, 25, 399],⟨areaIndex (0,3,5),true,(592943/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[415, 4, 3],⟨areaIndex (1,3,4),true,(10727/20000)⟩⟩, .regular ⟨.polynomial 76,[416, 14, 90],⟨areaIndex (1,3,5),true,(857277/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 34, 398],⟨areaIndex (1,4,5),true,(91449/200000)⟩⟩, .regular ⟨.polynomial 96,[32, 31, 92],⟨areaIndex (2,3,5),true,(821453/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(821453/1000000)⟩, ⟨areaIndex (1,4,5),true,(91449/200000)⟩, ⟨areaIndex (1,3,5),true,(857277/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(10727/20000)⟩, ⟨areaIndex (0,3,5),true,(592943/1000000)⟩, ⟨areaIndex (0,2,9),true,(435203/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(327217/1000000)⟩, ⟨areaIndex (3,4,7),true,(6687/25000)⟩, ⟨areaIndex (1,4,7),true,(17587/100000)⟩,
   ⟨areaIndex (2,5,8),true,(94599/500000)⟩, ⟨areaIndex (2,4,8),true,(21901/125000)⟩, ⟨areaIndex (1,4,8),true,(77541/500000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 56,[10, 9, 400],⟨areaIndex (2,4,5),true,(228703/500000)⟩⟩, .regular ⟨.polynomial 58,[405, 30, 398],⟨areaIndex (3,5,9),true,(428323/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[18],⟨areaIndex (0,1,3),false,(327937/500000)⟩⟩, .regular ⟨.polynomial 78,[6],⟨areaIndex (0,1,4),false,(9273/20000)⟩⟩,
   .regular ⟨.polynomial 78,[10],⟨areaIndex (1,3,4),false,(672783/1000000)⟩⟩, .support 97 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [31, 1] ⟨areaIndex (1,4,7),true,(197571/1000000)⟩,
   .regular ⟨.polynomial 60,[5],⟨areaIndex (2,3,4),false,(271297/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[4, 426, 35, 25, 12, 429, 421],⟨areaIndex (2,7,9),true,(70761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[5, 427, 36, 26, 24, 11],⟨areaIndex (3,4,7),true,(136559/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[21, 1, 437, 43, 13, 9, 7],⟨areaIndex (3,5,7),true,(527949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,5, true⟩,[5, 1, 4, 429, 12, 11],⟨areaIndex (1,5,7),true,(62991/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,4, false⟩,[400, 1, 0, 430, 55, 4, 10],⟨areaIndex (2,4,7),false,(78397/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(78397/1000000)⟩, ⟨areaIndex (1,5,7),true,(62991/200000)⟩, ⟨areaIndex (3,5,7),true,(527949/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(136559/500000)⟩, ⟨areaIndex (2,7,9),true,(70761/500000)⟩, ⟨areaIndex (2,3,4),false,(271297/500000)⟩,
   ⟨areaIndex (1,4,7),true,(197571/1000000)⟩, ⟨areaIndex (1,3,4),false,(672783/1000000)⟩, ⟨areaIndex (0,1,4),false,(9273/20000)⟩,
   ⟨areaIndex (0,1,3),false,(327937/500000)⟩, ⟨areaIndex (3,5,9),true,(428323/1000000)⟩, ⟨areaIndex (2,4,5),true,(228703/500000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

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
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  exact false_of_endpoints (l := 424) (u := 0)
    (index := areaIndex (2,4,7)) (low := (93/1000))
    (high := (78397/1000000)) hb33
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppmppmStage0
