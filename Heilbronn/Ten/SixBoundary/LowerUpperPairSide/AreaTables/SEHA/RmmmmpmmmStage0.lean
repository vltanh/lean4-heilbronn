module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmmmmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmpmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(10019/15625)), ((21139/200000),(201211/500000)), ((283301/500000),(881577/1000000)), ((825087/1000000),(907/1000)), ((89023/500000),(295829/500000)), ((825087/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((109519/200000),(427431/500000)), ((81109/250000),(145157/250000)), ((55701/250000),(150709/250000)), ((333233/1000000),(708441/1000000)), ((181603/250000),(1)), ((119863/1000000),(12611/62500))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(44775882283/100000000000)⟩, ⟨areaIndex (3,5,9),false,(203145171/250000000)⟩, ⟨areaIndex (2,3,5),false,(473653007/500000000)⟩,
   ⟨areaIndex (1,5,7),false,(40526823823/50000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,8),false,(132644567133/250000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(109440632671/125000000000)⟩,
   ⟨areaIndex (0,1,3),false,(46760833053/62500000000)⟩, ⟨areaIndex (0,1,2),false,(3886780879/7812500000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,7),true,(244459/1000000)⟩, ⟨areaIndex (3,4,7),true,(31302349993/250000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(825087/1000000)⟩, ⟨areaIndex (1,5,9),true,(78888861329/250000000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(825087/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(10589548039/31250000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(183871/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(12595673133/62500000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (44775882283/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (203145171/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (473653007/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (40526823823/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (132644567133/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (109440632671/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (46760833053/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (3886780879/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,7) true true
      [((1),[9]), ((1),[5, 8]), ((-1),[5]), ((-1),[3, 8])] (244459/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (31302349993/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (825087/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (78888861329/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (825087/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (10589548039/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (183871/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (12595673133/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,2,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,3,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (3,4,9) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (3,5,9) 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .fan (3,5,9) 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨3,0,4,7,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,0,1,7,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨9,0,2,4,7⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨9,0,3,5,7⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 0 3 2 4 7 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 0 3 2 4 8 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 0 8 2 3 5 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 0 8 2 5 7 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 0 8 3 4 5 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 0 8 3 5 7 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 4 5 0 3 8 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 5 8 0 2 3 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 5 8 0 2 3 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 5 8 0 3 7 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 5 9 0 2 3 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 5 9 1 2 3 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 7 8 0 2 3 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (0,3,5,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,3,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,4,8,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,5,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (1,2,3,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,3,4,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,3,5,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (2,3,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (3,4,7,9)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (3,5,7,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (3,7,8,9)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (4,5,8,9)

def clause47 : Clause := [(relation47.index facts false).getD []]

def terms48 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms51 : SignedPoly := [((1),[(0,5,7),(5,7,9)]), ((1023/1000),[(0,5,7)]), ((-1023/1000),[(0,5,9)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 9) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms52 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms53 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms54 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms55 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms56 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,3,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation57 : Relation := .fan (0,1,3) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (0,3,7) 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (0,4,9) 8

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .fan (1,2,3) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (2,5,7) 8

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .fan (3,8,9) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (4,5,9) 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (5,7,9) 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨5,0,1,2,7⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨5,0,2,7,9⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨7,0,3,8,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 1 2 3 5 7 9

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 3 5 2 4 7 9

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 3 5 2 4 8 9

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (0,3,5,8)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (0,3,7,8)

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .affine (0,3,8,9)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (0,5,7,9)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (0,5,8,9)

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .affine (2,4,5,8)

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .fan (0,5,7) 8

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .plucker ⟨2,1,5,7,9⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨3,0,5,7,9⟩

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨7,0,3,5,8⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨7,0,5,8,9⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   clause48_holds S hbox hs,
   clause49_holds S hbox hs,
   clause50_holds S hs,
   clause51_holds S hs,
   clause52_holds S hs,
   clause53_holds S hs,
   clause54_holds S hs,
   clause55_holds S hs,
   clause56_holds S hs,
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 17],⟨areaIndex (3,7,8),false,(212731/1000000)⟩⟩, .regular ⟨.polynomial 1,[12, 47, 33],⟨areaIndex (0,2,7),false,(251763/500000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 48, 23],⟨areaIndex (0,7,9),false,(415137/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 35, 27],⟨areaIndex (2,5,7),false,(76231/125000)⟩⟩,
   .regular ⟨.polynomial 4,[29, 25, 22],⟨areaIndex (3,4,9),true,(311209/1000000)⟩⟩, .regular ⟨.polynomial 5,[6, 26, 21],⟨areaIndex (3,5,7),false,(440581/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[7, 26, 21],⟨areaIndex (3,5,8),false,(440581/1000000)⟩⟩, .regular ⟨.polynomial 7,[59, 44, 57, 46, 19],⟨areaIndex (1,2,5),true,(137241/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[60, 39, 57, 46, 15],⟨areaIndex (0,2,9),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 9,[1, 40, 47, 42, 16],⟨areaIndex (2,5,9),true,(128957/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[57, 42, 56, 43, 21],⟨areaIndex (3,5,7),true,(141229/500000)⟩⟩, .regular ⟨.polynomial 11,[57, 42, 55, 43, 22],⟨areaIndex (3,7,9),true,(103353/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(103353/1000000)⟩, ⟨areaIndex (3,5,7),true,(141229/500000)⟩, ⟨areaIndex (2,5,9),true,(128957/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(52731/500000)⟩, ⟨areaIndex (1,2,5),true,(137241/1000000)⟩, ⟨areaIndex (3,5,8),false,(440581/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(440581/1000000)⟩, ⟨areaIndex (3,4,9),true,(311209/1000000)⟩, ⟨areaIndex (2,5,7),false,(76231/125000)⟩,
   ⟨areaIndex (0,7,9),false,(415137/1000000)⟩, ⟨areaIndex (0,2,7),false,(251763/500000)⟩, ⟨areaIndex (3,7,8),false,(212731/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[60, 0, 58, 7, 21],⟨areaIndex (3,4,7),true,(136769/1000000)⟩⟩, .regular ⟨.polynomial 13,[50, 45, 49, 46, 7],⟨areaIndex (1,2,3),true,(174163/500000)⟩⟩,
   .regular ⟨.polynomial 14,[64, 30, 55, 48, 17],⟨areaIndex (0,5,9),true,(140631/1000000)⟩⟩, .regular ⟨.polynomial 15,[48, 32, 44, 4, 11],⟨areaIndex (3,5,8),true,(168897/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[49, 32, 6, 5, 17],⟨areaIndex (2,5,7),true,(8203/25000)⟩⟩, .regular ⟨.polynomial 17,[50, 32, 7, 1, 18],⟨areaIndex (2,5,8),true,(24247/200000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 33, 41, 35, 18],⟨areaIndex (3,5,8),true,(202811/1000000)⟩⟩, .regular ⟨.polynomial 19,[64, 36, 59, 0, 18],⟨areaIndex (0,5,8),true,(3233/25000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 38, 62, 48, 17],⟨areaIndex (2,4,9),true,(99539/1000000)⟩⟩, .regular ⟨.polynomial 21,[65, 37, 6, 9, 22],⟨areaIndex (0,7,9),true,(64043/250000)⟩⟩,
   .regular ⟨.polynomial 22,[60, 45, 56, 53, 26],⟨areaIndex (2,5,9),true,(1067/8000)⟩⟩, .regular ⟨.polynomial 23,[41, 72, 51, 71, 2, 69, 32],⟨areaIndex (2,4,7),true,(4409/31250)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(4409/31250)⟩, ⟨areaIndex (2,5,9),true,(1067/8000)⟩, ⟨areaIndex (0,7,9),true,(64043/250000)⟩,
   ⟨areaIndex (2,4,9),true,(99539/1000000)⟩, ⟨areaIndex (0,5,8),true,(3233/25000)⟩, ⟨areaIndex (3,5,8),true,(202811/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(24247/200000)⟩, ⟨areaIndex (2,5,7),true,(8203/25000)⟩, ⟨areaIndex (3,5,8),true,(168897/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(140631/1000000)⟩, ⟨areaIndex (1,2,3),true,(174163/500000)⟩, ⟨areaIndex (3,4,7),true,(136769/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[54, 68, 51, 72, 3, 69, 35],⟨areaIndex (4,8,9),true,(52849/500000)⟩⟩, .regular ⟨.polynomial 25,[58, 65, 8, 70, 57, 5, 19],⟨areaIndex (0,2,8),true,(135361/500000)⟩⟩,
   .regular ⟨.polynomial 26,[42, 0, 54, 6, 3, 66, 22],⟨areaIndex (0,8,9),true,(163913/1000000)⟩⟩, .regular ⟨.polynomial 27,[53, 0, 46, 72, 22, 7, 28],⟨areaIndex (0,4,8),true,(100219/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[44, 73, 16, 8, 51, 68, 22],⟨areaIndex (0,8,9),true,(235721/1000000)⟩⟩, .regular ⟨.polynomial 29,[74, 48, 49, 72, 0, 55, 38],⟨areaIndex (4,5,8),true,(93777/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[79, 47, 62, 10, 76, 12, 28],⟨areaIndex (3,5,8),true,(5481/25000)⟩⟩, .regular ⟨.polynomial 31,[80, 46, 62, 11, 22, 0, 40],⟨areaIndex (2,5,8),true,(126649/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[78, 47, 20, 12, 76, 49, 29],⟨areaIndex (3,5,8),true,(250169/1000000)⟩⟩, .regular ⟨.polynomial 33,[82, 49, 65, 18, 79, 10, 34],⟨areaIndex (0,2,7),true,(150087/500000)⟩⟩,
   .regular ⟨.polynomial 34,[20, 50, 66, 68, 70, 11, 35],⟨areaIndex (1,2,7),true,(85489/500000)⟩⟩, .regular ⟨.polynomial 35,[84, 49, 66, 75, 26, 57, 44],⟨areaIndex (2,7,8),true,(26361/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(26361/250000)⟩, ⟨areaIndex (1,2,7),true,(85489/500000)⟩, ⟨areaIndex (0,2,7),true,(150087/500000)⟩,
   ⟨areaIndex (3,5,8),true,(250169/1000000)⟩, ⟨areaIndex (2,5,8),true,(126649/1000000)⟩, ⟨areaIndex (3,5,8),true,(5481/25000)⟩,
   ⟨areaIndex (4,5,8),true,(93777/1000000)⟩, ⟨areaIndex (0,8,9),true,(235721/1000000)⟩, ⟨areaIndex (0,4,8),true,(100219/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(163913/1000000)⟩, ⟨areaIndex (0,2,8),true,(135361/500000)⟩, ⟨areaIndex (4,8,9),true,(52849/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[81, 44, 29],⟨areaIndex (0,3,5),false,(10977/12500)⟩⟩, .regular ⟨.polynomial 37,[83, 46, 25],⟨areaIndex (0,7,9),false,(25299/62500)⟩⟩,
   .regular ⟨.polynomial 38,[10, 9, 13],⟨areaIndex (0,4,9),true,(220819/500000)⟩⟩, .regular ⟨.polynomial 39,[19, 79, 56],⟨areaIndex (0,5,7),true,(7883/25000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 76, 72],⟨areaIndex (1,2,3),true,(178489/500000)⟩⟩, .regular ⟨.polynomial 41,[73, 17, 28],⟨areaIndex (2,3,4),true,(370857/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[44, 74, 31],⟨areaIndex (2,5,7),false,(571849/1000000)⟩⟩, .regular ⟨.polynomial 43,[75, 7, 65],⟨areaIndex (2,3,8),true,(72861/250000)⟩⟩,
   .regular ⟨.polynomial 44,[31, 32, 62],⟨areaIndex (3,4,9),true,(166561/500000)⟩⟩, .regular ⟨.polynomial 45,[34, 46, 33],⟨areaIndex (5,7,9),false,(42677/100000)⟩⟩,
   .regular ⟨.polynomial 46,[68, 34, 60],⟨areaIndex (3,8,9),true,(289353/1000000)⟩⟩, .regular ⟨.polynomial 47,[17, 22, 62],⟨areaIndex (4,5,9),true,(11699/40000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(11699/40000)⟩, ⟨areaIndex (3,8,9),true,(289353/1000000)⟩, ⟨areaIndex (5,7,9),false,(42677/100000)⟩,
   ⟨areaIndex (3,4,9),true,(166561/500000)⟩, ⟨areaIndex (2,3,8),true,(72861/250000)⟩, ⟨areaIndex (2,5,7),false,(571849/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(370857/1000000)⟩, ⟨areaIndex (1,2,3),true,(178489/500000)⟩, ⟨areaIndex (0,5,7),true,(7883/25000)⟩,
   ⟨areaIndex (0,4,9),true,(220819/500000)⟩, ⟨areaIndex (0,7,9),false,(25299/62500)⟩, ⟨areaIndex (0,3,5),false,(10977/12500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 48,[0],⟨areaIndex (3,4,9),false,(293831/500000)⟩⟩, .regular ⟨.polynomial 49,[75],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .support 50 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [10, 7] ⟨areaIndex (0,2,5),true,(69529/500000)⟩, .support 51 ⟨areaIndex (0,5,7), areaIndex (5,7,9), areaIndex (0,5,9), (1023/1000)⟩ [11, 5] ⟨areaIndex (0,5,9),true,(5743/31250)⟩,
   .regular ⟨.polynomial 52,[11],⟨areaIndex (1,2,5),true,(178489/500000)⟩⟩, .regular ⟨.polynomial 53,[79],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 54,[12],⟨areaIndex (2,4,5),false,(629143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[66, 87, 101, 21, 65, 18],⟨areaIndex (0,5,7),false,(752297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,1,5, false⟩,[67, 88, 102, 22, 106, 62, 61],⟨areaIndex (1,5,7),false,(201707/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[68, 89, 103, 23, 6, 3],⟨areaIndex (2,5,7),false,(63357/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,3,4, false⟩,[67, 46, 36, 104, 106, 13],⟨areaIndex (3,4,7),true,(18067/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[68, 47, 37, 105, 102, 85, 11],⟨areaIndex (4,5,7),true,(163703/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(163703/1000000)⟩, ⟨areaIndex (3,4,7),true,(18067/125000)⟩, ⟨areaIndex (2,5,7),false,(63357/125000)⟩,
   ⟨areaIndex (1,5,7),false,(201707/250000)⟩, ⟨areaIndex (0,5,7),false,(752297/1000000)⟩, ⟨areaIndex (2,4,5),false,(629143/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(178489/500000)⟩, ⟨areaIndex (0,5,9),true,(5743/31250)⟩,
   ⟨areaIndex (0,2,5),true,(69529/500000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,4,9),false,(293831/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,5,9, true⟩,[69, 48, 38, 106, 8, 10],⟨areaIndex (5,7,9),false,(190327/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[70, 14, 32, 106, 109, 22],⟨areaIndex (0,4,8),true,(112531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[71, 15, 33, 107, 71],⟨areaIndex (0,8,9),false,(25299/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,4,5, false⟩,[72, 16, 34, 108, 106, 89, 15],⟨areaIndex (4,5,8),true,(116567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,9, false⟩,[8, 81, 104, 44, 55, 41, 92],⟨areaIndex (2,8,9),true,(99531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[11, 32, 33, 21, 117, 116, 115],⟨areaIndex (0,1,8),true,(29743/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[11, 2, 34, 96, 94, 84, 82],⟨areaIndex (7,8,9),true,(60247/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[18, 85, 55, 8, 23, 97, 2],⟨areaIndex (2,7,8),true,(12601/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,3, false⟩,[18, 84, 56, 57, 115, 77],⟨areaIndex (0,3,7),false,(190321/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[19, 85, 57, 58, 28, 16, 107],⟨areaIndex (1,2,7),true,(221227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[20, 86, 58, 59, 20],⟨areaIndex (3,5,7),false,(25299/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[21, 86, 24, 38, 104, 48],⟨areaIndex (2,5,8),true,(139873/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(139873/1000000)⟩, ⟨areaIndex (3,5,7),false,(25299/62500)⟩, ⟨areaIndex (1,2,7),true,(221227/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(190321/500000)⟩, ⟨areaIndex (2,7,8),true,(12601/100000)⟩, ⟨areaIndex (7,8,9),true,(60247/500000)⟩,
   ⟨areaIndex (0,1,8),true,(29743/250000)⟩, ⟨areaIndex (2,8,9),true,(99531/1000000)⟩, ⟨areaIndex (4,5,8),true,(116567/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(25299/62500)⟩, ⟨areaIndex (0,4,8),true,(112531/1000000)⟩, ⟨areaIndex (5,7,9),false,(190327/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,3,5, true⟩,[22, 87, 25, 39, 22],⟨areaIndex (3,5,8),false,(25299/62500)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,7, false⟩,[12, 6, 88, 90, 2, 61],⟨areaIndex (3,7,8),false,(181743/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[114, 6],⟨areaIndex (0,2,3),true,(36293/50000)⟩⟩, .regular ⟨.polynomial 56,[115, 8],⟨areaIndex (0,3,9),true,(90043/125000)⟩⟩,
   .regular ⟨.polynomial 57,[10, 121, 111],⟨areaIndex (0,1,3),true,(76243/250000)⟩⟩, .regular ⟨.polynomial 58,[8, 117, 99],⟨areaIndex (0,3,8),false,(97321/500000)⟩⟩,
   .regular ⟨.polynomial 59,[16, 49, 53],⟨areaIndex (0,4,9),true,(9079/20000)⟩⟩, .regular ⟨.polynomial 60,[9, 115, 111],⟨areaIndex (1,2,3),true,(407227/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[8, 12, 97],⟨areaIndex (2,5,7),true,(358883/1000000)⟩⟩, .regular ⟨.polynomial 4,[22, 69, 99],⟨areaIndex (3,4,9),true,(340889/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[104, 70, 15],⟨areaIndex (3,8,9),true,(316847/1000000)⟩⟩, .regular ⟨.polynomial 63,[19, 58, 98],⟨areaIndex (4,5,9),true,(63053/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(63053/200000)⟩, ⟨areaIndex (3,8,9),true,(316847/1000000)⟩, ⟨areaIndex (3,4,9),true,(340889/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(358883/1000000)⟩, ⟨areaIndex (1,2,3),true,(407227/1000000)⟩, ⟨areaIndex (0,4,9),true,(9079/20000)⟩,
   ⟨areaIndex (0,3,8),false,(97321/500000)⟩, ⟨areaIndex (0,1,3),true,(76243/250000)⟩, ⟨areaIndex (0,3,9),true,(90043/125000)⟩,
   ⟨areaIndex (0,2,3),true,(36293/50000)⟩, ⟨areaIndex (3,7,8),false,(181743/1000000)⟩, ⟨areaIndex (3,5,8),false,(25299/62500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 64,[101, 99, 17],⟨areaIndex (5,7,9),true,(153247/500000)⟩⟩, .regular ⟨.polynomial 65,[137, 9, 8, 76, 96],⟨areaIndex (0,1,9),true,(113251/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[33, 117, 124, 119, 93],⟨areaIndex (2,5,9),true,(158403/1000000)⟩⟩, .regular ⟨.polynomial 11,[133, 118, 11, 119, 98],⟨areaIndex (3,7,9),true,(13269/125000)⟩⟩,
   .regular ⟨.polynomial 12,[136, 0, 134, 6, 97],⟨areaIndex (3,4,7),true,(29601/200000)⟩⟩, .regular ⟨.polynomial 66,[139, 8, 49, 36, 32],⟨areaIndex (0,2,5),true,(180879/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[0, 5, 50, 3, 32],⟨areaIndex (0,5,9),true,(2599/12500)⟩⟩, .regular ⟨.polynomial 17,[124, 106, 4, 58, 41],⟨areaIndex (2,5,8),true,(147827/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[32, 107, 8, 109, 31],⟨areaIndex (4,5,8),true,(117019/1000000)⟩⟩, .regular ⟨.polynomial 69,[139, 8, 53, 5, 55],⟨areaIndex (3,5,7),true,(293943/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[140, 27, 134, 6, 56],⟨areaIndex (3,7,8),true,(107439/1000000)⟩⟩, .regular ⟨.polynomial 71,[127, 10, 123, 1, 37],⟨areaIndex (3,7,9),true,(11017/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(11017/100000)⟩, ⟨areaIndex (3,7,8),true,(107439/1000000)⟩, ⟨areaIndex (3,5,7),true,(293943/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(117019/1000000)⟩, ⟨areaIndex (2,5,8),true,(147827/1000000)⟩, ⟨areaIndex (0,5,9),true,(2599/12500)⟩,
   ⟨areaIndex (0,2,5),true,(180879/1000000)⟩, ⟨areaIndex (3,4,7),true,(29601/200000)⟩, ⟨areaIndex (3,7,9),true,(13269/125000)⟩,
   ⟨areaIndex (2,5,9),true,(158403/1000000)⟩, ⟨areaIndex (0,1,9),true,(113251/1000000)⟩, ⟨areaIndex (5,7,9),true,(153247/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 19,[141, 113, 136, 63, 22],⟨areaIndex (0,5,8),true,(175603/1000000)⟩⟩, .regular ⟨.polynomial 72,[34, 24, 142, 112, 14],⟨areaIndex (0,5,8),false,(48983/100000)⟩⟩,
   .regular ⟨.polynomial 73,[12, 129, 22, 136, 102],⟨areaIndex (0,2,9),true,(110129/1000000)⟩⟩, .regular ⟨.polynomial 20,[0, 117, 20, 127, 61],⟨areaIndex (2,4,9),true,(64799/500000)⟩⟩,
   .regular ⟨.polynomial 21,[24, 15, 9, 4, 50],⟨areaIndex (0,7,9),true,(309587/1000000)⟩⟩, .regular ⟨.polynomial 74,[7, 139, 16, 21, 5, 48, 51],⟨areaIndex (1,2,7),true,(121629/500000)⟩⟩,
   .regular ⟨.polynomial 75,[120, 135, 130, 128, 2, 8, 52],⟨areaIndex (2,4,7),true,(156867/1000000)⟩⟩, .regular ⟨.polynomial 76,[133, 126, 38, 129, 3, 70, 49],⟨areaIndex (4,8,9),true,(117111/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[150, 119, 8, 7, 28, 121, 66],⟨areaIndex (3,5,8),true,(55479/200000)⟩⟩, .regular ⟨.polynomial 33,[30, 20, 137, 14, 151, 18, 55],⟨areaIndex (0,2,7),true,(72669/200000)⟩⟩,
   .regular ⟨.polynomial 35,[31, 39, 137, 146, 7, 11, 115],⟨areaIndex (2,7,8),true,(137133/1000000)⟩⟩, .regular ⟨.polynomial 77,[29, 10, 2],⟨areaIndex (0,3,5),true,(64589/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(64589/250000)⟩, ⟨areaIndex (2,7,8),true,(137133/1000000)⟩, ⟨areaIndex (0,2,7),true,(72669/200000)⟩,
   ⟨areaIndex (3,5,8),true,(55479/200000)⟩, ⟨areaIndex (4,8,9),true,(117111/1000000)⟩, ⟨areaIndex (2,4,7),true,(156867/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(121629/500000)⟩, ⟨areaIndex (0,7,9),true,(309587/1000000)⟩, ⟨areaIndex (2,4,9),true,(64799/500000)⟩,
   ⟨areaIndex (0,2,9),true,(110129/1000000)⟩, ⟨areaIndex (0,5,8),false,(48983/100000)⟩, ⟨areaIndex (0,5,8),true,(175603/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 36,[153, 10, 35],⟨areaIndex (0,3,5),false,(400807/500000)⟩⟩, .regular ⟨.polynomial 78,[154, 149, 14],⟨areaIndex (0,3,7),true,(293439/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[0, 119, 14],⟨areaIndex (0,7,9),false,(47941/125000)⟩⟩, .regular ⟨.polynomial 79,[156, 120, 28],⟨areaIndex (0,8,9),false,(37729/100000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 152, 129],⟨areaIndex (0,5,7),true,(361603/1000000)⟩⟩, .regular ⟨.polynomial 80,[0, 12, 52],⟨areaIndex (0,5,9),true,(36317/125000)⟩⟩,
   .regular ⟨.polynomial 81,[16, 2, 129],⟨areaIndex (0,5,9),false,(19353/25000)⟩⟩, .regular ⟨.polynomial 40,[13, 151, 147],⟨areaIndex (1,2,3),true,(214629/500000)⟩⟩,
   .regular ⟨.polynomial 41,[148, 13, 27],⟨areaIndex (2,3,4),true,(24867/62500)⟩⟩, .regular ⟨.polynomial 43,[149, 10, 22],⟨areaIndex (2,3,8),true,(84393/250000)⟩⟩,
   .regular ⟨.polynomial 82,[148, 26, 25],⟨areaIndex (2,4,5),true,(178923/500000)⟩⟩, .regular ⟨.polynomial 44,[30, 23, 137],⟨areaIndex (3,4,9),true,(14047/40000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(14047/40000)⟩, ⟨areaIndex (2,4,5),true,(178923/500000)⟩, ⟨areaIndex (2,3,8),true,(84393/250000)⟩,
   ⟨areaIndex (2,3,4),true,(24867/62500)⟩, ⟨areaIndex (1,2,3),true,(214629/500000)⟩, ⟨areaIndex (0,5,9),false,(19353/25000)⟩,
   ⟨areaIndex (0,5,9),true,(36317/125000)⟩, ⟨areaIndex (0,5,7),true,(361603/1000000)⟩, ⟨areaIndex (0,8,9),false,(37729/100000)⟩,
   ⟨areaIndex (0,7,9),false,(47941/125000)⟩, ⟨areaIndex (0,3,7),true,(293439/1000000)⟩, ⟨areaIndex (0,3,5),false,(400807/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 45,[70, 24, 35],⟨areaIndex (3,5,7),false,(370473/1000000)⟩⟩, .regular ⟨.polynomial 46,[26, 25, 54],⟨areaIndex (3,8,9),true,(338103/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[29, 18, 137],⟨areaIndex (4,5,9),true,(32713/100000)⟩⟩, .regular ⟨.polynomial 48,[0],⟨areaIndex (3,4,9),false,(553007/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[8],⟨areaIndex (1,2,5),true,(214629/500000)⟩⟩, .regular ⟨.polynomial 54,[8],⟨areaIndex (2,4,5),false,(37633/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[137, 158, 16, 20, 137],⟨areaIndex (0,2,7),false,(489087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,2, true⟩,[138, 159, 17, 21, 140, 134],⟨areaIndex (1,2,7),false,(440529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[139, 160, 18, 22, 20, 161],⟨areaIndex (3,5,7),true,(303977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,5, false⟩,[138, 33, 28, 19, 20, 14],⟨areaIndex (0,5,7),false,(679169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,3,4, false⟩,[139, 34, 29, 20, 178, 10],⟨areaIndex (3,4,7),true,(79561/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,9, true⟩,[140, 35, 30, 21, 17, 81],⟨areaIndex (5,7,9),false,(21429/62500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(21429/62500)⟩, ⟨areaIndex (3,4,7),true,(79561/500000)⟩, ⟨areaIndex (0,5,7),false,(679169/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(303977/1000000)⟩, ⟨areaIndex (1,2,7),false,(440529/1000000)⟩, ⟨areaIndex (0,2,7),false,(489087/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(37633/62500)⟩, ⟨areaIndex (1,2,5),true,(214629/500000)⟩, ⟨areaIndex (3,4,9),false,(553007/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(32713/100000)⟩, ⟨areaIndex (3,8,9),true,(338103/1000000)⟩, ⟨areaIndex (3,5,7),false,(370473/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,2,9, false⟩,[2, 149, 172, 35, 33, 45, 160],⟨areaIndex (2,8,9),true,(104301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[79, 28, 41, 15, 14, 159],⟨areaIndex (4,5,8),true,(623/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[8, 0, 42, 164, 162, 152, 49],⟨areaIndex (7,8,9),true,(62987/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[11, 153, 39, 4, 17, 165, 2],⟨areaIndex (2,7,8),true,(137381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,9, false⟩,[86, 51, 40, 7, 60, 22],⟨areaIndex (0,7,9),true,(6423/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[87, 152, 15, 32, 170, 50],⟨areaIndex (2,5,8),true,(76653/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[6, 3, 153, 155, 25, 24],⟨areaIndex (0,5,8),true,(176889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,7, false⟩,[7, 4, 154, 156, 18, 43],⟨areaIndex (3,7,8),false,(139613/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[1, 180, 157],⟨areaIndex (0,5,7),true,(362889/1000000)⟩⟩, .regular ⟨.polynomial 61,[3, 5, 158],⟨areaIndex (2,5,7),true,(383687/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[13, 46, 57],⟨areaIndex (3,5,9),true,(720641/1000000)⟩⟩, .regular ⟨.polynomial 64,[160, 158, 8],⟨areaIndex (5,7,9),true,(155987/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(155987/500000)⟩, ⟨areaIndex (3,5,9),true,(720641/1000000)⟩, ⟨areaIndex (2,5,7),true,(383687/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(362889/1000000)⟩, ⟨areaIndex (3,7,8),false,(139613/1000000)⟩, ⟨areaIndex (0,5,8),true,(176889/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(76653/500000)⟩, ⟨areaIndex (0,7,9),true,(6423/20000)⟩, ⟨areaIndex (2,7,8),true,(137381/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(62987/500000)⟩, ⟨areaIndex (4,5,8),true,(623/5000)⟩, ⟨areaIndex (2,8,9),true,(104301/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 84,[19, 172, 182, 2, 16],⟨areaIndex (2,5,9),true,(8581/50000)⟩⟩, .regular ⟨.polynomial 85,[37, 49, 35, 2, 154],⟨areaIndex (3,5,7),true,(30481/100000)⟩⟩,
   .regular ⟨.polynomial 16,[179, 2, 1, 0, 96],⟨areaIndex (2,5,7),true,(393473/1000000)⟩⟩, .regular ⟨.polynomial 86,[37, 0, 6, 179, 20],⟨areaIndex (3,5,7),true,(76269/250000)⟩⟩,
   .regular ⟨.polynomial 87,[38, 176, 11, 180, 21],⟨areaIndex (3,7,9),true,(1826/15625)⟩⟩, .regular ⟨.polynomial 88,[39, 166, 189, 1, 9],⟨areaIndex (0,5,7),true,(398687/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[40, 6, 0, 1, 29],⟨areaIndex (0,7,9),true,(372867/1000000)⟩⟩, .regular ⟨.polynomial 69,[40, 30, 41, 7, 2],⟨areaIndex (0,5,7),false,(432481/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[41, 12, 192, 3, 42],⟨areaIndex (7,8,9),false,(72719/500000)⟩⟩, .regular ⟨.polynomial 89,[193, 9, 2, 170, 0],⟨areaIndex (0,5,7),true,(2737/6250)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(2737/6250)⟩, ⟨areaIndex (7,8,9),false,(72719/500000)⟩, ⟨areaIndex (0,5,7),false,(432481/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(372867/1000000)⟩, ⟨areaIndex (0,5,7),true,(398687/1000000)⟩, ⟨areaIndex (3,7,9),true,(1826/15625)⟩,
   ⟨areaIndex (3,5,7),true,(76269/250000)⟩, ⟨areaIndex (2,5,7),true,(393473/1000000)⟩, ⟨areaIndex (3,5,7),true,(30481/100000)⟩,
   ⟨areaIndex (2,5,9),true,(8581/50000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 2)
    (index := areaIndex (0,5,7)) (low := (2737/6250))
    (high := (432481/1000000)) hb13
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmpmmmStage0
