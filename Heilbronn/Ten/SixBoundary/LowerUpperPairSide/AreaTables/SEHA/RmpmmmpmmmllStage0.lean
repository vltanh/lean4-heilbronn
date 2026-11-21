module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmmLL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmllStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(182493/500000)), ((21139/200000),(69629/200000)), ((639127/1000000),(881577/1000000)), ((76419/100000),(907/1000)), ((1717/12500),(25139/62500)), ((76419/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((160409/250000),(86617/100000)), ((219779/500000),(667279/1000000)), ((223199/1000000),(74189/125000)), ((19877/50000),(799503/1000000)), ((789353/1000000),(1)), ((119863/1000000),(232591/1000000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true,
   Bracket.fact (4,8,9) true, Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (6,7,9) false,
   Bracket.fact (6,8,9) false, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(499713945777/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(806727171/1000000000)⟩, ⟨areaIndex (2,5,7),false,(653519025433/1000000000000)⟩,
   ⟨areaIndex (2,4,5),false,(51526023093/100000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(824120311361/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(55368546403/100000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(76419/100000)⟩,
   ⟨areaIndex (2,3,4),true,(48473976907/100000000000)⟩, ⟨areaIndex (1,5,9),true,(75779289131/200000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(76419/100000)⟩,
   ⟨areaIndex (1,3,4),true,(602805347/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(2891924607/25000000000)⟩,
   ⟨areaIndex (1,2,5),true,(11118276729/50000000000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(13031342527/31250000000)⟩,
   ⟨areaIndex (0,2,3),true,(531669782529/1000000000000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (499713945777/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (806727171/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (653519025433/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (51526023093/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (824120311361/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (55368546403/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (76419/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (48473976907/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (75779289131/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (76419/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (602805347/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,8) true true
      [((-1),[2, 11]), ((1),[1, 11])] (2891924607/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (11118276729/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (13031342527/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (531669782529/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,5,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 3 2 4 7 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 4 5 7 8 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 6 3 5 7 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 5 6 0 2 3 4

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 5 9 1 2 3 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (1,2,3,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,3,6,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (5,7,8,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def terms17 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation19 : Relation := .fan (1,2,3) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (2,3,6) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (5,7,9) 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 2 3 5 7 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨1,0,2,3,6⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨3,2,4,5,6⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 7 9 2 3 5 6

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (3,6,7,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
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
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   clause17_holds S hs,
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[35, 29, 22],⟨areaIndex (1,2,4),true,(75419/250000)⟩⟩, .regular ⟨.polynomial 1,[2, 15, 10],⟨areaIndex (3,5,7),false,(54341/125000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 25, 36, 29, 7],⟨areaIndex (2,4,9),true,(13173/125000)⟩⟩, .regular ⟨.polynomial 3,[39, 26, 37, 29, 8],⟨areaIndex (2,5,9),true,(33051/250000)⟩⟩,
   .regular ⟨.polynomial 4,[36, 28, 34, 30, 2],⟨areaIndex (1,2,3),true,(326961/1000000)⟩⟩, .regular ⟨.polynomial 4,[37, 29, 35, 31, 10],⟨areaIndex (3,5,7),true,(204811/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[32, 16, 26, 0, 8],⟨areaIndex (3,5,8),true,(27579/200000)⟩⟩, .regular ⟨.polynomial 6,[33, 15, 3, 0, 8],⟨areaIndex (2,5,8),true,(55347/500000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 16, 24, 18, 8],⟨areaIndex (3,5,8),true,(83637/500000)⟩⟩, .regular ⟨.polynomial 8,[43, 25, 37, 32, 13],⟨areaIndex (2,5,9),true,(8859/62500)⟩⟩,
   .regular ⟨.polynomial 9,[21, 5, 28, 43, 7, 40, 14],⟨areaIndex (2,4,7),true,(136757/1000000)⟩⟩, .regular ⟨.polynomial 10,[21, 8, 19, 0, 20, 33, 14],⟨areaIndex (7,8,9),true,(94061/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(94061/1000000)⟩, ⟨areaIndex (2,4,7),true,(136757/1000000)⟩, ⟨areaIndex (2,5,9),true,(8859/62500)⟩,
   ⟨areaIndex (3,5,8),true,(83637/500000)⟩, ⟨areaIndex (2,5,8),true,(55347/500000)⟩, ⟨areaIndex (3,5,8),true,(27579/200000)⟩,
   ⟨areaIndex (3,5,7),true,(204811/1000000)⟩, ⟨areaIndex (1,2,3),true,(326961/1000000)⟩, ⟨areaIndex (2,5,9),true,(33051/250000)⟩,
   ⟨areaIndex (2,4,9),true,(13173/125000)⟩, ⟨areaIndex (3,5,7),false,(54341/125000)⟩, ⟨areaIndex (1,2,4),true,(75419/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[6, 31, 21, 37, 26, 33, 13],⟨areaIndex (2,6,7),true,(130821/1000000)⟩⟩, .regular ⟨.polynomial 12,[52, 26, 40, 50, 51, 34, 19],⟨areaIndex (3,5,6),true,(161757/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[9, 23, 38, 42, 44, 4, 15],⟨areaIndex (1,2,7),true,(21637/125000)⟩⟩, .regular ⟨.polynomial 14,[0, 45, 39],⟨areaIndex (1,2,3),true,(44887/125000)⟩⟩,
   .regular ⟨.polynomial 15,[40, 3, 31],⟨areaIndex (2,3,6),true,(316821/1000000)⟩⟩, .regular ⟨.polynomial 16,[27, 25, 5],⟨areaIndex (5,7,9),true,(280061/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (1,2,5),true,(44887/125000)⟩⟩, .regular ⟨.polynomial 18,[36],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[23, 32, 12, 42, 38, 31, 2],⟨areaIndex (7,8,9),true,(63381/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[22, 3, 35, 15, 5, 2, 55],⟨areaIndex (1,2,7),true,(54013/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[23, 4, 36, 16, 5, 43, 41],⟨areaIndex (2,6,7),true,(170701/1000000)⟩⟩, .regular ⟨.polynomial 19,[1, 53, 47],⟨areaIndex (1,2,3),true,(100513/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(100513/250000)⟩, ⟨areaIndex (2,6,7),true,(170701/1000000)⟩, ⟨areaIndex (1,2,7),true,(54013/250000)⟩,
   ⟨areaIndex (7,8,9),true,(63381/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(44887/125000)⟩,
   ⟨areaIndex (5,7,9),true,(280061/1000000)⟩, ⟨areaIndex (2,3,6),true,(316821/1000000)⟩, ⟨areaIndex (1,2,3),true,(44887/125000)⟩,
   ⟨areaIndex (1,2,7),true,(21637/125000)⟩, ⟨areaIndex (3,5,6),true,(161757/1000000)⟩, ⟨areaIndex (2,6,7),true,(130821/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 20,[48, 1, 39],⟨areaIndex (2,3,6),true,(356701/1000000)⟩⟩, .regular ⟨.polynomial 21,[35, 33, 4],⟨areaIndex (5,7,9),true,(156381/500000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 49, 60, 52, 31],⟨areaIndex (2,5,9),true,(75263/500000)⟩⟩, .regular ⟨.polynomial 6,[53, 35, 0, 18, 28],⟨areaIndex (2,5,8),true,(119307/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[22, 62, 2, 4, 42, 9, 29],⟨areaIndex (1,2,7),true,(2761/12500)⟩⟩, .regular ⟨.polynomial 11,[23, 48, 3, 4, 43, 50, 30],⟨areaIndex (2,6,7),true,(86311/500000)⟩⟩,
   .regular ⟨.polynomial 14,[1, 60, 54],⟨areaIndex (1,2,3),true,(2543/6250)⟩⟩, .regular ⟨.polynomial 15,[55, 1, 46],⟨areaIndex (2,3,6),true,(179311/500000)⟩⟩,
   .regular ⟨.polynomial 17,[1],⟨areaIndex (1,2,5),true,(2543/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[36, 45, 5, 55, 51, 44, 7],⟨areaIndex (7,8,9),true,(26533/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[35, 8, 48, 28, 3, 1, 68],⟨areaIndex (1,2,7),true,(250873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[36, 9, 49, 29, 3, 56, 54],⟨areaIndex (2,6,7),true,(195979/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(195979/1000000)⟩, ⟨areaIndex (1,2,7),true,(250873/1000000)⟩, ⟨areaIndex (7,8,9),true,(26533/200000)⟩,
   ⟨areaIndex (1,2,5),true,(2543/6250)⟩, ⟨areaIndex (2,3,6),true,(179311/500000)⟩, ⟨areaIndex (1,2,3),true,(2543/6250)⟩,
   ⟨areaIndex (2,6,7),true,(86311/500000)⟩, ⟨areaIndex (1,2,7),true,(2761/12500)⟩, ⟨areaIndex (2,5,8),true,(119307/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(75263/500000)⟩, ⟨areaIndex (5,7,9),true,(156381/500000)⟩, ⟨areaIndex (2,3,6),true,(356701/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 19,[1, 66, 60],⟨areaIndex (1,2,3),true,(436873/1000000)⟩⟩, .regular ⟨.polynomial 20,[61, 1, 52],⟨areaIndex (2,3,6),true,(381979/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[48, 46, 4],⟨areaIndex (5,7,9),true,(63733/200000)⟩⟩, .regular ⟨.polynomial 3,[6, 62, 73, 65, 44],⟨areaIndex (2,5,9),true,(15693/100000)⟩⟩,
   .regular ⟨.polynomial 6,[66, 48, 0, 31, 41],⟨areaIndex (2,5,8),true,(24127/200000)⟩⟩, .regular ⟨.polynomial 17,[4],⟨areaIndex (1,2,5),true,(436873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[45, 54, 1, 64, 60, 53, 3],⟨areaIndex (7,8,9),true,(13373/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[44, 4, 57, 37, 6, 1, 77],⟨areaIndex (1,2,7),true,(10739/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[45, 5, 58, 38, 6, 65, 63],⟨areaIndex (2,6,7),true,(207149/1000000)⟩⟩, .regular ⟨.polynomial 19,[1, 75, 69],⟨areaIndex (1,2,3),true,(18179/40000)⟩⟩,
   .regular ⟨.polynomial 20,[70, 1, 61],⟨areaIndex (2,3,6),true,(393149/1000000)⟩⟩, .regular ⟨.polynomial 21,[57, 55, 4],⟨areaIndex (5,7,9),true,(31973/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(31973/100000)⟩, ⟨areaIndex (2,3,6),true,(393149/1000000)⟩, ⟨areaIndex (1,2,3),true,(18179/40000)⟩,
   ⟨areaIndex (2,6,7),true,(207149/1000000)⟩, ⟨areaIndex (1,2,7),true,(10739/40000)⟩, ⟨areaIndex (7,8,9),true,(13373/100000)⟩,
   ⟨areaIndex (1,2,5),true,(436873/1000000)⟩, ⟨areaIndex (2,5,8),true,(24127/200000)⟩, ⟨areaIndex (2,5,9),true,(15693/100000)⟩,
   ⟨areaIndex (5,7,9),true,(63733/200000)⟩, ⟨areaIndex (2,3,6),true,(381979/1000000)⟩, ⟨areaIndex (1,2,3),true,(436873/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 3,[6, 71, 82, 74, 53],⟨areaIndex (2,5,9),true,(160949/1000000)⟩⟩, .regular ⟨.polynomial 6,[75, 57, 0, 40, 50],⟨areaIndex (2,5,8),true,(30367/250000)⟩⟩,
   .regular ⟨.polynomial 17,[4],⟨areaIndex (1,2,5),true,(18179/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[54, 63, 1, 73, 69, 62, 3],⟨areaIndex (7,8,9),true,(66961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[53, 4, 66, 46, 6, 1, 86],⟨areaIndex (1,2,7),true,(138967/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[54, 5, 67, 47, 6, 74, 72],⟨areaIndex (2,6,7),true,(211957/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 84, 78],⟨areaIndex (1,2,3),true,(231967/500000)⟩⟩, .regular ⟨.polynomial 20,[79, 1, 70],⟨areaIndex (2,3,6),true,(397957/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[66, 64, 4],⟨areaIndex (5,7,9),true,(159961/500000)⟩⟩, .regular ⟨.polynomial 3,[6, 80, 91, 83, 62],⟨areaIndex (2,5,9),true,(40827/250000)⟩⟩,
   .regular ⟨.polynomial 6,[84, 66, 0, 49, 59],⟨areaIndex (2,5,8),true,(60979/500000)⟩⟩, .regular ⟨.polynomial 17,[4],⟨areaIndex (1,2,5),true,(231967/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(231967/500000)⟩, ⟨areaIndex (2,5,8),true,(60979/500000)⟩, ⟨areaIndex (2,5,9),true,(40827/250000)⟩,
   ⟨areaIndex (5,7,9),true,(159961/500000)⟩, ⟨areaIndex (2,3,6),true,(397957/1000000)⟩, ⟨areaIndex (1,2,3),true,(231967/500000)⟩,
   ⟨areaIndex (2,6,7),true,(211957/1000000)⟩, ⟨areaIndex (1,2,7),true,(138967/500000)⟩, ⟨areaIndex (7,8,9),true,(66961/500000)⟩,
   ⟨areaIndex (1,2,5),true,(18179/40000)⟩, ⟨areaIndex (2,5,8),true,(30367/250000)⟩, ⟨areaIndex (2,5,9),true,(160949/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[63, 72, 1, 82, 78, 71, 3],⟨areaIndex (7,8,9),true,(133957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[62, 4, 75, 55, 6, 1, 95],⟨areaIndex (1,2,7),true,(282861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[63, 5, 76, 56, 6, 83, 81],⟨areaIndex (2,6,7),true,(13371/62500)⟩⟩, .regular ⟨.polynomial 19,[1, 93, 87],⟨areaIndex (1,2,3),true,(468861/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[88, 1, 79],⟨areaIndex (2,3,6),true,(6249/15625)⟩⟩, .regular ⟨.polynomial 21,[75, 73, 4],⟨areaIndex (5,7,9),true,(319957/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 89, 100, 92, 71],⟨areaIndex (2,5,9),true,(6583/40000)⟩⟩, .regular ⟨.polynomial 6,[93, 75, 0, 58, 68],⟨areaIndex (2,5,8),true,(6111/50000)⟩⟩,
   .regular ⟨.polynomial 17,[4],⟨areaIndex (1,2,5),true,(468861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[72, 81, 1, 91, 87, 80, 3],⟨areaIndex (7,8,9),true,(133963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[71, 4, 84, 64, 6, 1, 104],⟨areaIndex (1,2,7),true,(1427/5000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[72, 5, 85, 65, 6, 92, 90],⟨areaIndex (2,6,7),true,(107367/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(107367/500000)⟩, ⟨areaIndex (1,2,7),true,(1427/5000)⟩, ⟨areaIndex (7,8,9),true,(133963/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(468861/1000000)⟩, ⟨areaIndex (2,5,8),true,(6111/50000)⟩, ⟨areaIndex (2,5,9),true,(6583/40000)⟩,
   ⟨areaIndex (5,7,9),true,(319957/1000000)⟩, ⟨areaIndex (2,3,6),true,(6249/15625)⟩, ⟨areaIndex (1,2,3),true,(468861/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(13371/62500)⟩, ⟨areaIndex (1,2,7),true,(282861/1000000)⟩, ⟨areaIndex (7,8,9),true,(133957/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 19,[1, 102, 96],⟨areaIndex (1,2,3),true,(2357/5000)⟩⟩, .regular ⟨.polynomial 20,[97, 1, 88],⟨areaIndex (2,3,6),true,(200367/500000)⟩⟩,
   .regular ⟨.polynomial 21,[84, 82, 4],⟨areaIndex (5,7,9),true,(319963/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 98, 109, 101, 80],⟨areaIndex (2,5,9),true,(33047/200000)⟩⟩,
   .regular ⟨.polynomial 6,[102, 84, 0, 67, 77],⟨areaIndex (2,5,8),true,(122357/1000000)⟩⟩, .regular ⟨.polynomial 17,[4],⟨areaIndex (1,2,5),true,(2357/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[81, 90, 1, 100, 96, 89, 3],⟨areaIndex (7,8,9),true,(33491/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[80, 4, 93, 73, 6, 1, 113],⟨areaIndex (1,2,7),true,(143351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[81, 5, 94, 74, 6, 101, 99],⟨areaIndex (2,6,7),true,(215053/1000000)⟩⟩, .regular ⟨.polynomial 19,[1, 111, 105],⟨areaIndex (1,2,3),true,(236351/500000)⟩⟩,
   .regular ⟨.polynomial 20,[106, 1, 97],⟨areaIndex (2,3,6),true,(401053/1000000)⟩⟩, .regular ⟨.polynomial 21,[93, 91, 4],⟨areaIndex (5,7,9),true,(79991/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(79991/250000)⟩, ⟨areaIndex (2,3,6),true,(401053/1000000)⟩, ⟨areaIndex (1,2,3),true,(236351/500000)⟩,
   ⟨areaIndex (2,6,7),true,(215053/1000000)⟩, ⟨areaIndex (1,2,7),true,(143351/500000)⟩, ⟨areaIndex (7,8,9),true,(33491/250000)⟩,
   ⟨areaIndex (1,2,5),true,(2357/5000)⟩, ⟨areaIndex (2,5,8),true,(122357/1000000)⟩, ⟨areaIndex (2,5,9),true,(33047/200000)⟩,
   ⟨areaIndex (5,7,9),true,(319963/1000000)⟩, ⟨areaIndex (2,3,6),true,(200367/500000)⟩, ⟨areaIndex (1,2,3),true,(2357/5000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 3,[6, 107, 118, 110, 89],⟨areaIndex (2,5,9),true,(20697/125000)⟩⟩, .regular ⟨.polynomial 6,[111, 93, 0, 76, 86],⟨areaIndex (2,5,8),true,(30607/250000)⟩⟩,
   .regular ⟨.polynomial 17,[4],⟨areaIndex (1,2,5),true,(236351/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[90, 99, 1, 109, 105, 98, 3],⟨areaIndex (7,8,9),true,(26793/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[89, 4, 102, 82, 6, 1, 122],⟨areaIndex (1,2,7),true,(287369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[90, 5, 103, 83, 6, 110, 108],⟨areaIndex (2,6,7),true,(215179/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 120, 114],⟨areaIndex (1,2,3),true,(473369/1000000)⟩⟩, .regular ⟨.polynomial 20,[115, 1, 106],⟨areaIndex (2,3,6),true,(401179/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[102, 100, 4],⟨areaIndex (5,7,9),true,(63993/200000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (1,2,5),true,(473369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[95, 1, 108, 88, 3, 0, 128],⟨areaIndex (1,2,7),true,(287711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[96, 2, 109, 89, 3, 116, 114],⟨areaIndex (2,6,7),true,(21523/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(21523/100000)⟩, ⟨areaIndex (1,2,7),true,(287711/1000000)⟩, ⟨areaIndex (1,2,5),true,(473369/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(63993/200000)⟩, ⟨areaIndex (2,3,6),true,(401179/1000000)⟩, ⟨areaIndex (1,2,3),true,(473369/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(215179/1000000)⟩, ⟨areaIndex (1,2,7),true,(287369/1000000)⟩, ⟨areaIndex (7,8,9),true,(26793/200000)⟩,
   ⟨areaIndex (1,2,5),true,(236351/500000)⟩, ⟨areaIndex (2,5,8),true,(30607/250000)⟩, ⟨areaIndex (2,5,9),true,(20697/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 19,[1, 126, 120],⟨areaIndex (1,2,3),true,(473711/1000000)⟩⟩, .regular ⟨.polynomial 20,[121, 1, 112],⟨areaIndex (2,3,6),true,(40123/100000)⟩⟩,
   .regular ⟨.polynomial 23,[139, 129, 138, 1, 105],⟨areaIndex (1,2,6),true,(95187/1000000)⟩⟩, .regular ⟨.polynomial 24,[126, 85, 1, 116, 79],⟨areaIndex (3,4,6),true,(12759/100000)⟩⟩,
   .regular ⟨.polynomial 25,[86, 118, 121, 114, 2, 7, 80],⟨areaIndex (6,7,9),true,(10479/62500)⟩⟩, .regular ⟨.polynomial 26,[116, 115, 0],⟨areaIndex (3,6,9),true,(5526/15625)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(5526/15625)⟩, ⟨areaIndex (6,7,9),true,(10479/62500)⟩, ⟨areaIndex (3,4,6),true,(12759/100000)⟩,
   ⟨areaIndex (1,2,6),true,(95187/1000000)⟩, ⟨areaIndex (2,3,6),true,(40123/100000)⟩, ⟨areaIndex (1,2,3),true,(473711/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(95187/1000000)⟩, ⟨areaIndex (2,3,6),true,(40123/100000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (3,4,6),true,(12759/100000)⟩, ⟨areaIndex (3,6,9),true,(5526/15625)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hsub : exported.all (state8.contains) = true := by decide +kernel
  intro e he
  exact hb9 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmllStage0
