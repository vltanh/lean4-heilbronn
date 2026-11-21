module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmmmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(66273/100000)), ((21139/200000),(201211/500000)), ((271157/500000),(881577/1000000)), ((813863/1000000),(907/1000)), ((21027/125000),(740967/1000000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((10149/20000),(856467/1000000)), ((146527/500000),(29647/50000)), ((92749/500000),(316479/500000)), ((146527/500000),(724343/1000000)), ((71/100),(1)), ((119863/1000000),(213/1000))]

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
   Bracket.fact (1,4,8) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(76713972357/100000000000)⟩, ⟨areaIndex (2,3,5),false,(474782399/500000000)⟩, ⟨areaIndex (1,4,5),false,(740967/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,7),false,(57888519409/100000000000)⟩, ⟨areaIndex (0,2,3),false,(87807281379/100000000000)⟩,
   ⟨areaIndex (0,1,4),false,(12535718557/20000000000)⟩, ⟨areaIndex (0,1,3),false,(38051481097/50000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(813863/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(813863/1000000)⟩, ⟨areaIndex (1,3,4),true,(58103537/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(151133/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(15627399091/100000000000)⟩, ⟨areaIndex (0,2,4),true,(14719401623/50000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (76713972357/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (474782399/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (740967/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,7) false false
      [((-1),[9]), ((1),[0]), ((1),[3, 8]), ((-1),[0, 8])] (57888519409/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (87807281379/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (12535718557/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (38051481097/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (813863/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (813863/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (58103537/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (151133/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (15627399091/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (14719401623/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,2,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,3,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,0,3,7,8⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 2 1 3 4 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 8 2 3 5 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 4 0 3 7 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 5 1 3 4 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 4 8 0 1 2 3

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 5 8 0 2 3 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 0 2 3 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,1,3,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,2,3,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,3,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,2,3,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,3,4,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,3,5,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,4,5,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,5,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (3,7,8,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def terms33 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,3,7) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,2,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,3,4) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,5,7) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨8,0,2,5,7⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 2 3 0 7 8 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 4 8 1 2 3 5

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,2,3,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,5,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (1,4,5,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (2,4,5) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 0 8 2 3 4 5

def clause49 : Clause := [(relation49.index facts false).getD []]

def terms50 : SignedPoly := [((1),[(0,5,7),(0,3,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,3,5)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 5) (c := 4) (d := 3) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation51 : Relation := .fan (0,1,3) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (1,4,5) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨0,1,3,7,8⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨5,0,1,2,7⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (0,1,4,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def terms56 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   clause50_holds S hs,
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   clause56_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 33],⟨areaIndex (2,7,8),false,(278223/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 41, 23],⟨areaIndex (0,2,7),false,(506073/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 41, 33],⟨areaIndex (3,8,9),false,(601137/1000000)⟩⟩, .regular ⟨.polynomial 3,[4, 25, 21],⟨areaIndex (3,5,7),false,(115513/200000)⟩⟩,
   .regular ⟨.polynomial 4,[51, 45, 50, 48, 14],⟨areaIndex (0,2,5),true,(103277/1000000)⟩⟩, .regular ⟨.polynomial 5,[44, 37, 43, 38, 12],⟨areaIndex (0,8,9),true,(63217/500000)⟩⟩,
   .regular ⟨.polynomial 6,[53, 33, 52, 36, 16],⟨areaIndex (1,2,5),true,(2671/20000)⟩⟩, .regular ⟨.polynomial 7,[54, 27, 51, 36, 12],⟨areaIndex (0,2,9),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 8,[52, 26, 3, 30, 9],⟨areaIndex (0,2,7),true,(8561/40000)⟩⟩, .regular ⟨.polynomial 9,[39, 27, 2, 31, 10],⟨areaIndex (1,2,7),true,(19011/200000)⟩⟩,
   .regular ⟨.polynomial 10,[52, 32, 50, 34, 18],⟨areaIndex (3,4,7),true,(105201/1000000)⟩⟩, .regular ⟨.polynomial 11,[52, 33, 51, 34, 19],⟨areaIndex (3,5,7),true,(68651/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(68651/250000)⟩, ⟨areaIndex (3,4,7),true,(105201/1000000)⟩, ⟨areaIndex (1,2,7),true,(19011/200000)⟩,
   ⟨areaIndex (0,2,7),true,(8561/40000)⟩, ⟨areaIndex (0,2,9),true,(52731/500000)⟩, ⟨areaIndex (1,2,5),true,(2671/20000)⟩,
   ⟨areaIndex (0,8,9),true,(63217/500000)⟩, ⟨areaIndex (0,2,5),true,(103277/1000000)⟩, ⟨areaIndex (3,5,7),false,(115513/200000)⟩,
   ⟨areaIndex (3,8,9),false,(601137/1000000)⟩, ⟨areaIndex (0,2,7),false,(506073/1000000)⟩, ⟨areaIndex (2,7,8),false,(278223/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[53, 33, 51, 35, 20],⟨areaIndex (3,5,8),true,(6711/50000)⟩⟩, .regular ⟨.polynomial 13,[53, 33, 51, 35, 21],⟨areaIndex (3,7,9),true,(51527/500000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 1, 41, 31, 15],⟨areaIndex (1,5,8),true,(49293/500000)⟩⟩, .regular ⟨.polynomial 15,[53, 26, 9, 1, 12],⟨areaIndex (0,7,9),true,(129041/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[44, 7, 5, 63, 42, 59, 24],⟨areaIndex (1,4,7),true,(113133/1000000)⟩⟩, .regular ⟨.polynomial 17,[40, 50, 35, 56, 39, 51, 13],⟨areaIndex (0,2,8),true,(47737/250000)⟩⟩,
   .regular ⟨.polynomial 18,[58, 43, 51, 46, 57, 1, 27],⟨areaIndex (3,7,8),true,(12661/125000)⟩⟩, .regular ⟨.polynomial 19,[47, 36, 33, 12, 44, 42, 19],⟨areaIndex (1,3,8),true,(150073/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[67, 34, 50, 56, 64, 45, 30],⟨areaIndex (2,4,8),true,(32567/250000)⟩⟩, .regular ⟨.polynomial 21,[65, 33, 43, 55, 61, 38, 19],⟨areaIndex (3,5,8),true,(24487/125000)⟩⟩,
   .regular ⟨.polynomial 22,[66, 33, 42, 55, 14, 3, 28],⟨areaIndex (2,7,8),true,(53277/500000)⟩⟩, .regular ⟨.polynomial 23,[68, 62, 3],⟨areaIndex (0,1,3),true,(336073/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(336073/1000000)⟩, ⟨areaIndex (2,7,8),true,(53277/500000)⟩, ⟨areaIndex (3,5,8),true,(24487/125000)⟩,
   ⟨areaIndex (2,4,8),true,(32567/250000)⟩, ⟨areaIndex (1,3,8),true,(150073/1000000)⟩, ⟨areaIndex (3,7,8),true,(12661/125000)⟩,
   ⟨areaIndex (0,2,8),true,(47737/250000)⟩, ⟨areaIndex (1,4,7),true,(113133/1000000)⟩, ⟨areaIndex (0,7,9),true,(129041/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(49293/500000)⟩, ⟨areaIndex (3,7,9),true,(51527/500000)⟩, ⟨areaIndex (3,5,8),true,(6711/50000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[32, 6, 63],⟨areaIndex (2,3,8),false,(4753/8000)⟩⟩, .regular ⟨.polynomial 25,[64, 58, 6],⟨areaIndex (0,3,7),true,(35911/125000)⟩⟩,
   .regular ⟨.polynomial 26,[32, 10, 12],⟨areaIndex (0,3,7),false,(277521/500000)⟩⟩, .regular ⟨.polynomial 27,[17, 53, 49],⟨areaIndex (1,2,3),true,(56211/200000)⟩⟩,
   .regular ⟨.polynomial 28,[50, 47, 17],⟨areaIndex (2,3,4),true,(291201/1000000)⟩⟩, .regular ⟨.polynomial 29,[30, 51, 17],⟨areaIndex (2,5,7),false,(581961/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 47, 43],⟨areaIndex (2,4,5),true,(79067/250000)⟩⟩, .regular ⟨.polynomial 31,[48, 8, 43],⟨areaIndex (2,5,7),true,(146277/500000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 18, 43],⟨areaIndex (3,8,9),true,(148671/500000)⟩⟩, .support 33 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [68, 3] ⟨areaIndex (0,2,5),true,(120283/1000000)⟩,
   .regular ⟨.polynomial 34,[6],⟨areaIndex (1,2,5),true,(56211/200000)⟩⟩, .regular ⟨.polynomial 35,[50],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(56211/200000)⟩, ⟨areaIndex (0,2,5),true,(120283/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(148671/500000)⟩, ⟨areaIndex (2,5,7),true,(146277/500000)⟩, ⟨areaIndex (2,4,5),true,(79067/250000)⟩,
   ⟨areaIndex (2,5,7),false,(581961/1000000)⟩, ⟨areaIndex (2,3,4),true,(291201/1000000)⟩, ⟨areaIndex (1,2,3),true,(56211/200000)⟩,
   ⟨areaIndex (0,3,7),false,(277521/500000)⟩, ⟨areaIndex (0,3,7),true,(35911/125000)⟩, ⟨areaIndex (2,3,8),false,(4753/8000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[7],⟨areaIndex (2,4,5),false,(708799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[46, 62, 73, 82, 81, 9, 8],⟨areaIndex (2,3,8),true,(343831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[47, 63, 74, 83, 12, 64, 27],⟨areaIndex (3,7,8),true,(61819/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[47, 61, 13, 30, 47],⟨areaIndex (0,2,7),false,(99557/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[48, 62, 14, 31, 6, 4],⟨areaIndex (2,5,7),false,(100289/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[49, 63, 15, 32, 83, 12],⟨areaIndex (3,4,7),true,(55913/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[50, 64, 16, 33, 83, 65],⟨areaIndex (3,5,7),true,(141143/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[51, 65, 17, 34, 81, 63],⟨areaIndex (3,7,9),true,(103931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[52, 6, 83, 26, 81, 13, 59],⟨areaIndex (4,5,8),true,(116647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[18, 6, 78, 84, 83, 29],⟨areaIndex (0,8,9),true,(8619/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[52, 2, 30, 20, 93, 18, 75],⟨areaIndex (1,2,7),true,(123829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[53, 14, 1, 86, 53],⟨areaIndex (3,8,9),false,(556233/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(556233/1000000)⟩, ⟨areaIndex (1,2,7),true,(123829/1000000)⟩, ⟨areaIndex (0,8,9),true,(8619/62500)⟩,
   ⟨areaIndex (4,5,8),true,(116647/1000000)⟩, ⟨areaIndex (3,7,9),true,(103931/1000000)⟩, ⟨areaIndex (3,5,7),true,(141143/500000)⟩,
   ⟨areaIndex (3,4,7),true,(55913/500000)⟩, ⟨areaIndex (2,5,7),false,(100289/200000)⟩, ⟨areaIndex (0,2,7),false,(99557/200000)⟩,
   ⟨areaIndex (3,7,8),true,(61819/500000)⟩, ⟨areaIndex (2,3,8),true,(343831/1000000)⟩, ⟨areaIndex (2,4,5),false,(708799/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[50, 3, 33, 73, 20, 19, 71],⟨areaIndex (2,3,8),true,(174639/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[51, 4, 34, 74, 2, 68, 17],⟨areaIndex (2,7,8),true,(122899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[14, 7, 18, 72, 58, 91],⟨areaIndex (0,3,7),false,(489319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[15, 8, 19, 73, 15],⟨areaIndex (3,5,7),false,(260723/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[16, 30, 69, 3, 99, 28, 98],⟨areaIndex (0,1,8),true,(117923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[17, 31, 70, 4, 25, 18],⟨areaIndex (1,2,8),true,(2741/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[13, 66, 4, 71, 25, 69, 12],⟨areaIndex (3,4,8),true,(533/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[14, 67, 5, 72, 78, 12],⟨areaIndex (3,5,8),true,(6353/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[8, 67, 12, 17, 94, 10],⟨areaIndex (0,7,9),true,(141801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[9, 68, 13, 18, 29, 3, 86],⟨areaIndex (1,2,7),true,(2073/15625)⟩⟩,
   .regular ⟨.polynomial 0,[91, 8],⟨areaIndex (0,2,3),true,(722749/1000000)⟩⟩, .regular ⟨.polynomial 37,[98, 92, 20],⟨areaIndex (0,3,7),true,(154819/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(154819/500000)⟩, ⟨areaIndex (0,2,3),true,(722749/1000000)⟩, ⟨areaIndex (1,2,7),true,(2073/15625)⟩,
   ⟨areaIndex (0,7,9),true,(141801/1000000)⟩, ⟨areaIndex (3,5,8),true,(6353/31250)⟩, ⟨areaIndex (3,4,8),true,(533/4000)⟩,
   ⟨areaIndex (1,2,8),true,(2741/20000)⟩, ⟨areaIndex (0,1,8),true,(117923/1000000)⟩, ⟨areaIndex (3,5,7),false,(260723/500000)⟩,
   ⟨areaIndex (0,3,7),false,(489319/1000000)⟩, ⟨areaIndex (2,7,8),true,(122899/1000000)⟩, ⟨areaIndex (2,3,8),true,(174639/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[2, 86, 82],⟨areaIndex (1,2,3),true,(19917/62500)⟩⟩, .regular ⟨.polynomial 39,[83, 80, 19],⟨areaIndex (2,3,4),true,(148913/500000)⟩⟩,
   .regular ⟨.polynomial 40,[79, 12, 74],⟨areaIndex (2,5,7),true,(308899/1000000)⟩⟩, .regular ⟨.polynomial 5,[102, 6, 101, 96, 12],⟨areaIndex (0,8,9),true,(39713/250000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 1, 30, 86, 28],⟨areaIndex (0,2,7),true,(258481/1000000)⟩⟩, .regular ⟨.polynomial 9,[4, 2, 30, 87, 29],⟨areaIndex (1,2,7),true,(137349/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[108, 88, 6, 4, 74],⟨areaIndex (3,4,7),true,(4863/40000)⟩⟩, .regular ⟨.polynomial 11,[108, 89, 7, 90, 75],⟨areaIndex (3,5,7),true,(151501/500000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 88, 106, 90, 76],⟨areaIndex (3,7,9),true,(106299/1000000)⟩⟩, .regular ⟨.polynomial 41,[8, 84, 96, 7, 33],⟨areaIndex (1,3,4),true,(149959/500000)⟩⟩,
   .regular ⟨.polynomial 14,[35, 14, 97, 87, 34],⟨areaIndex (1,5,8),true,(73223/500000)⟩⟩, .regular ⟨.polynomial 42,[53, 83, 104, 88, 70],⟨areaIndex (0,5,8),true,(94913/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(94913/1000000)⟩, ⟨areaIndex (1,5,8),true,(73223/500000)⟩, ⟨areaIndex (1,3,4),true,(149959/500000)⟩,
   ⟨areaIndex (3,7,9),true,(106299/1000000)⟩, ⟨areaIndex (3,5,7),true,(151501/500000)⟩, ⟨areaIndex (3,4,7),true,(4863/40000)⟩,
   ⟨areaIndex (1,2,7),true,(137349/1000000)⟩, ⟨areaIndex (0,2,7),true,(258481/1000000)⟩, ⟨areaIndex (0,8,9),true,(39713/250000)⟩,
   ⟨areaIndex (2,5,7),true,(308899/1000000)⟩, ⟨areaIndex (2,3,4),true,(148913/500000)⟩, ⟨areaIndex (1,2,3),true,(19917/62500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 17,[95, 105, 9, 111, 94, 0, 20],⟨areaIndex (0,2,8),true,(54293/250000)⟩⟩, .regular ⟨.polynomial 43,[106, 93, 84, 14, 9, 95, 48],⟨areaIndex (0,7,9),true,(38139/250000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 91, 19, 39, 99, 97, 37],⟨areaIndex (1,3,8),true,(198973/1000000)⟩⟩, .regular ⟨.polynomial 44,[14, 30, 98, 100, 40, 20, 78],⟨areaIndex (2,4,8),true,(37951/250000)⟩⟩,
   .regular ⟨.polynomial 21,[17, 88, 98, 4, 16, 93, 36],⟨areaIndex (3,5,8),true,(21061/100000)⟩⟩, .regular ⟨.polynomial 23,[24, 116, 2],⟨areaIndex (0,1,3),true,(51237/125000)⟩⟩,
   .regular ⟨.polynomial 45,[86, 18, 100],⟨areaIndex (0,2,7),false,(95087/200000)⟩⟩, .regular ⟨.polynomial 24,[87, 6, 118],⟨areaIndex (2,3,8),false,(567901/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 113, 92],⟨areaIndex (0,5,7),true,(280913/1000000)⟩⟩, .regular ⟨.polynomial 27,[15, 107, 103],⟨areaIndex (1,2,3),true,(323349/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[107, 11, 37],⟨areaIndex (1,4,5),true,(356093/1000000)⟩⟩, .regular ⟨.polynomial 28,[105, 102, 16],⟨areaIndex (2,3,4),true,(12303/40000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(12303/40000)⟩, ⟨areaIndex (1,4,5),true,(356093/1000000)⟩, ⟨areaIndex (1,2,3),true,(323349/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(280913/1000000)⟩, ⟨areaIndex (2,3,8),false,(567901/1000000)⟩, ⟨areaIndex (0,2,7),false,(95087/200000)⟩,
   ⟨areaIndex (0,1,3),true,(51237/125000)⟩, ⟨areaIndex (3,5,8),true,(21061/100000)⟩, ⟨areaIndex (2,4,8),true,(37951/250000)⟩,
   ⟨areaIndex (1,3,8),true,(198973/1000000)⟩, ⟨areaIndex (0,7,9),true,(38139/250000)⟩, ⟨areaIndex (0,2,8),true,(54293/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 29,[48, 106, 21],⟨areaIndex (3,5,7),false,(505101/1000000)⟩⟩, .regular ⟨.polynomial 32,[46, 16, 96],⟨areaIndex (3,8,9),true,(322937/1000000)⟩⟩,
   .support 33 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [5, 45] ⟨areaIndex (0,2,5),true,(143217/1000000)⟩, .regular ⟨.polynomial 34,[5],⟨areaIndex (1,2,5),true,(323349/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[4],⟨areaIndex (2,4,5),false,(27697/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[99, 14, 128, 36, 126, 6, 104],⟨areaIndex (4,5,8),true,(2503/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[99, 115, 126, 37, 30, 116, 23],⟨areaIndex (3,7,8),true,(130519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[99, 113, 31, 26, 4, 55],⟨areaIndex (2,5,7),false,(475929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[100, 114, 32, 27, 134, 8],⟨areaIndex (3,4,7),true,(31253/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[42, 2, 126, 132, 131, 19],⟨areaIndex (0,8,9),true,(2514/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[43, 3, 127, 133, 15, 116],⟨areaIndex (2,7,8),false,(138519/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[101, 26, 21, 35, 142, 13, 124],⟨areaIndex (1,2,7),true,(34411/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(34411/250000)⟩, ⟨areaIndex (2,7,8),false,(138519/500000)⟩, ⟨areaIndex (0,8,9),true,(2514/15625)⟩,
   ⟨areaIndex (3,4,7),true,(31253/250000)⟩, ⟨areaIndex (2,5,7),false,(475929/1000000)⟩, ⟨areaIndex (3,7,8),true,(130519/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(2503/20000)⟩, ⟨areaIndex (2,4,5),false,(27697/40000)⟩, ⟨areaIndex (1,2,5),true,(323349/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(143217/1000000)⟩, ⟨areaIndex (3,8,9),true,(322937/1000000)⟩, ⟨areaIndex (3,5,7),false,(505101/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[102, 10, 2, 135, 102],⟨areaIndex (3,8,9),false,(533241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[99, 7, 26, 122, 15, 13, 120],⟨areaIndex (2,3,8),true,(46723/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[100, 8, 27, 123, 2, 117, 35],⟨areaIndex (2,7,8),true,(63819/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[63, 31, 36, 121, 107, 140],⟨areaIndex (0,3,7),false,(59187/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[64, 23, 117, 2, 147, 22, 146],⟨areaIndex (0,1,8),true,(125493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[65, 24, 118, 3, 19, 13],⟨areaIndex (1,2,8),true,(16641/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[10, 114, 3, 119, 18, 117, 9],⟨areaIndex (3,4,8),true,(2206/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[11, 115, 4, 120, 126, 35],⟨areaIndex (3,5,8),true,(218243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[7, 115, 35, 13, 142, 10],⟨areaIndex (0,7,9),true,(153111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[8, 116, 36, 14, 23, 3, 134],⟨areaIndex (1,2,7),true,(147807/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[139, 7],⟨areaIndex (0,2,3),true,(11367/15625)⟩⟩, .regular ⟨.polynomial 37,[146, 140, 16],⟨areaIndex (0,3,7),true,(316519/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(316519/1000000)⟩, ⟨areaIndex (0,2,3),true,(11367/15625)⟩, ⟨areaIndex (1,2,7),true,(147807/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(153111/1000000)⟩, ⟨areaIndex (3,5,8),true,(218243/1000000)⟩, ⟨areaIndex (3,4,8),true,(2206/15625)⟩,
   ⟨areaIndex (1,2,8),true,(16641/100000)⟩, ⟨areaIndex (0,1,8),true,(125493/1000000)⟩, ⟨areaIndex (0,3,7),false,(59187/125000)⟩,
   ⟨areaIndex (2,7,8),true,(63819/500000)⟩, ⟨areaIndex (2,3,8),true,(46723/125000)⟩, ⟨areaIndex (3,8,9),false,(533241/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 38,[2, 134, 130],⟨areaIndex (1,2,3),true,(333807/1000000)⟩⟩, .regular ⟨.polynomial 39,[131, 128, 16],⟨areaIndex (2,3,4),true,(77753/250000)⟩⟩,
   .regular ⟨.polynomial 48,[34, 127, 20],⟨areaIndex (2,4,5),true,(184977/500000)⟩⟩, .regular ⟨.polynomial 40,[128, 12, 123],⟨areaIndex (2,5,7),true,(156819/500000)⟩⟩,
   .regular ⟨.polynomial 5,[151, 7, 150, 145, 12],⟨areaIndex (0,8,9),true,(83191/500000)⟩⟩, .regular ⟨.polynomial 8,[6, 1, 26, 135, 77],⟨areaIndex (0,2,7),true,(33281/125000)⟩⟩,
   .regular ⟨.polynomial 9,[5, 2, 26, 136, 78],⟨areaIndex (1,2,7),true,(18573/125000)⟩⟩, .regular ⟨.polynomial 10,[157, 137, 7, 5, 123],⟨areaIndex (3,4,7),true,(64331/500000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 136, 154, 138, 124],⟨areaIndex (3,7,9),true,(107027/1000000)⟩⟩, .regular ⟨.polynomial 41,[8, 132, 144, 7, 81],⟨areaIndex (1,3,4),true,(156651/500000)⟩⟩,
   .regular ⟨.polynomial 14,[30, 14, 145, 135, 82],⟨areaIndex (1,5,8),true,(80627/500000)⟩⟩, .regular ⟨.polynomial 42,[46, 131, 152, 136, 24],⟨areaIndex (0,5,8),true,(52061/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(52061/500000)⟩, ⟨areaIndex (1,5,8),true,(80627/500000)⟩, ⟨areaIndex (1,3,4),true,(156651/500000)⟩,
   ⟨areaIndex (3,7,9),true,(107027/1000000)⟩, ⟨areaIndex (3,4,7),true,(64331/500000)⟩, ⟨areaIndex (1,2,7),true,(18573/125000)⟩,
   ⟨areaIndex (0,2,7),true,(33281/125000)⟩, ⟨areaIndex (0,8,9),true,(83191/500000)⟩, ⟨areaIndex (2,5,7),true,(156819/500000)⟩,
   ⟨areaIndex (2,4,5),true,(184977/500000)⟩, ⟨areaIndex (2,3,4),true,(77753/250000)⟩, ⟨areaIndex (1,2,3),true,(333807/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 49,[10, 0, 135, 47, 9, 159, 84],⟨areaIndex (0,4,8),true,(19181/200000)⟩⟩, .regular ⟨.polynomial 17,[144, 154, 9, 160, 143, 1, 36],⟨areaIndex (0,2,8),true,(14173/62500)⟩⟩,
   .regular ⟨.polynomial 43,[155, 142, 133, 15, 9, 144, 42],⟨areaIndex (0,7,9),true,(16161/100000)⟩⟩, .regular ⟨.polynomial 19,[5, 140, 20, 35, 148, 146, 34],⟨areaIndex (1,3,8),true,(5433/25000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 34, 147, 149, 36, 21, 127],⟨areaIndex (2,4,8),true,(2574/15625)⟩⟩, .regular ⟨.polynomial 21,[18, 137, 147, 5, 17, 142, 46],⟨areaIndex (3,5,8),true,(44917/200000)⟩⟩,
   .regular ⟨.polynomial 23,[25, 165, 2],⟨areaIndex (0,1,3),true,(435813/1000000)⟩⟩, .regular ⟨.polynomial 45,[135, 19, 149],⟨areaIndex (0,2,7),false,(234277/500000)⟩⟩,
   .regular ⟨.polynomial 24,[136, 6, 167],⟨areaIndex (2,3,8),false,(111661/200000)⟩⟩, .regular ⟨.polynomial 46,[9, 162, 141],⟨areaIndex (0,5,7),true,(145061/500000)⟩⟩,
   .regular ⟨.polynomial 27,[15, 156, 152],⟨areaIndex (1,2,3),true,(41823/125000)⟩⟩, .regular ⟨.polynomial 47,[156, 12, 41],⟨areaIndex (1,4,5),true,(94851/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(94851/250000)⟩, ⟨areaIndex (1,2,3),true,(41823/125000)⟩, ⟨areaIndex (0,5,7),true,(145061/500000)⟩,
   ⟨areaIndex (2,3,8),false,(111661/200000)⟩, ⟨areaIndex (0,2,7),false,(234277/500000)⟩, ⟨areaIndex (0,1,3),true,(435813/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(44917/200000)⟩, ⟨areaIndex (2,4,8),true,(2574/15625)⟩, ⟨areaIndex (1,3,8),true,(5433/25000)⟩,
   ⟨areaIndex (0,7,9),true,(16161/100000)⟩, ⟨areaIndex (0,2,8),true,(14173/62500)⟩, ⟨areaIndex (0,4,8),true,(19181/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 28,[154, 151, 16],⟨areaIndex (2,3,4),true,(157331/500000)⟩⟩, .regular ⟨.polynomial 29,[97, 155, 21],⟨areaIndex (3,5,7),false,(250181/500000)⟩⟩,
   .regular ⟨.polynomial 32,[43, 17, 145],⟨areaIndex (3,8,9),true,(165273/500000)⟩⟩, .support 33 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [5, 43] ⟨areaIndex (0,2,5),true,(38787/250000)⟩,
   .support 50 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [6, 36] ⟨areaIndex (0,3,5),true,(77919/500000)⟩, .regular ⟨.polynomial 34,[6],⟨areaIndex (1,2,5),true,(41823/125000)⟩⟩,
   .regular ⟨.polynomial 36,[5],⟨areaIndex (2,4,5),false,(342669/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[149, 15, 178, 38, 176, 7, 154],⟨areaIndex (4,5,8),true,(127999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[149, 165, 19, 39, 32, 166, 24],⟨areaIndex (3,7,8),true,(16663/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[149, 163, 33, 27, 5, 105],⟨areaIndex (2,5,7),false,(233779/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[150, 164, 34, 28, 184, 9],⟨areaIndex (3,4,7),true,(129977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[151, 165, 35, 29, 6, 166],⟨areaIndex (3,5,7),true,(154939/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(154939/500000)⟩, ⟨areaIndex (3,4,7),true,(129977/1000000)⟩, ⟨areaIndex (2,5,7),false,(233779/500000)⟩,
   ⟨areaIndex (3,7,8),true,(16663/125000)⟩, ⟨areaIndex (4,5,8),true,(127999/1000000)⟩, ⟨areaIndex (2,4,5),false,(342669/500000)⟩,
   ⟨areaIndex (1,2,5),true,(41823/125000)⟩, ⟨areaIndex (0,3,5),true,(77919/500000)⟩, ⟨areaIndex (0,2,5),true,(38787/250000)⟩,
   ⟨areaIndex (3,8,9),true,(165273/500000)⟩, ⟨areaIndex (3,5,7),false,(250181/500000)⟩, ⟨areaIndex (2,3,4),true,(157331/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[44, 3, 177, 183, 182, 21],⟨areaIndex (0,8,9),true,(168051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[45, 4, 178, 184, 17, 167],⟨areaIndex (2,7,8),false,(26623/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[152, 11, 1, 185, 152],⟨areaIndex (3,8,9),false,(263043/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[149, 7, 28, 172, 16, 14, 170],⟨areaIndex (2,3,8),true,(190379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[150, 8, 29, 173, 33, 167, 36],⟨areaIndex (2,7,8),true,(65147/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[113, 5, 37, 171, 196, 22, 195],⟨areaIndex (0,1,7),true,(211543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[114, 6, 38, 172, 158, 13],⟨areaIndex (0,3,7),false,(18737/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[115, 25, 168, 3, 198, 24, 197],⟨areaIndex (0,1,8),true,(2563/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[116, 26, 169, 4, 21, 14],⟨areaIndex (1,2,8),true,(43691/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[117, 27, 170, 5, 15, 180],⟨areaIndex (1,5,8),true,(166297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 166, 5, 171, 21, 169, 11],⟨areaIndex (3,4,8),true,(36111/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[8, 166, 38, 14, 24, 2, 184],⟨areaIndex (1,2,7),true,(7617/50000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(7617/50000)⟩, ⟨areaIndex (3,4,8),true,(36111/250000)⟩, ⟨areaIndex (1,5,8),true,(166297/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(43691/250000)⟩, ⟨areaIndex (0,1,8),true,(2563/20000)⟩, ⟨areaIndex (0,3,7),false,(18737/40000)⟩,
   ⟨areaIndex (0,1,7),true,(211543/1000000)⟩, ⟨areaIndex (2,7,8),true,(65147/500000)⟩, ⟨areaIndex (2,3,8),true,(190379/500000)⟩,
   ⟨areaIndex (3,8,9),false,(263043/500000)⟩, ⟨areaIndex (2,7,8),false,(26623/100000)⟩, ⟨areaIndex (0,8,9),true,(168051/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 0,[189, 7],⟨areaIndex (0,2,3),true,(22817/31250)⟩⟩, .regular ⟨.polynomial 51,[5, 196, 33],⟨areaIndex (0,1,3),true,(43847/100000)⟩⟩,
   .regular ⟨.polynomial 37,[197, 191, 17],⟨areaIndex (0,3,7),true,(39913/125000)⟩⟩, .regular ⟨.polynomial 38,[3, 185, 181],⟨areaIndex (1,2,3),true,(16917/50000)⟩⟩,
   .regular ⟨.polynomial 52,[185, 6, 20],⟨areaIndex (1,4,5),true,(12103/31250)⟩⟩, .regular ⟨.polynomial 39,[183, 180, 18],⟨areaIndex (2,3,4),true,(315977/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[37, 179, 22],⟨areaIndex (2,4,5),true,(77147/200000)⟩⟩, .regular ⟨.polynomial 40,[180, 14, 175],⟨areaIndex (2,5,7),true,(158147/500000)⟩⟩,
   .regular ⟨.polynomial 53,[6, 197, 14, 203, 13],⟨areaIndex (0,1,8),true,(32263/250000)⟩⟩, .regular ⟨.polynomial 5,[204, 42, 203, 198, 14],⟨areaIndex (0,8,9),true,(16987/100000)⟩⟩,
   .regular ⟨.polynomial 8,[9, 2, 30, 188, 130],⟨areaIndex (0,2,7),true,(4227/15625)⟩⟩, .regular ⟨.polynomial 10,[209, 189, 8, 5, 175],⟨areaIndex (3,4,7),true,(65727/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(65727/500000)⟩, ⟨areaIndex (0,2,7),true,(4227/15625)⟩, ⟨areaIndex (0,8,9),true,(16987/100000)⟩,
   ⟨areaIndex (0,1,8),true,(32263/250000)⟩, ⟨areaIndex (2,5,7),true,(158147/500000)⟩, ⟨areaIndex (2,4,5),true,(77147/200000)⟩,
   ⟨areaIndex (2,3,4),true,(315977/1000000)⟩, ⟨areaIndex (1,4,5),true,(12103/31250)⟩, ⟨areaIndex (1,2,3),true,(16917/50000)⟩,
   ⟨areaIndex (0,3,7),true,(39913/125000)⟩, ⟨areaIndex (0,1,3),true,(43847/100000)⟩, ⟨areaIndex (0,2,3),true,(22817/31250)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 13,[9, 188, 206, 190, 176],⟨areaIndex (3,7,9),true,(53661/500000)⟩⟩, .regular ⟨.polynomial 41,[9, 184, 196, 7, 133],⟨areaIndex (1,3,4),true,(159111/500000)⟩⟩,
   .regular ⟨.polynomial 42,[48, 182, 203, 187, 24],⟨areaIndex (0,5,8),true,(55851/500000)⟩⟩, .regular ⟨.polynomial 49,[9, 0, 186, 49, 8, 210, 135],⟨areaIndex (0,4,8),true,(101717/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[195, 205, 8, 211, 194, 1, 38],⟨areaIndex (0,2,8),true,(115409/500000)⟩⟩, .regular ⟨.polynomial 43,[206, 193, 184, 16, 7, 195, 44],⟨areaIndex (0,7,9),true,(165411/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 191, 19, 36, 199, 197, 35],⟨areaIndex (1,3,8),true,(224141/1000000)⟩⟩, .regular ⟨.polynomial 44,[15, 35, 198, 200, 37, 20, 178],⟨areaIndex (2,4,8),true,(84493/500000)⟩⟩,
   .regular ⟨.polynomial 21,[19, 188, 198, 5, 17, 193, 48],⟨areaIndex (3,5,8),true,(57617/250000)⟩⟩, .regular ⟨.polynomial 23,[12, 216, 2],⟨areaIndex (0,1,3),true,(446193/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[186, 19, 200],⟨areaIndex (0,2,7),false,(465769/1000000)⟩⟩, .regular ⟨.polynomial 24,[187, 6, 218],⟨areaIndex (2,3,8),false,(110851/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(110851/200000)⟩, ⟨areaIndex (0,2,7),false,(465769/1000000)⟩, ⟨areaIndex (0,1,3),true,(446193/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(57617/250000)⟩, ⟨areaIndex (2,4,8),true,(84493/500000)⟩, ⟨areaIndex (1,3,8),true,(224141/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(165411/1000000)⟩, ⟨areaIndex (0,2,8),true,(115409/500000)⟩, ⟨areaIndex (0,4,8),true,(101717/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(55851/500000)⟩, ⟨areaIndex (1,3,4),true,(159111/500000)⟩, ⟨areaIndex (3,7,9),true,(53661/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 46,[9, 213, 192],⟨areaIndex (0,5,7),true,(148851/500000)⟩⟩, .regular ⟨.polynomial 28,[203, 200, 13],⟨areaIndex (2,3,4),true,(158727/500000)⟩⟩,
   .regular ⟨.polynomial 29,[146, 204, 18],⟨areaIndex (3,5,7),false,(248853/500000)⟩⟩, .regular ⟨.polynomial 32,[42, 14, 194],⟨areaIndex (3,8,9),true,(166813/500000)⟩⟩,
   .support 33 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [3, 42] ⟨areaIndex (0,2,5),true,(80819/500000)⟩, .support 50 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [4, 34] ⟨areaIndex (0,3,5),true,(80693/500000)⟩,
   .regular ⟨.polynomial 34,[26],⟨areaIndex (1,2,5),true,(16917/50000)⟩⟩, .regular ⟨.polynomial 36,[5],⟨areaIndex (2,4,5),false,(341273/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[198, 13, 227, 23, 225, 27, 203],⟨areaIndex (4,5,8),true,(128963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[198, 214, 17, 24, 30, 215, 21],⟨areaIndex (3,7,8),true,(26899/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[198, 212, 31, 23, 5, 154],⟨areaIndex (2,5,7),false,(231997/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[199, 213, 32, 24, 233, 9],⟨areaIndex (3,4,7),true,(131991/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(131991/1000000)⟩, ⟨areaIndex (2,5,7),false,(231997/500000)⟩, ⟨areaIndex (3,7,8),true,(26899/200000)⟩,
   ⟨areaIndex (4,5,8),true,(128963/1000000)⟩, ⟨areaIndex (2,4,5),false,(341273/500000)⟩, ⟨areaIndex (1,2,5),true,(16917/50000)⟩,
   ⟨areaIndex (0,3,5),true,(80693/500000)⟩, ⟨areaIndex (0,2,5),true,(80819/500000)⟩, ⟨areaIndex (3,8,9),true,(166813/500000)⟩,
   ⟨areaIndex (3,5,7),false,(248853/500000)⟩, ⟨areaIndex (2,3,4),true,(158727/500000)⟩, ⟨areaIndex (0,5,7),true,(148851/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[200, 214, 33, 25, 6, 215],⟨areaIndex (3,5,7),true,(313047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,1, false⟩,[42, 3, 226, 232, 15, 43],⟨areaIndex (0,1,8),true,(26117/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[43, 4, 227, 233, 232, 20],⟨areaIndex (0,8,9),true,(273/1600)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[44, 5, 228, 234, 16, 217],⟨areaIndex (2,7,8),false,(6559/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[202, 12, 1, 235, 202],⟨areaIndex (3,8,9),false,(65439/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[199, 8, 43, 222, 37, 15, 220],⟨areaIndex (2,3,8),true,(191697/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[200, 9, 44, 223, 42, 217, 34],⟨areaIndex (2,7,8),true,(131353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[163, 6, 35, 221, 246, 21, 245],⟨areaIndex (0,1,7),true,(216167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[164, 7, 36, 222, 208, 14],⟨areaIndex (0,3,7),false,(93057/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[165, 24, 218, 3, 41, 14],⟨areaIndex (1,2,8),true,(17771/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[166, 25, 219, 4, 15, 229],⟨areaIndex (1,5,8),true,(84711/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 215, 4, 220, 21, 218, 11],⟨areaIndex (3,4,8),true,(145803/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(145803/1000000)⟩, ⟨areaIndex (1,5,8),true,(84711/500000)⟩, ⟨areaIndex (1,2,8),true,(17771/100000)⟩,
   ⟨areaIndex (0,3,7),false,(93057/200000)⟩, ⟨areaIndex (0,1,7),true,(216167/1000000)⟩, ⟨areaIndex (2,7,8),true,(131353/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(191697/500000)⟩, ⟨areaIndex (3,8,9),false,(65439/125000)⟩, ⟨areaIndex (2,7,8),false,(6559/25000)⟩,
   ⟨areaIndex (0,8,9),true,(273/1600)⟩, ⟨areaIndex (0,1,8),true,(26117/200000)⟩, ⟨areaIndex (3,5,7),true,(313047/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[7, 215, 35, 14, 44, 2, 233],⟨areaIndex (1,2,7),true,(153949/1000000)⟩⟩, .regular ⟨.polynomial 0,[238, 6],⟨areaIndex (0,2,3),true,(731203/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[12, 245, 31],⟨areaIndex (0,1,3),true,(223863/500000)⟩⟩, .regular ⟨.polynomial 37,[246, 240, 17],⟨areaIndex (0,3,7),true,(64099/200000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 234, 230],⟨areaIndex (1,2,3),true,(339949/1000000)⟩⟩, .regular ⟨.polynomial 52,[234, 6, 20],⟨areaIndex (1,4,5),true,(78277/200000)⟩⟩,
   .regular ⟨.polynomial 39,[232, 229, 18],⟨areaIndex (2,3,4),true,(317991/1000000)⟩⟩, .regular ⟨.polynomial 48,[35, 228, 22],⟨areaIndex (2,4,5),true,(390949/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[229, 13, 224],⟨areaIndex (2,5,7),true,(317353/1000000)⟩⟩, .regular ⟨.polynomial 53,[6, 246, 13, 252, 12],⟨areaIndex (0,1,8),true,(132697/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[253, 40, 252, 247, 13],⟨areaIndex (0,8,9),true,(2684/15625)⟩⟩, .regular ⟨.polynomial 8,[9, 2, 30, 237, 179],⟨areaIndex (0,2,7),true,(8513/31250)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(8513/31250)⟩, ⟨areaIndex (0,8,9),true,(2684/15625)⟩, ⟨areaIndex (0,1,8),true,(132697/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(317353/1000000)⟩, ⟨areaIndex (2,4,5),true,(390949/1000000)⟩, ⟨areaIndex (2,3,4),true,(317991/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(78277/200000)⟩, ⟨areaIndex (1,2,3),true,(339949/1000000)⟩, ⟨areaIndex (0,3,7),true,(64099/200000)⟩,
   ⟨areaIndex (0,1,3),true,(223863/500000)⟩, ⟨areaIndex (0,2,3),true,(731203/1000000)⟩, ⟨areaIndex (1,2,7),true,(153949/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 10,[258, 238, 8, 5, 224],⟨areaIndex (3,4,7),true,(132617/1000000)⟩⟩, .regular ⟨.polynomial 13,[9, 237, 255, 239, 225],⟨areaIndex (3,7,9),true,(13431/125000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 233, 245, 7, 182],⟨areaIndex (1,3,4),true,(160097/500000)⟩⟩, .regular ⟨.polynomial 42,[46, 231, 252, 236, 23],⟨areaIndex (0,5,8),true,(22957/200000)⟩⟩,
   .regular ⟨.polynomial 49,[9, 0, 235, 47, 8, 259, 184],⟨areaIndex (0,4,8),true,(25999/250000)⟩⟩, .regular ⟨.polynomial 17,[244, 254, 8, 260, 243, 1, 38],⟨areaIndex (0,2,8),true,(29103/125000)⟩⟩,
   .regular ⟨.polynomial 43,[255, 242, 233, 16, 7, 244, 42],⟨areaIndex (0,7,9),true,(83559/500000)⟩⟩, .regular ⟨.polynomial 19,[4, 240, 19, 36, 248, 246, 35],⟨areaIndex (1,3,8),true,(45359/200000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 35, 247, 249, 37, 20, 227],⟨areaIndex (2,4,8),true,(170537/1000000)⟩⟩, .regular ⟨.polynomial 21,[19, 237, 247, 5, 17, 242, 46],⟨areaIndex (3,5,8),true,(232911/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[12, 265, 2],⟨areaIndex (0,1,3),true,(113123/250000)⟩⟩, .regular ⟨.polynomial 45,[235, 19, 249],⟨areaIndex (0,2,7),false,(232289/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(232289/500000)⟩, ⟨areaIndex (0,1,3),true,(113123/250000)⟩, ⟨areaIndex (3,5,8),true,(232911/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(170537/1000000)⟩, ⟨areaIndex (1,3,8),true,(45359/200000)⟩, ⟨areaIndex (0,7,9),true,(83559/500000)⟩,
   ⟨areaIndex (0,2,8),true,(29103/125000)⟩, ⟨areaIndex (0,4,8),true,(25999/250000)⟩, ⟨areaIndex (0,5,8),true,(22957/200000)⟩,
   ⟨areaIndex (1,3,4),true,(160097/500000)⟩, ⟨areaIndex (3,7,9),true,(13431/125000)⟩, ⟨areaIndex (3,4,7),true,(132617/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 24,[236, 6, 267],⟨areaIndex (2,3,8),false,(552249/1000000)⟩⟩, .regular ⟨.polynomial 46,[9, 262, 241],⟨areaIndex (0,5,7),true,(60157/200000)⟩⟩,
   .regular ⟨.polynomial 28,[252, 249, 13],⟨areaIndex (2,3,4),true,(318617/1000000)⟩⟩, .regular ⟨.polynomial 29,[195, 253, 18],⟨areaIndex (3,5,7),false,(496647/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[42, 14, 243],⟨areaIndex (3,8,9),true,(334943/1000000)⟩⟩, .support 33 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [3, 42] ⟨areaIndex (0,2,5),true,(4109/25000)⟩,
   .support 50 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [4, 33] ⟨areaIndex (0,3,5),true,(8199/50000)⟩, .regular ⟨.polynomial 34,[26],⟨areaIndex (1,2,5),true,(339949/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[5],⟨areaIndex (2,4,5),false,(681383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[247, 13, 276, 23, 274, 27, 252],⟨areaIndex (4,5,8),true,(129463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[247, 263, 17, 24, 30, 264, 21],⟨areaIndex (3,7,8),true,(67571/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[247, 261, 31, 23, 5, 203],⟨areaIndex (2,5,7),false,(18499/40000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(18499/40000)⟩, ⟨areaIndex (3,7,8),true,(67571/500000)⟩, ⟨areaIndex (4,5,8),true,(129463/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(681383/1000000)⟩, ⟨areaIndex (1,2,5),true,(339949/1000000)⟩, ⟨areaIndex (0,3,5),true,(8199/50000)⟩,
   ⟨areaIndex (0,2,5),true,(4109/25000)⟩, ⟨areaIndex (3,8,9),true,(334943/1000000)⟩, ⟨areaIndex (3,5,7),false,(496647/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(318617/1000000)⟩, ⟨areaIndex (0,5,7),true,(60157/200000)⟩, ⟨areaIndex (2,3,8),false,(552249/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[248, 262, 32, 24, 282, 9],⟨areaIndex (3,4,7),true,(66423/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[249, 263, 33, 25, 6, 264],⟨areaIndex (3,5,7),true,(157213/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,1, false⟩,[41, 3, 275, 281, 15, 42],⟨areaIndex (0,1,8),true,(133649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[42, 4, 276, 282, 281, 20],⟨areaIndex (0,8,9),true,(86059/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[43, 5, 277, 283, 16, 266],⟨areaIndex (2,7,8),false,(260273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[251, 12, 1, 284, 251],⟨areaIndex (3,8,9),false,(522019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[248, 8, 43, 271, 37, 15, 269],⟨areaIndex (2,3,8),true,(384503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[249, 9, 44, 272, 42, 266, 34],⟨areaIndex (2,7,8),true,(4119/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[212, 6, 35, 270, 295, 21, 294],⟨areaIndex (0,1,7),true,(218783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[213, 7, 36, 271, 257, 14],⟨areaIndex (0,3,7),false,(231997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[214, 24, 267, 3, 41, 14],⟨areaIndex (1,2,8),true,(17897/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[215, 25, 268, 4, 15, 278],⟨areaIndex (1,5,8),true,(85373/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(85373/500000)⟩, ⟨areaIndex (1,2,8),true,(17897/100000)⟩, ⟨areaIndex (0,3,7),false,(231997/500000)⟩,
   ⟨areaIndex (0,1,7),true,(218783/1000000)⟩, ⟨areaIndex (2,7,8),true,(4119/31250)⟩, ⟨areaIndex (2,3,8),true,(384503/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(522019/1000000)⟩, ⟨areaIndex (2,7,8),false,(260273/1000000)⟩, ⟨areaIndex (0,8,9),true,(86059/500000)⟩,
   ⟨areaIndex (0,1,8),true,(133649/1000000)⟩, ⟨areaIndex (3,5,7),true,(157213/500000)⟩, ⟨areaIndex (3,4,7),true,(66423/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 264, 4, 269, 21, 267, 11],⟨areaIndex (3,4,8),true,(73191/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[7, 264, 35, 14, 44, 2, 282],⟨areaIndex (1,2,7),true,(15469/100000)⟩⟩,
   .regular ⟨.polynomial 0,[287, 6],⟨areaIndex (0,2,3),true,(365829/500000)⟩⟩, .regular ⟨.polynomial 51,[12, 294, 31],⟨areaIndex (0,1,3),true,(113361/250000)⟩⟩,
   .regular ⟨.polynomial 37,[295, 289, 17],⟨areaIndex (0,3,7),true,(160571/500000)⟩⟩, .regular ⟨.polynomial 38,[3, 283, 279],⟨areaIndex (1,2,3),true,(34069/100000)⟩⟩,
   .regular ⟨.polynomial 52,[283, 6, 20],⟨areaIndex (1,4,5),true,(393209/1000000)⟩⟩, .regular ⟨.polynomial 39,[281, 278, 18],⟨areaIndex (2,3,4),true,(159423/500000)⟩⟩,
   .regular ⟨.polynomial 48,[35, 277, 22],⟨areaIndex (2,4,5),true,(393/1000)⟩⟩, .regular ⟨.polynomial 40,[278, 13, 273],⟨areaIndex (2,5,7),true,(19863/62500)⟩⟩,
   .regular ⟨.polynomial 53,[6, 295, 13, 301, 12],⟨areaIndex (0,1,8),true,(8421/62500)⟩⟩, .regular ⟨.polynomial 5,[302, 40, 301, 296, 13],⟨areaIndex (0,8,9),true,(172597/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(172597/1000000)⟩, ⟨areaIndex (0,1,8),true,(8421/62500)⟩, ⟨areaIndex (2,5,7),true,(19863/62500)⟩,
   ⟨areaIndex (2,4,5),true,(393/1000)⟩, ⟨areaIndex (2,3,4),true,(159423/500000)⟩, ⟨areaIndex (1,4,5),true,(393209/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(34069/100000)⟩, ⟨areaIndex (0,3,7),true,(160571/500000)⟩, ⟨areaIndex (0,1,3),true,(113361/250000)⟩,
   ⟨areaIndex (0,2,3),true,(365829/500000)⟩, ⟨areaIndex (1,2,7),true,(15469/100000)⟩, ⟨areaIndex (3,4,8),true,(73191/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 8,[9, 2, 30, 286, 228],⟨areaIndex (0,2,7),true,(273221/1000000)⟩⟩, .regular ⟨.polynomial 10,[307, 287, 8, 5, 273],⟨areaIndex (3,4,7),true,(33291/250000)⟩⟩,
   .regular ⟨.polynomial 13,[9, 286, 304, 288, 274],⟨areaIndex (3,7,9),true,(107517/1000000)⟩⟩, .regular ⟨.polynomial 41,[9, 282, 294, 7, 231],⟨areaIndex (1,3,4),true,(321037/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[46, 280, 301, 285, 23],⟨areaIndex (0,5,8),true,(58211/500000)⟩⟩, .regular ⟨.polynomial 49,[9, 0, 284, 47, 8, 308, 233],⟨areaIndex (0,4,8),true,(13137/125000)⟩⟩,
   .regular ⟨.polynomial 17,[293, 303, 8, 309, 292, 1, 38],⟨areaIndex (0,2,8),true,(14607/62500)⟩⟩, .regular ⟨.polynomial 43,[304, 291, 282, 16, 7, 293, 42],⟨areaIndex (0,7,9),true,(8397/50000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 289, 19, 36, 297, 295, 35],⟨areaIndex (1,3,8),true,(22793/100000)⟩⟩, .regular ⟨.polynomial 44,[15, 35, 296, 298, 37, 20, 276],⟨areaIndex (2,4,8),true,(171241/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[19, 286, 296, 5, 17, 291, 46],⟨areaIndex (3,5,8),true,(29257/125000)⟩⟩, .regular ⟨.polynomial 23,[12, 314, 2],⟨areaIndex (0,1,3),true,(227833/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(227833/500000)⟩, ⟨areaIndex (3,5,8),true,(29257/125000)⟩, ⟨areaIndex (2,4,8),true,(171241/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(22793/100000)⟩, ⟨areaIndex (0,7,9),true,(8397/50000)⟩, ⟨areaIndex (0,2,8),true,(14607/62500)⟩,
   ⟨areaIndex (0,4,8),true,(13137/125000)⟩, ⟨areaIndex (0,5,8),true,(58211/500000)⟩, ⟨areaIndex (1,3,4),true,(321037/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(107517/1000000)⟩, ⟨areaIndex (3,4,7),true,(33291/250000)⟩, ⟨areaIndex (0,2,7),true,(273221/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 45,[284, 19, 298],⟨areaIndex (0,2,7),false,(463931/1000000)⟩⟩, .regular ⟨.polynomial 24,[285, 6, 316],⟨areaIndex (2,3,8),false,(551361/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[9, 311, 290],⟨areaIndex (0,5,7),true,(151211/500000)⟩⟩, .regular ⟨.polynomial 28,[301, 298, 13],⟨areaIndex (2,3,4),true,(79791/250000)⟩⟩,
   .regular ⟨.polynomial 29,[244, 302, 18],⟨areaIndex (3,5,7),false,(7753/15625)⟩⟩, .regular ⟨.polynomial 32,[42, 14, 292],⟨areaIndex (3,8,9),true,(335659/1000000)⟩⟩,
   .support 33 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [3, 42] ⟨areaIndex (0,2,5),true,(165703/1000000)⟩, .support 50 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [4, 33] ⟨areaIndex (0,3,5),true,(82627/500000)⟩,
   .regular ⟨.polynomial 34,[26],⟨areaIndex (1,2,5),true,(34069/100000)⟩⟩, .regular ⟨.polynomial 36,[5],⟨areaIndex (2,4,5),false,(170209/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[296, 13, 325, 23, 323, 27, 301],⟨areaIndex (4,5,8),true,(64843/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[296, 312, 17, 24, 30, 313, 21],⟨areaIndex (3,7,8),true,(33871/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(33871/250000)⟩, ⟨areaIndex (4,5,8),true,(64843/500000)⟩, ⟨areaIndex (2,4,5),false,(170209/250000)⟩,
   ⟨areaIndex (1,2,5),true,(34069/100000)⟩, ⟨areaIndex (0,3,5),true,(82627/500000)⟩, ⟨areaIndex (0,2,5),true,(165703/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(335659/1000000)⟩, ⟨areaIndex (3,5,7),false,(7753/15625)⟩, ⟨areaIndex (2,3,4),true,(79791/250000)⟩,
   ⟨areaIndex (0,5,7),true,(151211/500000)⟩, ⟨areaIndex (2,3,8),false,(551361/1000000)⟩, ⟨areaIndex (0,2,7),false,(463931/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,1,5, false⟩,[296, 310, 31, 23, 334, 292, 291],⟨areaIndex (1,5,7),false,(31883/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[297, 311, 32, 24, 6, 253],⟨areaIndex (2,5,7),false,(92333/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[298, 312, 33, 25, 332, 10],⟨areaIndex (3,4,7),true,(133281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[299, 313, 34, 26, 7, 314],⟨areaIndex (3,5,7),true,(7879/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,1, false⟩,[42, 4, 325, 331, 16, 43],⟨areaIndex (0,1,8),true,(67591/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[43, 5, 326, 332, 331, 21],⟨areaIndex (0,8,9),true,(172761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[44, 6, 327, 333, 17, 316],⟨areaIndex (2,7,8),false,(64829/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[301, 13, 1, 334, 301],⟨areaIndex (3,8,9),false,(16293/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[298, 9, 44, 321, 38, 16, 319],⟨areaIndex (2,3,8),true,(192511/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[299, 10, 45, 322, 43, 316, 35],⟨areaIndex (2,7,8),true,(132013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[262, 6, 36, 320, 345, 22, 344],⟨areaIndex (0,1,7),true,(55019/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[263, 7, 37, 321, 307, 15],⟨areaIndex (0,3,7),false,(463423/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(463423/1000000)⟩, ⟨areaIndex (0,1,7),true,(55019/250000)⟩, ⟨areaIndex (2,7,8),true,(132013/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(192511/500000)⟩, ⟨areaIndex (3,8,9),false,(16293/31250)⟩, ⟨areaIndex (2,7,8),false,(64829/250000)⟩,
   ⟨areaIndex (0,8,9),true,(172761/1000000)⟩, ⟨areaIndex (0,1,8),true,(67591/500000)⟩, ⟨areaIndex (3,5,7),true,(7879/25000)⟩,
   ⟨areaIndex (3,4,7),true,(133281/1000000)⟩, ⟨areaIndex (2,5,7),false,(92333/200000)⟩, ⟨areaIndex (1,5,7),false,(31883/40000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[264, 25, 317, 3, 42, 15],⟨areaIndex (1,2,8),true,(44889/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[265, 26, 318, 4, 16, 328],⟨areaIndex (1,5,8),true,(85683/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 314, 4, 319, 22, 317, 11],⟨areaIndex (3,4,8),true,(146673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[7, 314, 36, 15, 45, 2, 332],⟨areaIndex (1,2,7),true,(15503/100000)⟩⟩,
   .regular ⟨.polynomial 0,[337, 6],⟨areaIndex (0,2,3),true,(731863/1000000)⟩⟩, .regular ⟨.polynomial 51,[12, 344, 32],⟨areaIndex (0,1,3),true,(28507/62500)⟩⟩,
   .regular ⟨.polynomial 37,[345, 339, 18],⟨areaIndex (0,3,7),true,(80371/250000)⟩⟩, .regular ⟨.polynomial 38,[3, 333, 329],⟨areaIndex (1,2,3),true,(34103/100000)⟩⟩,
   .regular ⟨.polynomial 52,[333, 6, 21],⟨areaIndex (1,4,5),true,(98513/250000)⟩⟩, .regular ⟨.polynomial 39,[331, 328, 18],⟨areaIndex (2,3,4),true,(319281/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[36, 327, 23],⟨areaIndex (2,4,5),true,(393927/1000000)⟩⟩, .regular ⟨.polynomial 40,[328, 13, 323],⟨areaIndex (2,5,7),true,(318013/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(318013/1000000)⟩, ⟨areaIndex (2,4,5),true,(393927/1000000)⟩, ⟨areaIndex (2,3,4),true,(319281/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(98513/250000)⟩, ⟨areaIndex (1,2,3),true,(34103/100000)⟩, ⟨areaIndex (0,3,7),true,(80371/250000)⟩,
   ⟨areaIndex (0,1,3),true,(28507/62500)⟩, ⟨areaIndex (0,2,3),true,(731863/1000000)⟩, ⟨areaIndex (1,2,7),true,(15503/100000)⟩,
   ⟨areaIndex (3,4,8),true,(146673/1000000)⟩, ⟨areaIndex (1,5,8),true,(85683/500000)⟩, ⟨areaIndex (1,2,8),true,(44889/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 53,[6, 345, 13, 351, 12],⟨areaIndex (0,1,8),true,(135697/1000000)⟩⟩, .regular ⟨.polynomial 5,[352, 41, 351, 346, 13],⟨areaIndex (0,8,9),true,(86487/500000)⟩⟩,
   .regular ⟨.polynomial 8,[9, 2, 31, 336, 278],⟨areaIndex (0,2,7),true,(68399/250000)⟩⟩, .regular ⟨.polynomial 10,[357, 337, 8, 5, 323],⟨areaIndex (3,4,7),true,(16681/125000)⟩⟩,
   .regular ⟨.polynomial 13,[9, 336, 354, 338, 324],⟨areaIndex (3,7,9),true,(107553/1000000)⟩⟩, .regular ⟨.polynomial 41,[9, 332, 344, 7, 281],⟨areaIndex (1,3,4),true,(160731/500000)⟩⟩,
   .regular ⟨.polynomial 54,[364, 6, 39, 33, 29],⟨areaIndex (0,2,5),true,(166367/1000000)⟩⟩, .regular ⟨.polynomial 42,[48, 331, 352, 336, 24],⟨areaIndex (0,5,8),true,(11717/100000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 0, 335, 49, 9, 359, 284],⟨areaIndex (0,4,8),true,(105601/1000000)⟩⟩, .regular ⟨.polynomial 17,[344, 354, 9, 360, 343, 1, 40],⟨areaIndex (0,2,8),true,(46821/200000)⟩⟩,
   .regular ⟨.polynomial 43,[355, 342, 333, 17, 8, 344, 44],⟨areaIndex (0,7,9),true,(42077/250000)⟩⟩, .regular ⟨.polynomial 19,[5, 340, 20, 38, 348, 346, 37],⟨areaIndex (1,3,8),true,(57119/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(57119/250000)⟩, ⟨areaIndex (0,7,9),true,(42077/250000)⟩, ⟨areaIndex (0,2,8),true,(46821/200000)⟩,
   ⟨areaIndex (0,4,8),true,(105601/1000000)⟩, ⟨areaIndex (0,5,8),true,(11717/100000)⟩, ⟨areaIndex (0,2,5),true,(166367/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(160731/500000)⟩, ⟨areaIndex (3,7,9),true,(107553/1000000)⟩, ⟨areaIndex (3,4,7),true,(16681/125000)⟩,
   ⟨areaIndex (0,2,7),true,(68399/250000)⟩, ⟨areaIndex (0,8,9),true,(86487/500000)⟩, ⟨areaIndex (0,1,8),true,(135697/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 44,[16, 37, 347, 349, 39, 21, 327],⟨areaIndex (2,4,8),true,(42893/250000)⟩⟩, .regular ⟨.polynomial 21,[20, 337, 347, 5, 18, 342, 48],⟨areaIndex (3,5,8),true,(117321/500000)⟩⟩,
   .regular ⟨.polynomial 23,[13, 365, 2],⟨areaIndex (0,1,3),true,(457173/1000000)⟩⟩, .regular ⟨.polynomial 45,[335, 20, 349],⟨areaIndex (0,2,7),false,(463589/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[336, 6, 367],⟨areaIndex (2,3,8),false,(68871/125000)⟩⟩, .regular ⟨.polynomial 46,[9, 362, 341],⟨areaIndex (0,5,7),true,(30317/100000)⟩⟩,
   .regular ⟨.polynomial 28,[352, 349, 14],⟨areaIndex (2,3,4),true,(39931/125000)⟩⟩, .regular ⟨.polynomial 29,[295, 353, 19],⟨areaIndex (3,5,7),false,(495987/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[44, 15, 343],⟨areaIndex (3,8,9),true,(336037/1000000)⟩⟩, .support 50 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [3, 33] ⟨areaIndex (0,3,5),true,(20729/125000)⟩,
   .regular ⟨.polynomial 34,[26],⟨areaIndex (1,2,5),true,(34103/100000)⟩⟩, .regular ⟨.polynomial 36,[4],⟨areaIndex (2,4,5),false,(85069/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(85069/125000)⟩, ⟨areaIndex (1,2,5),true,(34103/100000)⟩, ⟨areaIndex (0,3,5),true,(20729/125000)⟩,
   ⟨areaIndex (3,8,9),true,(336037/1000000)⟩, ⟨areaIndex (3,5,7),false,(495987/1000000)⟩, ⟨areaIndex (2,3,4),true,(39931/125000)⟩,
   ⟨areaIndex (0,5,7),true,(30317/100000)⟩, ⟨areaIndex (2,3,8),false,(68871/125000)⟩, ⟨areaIndex (0,2,7),false,(463589/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(457173/1000000)⟩, ⟨areaIndex (3,5,8),true,(117321/500000)⟩, ⟨areaIndex (2,4,8),true,(42893/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[346, 12, 375, 23, 373, 27, 351],⟨areaIndex (4,5,8),true,(129789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[346, 362, 16, 24, 30, 363, 21],⟨areaIndex (3,7,8),true,(67829/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,1,5, false⟩,[346, 360, 31, 23, 384, 342, 341],⟨areaIndex (1,5,7),false,(12453/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[347, 361, 32, 24, 20, 303],⟨areaIndex (2,5,7),false,(461241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[348, 362, 33, 25, 382, 9],⟨areaIndex (3,4,7),true,(133509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[349, 363, 34, 26, 7, 364],⟨areaIndex (3,5,7),true,(315539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,1, false⟩,[42, 4, 375, 381, 15, 43],⟨areaIndex (0,1,8),true,(13591/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[43, 5, 376, 382, 381, 20],⟨areaIndex (0,8,9),true,(21631/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[44, 6, 377, 383, 16, 366],⟨areaIndex (2,7,8),false,(12943/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[351, 12, 1, 384, 351],⟨areaIndex (3,8,9),false,(521089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[348, 9, 44, 371, 38, 15, 369],⟨areaIndex (2,3,8),true,(385283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[349, 10, 45, 372, 43, 366, 35],⟨areaIndex (2,7,8),true,(132107/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(132107/1000000)⟩, ⟨areaIndex (2,3,8),true,(385283/1000000)⟩, ⟨areaIndex (3,8,9),false,(521089/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(12943/50000)⟩, ⟨areaIndex (0,8,9),true,(21631/125000)⟩, ⟨areaIndex (0,1,8),true,(13591/100000)⟩,
   ⟨areaIndex (3,5,7),true,(315539/1000000)⟩, ⟨areaIndex (3,4,7),true,(133509/1000000)⟩, ⟨areaIndex (2,5,7),false,(461241/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(12453/15625)⟩, ⟨areaIndex (3,7,8),true,(67829/500000)⟩, ⟨areaIndex (4,5,8),true,(129789/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[312, 6, 36, 370, 395, 21, 394],⟨areaIndex (0,1,7),true,(110343/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[313, 7, 37, 371, 357, 15],⟨areaIndex (0,3,7),false,(92633/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[314, 24, 367, 3, 42, 15],⟨areaIndex (1,2,8),true,(179833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[315, 25, 368, 4, 16, 378],⟨areaIndex (1,5,8),true,(85837/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 364, 4, 369, 21, 367, 11],⟨areaIndex (3,4,8),true,(73413/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[7, 364, 36, 15, 45, 2, 382],⟨areaIndex (1,2,7),true,(38797/250000)⟩⟩,
   .regular ⟨.polynomial 0,[387, 6],⟨areaIndex (0,2,3),true,(731957/1000000)⟩⟩, .regular ⟨.polynomial 51,[12, 394, 31],⟨areaIndex (0,1,3),true,(228693/500000)⟩⟩,
   .regular ⟨.polynomial 37,[395, 389, 18],⟨areaIndex (0,3,7),true,(160829/500000)⟩⟩, .regular ⟨.polynomial 38,[3, 383, 379],⟨areaIndex (1,2,3),true,(85297/250000)⟩⟩,
   .regular ⟨.polynomial 52,[383, 6, 21],⟨areaIndex (1,4,5),true,(394463/1000000)⟩⟩, .regular ⟨.polynomial 39,[381, 378, 18],⟨areaIndex (2,3,4),true,(319509/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(319509/1000000)⟩, ⟨areaIndex (1,4,5),true,(394463/1000000)⟩, ⟨areaIndex (1,2,3),true,(85297/250000)⟩,
   ⟨areaIndex (0,3,7),true,(160829/500000)⟩, ⟨areaIndex (0,1,3),true,(228693/500000)⟩, ⟨areaIndex (0,2,3),true,(731957/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(38797/250000)⟩, ⟨areaIndex (3,4,8),true,(73413/500000)⟩, ⟨areaIndex (1,5,8),true,(85837/500000)⟩,
   ⟨areaIndex (1,2,8),true,(179833/1000000)⟩, ⟨areaIndex (0,3,7),false,(92633/200000)⟩, ⟨areaIndex (0,1,7),true,(110343/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 48,[35, 377, 23],⟨areaIndex (2,4,5),true,(394361/1000000)⟩⟩, .regular ⟨.polynomial 40,[378, 13, 373],⟨areaIndex (2,5,7),true,(318107/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[6, 395, 13, 401, 12],⟨areaIndex (0,1,8),true,(136151/1000000)⟩⟩, .regular ⟨.polynomial 5,[402, 40, 401, 396, 13],⟨areaIndex (0,8,9),true,(21643/125000)⟩⟩,
   .regular ⟨.polynomial 8,[9, 2, 45, 386, 328],⟨areaIndex (0,2,7),true,(273773/1000000)⟩⟩, .regular ⟨.polynomial 10,[407, 387, 8, 5, 373],⟨areaIndex (3,4,7),true,(66797/500000)⟩⟩,
   .regular ⟨.polynomial 13,[9, 386, 404, 388, 374],⟨areaIndex (3,7,9),true,(26893/250000)⟩⟩, .regular ⟨.polynomial 41,[9, 382, 394, 7, 331],⟨areaIndex (1,3,4),true,(321683/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[414, 6, 38, 33, 29],⟨areaIndex (0,2,5),true,(41711/250000)⟩⟩, .regular ⟨.polynomial 42,[47, 381, 402, 386, 24],⟨areaIndex (0,5,8),true,(58759/500000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 0, 385, 48, 9, 409, 334],⟨areaIndex (0,4,8),true,(52919/500000)⟩⟩, .regular ⟨.polynomial 17,[394, 404, 9, 410, 393, 1, 39],⟨areaIndex (0,2,8),true,(46857/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(46857/200000)⟩, ⟨areaIndex (0,4,8),true,(52919/500000)⟩, ⟨areaIndex (0,5,8),true,(58759/500000)⟩,
   ⟨areaIndex (0,2,5),true,(41711/250000)⟩, ⟨areaIndex (1,3,4),true,(321683/1000000)⟩, ⟨areaIndex (3,7,9),true,(26893/250000)⟩,
   ⟨areaIndex (3,4,7),true,(66797/500000)⟩, ⟨areaIndex (0,2,7),true,(273773/1000000)⟩, ⟨areaIndex (0,8,9),true,(21643/125000)⟩,
   ⟨areaIndex (0,1,8),true,(136151/1000000)⟩, ⟨areaIndex (2,5,7),true,(318107/1000000)⟩, ⟨areaIndex (2,4,5),true,(394361/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 43,[405, 392, 383, 17, 8, 394, 43],⟨areaIndex (0,7,9),true,(168473/1000000)⟩⟩, .regular ⟨.polynomial 19,[5, 390, 20, 38, 398, 396, 37],⟨areaIndex (1,3,8),true,(14297/62500)⟩⟩,
   .regular ⟨.polynomial 44,[16, 37, 397, 399, 39, 21, 377],⟨areaIndex (2,4,8),true,(171731/1000000)⟩⟩, .regular ⟨.polynomial 21,[20, 387, 397, 5, 18, 392, 47],⟨areaIndex (3,5,8),true,(234939/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[13, 415, 2],⟨areaIndex (0,1,3),true,(457903/1000000)⟩⟩, .regular ⟨.polynomial 45,[385, 20, 399],⟨areaIndex (0,2,7),false,(92683/200000)⟩⟩,
   .regular ⟨.polynomial 24,[386, 6, 417],⟨areaIndex (2,3,8),false,(137697/250000)⟩⟩, .regular ⟨.polynomial 46,[9, 412, 391],⟨areaIndex (0,5,7),true,(151759/500000)⟩⟩,
   .regular ⟨.polynomial 28,[402, 399, 14],⟨areaIndex (2,3,4),true,(159797/500000)⟩⟩, .regular ⟨.polynomial 29,[345, 403, 19],⟨areaIndex (3,5,7),false,(495893/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[44, 15, 393],⟨areaIndex (3,8,9),true,(33623/100000)⟩⟩, .support 50 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [3, 33] ⟨areaIndex (0,3,5),true,(166099/1000000)⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(166099/1000000)⟩, ⟨areaIndex (3,8,9),true,(33623/100000)⟩, ⟨areaIndex (3,5,7),false,(495893/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(159797/500000)⟩, ⟨areaIndex (0,5,7),true,(151759/500000)⟩, ⟨areaIndex (2,3,8),false,(137697/250000)⟩,
   ⟨areaIndex (0,2,7),false,(92683/200000)⟩, ⟨areaIndex (0,1,3),true,(457903/1000000)⟩, ⟨areaIndex (3,5,8),true,(234939/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(171731/1000000)⟩, ⟨areaIndex (1,3,8),true,(14297/62500)⟩, ⟨areaIndex (0,7,9),true,(168473/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 34,[26],⟨areaIndex (1,2,5),true,(85297/250000)⟩⟩, .regular ⟨.polynomial 36,[4],⟨areaIndex (2,4,5),false,(340203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[396, 12, 425, 23, 423, 27, 401],⟨areaIndex (4,5,8),true,(129839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[396, 412, 16, 24, 30, 413, 21],⟨areaIndex (3,7,8),true,(27149/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,1,5, false⟩,[396, 410, 31, 23, 434, 392, 391],⟨areaIndex (1,5,7),false,(15939/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[397, 411, 32, 24, 20, 353],⟨areaIndex (2,5,7),false,(461011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[398, 412, 33, 25, 432, 9],⟨areaIndex (3,4,7),true,(66813/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[399, 413, 34, 26, 7, 414],⟨areaIndex (3,5,7),true,(19733/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,1, false⟩,[42, 4, 425, 431, 15, 43],⟨areaIndex (0,1,8),true,(27251/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[43, 5, 426, 432, 431, 20],⟨areaIndex (0,8,9),true,(86589/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[44, 6, 427, 433, 16, 416],⟨areaIndex (2,7,8),false,(258641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[401, 12, 1, 434, 401],⟨areaIndex (3,8,9),false,(520959/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(520959/1000000)⟩, ⟨areaIndex (2,7,8),false,(258641/1000000)⟩, ⟨areaIndex (0,8,9),true,(86589/500000)⟩,
   ⟨areaIndex (0,1,8),true,(27251/200000)⟩, ⟨areaIndex (3,5,7),true,(19733/62500)⟩, ⟨areaIndex (3,4,7),true,(66813/500000)⟩,
   ⟨areaIndex (2,5,7),false,(461011/1000000)⟩, ⟨areaIndex (1,5,7),false,(15939/20000)⟩, ⟨areaIndex (3,7,8),true,(27149/200000)⟩,
   ⟨areaIndex (4,5,8),true,(129839/1000000)⟩, ⟨areaIndex (2,4,5),false,(340203/500000)⟩, ⟨areaIndex (1,2,5),true,(85297/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[398, 9, 44, 421, 38, 15, 419],⟨areaIndex (2,3,8),true,(192707/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[399, 10, 45, 422, 43, 416, 35],⟨areaIndex (2,7,8),true,(2643/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[362, 6, 36, 420, 445, 21, 444],⟨areaIndex (0,1,7),true,(11049/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[363, 7, 37, 421, 407, 15],⟨areaIndex (0,3,7),false,(463047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[364, 24, 417, 3, 42, 15],⟨areaIndex (1,2,8),true,(35993/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[365, 25, 418, 4, 16, 428],⟨areaIndex (1,5,8),true,(171827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 414, 4, 419, 21, 417, 11],⟨areaIndex (3,4,8),true,(73453/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[7, 414, 36, 15, 45, 2, 432],⟨areaIndex (1,2,7),true,(155263/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[437, 6],⟨areaIndex (0,2,3),true,(183/250)⟩⟩, .regular ⟨.polynomial 51,[12, 444, 31],⟨areaIndex (0,1,3),true,(458007/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[445, 439, 18],⟨areaIndex (0,3,7),true,(64349/200000)⟩⟩, .regular ⟨.polynomial 38,[3, 433, 429],⟨areaIndex (1,2,3),true,(341263/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(341263/1000000)⟩, ⟨areaIndex (0,3,7),true,(64349/200000)⟩, ⟨areaIndex (0,1,3),true,(458007/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(183/250)⟩, ⟨areaIndex (1,2,7),true,(155263/1000000)⟩, ⟨areaIndex (3,4,8),true,(73453/500000)⟩,
   ⟨areaIndex (1,5,8),true,(171827/1000000)⟩, ⟨areaIndex (1,2,8),true,(35993/200000)⟩, ⟨areaIndex (0,3,7),false,(463047/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(11049/50000)⟩, ⟨areaIndex (2,7,8),true,(2643/20000)⟩, ⟨areaIndex (2,3,8),true,(192707/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 52,[433, 6, 21],⟨areaIndex (1,4,5),true,(197333/500000)⟩⟩, .regular ⟨.polynomial 39,[431, 428, 18],⟨areaIndex (2,3,4),true,(159813/500000)⟩⟩,
   .regular ⟨.polynomial 48,[35, 427, 23],⟨areaIndex (2,4,5),true,(39457/100000)⟩⟩, .regular ⟨.polynomial 40,[428, 13, 423],⟨areaIndex (2,5,7),true,(6363/20000)⟩⟩,
   .regular ⟨.polynomial 53,[6, 445, 13, 451, 12],⟨areaIndex (0,1,8),true,(13637/100000)⟩⟩, .regular ⟨.polynomial 5,[452, 40, 451, 446, 13],⟨areaIndex (0,8,9),true,(86611/500000)⟩⟩,
   .regular ⟨.polynomial 8,[9, 2, 45, 436, 378],⟨areaIndex (0,2,7),true,(17117/62500)⟩⟩, .regular ⟨.polynomial 10,[457, 437, 8, 5, 423],⟨areaIndex (3,4,7),true,(133669/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[9, 436, 454, 438, 424],⟨areaIndex (3,7,9),true,(107581/1000000)⟩⟩, .regular ⟨.polynomial 41,[9, 432, 444, 7, 381],⟨areaIndex (1,3,4),true,(80449/250000)⟩⟩,
   .regular ⟨.polynomial 54,[464, 6, 38, 33, 29],⟨areaIndex (0,2,5),true,(167067/1000000)⟩⟩, .regular ⟨.polynomial 42,[47, 431, 452, 436, 24],⟨areaIndex (0,5,8),true,(58841/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(58841/500000)⟩, ⟨areaIndex (0,2,5),true,(167067/1000000)⟩, ⟨areaIndex (1,3,4),true,(80449/250000)⟩,
   ⟨areaIndex (3,7,9),true,(107581/1000000)⟩, ⟨areaIndex (3,4,7),true,(133669/1000000)⟩, ⟨areaIndex (0,2,7),true,(17117/62500)⟩,
   ⟨areaIndex (0,8,9),true,(86611/500000)⟩, ⟨areaIndex (0,1,8),true,(13637/100000)⟩, ⟨areaIndex (2,5,7),true,(6363/20000)⟩,
   ⟨areaIndex (2,4,5),true,(39457/100000)⟩, ⟨areaIndex (2,3,4),true,(159813/500000)⟩, ⟨areaIndex (1,4,5),true,(197333/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 49,[10, 0, 435, 48, 9, 459, 384],⟨areaIndex (0,4,8),true,(105951/1000000)⟩⟩, .regular ⟨.polynomial 17,[444, 454, 9, 460, 443, 1, 39],⟨areaIndex (0,2,8),true,(3662/15625)⟩⟩,
   .regular ⟨.polynomial 43,[455, 442, 433, 17, 8, 444, 43],⟨areaIndex (0,7,9),true,(42137/250000)⟩⟩, .regular ⟨.polynomial 19,[5, 440, 20, 38, 448, 446, 37],⟨areaIndex (1,3,8),true,(228891/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 37, 447, 449, 39, 21, 427],⟨areaIndex (2,4,8),true,(171809/1000000)⟩⟩, .regular ⟨.polynomial 21,[20, 437, 447, 5, 18, 442, 47],⟨areaIndex (3,5,8),true,(117543/500000)⟩⟩,
   .regular ⟨.polynomial 23,[13, 465, 2],⟨areaIndex (0,1,3),true,(458261/1000000)⟩⟩, .regular ⟨.polynomial 45,[435, 20, 449],⟨areaIndex (0,2,7),false,(14479/31250)⟩⟩,
   .regular ⟨.polynomial 46,[8, 461, 440],⟨areaIndex (0,5,7),true,(151841/500000)⟩⟩, .regular ⟨.polynomial 28,[451, 448, 13],⟨areaIndex (2,3,4),true,(319669/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[42, 13, 441],⟨areaIndex (3,8,9),true,(168163/500000)⟩⟩, .support 50 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [2, 31] ⟨areaIndex (0,3,5),true,(10389/62500)⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(10389/62500)⟩, ⟨areaIndex (3,8,9),true,(168163/500000)⟩, ⟨areaIndex (2,3,4),true,(319669/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(151841/500000)⟩, ⟨areaIndex (0,2,7),false,(14479/31250)⟩, ⟨areaIndex (0,1,3),true,(458261/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(117543/500000)⟩, ⟨areaIndex (2,4,8),true,(171809/1000000)⟩, ⟨areaIndex (1,3,8),true,(228891/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(42137/250000)⟩, ⟨areaIndex (0,2,8),true,(3662/15625)⟩, ⟨areaIndex (0,4,8),true,(105951/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 34,[24],⟨areaIndex (1,2,5),true,(341263/1000000)⟩⟩, .regular ⟨.polynomial 36,[3],⟨areaIndex (2,4,5),false,(680331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[444, 10, 473, 21, 471, 25, 449],⟨areaIndex (4,5,8),true,(16233/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[444, 460, 14, 22, 28, 461, 19],⟨areaIndex (3,7,8),true,(33947/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[444, 458, 29, 21, 17, 400],⟨areaIndex (2,5,7),false,(460897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[445, 459, 30, 22, 479, 7],⟨areaIndex (3,4,7),true,(26737/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[446, 460, 31, 23, 6, 461],⟨areaIndex (3,5,7),true,(157911/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,1, false⟩,[39, 3, 472, 478, 12, 40],⟨areaIndex (0,1,8),true,(136421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[40, 4, 473, 479, 478, 17],⟨areaIndex (0,8,9),true,(173237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[41, 5, 474, 480, 13, 463],⟨areaIndex (2,7,8),false,(258537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[448, 11, 1, 481, 448],⟨areaIndex (3,8,9),false,(5209/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[445, 8, 41, 468, 35, 13, 466],⟨areaIndex (2,3,8),true,(9637/25000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(9637/25000)⟩, ⟨areaIndex (3,8,9),false,(5209/10000)⟩, ⟨areaIndex (2,7,8),false,(258537/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(173237/1000000)⟩, ⟨areaIndex (0,1,8),true,(136421/1000000)⟩, ⟨areaIndex (3,5,7),true,(157911/500000)⟩,
   ⟨areaIndex (3,4,7),true,(26737/200000)⟩, ⟨areaIndex (2,5,7),false,(460897/1000000)⟩, ⟨areaIndex (3,7,8),true,(33947/250000)⟩,
   ⟨areaIndex (4,5,8),true,(16233/125000)⟩, ⟨areaIndex (2,4,5),false,(680331/1000000)⟩, ⟨areaIndex (1,2,5),true,(341263/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[446, 9, 42, 469, 40, 463, 32],⟨areaIndex (2,7,8),true,(132171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[409, 6, 33, 467, 492, 18, 491],⟨areaIndex (0,1,7),true,(221123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[410, 7, 34, 468, 454, 14],⟨areaIndex (0,3,7),false,(28937/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[411, 21, 464, 3, 39, 14],⟨areaIndex (1,2,8),true,(18003/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[412, 22, 465, 4, 15, 475],⟨areaIndex (1,5,8),true,(85951/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 461, 4, 466, 19, 464, 11],⟨areaIndex (3,4,8),true,(73473/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[7, 461, 33, 14, 42, 2, 479],⟨areaIndex (1,2,7),true,(77649/500000)⟩⟩, .regular ⟨.polynomial 0,[484, 6],⟨areaIndex (0,2,3),true,(732021/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[12, 491, 28],⟨areaIndex (0,1,3),true,(57289/125000)⟩⟩, .regular ⟨.polynomial 37,[492, 486, 17],⟨areaIndex (0,3,7),true,(80447/250000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 480, 476],⟨areaIndex (1,2,3),true,(170649/500000)⟩⟩, .regular ⟨.polynomial 52,[480, 6, 20],⟨areaIndex (1,4,5),true,(197383/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(197383/500000)⟩, ⟨areaIndex (1,2,3),true,(170649/500000)⟩, ⟨areaIndex (0,3,7),true,(80447/250000)⟩,
   ⟨areaIndex (0,1,3),true,(57289/125000)⟩, ⟨areaIndex (0,2,3),true,(732021/1000000)⟩, ⟨areaIndex (1,2,7),true,(77649/500000)⟩,
   ⟨areaIndex (3,4,8),true,(73473/500000)⟩, ⟨areaIndex (1,5,8),true,(85951/500000)⟩, ⟨areaIndex (1,2,8),true,(18003/100000)⟩,
   ⟨areaIndex (0,3,7),false,(28937/62500)⟩, ⟨areaIndex (0,1,7),true,(221123/1000000)⟩, ⟨areaIndex (2,7,8),true,(132171/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 39,[478, 475, 18],⟨areaIndex (2,3,4),true,(63937/200000)⟩⟩, .regular ⟨.polynomial 48,[32, 474, 22],⟨areaIndex (2,4,5),true,(394673/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[475, 13, 470],⟨areaIndex (2,5,7),true,(318171/1000000)⟩⟩, .regular ⟨.polynomial 53,[6, 492, 13, 498, 12],⟨areaIndex (0,1,8),true,(34119/250000)⟩⟩,
   .regular ⟨.polynomial 8,[8, 1, 41, 482, 424],⟨areaIndex (0,2,7),true,(273919/1000000)⟩⟩, .regular ⟨.polynomial 10,[503, 483, 7, 4, 469],⟨areaIndex (3,4,7),true,(66853/500000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 482, 500, 484, 470],⟨areaIndex (3,7,9),true,(21517/200000)⟩⟩, .regular ⟨.polynomial 41,[8, 478, 490, 6, 427],⟨areaIndex (1,3,4),true,(80463/250000)⟩⟩,
   .regular ⟨.polynomial 42,[42, 476, 497, 481, 22],⟨areaIndex (0,5,8),true,(117759/1000000)⟩⟩, .regular ⟨.polynomial 49,[8, 0, 480, 43, 7, 504, 429],⟨areaIndex (0,4,8),true,(21201/200000)⟩⟩,
   .regular ⟨.polynomial 19,[2, 483, 16, 33, 491, 489, 32],⟨areaIndex (1,3,8),true,(1431/6250)⟩⟩, .regular ⟨.polynomial 21,[15, 479, 489, 2, 13, 484, 39],⟨areaIndex (3,5,8),true,(235159/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(235159/1000000)⟩, ⟨areaIndex (1,3,8),true,(1431/6250)⟩, ⟨areaIndex (0,4,8),true,(21201/200000)⟩,
   ⟨areaIndex (0,5,8),true,(117759/1000000)⟩, ⟨areaIndex (1,3,4),true,(80463/250000)⟩, ⟨areaIndex (3,7,9),true,(21517/200000)⟩,
   ⟨areaIndex (3,4,7),true,(66853/500000)⟩, ⟨areaIndex (0,2,7),true,(273919/1000000)⟩, ⟨areaIndex (0,1,8),true,(34119/250000)⟩,
   ⟨areaIndex (2,5,7),true,(318171/1000000)⟩, ⟨areaIndex (2,4,5),true,(394673/1000000)⟩, ⟨areaIndex (2,3,4),true,(63937/200000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 23,[8, 507, 1],⟨areaIndex (0,1,3),true,(114609/250000)⟩⟩, .regular ⟨.polynomial 55,[9, 3, 494],⟨areaIndex (0,1,4),true,(335481/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[5, 503, 482],⟨areaIndex (0,5,7),true,(303759/1000000)⟩⟩, .regular ⟨.polynomial 28,[493, 490, 9],⟨areaIndex (2,3,4),true,(159853/500000)⟩⟩,
   .regular ⟨.polynomial 29,[436, 494, 13],⟨areaIndex (3,5,7),false,(495829/1000000)⟩⟩, .regular ⟨.polynomial 32,[37, 10, 484],⟨areaIndex (3,8,9),true,(336373/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[4],⟨areaIndex (1,3,4),false,(664519/1000000)⟩⟩, .support 50 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [4, 28] ⟨areaIndex (0,3,5),true,(83141/500000)⟩,
   .regular ⟨.polynomial 34,[21],⟨areaIndex (1,2,5),true,(170649/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[487, 10, 516, 17, 514, 21, 492],⟨areaIndex (4,5,8),true,(32469/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[486, 500, 24, 17, 2, 501],⟨areaIndex (3,5,7),true,(78967/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[481, 1, 30, 504, 24, 7, 502],⟨areaIndex (2,3,8),true,(385513/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(385513/1000000)⟩, ⟨areaIndex (3,5,7),true,(78967/250000)⟩, ⟨areaIndex (4,5,8),true,(32469/250000)⟩,
   ⟨areaIndex (1,2,5),true,(170649/500000)⟩, ⟨areaIndex (0,3,5),true,(83141/500000)⟩, ⟨areaIndex (1,3,4),false,(664519/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(336373/1000000)⟩, ⟨areaIndex (3,5,7),false,(495829/1000000)⟩, ⟨areaIndex (2,3,4),true,(159853/500000)⟩,
   ⟨areaIndex (0,5,7),true,(303759/1000000)⟩, ⟨areaIndex (0,1,4),true,(335481/1000000)⟩, ⟨areaIndex (0,1,3),true,(114609/250000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[444, 1, 21, 502, 527, 11, 526],⟨areaIndex (0,1,7),true,(221193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[445, 13, 498, 1, 4, 508],⟨areaIndex (1,5,8),true,(85969/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[446, 14, 499, 2, 446],⟨areaIndex (3,5,8),false,(428487/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(428487/1000000)⟩, ⟨areaIndex (1,5,8),true,(85969/500000)⟩, ⟨areaIndex (0,1,7),true,(221193/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(114609/250000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(221193/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(80447/250000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,7),true,(303759/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),false,(664519/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(197383/500000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(85969/500000)⟩, ⟨areaIndex (2,3,4),true,(159853/500000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(385513/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(318171/1000000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(495829/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(428487/1000000)⟩, ⟨areaIndex (3,8,9),true,(336373/1000000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmppStage0
