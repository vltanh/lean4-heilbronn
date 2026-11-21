module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmmmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmpmStage0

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
   Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(474782399/500000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(843421471377/1000000000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,7),false,(57888519409/100000000000)⟩, ⟨areaIndex (0,2,3),false,(87807281379/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(38051481097/50000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(813863/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(156578528623/1000000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(813863/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(151133/1000000)⟩, ⟨areaIndex (0,3,4),true,(15627399091/100000000000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(113188954623/1000000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (474782399/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (843421471377/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (38051481097/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (813863/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (156578528623/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (813863/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (113188954623/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨9,0,3,7,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 8 2 3 5 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 8 0 2 3 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,2,3,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,2,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,3,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,3,5,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (2,5,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (3,7,8,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def terms23 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,5,7) 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (1,2,3) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,3,4) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,4,5) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 2 3 0 7 8 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def terms31 : SignedPoly := [((1),[(0,5,7),(0,3,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,3,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 5) (c := 4) (d := 3) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms32 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .plucker ⟨5,0,1,2,7⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation35 : Relation := .six 5 8 0 2 3 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 39, 21],⟨areaIndex (0,2,7),false,(506073/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 39, 32],⟨areaIndex (3,8,9),false,(601137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 23, 18],⟨areaIndex (3,5,7),false,(115513/200000)⟩⟩, .regular ⟨.polynomial 3,[48, 43, 46, 45, 12],⟨areaIndex (0,2,5),true,(103277/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[42, 36, 41, 37, 11],⟨areaIndex (0,8,9),true,(63217/500000)⟩⟩, .regular ⟨.polynomial 5,[50, 33, 48, 35, 14],⟨areaIndex (1,2,5),true,(2671/20000)⟩⟩,
   .regular ⟨.polynomial 6,[51, 26, 48, 35, 11],⟨areaIndex (0,2,9),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 7,[49, 23, 3, 28, 7],⟨areaIndex (0,2,7),true,(8561/40000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 24, 2, 29, 8],⟨areaIndex (1,2,7),true,(19011/200000)⟩⟩, .regular ⟨.polynomial 9,[50, 30, 48, 32, 17],⟨areaIndex (3,4,7),true,(105201/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[50, 31, 49, 32, 18],⟨areaIndex (3,5,7),true,(68651/250000)⟩⟩, .regular ⟨.polynomial 11,[50, 31, 48, 32, 19],⟨areaIndex (3,7,9),true,(51527/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(51527/500000)⟩, ⟨areaIndex (3,5,7),true,(68651/250000)⟩, ⟨areaIndex (3,4,7),true,(105201/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(19011/200000)⟩, ⟨areaIndex (0,2,7),true,(8561/40000)⟩, ⟨areaIndex (0,2,9),true,(52731/500000)⟩,
   ⟨areaIndex (1,2,5),true,(2671/20000)⟩, ⟨areaIndex (0,8,9),true,(63217/500000)⟩, ⟨areaIndex (0,2,5),true,(103277/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(115513/200000)⟩, ⟨areaIndex (3,8,9),false,(601137/1000000)⟩, ⟨areaIndex (0,2,7),false,(506073/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[49, 22, 7, 0, 10],⟨areaIndex (0,7,9),true,(129041/1000000)⟩⟩, .regular ⟨.polynomial 13,[35, 46, 29, 51, 34, 47, 10],⟨areaIndex (0,2,8),true,(47737/250000)⟩⟩,
   .regular ⟨.polynomial 14,[56, 24, 34, 47, 7, 27, 20],⟨areaIndex (2,7,8),true,(26361/250000)⟩⟩, .regular ⟨.polynomial 15,[23, 1, 53],⟨areaIndex (2,3,8),false,(4753/8000)⟩⟩,
   .regular ⟨.polynomial 16,[22, 3, 4],⟨areaIndex (0,3,7),false,(277521/500000)⟩⟩, .regular ⟨.polynomial 17,[8, 44, 38],⟨areaIndex (1,2,3),true,(56211/200000)⟩⟩,
   .regular ⟨.polynomial 18,[39, 36, 8],⟨areaIndex (2,3,4),true,(291201/1000000)⟩⟩, .regular ⟨.polynomial 19,[19, 40, 8],⟨areaIndex (2,5,7),false,(581961/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[41, 5, 33],⟨areaIndex (2,3,8),true,(72861/250000)⟩⟩, .regular ⟨.polynomial 21,[36, 6, 32],⟨areaIndex (2,5,7),true,(72861/250000)⟩⟩,
   .regular ⟨.polynomial 22,[35, 10, 32],⟨areaIndex (3,8,9),true,(144527/500000)⟩⟩, .support 23 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [58, 3] ⟨areaIndex (0,2,5),true,(120283/1000000)⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(120283/1000000)⟩, ⟨areaIndex (3,8,9),true,(144527/500000)⟩, ⟨areaIndex (2,5,7),true,(72861/250000)⟩,
   ⟨areaIndex (2,3,8),true,(72861/250000)⟩, ⟨areaIndex (2,5,7),false,(581961/1000000)⟩, ⟨areaIndex (2,3,4),true,(291201/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(56211/200000)⟩, ⟨areaIndex (0,3,7),false,(277521/500000)⟩, ⟨areaIndex (2,3,8),false,(4753/8000)⟩,
   ⟨areaIndex (2,7,8),true,(26361/250000)⟩, ⟨areaIndex (0,2,8),true,(47737/250000)⟩, ⟨areaIndex (0,7,9),true,(129041/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[38],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,4, false⟩,[33, 46, 64, 17, 69, 29, 27],⟨areaIndex (1,4,7),false,(180161/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,1,5, false⟩,[34, 47, 65, 18, 69, 29, 27],⟨areaIndex (1,5,7),false,(2523/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[35, 48, 66, 19, 3, 2],⟨areaIndex (2,5,7),false,(255003/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[36, 49, 67, 20, 69, 9],⟨areaIndex (3,4,7),true,(54539/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[37, 8, 67, 15, 65, 48, 43],⟨areaIndex (4,5,8),true,(112699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[13, 43, 63, 68, 67, 17],⟨areaIndex (0,8,9),true,(8619/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[37, 8, 0, 69, 76, 13, 60],⟨areaIndex (1,2,8),true,(62973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[38, 9, 1, 70, 38],⟨areaIndex (3,8,9),false,(556233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[7, 45, 57, 58, 76, 69, 68],⟨areaIndex (0,5,8),true,(117003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[9, 23, 12, 55, 42, 74],⟨areaIndex (0,3,7),false,(245197/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[10, 24, 13, 56, 39, 37, 61],⟨areaIndex (1,4,7),false,(360219/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(360219/500000)⟩, ⟨areaIndex (0,3,7),false,(245197/500000)⟩, ⟨areaIndex (0,5,8),true,(117003/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(556233/1000000)⟩, ⟨areaIndex (1,2,8),true,(62973/500000)⟩, ⟨areaIndex (0,8,9),true,(8619/62500)⟩,
   ⟨areaIndex (4,5,8),true,(112699/1000000)⟩, ⟨areaIndex (3,4,7),true,(54539/500000)⟩, ⟨areaIndex (2,5,7),false,(255003/500000)⟩,
   ⟨areaIndex (1,5,7),false,(2523/3125)⟩, ⟨areaIndex (1,4,7),false,(180161/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[11, 25, 14, 57, 11],⟨areaIndex (3,5,7),false,(130639/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[4, 47, 25, 50, 74, 6],⟨areaIndex (0,7,9),true,(141583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[5, 48, 26, 51, 20, 6, 67],⟨areaIndex (1,2,7),true,(65273/500000)⟩⟩, .regular ⟨.polynomial 25,[72, 24],⟨areaIndex (0,2,3),true,(352647/500000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 73, 51],⟨areaIndex (0,5,7),true,(303003/1000000)⟩⟩, .regular ⟨.polynomial 27,[2, 68, 62],⟨areaIndex (1,2,3),true,(158273/500000)⟩⟩,
   .regular ⟨.polynomial 28,[63, 60, 13],⟨areaIndex (2,3,4),true,(147539/500000)⟩⟩, .regular ⟨.polynomial 29,[60, 58, 13],⟨areaIndex (2,4,5),true,(298699/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[82, 6, 81, 77, 9],⟨areaIndex (0,8,9),true,(79231/500000)⟩⟩, .regular ⟨.polynomial 6,[90, 65, 5, 74, 50],⟨areaIndex (0,2,9),true,(4279/40000)⟩⟩,
   .regular ⟨.polynomial 7,[6, 24, 22, 67, 21],⟨areaIndex (0,2,7),true,(238963/1000000)⟩⟩, .regular ⟨.polynomial 9,[88, 68, 86, 4, 55],⟨areaIndex (3,4,7),true,(11031/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(11031/100000)⟩, ⟨areaIndex (0,2,7),true,(238963/1000000)⟩, ⟨areaIndex (0,2,9),true,(4279/40000)⟩,
   ⟨areaIndex (0,8,9),true,(79231/500000)⟩, ⟨areaIndex (2,4,5),true,(298699/1000000)⟩, ⟨areaIndex (2,3,4),true,(147539/500000)⟩,
   ⟨areaIndex (1,2,3),true,(158273/500000)⟩, ⟨areaIndex (0,5,7),true,(303003/1000000)⟩, ⟨areaIndex (0,2,3),true,(352647/500000)⟩,
   ⟨areaIndex (1,2,7),true,(65273/500000)⟩, ⟨areaIndex (0,7,9),true,(141583/1000000)⟩, ⟨areaIndex (3,5,7),false,(130639/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 13,[70, 81, 26, 86, 69, 14, 11],⟨areaIndex (0,2,8),true,(3399/15625)⟩⟩, .regular ⟨.polynomial 30,[82, 69, 59, 9, 4, 70, 33],⟨areaIndex (0,7,9),true,(149763/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[10, 60, 70, 83, 4, 63, 56],⟨areaIndex (2,7,8),true,(106957/1000000)⟩⟩, .regular ⟨.polynomial 15,[59, 2, 89],⟨areaIndex (2,3,8),false,(567537/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[73, 70, 4],⟨areaIndex (2,3,4),true,(29631/100000)⟩⟩, .regular ⟨.polynomial 20,[74, 2, 66],⟨areaIndex (2,3,8),true,(292957/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[69, 3, 65],⟨areaIndex (2,5,7),true,(292957/1000000)⟩⟩, .support 23 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [14, 27] ⟨areaIndex (0,2,5),true,(18993/125000)⟩,
   .support 31 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [15, 21] ⟨areaIndex (0,3,5),true,(19719/125000)⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[65, 78, 96, 10, 1, 32],⟨areaIndex (2,5,7),false,(126663/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[66, 79, 97, 11, 99, 5],⟨areaIndex (3,4,7),true,(110701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[67, 80, 98, 12, 2, 81],⟨areaIndex (3,5,7),true,(55061/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(55061/200000)⟩, ⟨areaIndex (3,4,7),true,(110701/1000000)⟩, ⟨areaIndex (2,5,7),false,(126663/250000)⟩,
   ⟨areaIndex (0,3,5),true,(19719/125000)⟩, ⟨areaIndex (0,2,5),true,(18993/125000)⟩, ⟨areaIndex (2,5,7),true,(292957/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(292957/1000000)⟩, ⟨areaIndex (2,3,4),true,(29631/100000)⟩, ⟨areaIndex (2,3,8),false,(567537/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(106957/1000000)⟩, ⟨areaIndex (0,7,9),true,(149763/1000000)⟩, ⟨areaIndex (0,2,8),true,(3399/15625)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[68, 6, 98, 11, 96, 16, 74],⟨areaIndex (4,5,8),true,(57393/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[26, 74, 94, 99, 98, 11],⟨areaIndex (0,8,9),true,(80007/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[27, 75, 95, 100, 107, 20, 23],⟨areaIndex (1,2,8),true,(71257/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[69, 40, 1, 101, 69],⟨areaIndex (3,8,9),false,(534123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[28, 76, 88, 89, 107, 100, 23],⟨areaIndex (0,5,8),true,(30027/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[40, 5, 10, 86, 73, 8],⟨areaIndex (0,3,7),false,(488251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[41, 6, 11, 87, 70, 68, 92],⟨areaIndex (1,4,7),false,(360193/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[42, 7, 12, 88, 42],⟨areaIndex (3,5,7),false,(521043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[4, 78, 56, 81, 105, 6],⟨areaIndex (0,7,9),true,(15171/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[5, 79, 57, 82, 27, 6, 98],⟨areaIndex (1,2,7),true,(35369/250000)⟩⟩,
   .regular ⟨.polynomial 25,[103, 19],⟨areaIndex (0,2,3),true,(706807/1000000)⟩⟩, .regular ⟨.polynomial 26,[6, 104, 82],⟨areaIndex (0,5,7),true,(76527/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(76527/250000)⟩, ⟨areaIndex (0,2,3),true,(706807/1000000)⟩, ⟨areaIndex (1,2,7),true,(35369/250000)⟩,
   ⟨areaIndex (0,7,9),true,(15171/100000)⟩, ⟨areaIndex (3,5,7),false,(521043/1000000)⟩, ⟨areaIndex (1,4,7),false,(360193/500000)⟩,
   ⟨areaIndex (0,3,7),false,(488251/1000000)⟩, ⟨areaIndex (0,5,8),true,(30027/250000)⟩, ⟨areaIndex (3,8,9),false,(534123/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(71257/500000)⟩, ⟨areaIndex (0,8,9),true,(80007/500000)⟩, ⟨areaIndex (4,5,8),true,(57393/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 27,[2, 99, 93],⟨areaIndex (1,2,3),true,(81869/250000)⟩⟩, .regular ⟨.polynomial 28,[94, 91, 14],⟨areaIndex (2,3,4),true,(296701/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[91, 89, 13],⟨areaIndex (2,4,5),true,(150393/500000)⟩⟩, .regular ⟨.polynomial 4,[113, 6, 112, 108, 9],⟨areaIndex (0,8,9),true,(161087/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[121, 96, 5, 105, 81],⟨areaIndex (0,2,9),true,(53589/500000)⟩⟩, .regular ⟨.polynomial 7,[6, 22, 21, 98, 52],⟨areaIndex (0,2,7),true,(1951/8000)⟩⟩,
   .regular ⟨.polynomial 9,[119, 99, 117, 4, 86],⟨areaIndex (3,4,7),true,(4433/40000)⟩⟩, .regular ⟨.polynomial 13,[101, 112, 24, 117, 100, 14, 11],⟨areaIndex (0,2,8),true,(13687/62500)⟩⟩,
   .regular ⟨.polynomial 30,[113, 100, 90, 9, 4, 101, 28],⟨areaIndex (0,7,9),true,(157457/1000000)⟩⟩, .regular ⟨.polynomial 14,[10, 91, 101, 114, 4, 94, 87],⟨areaIndex (2,7,8),true,(2679/25000)⟩⟩,
   .regular ⟨.polynomial 15,[90, 2, 120],⟨areaIndex (2,3,8),false,(566081/1000000)⟩⟩, .regular ⟨.polynomial 18,[104, 101, 4],⟨areaIndex (2,3,4),true,(11873/40000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(11873/40000)⟩, ⟨areaIndex (2,3,8),false,(566081/1000000)⟩, ⟨areaIndex (2,7,8),true,(2679/25000)⟩,
   ⟨areaIndex (0,7,9),true,(157457/1000000)⟩, ⟨areaIndex (0,2,8),true,(13687/62500)⟩, ⟨areaIndex (3,4,7),true,(4433/40000)⟩,
   ⟨areaIndex (0,2,7),true,(1951/8000)⟩, ⟨areaIndex (0,2,9),true,(53589/500000)⟩, ⟨areaIndex (0,8,9),true,(161087/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(150393/500000)⟩, ⟨areaIndex (2,3,4),true,(296701/1000000)⟩, ⟨areaIndex (1,2,3),true,(81869/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 20,[105, 2, 97],⟨areaIndex (2,3,8),true,(7329/25000)⟩⟩, .regular ⟨.polynomial 21,[100, 3, 96],⟨areaIndex (2,5,7),true,(7329/25000)⟩⟩,
   .support 23 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [14, 28] ⟨areaIndex (0,2,5),true,(19313/125000)⟩, .support 31 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [15, 21] ⟨areaIndex (0,3,5),true,(16001/100000)⟩,
   .regular ⟨.polynomial 32,[15],⟨areaIndex (1,2,5),true,(81869/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[97, 110, 128, 11, 130, 5],⟨areaIndex (3,4,7),true,(22173/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[98, 111, 129, 12, 2, 112],⟨areaIndex (3,5,7),true,(55109/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[99, 6, 129, 11, 127, 16, 105],⟨areaIndex (4,5,8),true,(115007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[26, 105, 125, 130, 129, 11],⟨areaIndex (0,8,9),true,(162181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[27, 106, 126, 131, 138, 20, 23],⟨areaIndex (1,2,8),true,(29379/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[100, 71, 1, 132, 100],⟨areaIndex (3,8,9),false,(132989/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[28, 107, 119, 120, 138, 131, 23],⟨areaIndex (0,5,8),true,(120511/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(120511/1000000)⟩, ⟨areaIndex (3,8,9),false,(132989/250000)⟩, ⟨areaIndex (1,2,8),true,(29379/200000)⟩,
   ⟨areaIndex (0,8,9),true,(162181/1000000)⟩, ⟨areaIndex (4,5,8),true,(115007/1000000)⟩, ⟨areaIndex (3,5,7),true,(55109/200000)⟩,
   ⟨areaIndex (3,4,7),true,(22173/200000)⟩, ⟨areaIndex (1,2,5),true,(81869/250000)⟩, ⟨areaIndex (0,3,5),true,(16001/100000)⟩,
   ⟨areaIndex (0,2,5),true,(19313/125000)⟩, ⟨areaIndex (2,5,7),true,(7329/25000)⟩, ⟨areaIndex (2,3,8),true,(7329/25000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[71, 5, 10, 117, 104, 8],⟨areaIndex (0,3,7),false,(243911/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[72, 6, 11, 118, 101, 99, 123],⟨areaIndex (1,4,7),false,(45023/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[73, 7, 12, 119, 73],⟨areaIndex (3,5,7),false,(13021/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[4, 109, 87, 112, 26, 5, 128],⟨areaIndex (1,2,7),true,(144433/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[133, 18],⟨areaIndex (0,2,3),true,(70701/100000)⟩⟩, .regular ⟨.polynomial 26,[5, 134, 112],⟨areaIndex (0,5,7),true,(306511/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 129, 123],⟨areaIndex (1,2,3),true,(330433/1000000)⟩⟩, .regular ⟨.polynomial 28,[124, 121, 13],⟨areaIndex (2,3,4),true,(59373/200000)⟩⟩,
   .regular ⟨.polynomial 29,[121, 119, 12],⟨areaIndex (2,4,5),true,(301007/1000000)⟩⟩, .regular ⟨.polynomial 4,[143, 24, 142, 138, 8],⟨areaIndex (0,8,9),true,(40581/250000)⟩⟩,
   .regular ⟨.polynomial 6,[151, 126, 5, 135, 111],⟨areaIndex (0,2,9),true,(21441/200000)⟩⟩, .regular ⟨.polynomial 7,[6, 21, 20, 128, 82],⟨areaIndex (0,2,7),true,(244361/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(244361/1000000)⟩, ⟨areaIndex (0,2,9),true,(21441/200000)⟩, ⟨areaIndex (0,8,9),true,(40581/250000)⟩,
   ⟨areaIndex (2,4,5),true,(301007/1000000)⟩, ⟨areaIndex (2,3,4),true,(59373/200000)⟩, ⟨areaIndex (1,2,3),true,(330433/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(306511/1000000)⟩, ⟨areaIndex (0,2,3),true,(70701/100000)⟩, ⟨areaIndex (1,2,7),true,(144433/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(13021/25000)⟩, ⟨areaIndex (1,4,7),false,(45023/62500)⟩, ⟨areaIndex (0,3,7),false,(243911/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 9,[149, 129, 147, 4, 116],⟨areaIndex (3,4,7),true,(110877/1000000)⟩⟩, .regular ⟨.polynomial 33,[152, 23, 7, 20, 82],⟨areaIndex (0,2,5),true,(79047/500000)⟩⟩,
   .regular ⟨.polynomial 13,[132, 143, 24, 148, 131, 14, 11],⟨areaIndex (0,2,8),true,(43837/200000)⟩⟩, .regular ⟨.polynomial 30,[144, 131, 121, 10, 5, 132, 28],⟨areaIndex (0,7,9),true,(158099/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 122, 132, 145, 5, 125, 118],⟨areaIndex (2,7,8),true,(107187/1000000)⟩⟩, .regular ⟨.polynomial 15,[121, 2, 151],⟨areaIndex (2,3,8),false,(8842/15625)⟩⟩,
   .regular ⟨.polynomial 18,[135, 132, 5],⟨areaIndex (2,3,4),true,(296877/1000000)⟩⟩, .regular ⟨.polynomial 20,[136, 2, 128],⟨areaIndex (2,3,8),true,(293187/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[131, 3, 127],⟨areaIndex (2,5,7),true,(293187/1000000)⟩⟩, .support 31 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [15, 20] ⟨areaIndex (0,3,5),true,(160349/1000000)⟩,
   .regular ⟨.polynomial 32,[15],⟨areaIndex (1,2,5),true,(330433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[127, 140, 158, 11, 160, 4],⟨areaIndex (3,4,7),true,(110881/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(110881/1000000)⟩, ⟨areaIndex (1,2,5),true,(330433/1000000)⟩, ⟨areaIndex (0,3,5),true,(160349/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(293187/1000000)⟩, ⟨areaIndex (2,3,8),true,(293187/1000000)⟩, ⟨areaIndex (2,3,4),true,(296877/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(8842/15625)⟩, ⟨areaIndex (2,7,8),true,(107187/1000000)⟩, ⟨areaIndex (0,7,9),true,(158099/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(43837/200000)⟩, ⟨areaIndex (0,2,5),true,(79047/500000)⟩, ⟨areaIndex (3,4,7),true,(110877/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[128, 141, 159, 12, 2, 142],⟨areaIndex (3,5,7),true,(275581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[129, 5, 159, 10, 157, 16, 135],⟨areaIndex (4,5,8),true,(11503/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[25, 135, 155, 160, 159, 10],⟨areaIndex (0,8,9),true,(81223/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[26, 136, 156, 161, 168, 20, 23],⟨areaIndex (1,2,8),true,(14807/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[130, 101, 1, 162, 130],⟨areaIndex (3,8,9),false,(531691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[27, 137, 149, 150, 168, 161, 23],⟨areaIndex (0,5,8),true,(30141/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[101, 5, 9, 147, 134, 8],⟨areaIndex (0,3,7),false,(243881/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[102, 6, 10, 148, 131, 129, 153],⟨areaIndex (1,4,7),false,(144073/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[103, 7, 11, 149, 103],⟨areaIndex (3,5,7),false,(520813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[4, 139, 117, 142, 26, 5, 158],⟨areaIndex (1,2,7),true,(36301/250000)⟩⟩,
   .regular ⟨.polynomial 25,[163, 17],⟨areaIndex (0,2,3),true,(707037/1000000)⟩⟩, .regular ⟨.polynomial 26,[5, 164, 142],⟨areaIndex (0,5,7),true,(76641/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(76641/250000)⟩, ⟨areaIndex (0,2,3),true,(707037/1000000)⟩, ⟨areaIndex (1,2,7),true,(36301/250000)⟩,
   ⟨areaIndex (3,5,7),false,(520813/1000000)⟩, ⟨areaIndex (1,4,7),false,(144073/200000)⟩, ⟨areaIndex (0,3,7),false,(243881/500000)⟩,
   ⟨areaIndex (0,5,8),true,(30141/250000)⟩, ⟨areaIndex (3,8,9),false,(531691/1000000)⟩, ⟨areaIndex (1,2,8),true,(14807/100000)⟩,
   ⟨areaIndex (0,8,9),true,(81223/500000)⟩, ⟨areaIndex (4,5,8),true,(11503/100000)⟩, ⟨areaIndex (3,5,7),true,(275581/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 27,[2, 159, 153],⟨areaIndex (1,2,3),true,(82801/250000)⟩⟩, .regular ⟨.polynomial 28,[154, 151, 13],⟨areaIndex (2,3,4),true,(296881/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[151, 149, 12],⟨areaIndex (2,4,5),true,(30103/100000)⟩⟩, .regular ⟨.polynomial 4,[173, 23, 172, 168, 8],⟨areaIndex (0,8,9),true,(81233/500000)⟩⟩,
   .regular ⟨.polynomial 6,[181, 156, 5, 165, 141],⟨areaIndex (0,2,9),true,(107209/1000000)⟩⟩, .regular ⟨.polynomial 7,[6, 20, 27, 158, 112],⟨areaIndex (0,2,7),true,(244759/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[179, 159, 177, 4, 146],⟨areaIndex (3,4,7),true,(55441/500000)⟩⟩, .regular ⟨.polynomial 33,[182, 22, 7, 20, 112],⟨areaIndex (0,2,5),true,(159241/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[162, 173, 23, 178, 161, 14, 11],⟨areaIndex (0,2,8),true,(219211/1000000)⟩⟩, .regular ⟨.polynomial 30,[174, 161, 151, 10, 5, 162, 27],⟨areaIndex (0,7,9),true,(158181/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 152, 162, 175, 5, 155, 148],⟨areaIndex (2,7,8),true,(10719/100000)⟩⟩, .regular ⟨.polynomial 15,[151, 2, 181],⟨areaIndex (2,3,8),false,(282931/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(282931/500000)⟩, ⟨areaIndex (2,7,8),true,(10719/100000)⟩, ⟨areaIndex (0,7,9),true,(158181/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(219211/1000000)⟩, ⟨areaIndex (0,2,5),true,(159241/1000000)⟩, ⟨areaIndex (3,4,7),true,(55441/500000)⟩,
   ⟨areaIndex (0,2,7),true,(244759/1000000)⟩, ⟨areaIndex (0,2,9),true,(107209/1000000)⟩, ⟨areaIndex (0,8,9),true,(81233/500000)⟩,
   ⟨areaIndex (2,4,5),true,(30103/100000)⟩, ⟨areaIndex (2,3,4),true,(296881/1000000)⟩, ⟨areaIndex (1,2,3),true,(82801/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 18,[165, 162, 5],⟨areaIndex (2,3,4),true,(148441/500000)⟩⟩, .regular ⟨.polynomial 20,[166, 2, 158],⟨areaIndex (2,3,8),true,(29319/100000)⟩⟩,
   .regular ⟨.polynomial 21,[161, 3, 157],⟨areaIndex (2,5,7),true,(29319/100000)⟩⟩, .support 31 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [15, 20] ⟨areaIndex (0,3,5),true,(32079/200000)⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[156, 169, 187, 10, 189, 3],⟨areaIndex (3,4,7),true,(110883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[157, 170, 188, 11, 1, 171],⟨areaIndex (3,5,7),true,(55117/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[158, 4, 188, 9, 186, 15, 164],⟨areaIndex (4,5,8),true,(115033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[24, 164, 184, 189, 188, 9],⟨areaIndex (0,8,9),true,(81241/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[25, 165, 185, 190, 197, 19, 22],⟨areaIndex (1,2,8),true,(148371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[159, 130, 1, 191, 159],⟨areaIndex (3,8,9),false,(106331/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[26, 166, 178, 179, 197, 190, 22],⟨areaIndex (0,5,8),true,(120571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[130, 5, 8, 176, 163, 7],⟨areaIndex (0,3,7),false,(243877/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(243877/500000)⟩, ⟨areaIndex (0,5,8),true,(120571/1000000)⟩, ⟨areaIndex (3,8,9),false,(106331/200000)⟩,
   ⟨areaIndex (1,2,8),true,(148371/1000000)⟩, ⟨areaIndex (0,8,9),true,(81241/500000)⟩, ⟨areaIndex (4,5,8),true,(115033/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(55117/200000)⟩, ⟨areaIndex (3,4,7),true,(110883/1000000)⟩, ⟨areaIndex (0,3,5),true,(32079/200000)⟩,
   ⟨areaIndex (2,5,7),true,(29319/100000)⟩, ⟨areaIndex (2,3,8),true,(29319/100000)⟩, ⟨areaIndex (2,3,4),true,(148441/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[131, 6, 9, 177, 131],⟨areaIndex (3,5,7),false,(52081/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[3, 167, 145, 170, 24, 4, 186],⟨areaIndex (1,2,7),true,(727/5000)⟩⟩,
   .regular ⟨.polynomial 25,[191, 15],⟨areaIndex (0,2,3),true,(4419/6250)⟩⟩, .regular ⟨.polynomial 26,[4, 192, 170],⟨areaIndex (0,5,7),true,(306571/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 187, 181],⟨areaIndex (1,2,3),true,(1657/5000)⟩⟩, .regular ⟨.polynomial 28,[182, 179, 12],⟨areaIndex (2,3,4),true,(296883/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[179, 177, 11],⟨areaIndex (2,4,5),true,(301033/1000000)⟩⟩, .regular ⟨.polynomial 4,[201, 21, 200, 196, 7],⟨areaIndex (0,8,9),true,(32497/200000)⟩⟩,
   .regular ⟨.polynomial 7,[5, 17, 24, 185, 139],⟨areaIndex (0,2,7),true,(3061/12500)⟩⟩, .regular ⟨.polynomial 13,[187, 198, 18, 203, 186, 10, 8],⟨areaIndex (0,2,8),true,(109607/500000)⟩⟩,
   .regular ⟨.polynomial 30,[199, 186, 176, 7, 2, 187, 22],⟨areaIndex (0,7,9),true,(158191/1000000)⟩⟩, .regular ⟨.polynomial 14,[8, 177, 187, 200, 30, 180, 173],⟨areaIndex (2,7,8),true,(107191/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(107191/1000000)⟩, ⟨areaIndex (0,7,9),true,(158191/1000000)⟩, ⟨areaIndex (0,2,8),true,(109607/500000)⟩,
   ⟨areaIndex (0,2,7),true,(3061/12500)⟩, ⟨areaIndex (0,8,9),true,(32497/200000)⟩, ⟨areaIndex (2,4,5),true,(301033/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(296883/1000000)⟩, ⟨areaIndex (1,2,3),true,(1657/5000)⟩, ⟨areaIndex (0,5,7),true,(306571/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(4419/6250)⟩, ⟨areaIndex (1,2,7),true,(727/5000)⟩, ⟨areaIndex (3,5,7),false,(52081/100000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 15,[176, 2, 206],⟨areaIndex (2,3,8),false,(565859/1000000)⟩⟩, .regular ⟨.polynomial 20,[190, 1, 182],⟨areaIndex (2,3,8),true,(293191/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[185, 2, 181],⟨areaIndex (2,5,7),true,(293191/1000000)⟩⟩, .support 31 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [11, 15] ⟨areaIndex (0,3,5),true,(160401/1000000)⟩,
   .regular ⟨.polynomial 34,[9],⟨areaIndex (2,3,4),false,(698967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[181, 194, 212, 8, 1, 195],⟨areaIndex (3,5,7),true,(137793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[18, 187, 207, 212, 211, 7],⟨areaIndex (0,8,9),true,(162487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[19, 188, 208, 213, 220, 14, 17],⟨areaIndex (1,2,8),true,(74223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[182, 153, 1, 214, 182],⟨areaIndex (3,8,9),false,(10633/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[49, 189, 201, 202, 220, 213, 17],⟨areaIndex (0,5,8),true,(30143/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[153, 4, 7, 199, 186, 6],⟨areaIndex (0,3,7),false,(60969/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[2, 189, 167, 192, 18, 3, 208],⟨areaIndex (1,2,7),true,(2909/20000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(2909/20000)⟩, ⟨areaIndex (0,3,7),false,(60969/125000)⟩, ⟨areaIndex (0,5,8),true,(30143/250000)⟩,
   ⟨areaIndex (3,8,9),false,(10633/20000)⟩, ⟨areaIndex (1,2,8),true,(74223/500000)⟩, ⟨areaIndex (0,8,9),true,(162487/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(137793/500000)⟩, ⟨areaIndex (2,3,4),false,(698967/1000000)⟩, ⟨areaIndex (0,3,5),true,(160401/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(293191/1000000)⟩, ⟨areaIndex (2,3,8),true,(293191/1000000)⟩, ⟨areaIndex (2,3,8),false,(565859/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 25,[213, 12],⟨areaIndex (0,2,3),true,(707041/1000000)⟩⟩, .regular ⟨.polynomial 26,[3, 214, 192],⟨areaIndex (0,5,7),true,(76643/250000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 209, 203],⟨areaIndex (1,2,3),true,(6629/20000)⟩⟩, .regular ⟨.polynomial 30,[216, 203, 193, 2, 8, 204, 14],⟨areaIndex (0,7,9),true,(158193/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[3, 195, 205, 6, 223, 199, 183],⟨areaIndex (3,5,8),true,(1271/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[6, 198, 218, 223, 222, 1],⟨areaIndex (0,8,9),true,(20311/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[7, 199, 219, 224, 231, 3, 6],⟨areaIndex (1,2,8),true,(74233/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[193, 164, 1, 225, 193],⟨areaIndex (3,8,9),false,(531649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[0, 198, 176, 201, 5, 1, 217],⟨areaIndex (1,2,7),true,(72731/500000)⟩⟩, .regular ⟨.polynomial 27,[0, 216, 210],⟨areaIndex (1,2,3),true,(165731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[11, 203, 223, 228, 235, 0, 1],⟨areaIndex (1,2,8),true,(14847/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[3, 201, 179, 204, 1, 0, 220],⟨areaIndex (1,2,7),true,(29093/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(29093/200000)⟩, ⟨areaIndex (1,2,8),true,(14847/100000)⟩, ⟨areaIndex (1,2,3),true,(165731/500000)⟩,
   ⟨areaIndex (1,2,7),true,(72731/500000)⟩, ⟨areaIndex (3,8,9),false,(531649/1000000)⟩, ⟨areaIndex (1,2,8),true,(74233/500000)⟩,
   ⟨areaIndex (0,8,9),true,(20311/125000)⟩, ⟨areaIndex (3,5,8),true,(1271/6250)⟩, ⟨areaIndex (0,7,9),true,(158193/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(6629/20000)⟩, ⟨areaIndex (0,5,7),true,(76643/250000)⟩, ⟨areaIndex (0,2,3),true,(707041/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 27,[0, 219, 213],⟨areaIndex (1,2,3),true,(66293/200000)⟩⟩, .regular ⟨.polynomial 32,[0],⟨areaIndex (1,2,5),true,(66293/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[169, 9, 209, 24, 0, 222],⟨areaIndex (1,5,8),true,(19721/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(19721/125000)⟩, ⟨areaIndex (1,2,5),true,(66293/200000)⟩, ⟨areaIndex (1,2,3),true,(66293/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(76643/250000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(19721/125000)⟩, ⟨areaIndex (2,3,4),true,(296883/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(698967/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(293191/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(144527/500000)⟩]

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
  have hb10 := replay_sound hs hx hr hb9 steps9_checked
  have hb11 := replay_sound hs hx hr hb10 steps10_checked
  have hb12 := replay_sound hs hx hr hb11 steps11_checked
  have hb13 := replay_sound hs hx hr hb12 steps12_checked
  have hb14 := replay_sound hs hx hr hb13 steps13_checked
  have hb15 := replay_sound hs hx hr hb14 steps14_checked
  have hb16 := replay_sound hs hx hr hb15 steps15_checked
  have hb17 := replay_sound hs hx hr hb16 steps16_checked
  have hsub : exported.all (state16.contains) = true := by decide +kernel
  intro e he
  exact hb17 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmpmStage0
