module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rpmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21133/200000),(907/1000)), ((119863/1000000),(448587/500000)), ((21133/200000),(907/1000)), ((119863/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(119149/157000))]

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
   Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) false, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (14375809/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,2,3,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 3 2 5 7 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 8 0 2 3 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,3,4,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,4,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,3,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,3,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def terms20 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[(0,2,5),(0,2,9)]), ((-2076481/1000000),[(0,2,5)]), ((-2076481/1000000),[(0,5,9)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 5) (e := 0) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((833/1000) : ℝ)^2 ≤ sarea (W 3) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (833/1000)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation24 : Relation := .fan (0,3,4) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,8,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 5 8 0 3 4 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 7 8 0 2 5 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,3,5,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,3,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (2,3,5,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,4,5,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def terms33 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation34 : Relation := .plucker ⟨0,2,3,5,7⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 0 7 2 3 4 9

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (3,5,7,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def terms39 : SignedPoly := [((-1),[(0,2,5),(0,5,8)]), ((-1023/1000),[(0,2,5)]), ((1023/1000),[(0,2,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 2) (c := 7) (d := 8) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation40 : Relation := .fan (2,3,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 2 8 0 3 7 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 7 8 0 1 2 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 2 5 0 3 7 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 7 8 1 2 3 5

def clause46 : Clause := [(relation46.index facts false).getD []]

def terms47 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation48 : Relation := .affine (0,7,8,9)

def clause48 : Clause := [(relation48.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   clause47_holds S hs,
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 11],⟨areaIndex (0,7,8),false,(280287/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 41, 18],⟨areaIndex (0,5,7),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[9, 42, 39],⟨areaIndex (3,5,7),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 2,[10, 39, 19],⟨areaIndex (0,3,8),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[4, 27, 17],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 4,[31, 27, 30, 28, 0],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[52, 23, 46, 36, 13],⟨areaIndex (1,3,7),true,(3789/31250)⟩⟩, .regular ⟨.polynomial 6,[50, 24, 47, 35, 14],⟨areaIndex (2,3,7),true,(36561/250000)⟩⟩,
   .regular ⟨.polynomial 7,[53, 36, 49, 40, 10],⟨areaIndex (0,2,5),true,(26073/200000)⟩⟩, .regular ⟨.polynomial 8,[0, 26, 50, 3, 10],⟨areaIndex (0,5,7),true,(28329/250000)⟩⟩,
   .regular ⟨.polynomial 9,[51, 21, 0, 26, 7],⟨areaIndex (0,5,8),true,(108163/1000000)⟩⟩, .regular ⟨.polynomial 10,[43, 28, 41, 5, 12],⟨areaIndex (1,5,7),true,(51259/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(51259/500000)⟩, ⟨areaIndex (0,5,8),true,(108163/1000000)⟩, ⟨areaIndex (0,5,7),true,(28329/250000)⟩,
   ⟨areaIndex (0,2,5),true,(26073/200000)⟩, ⟨areaIndex (2,3,7),true,(36561/250000)⟩, ⟨areaIndex (1,3,7),true,(3789/31250)⟩,
   ⟨areaIndex (2,5,7),true,(105223/1000000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (0,3,8),false,(694137/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(694137/1000000)⟩, ⟨areaIndex (0,5,7),false,(508137/1000000)⟩, ⟨areaIndex (0,7,8),false,(280287/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[42, 23, 0, 28, 9],⟨areaIndex (1,5,8),true,(26679/250000)⟩⟩, .regular ⟨.polynomial 12,[41, 24, 7, 29, 10],⟨areaIndex (2,5,8),true,(107079/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[54, 28, 53, 31, 12],⟨areaIndex (3,4,7),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 14,[26, 58, 37, 56, 1, 55, 11],⟨areaIndex (2,5,7),true,(4317/31250)⟩⟩,
   .regular ⟨.polynomial 15,[59, 27, 57, 38, 7, 31, 17],⟨areaIndex (0,7,8),true,(101571/1000000)⟩⟩, .regular ⟨.polynomial 16,[57, 56, 2],⟨areaIndex (0,3,4),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 17,[56, 7, 31],⟨areaIndex (0,4,5),true,(294163/1000000)⟩⟩, .regular ⟨.polynomial 18,[21, 6, 35],⟨areaIndex (1,3,8),false,(158091/200000)⟩⟩,
   .regular ⟨.polynomial 19,[12, 42, 35],⟨areaIndex (2,3,8),true,(83061/250000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (0,2,5),true,(294163/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[42],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 21,[51],⟨areaIndex (3,4,5),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(294163/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(83061/250000)⟩, ⟨areaIndex (1,3,8),false,(158091/200000)⟩, ⟨areaIndex (0,4,5),true,(294163/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(144063/500000)⟩, ⟨areaIndex (0,7,8),true,(101571/1000000)⟩, ⟨areaIndex (2,5,7),true,(4317/31250)⟩,
   ⟨areaIndex (3,4,7),true,(51063/500000)⟩, ⟨areaIndex (2,5,8),true,(107079/1000000)⟩, ⟨areaIndex (1,5,8),true,(26679/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[50],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[30, 38, 14, 63, 29, 28],⟨areaIndex (0,8,9),false,(154929/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[0, 36, 61, 9, 8, 45, 44],⟨areaIndex (3,4,7),true,(4657/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 42, 56, 20, 58, 54, 48],⟨areaIndex (2,7,9),true,(12153/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[5, 45, 12, 20, 5],⟨areaIndex (3,5,7),false,(155653/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[6, 45, 15, 8, 7, 70],⟨areaIndex (0,5,8),true,(56047/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[7, 46, 16, 9, 7],⟨areaIndex (2,3,8),false,(706921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[0, 46, 53, 23, 9, 72, 1],⟨areaIndex (0,5,7),true,(212599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[1, 47, 54, 24, 64, 62, 19],⟨areaIndex (1,5,7),true,(87451/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[33, 47, 17, 58, 8, 9],⟨areaIndex (3,4,7),false,(5161/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[5, 45, 49, 50, 75, 2],⟨areaIndex (0,5,8),true,(135419/1000000)⟩⟩, .support 23 ⟨areaIndex (0,2,5), areaIndex (0,2,9), areaIndex (0,5,9), (2076481/1000000)⟩ [13, 43] ⟨areaIndex (0,5,9),true,(24481/125000)⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(24481/125000)⟩, ⟨areaIndex (0,5,8),true,(135419/1000000)⟩, ⟨areaIndex (3,4,7),false,(5161/20000)⟩,
   ⟨areaIndex (1,5,7),true,(87451/500000)⟩, ⟨areaIndex (0,5,7),true,(212599/1000000)⟩, ⟨areaIndex (2,3,8),false,(706921/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(56047/500000)⟩, ⟨areaIndex (3,5,7),false,(155653/250000)⟩, ⟨areaIndex (2,7,9),true,(12153/100000)⟩,
   ⟨areaIndex (3,4,7),true,(4657/40000)⟩, ⟨areaIndex (0,8,9),false,(154929/200000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 0,[19, 47],⟨areaIndex (0,3,5),true,(701421/1000000)⟩⟩, .regular ⟨.polynomial 24,[77, 76, 10],⟨areaIndex (0,3,4),true,(12097/40000)⟩⟩,
   .regular ⟨.polynomial 1,[45, 78, 6],⟨areaIndex (3,5,7),false,(287269/500000)⟩⟩, .regular ⟨.polynomial 2,[46, 4, 55],⟨areaIndex (0,3,8),false,(325859/500000)⟩⟩,
   .regular ⟨.polynomial 25,[62, 12, 50],⟨areaIndex (2,8,9),true,(30753/100000)⟩⟩, .regular ⟨.polynomial 26,[69, 59, 68, 61, 16],⟨areaIndex (3,5,9),true,(119593/500000)⟩⟩,
   .regular ⟨.polynomial 11,[72, 53, 9, 58, 3],⟨areaIndex (1,5,8),true,(17581/125000)⟩⟩, .regular ⟨.polynomial 12,[71, 54, 27, 59, 4],⟨areaIndex (2,5,8),true,(67349/500000)⟩⟩,
   .regular ⟨.polynomial 14,[55, 87, 66, 7, 0, 84, 4],⟨areaIndex (2,5,7),true,(19017/125000)⟩⟩, .regular ⟨.polynomial 27,[7, 56, 84, 61, 85, 58, 11],⟨areaIndex (0,5,8),true,(88013/500000)⟩⟩,
   .regular ⟨.polynomial 15,[89, 57, 9, 68, 24, 61, 23],⟨areaIndex (0,7,8),true,(125667/1000000)⟩⟩, .regular ⟨.polynomial 28,[25, 57, 11, 69, 89, 58, 46],⟨areaIndex (2,5,9),true,(48361/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(48361/250000)⟩, ⟨areaIndex (0,7,8),true,(125667/1000000)⟩, ⟨areaIndex (0,5,8),true,(88013/500000)⟩,
   ⟨areaIndex (2,5,7),true,(19017/125000)⟩, ⟨areaIndex (2,5,8),true,(67349/500000)⟩, ⟨areaIndex (1,5,8),true,(17581/125000)⟩,
   ⟨areaIndex (3,5,9),true,(119593/500000)⟩, ⟨areaIndex (2,8,9),true,(30753/100000)⟩, ⟨areaIndex (0,3,8),false,(325859/500000)⟩,
   ⟨areaIndex (3,5,7),false,(287269/500000)⟩, ⟨areaIndex (0,3,4),true,(12097/40000)⟩, ⟨areaIndex (0,3,5),true,(701421/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[55, 2, 64],⟨areaIndex (0,3,8),false,(611111/1000000)⟩⟩, .regular ⟨.polynomial 30,[89, 2, 64],⟨areaIndex (0,3,8),true,(311667/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[88, 4, 63],⟨areaIndex (0,4,5),true,(181013/500000)⟩⟩, .regular ⟨.polynomial 18,[53, 8, 67],⟨areaIndex (1,3,8),false,(756523/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[29, 8, 68],⟨areaIndex (2,3,8),false,(339651/500000)⟩⟩, .regular ⟨.polynomial 32,[53, 9, 66],⟨areaIndex (2,4,8),false,(653879/1000000)⟩⟩,
   .support 33 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [13, 0] ⟨areaIndex (2,4,9),true,(110963/1000000)⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (0,2,5),true,(181013/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[63, 73, 24, 96, 0, 33],⟨areaIndex (2,5,7),false,(204443/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[64, 73, 11, 7, 64],⟨areaIndex (0,5,8),false,(47547/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, true⟩,[65, 74, 12, 8, 64, 61],⟨areaIndex (0,8,9),false,(384269/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[0, 69, 94, 12, 21, 78, 77],⟨areaIndex (3,4,7),true,(59171/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(59171/500000)⟩, ⟨areaIndex (0,8,9),false,(384269/500000)⟩, ⟨areaIndex (0,5,8),false,(47547/100000)⟩,
   ⟨areaIndex (2,5,7),false,(204443/500000)⟩, ⟨areaIndex (0,2,5),true,(181013/500000)⟩, ⟨areaIndex (2,4,9),true,(110963/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(653879/1000000)⟩, ⟨areaIndex (2,3,8),false,(339651/500000)⟩, ⟨areaIndex (1,3,8),false,(756523/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(181013/500000)⟩, ⟨areaIndex (0,3,8),true,(311667/1000000)⟩, ⟨areaIndex (0,3,8),false,(611111/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[8, 75, 89, 53, 91, 87, 19],⟨areaIndex (2,7,9),true,(63691/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[38, 77, 17, 40, 103, 67, 64],⟨areaIndex (0,8,9),false,(153309/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[39, 78, 18, 41, 96, 64],⟨areaIndex (1,3,8),false,(366029/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[10, 78, 85, 55, 7, 26, 17],⟨areaIndex (0,5,7),true,(273419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[64, 78, 19, 89, 91, 82, 22],⟨areaIndex (3,7,9),true,(108421/1000000)⟩⟩, .regular ⟨.polynomial 0,[18, 76],⟨areaIndex (0,3,5),true,(725517/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[106, 105, 6],⟨areaIndex (0,3,4),true,(152171/500000)⟩⟩, .regular ⟨.polynomial 1,[74, 107, 3],⟨areaIndex (3,5,7),false,(256859/500000)⟩⟩,
   .regular ⟨.polynomial 25,[90, 7, 78],⟨areaIndex (2,8,9),true,(156691/500000)⟩⟩, .regular ⟨.polynomial 34,[112, 5, 13, 109, 76],⟨areaIndex (0,2,7),true,(27427/250000)⟩⟩,
   .regular ⟨.polynomial 35,[14, 28, 4, 22, 47],⟨areaIndex (0,5,9),true,(250207/1000000)⟩⟩, .regular ⟨.polynomial 9,[5, 82, 7, 87, 3],⟨areaIndex (0,5,8),true,(4521/25000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(4521/25000)⟩, ⟨areaIndex (0,5,9),true,(250207/1000000)⟩, ⟨areaIndex (0,2,7),true,(27427/250000)⟩,
   ⟨areaIndex (2,8,9),true,(156691/500000)⟩, ⟨areaIndex (3,5,7),false,(256859/500000)⟩, ⟨areaIndex (0,3,4),true,(152171/500000)⟩,
   ⟨areaIndex (0,3,5),true,(725517/1000000)⟩, ⟨areaIndex (3,7,9),true,(108421/1000000)⟩, ⟨areaIndex (0,5,7),true,(273419/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(366029/500000)⟩, ⟨areaIndex (0,8,9),false,(153309/200000)⟩, ⟨areaIndex (2,7,9),true,(63691/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 12,[100, 83, 27, 88, 4],⟨areaIndex (2,5,8),true,(76589/500000)⟩⟩, .regular ⟨.polynomial 36,[65, 84, 95, 90, 16],⟨areaIndex (3,7,8),true,(1209/12500)⟩⟩,
   .regular ⟨.polynomial 14,[85, 117, 96, 8, 1, 114, 25],⟨areaIndex (2,5,7),true,(6749/40000)⟩⟩, .regular ⟨.polynomial 37,[93, 5, 20, 115, 102, 114, 50],⟨areaIndex (0,7,9),true,(95331/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[119, 87, 10, 98, 20, 2, 53],⟨areaIndex (0,7,8),true,(136581/1000000)⟩⟩, .regular ⟨.polynomial 28,[21, 87, 6, 99, 119, 88, 76],⟨areaIndex (2,5,9),true,(116999/500000)⟩⟩,
   .regular ⟨.polynomial 17,[116, 6, 91],⟨areaIndex (0,4,5),true,(9171/25000)⟩⟩, .regular ⟨.polynomial 31,[56, 6, 95],⟨areaIndex (2,3,8),false,(330411/500000)⟩⟩,
   .regular ⟨.polynomial 19,[72, 102, 6],⟨areaIndex (2,3,8),true,(83991/250000)⟩⟩, .regular ⟨.polynomial 38,[97, 7, 92],⟨areaIndex (3,5,7),true,(1767/6250)⟩⟩,
   .support 39 ⟨areaIndex (0,2,5), areaIndex (0,5,8), areaIndex (0,2,8), (1023/1000)⟩ [26, 24] ⟨areaIndex (0,2,8),true,(193763/1000000)⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (0,2,5),true,(9171/25000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(9171/25000)⟩, ⟨areaIndex (0,2,8),true,(193763/1000000)⟩, ⟨areaIndex (3,5,7),true,(1767/6250)⟩,
   ⟨areaIndex (2,3,8),true,(83991/250000)⟩, ⟨areaIndex (2,3,8),false,(330411/500000)⟩, ⟨areaIndex (0,4,5),true,(9171/25000)⟩,
   ⟨areaIndex (2,5,9),true,(116999/500000)⟩, ⟨areaIndex (0,7,8),true,(136581/1000000)⟩, ⟨areaIndex (0,7,9),true,(95331/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(6749/40000)⟩, ⟨areaIndex (3,7,8),true,(1209/12500)⟩, ⟨areaIndex (2,5,8),true,(76589/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[91, 2, 20, 124, 130, 114],⟨areaIndex (1,3,7),true,(121887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,5, false⟩,[92, 3, 21, 125, 130, 87],⟨areaIndex (1,5,7),false,(107521/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[93, 4, 22, 126, 129, 114],⟨areaIndex (2,3,7),true,(147217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[94, 5, 23, 127, 3, 64],⟨areaIndex (2,5,7),false,(50247/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[26, 98, 12, 11, 21, 107, 106],⟨areaIndex (3,4,7),true,(1483/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[26, 15, 118, 4, 120, 116, 20],⟨areaIndex (2,7,9),true,(129693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[67, 106, 17, 9, 132, 96, 93],⟨areaIndex (0,8,9),false,(15293/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[68, 107, 18, 10, 125, 93],⟨areaIndex (1,3,8),false,(711883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[12, 18, 114, 5, 8, 26, 20],⟨areaIndex (0,5,7),true,(142359/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[25, 104, 19, 109, 27, 0],⟨areaIndex (0,5,8),true,(91443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,7, true⟩,[26, 105, 20, 110, 9, 8],⟨areaIndex (1,7,8),false,(320891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[27, 106, 21, 111, 123, 20],⟨areaIndex (2,5,8),true,(156181/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(156181/1000000)⟩, ⟨areaIndex (1,7,8),false,(320891/1000000)⟩, ⟨areaIndex (0,5,8),true,(91443/500000)⟩,
   ⟨areaIndex (0,5,7),true,(142359/500000)⟩, ⟨areaIndex (1,3,8),false,(711883/1000000)⟩, ⟨areaIndex (0,8,9),false,(15293/20000)⟩,
   ⟨areaIndex (2,7,9),true,(129693/1000000)⟩, ⟨areaIndex (3,4,7),true,(1483/12500)⟩, ⟨areaIndex (2,5,7),false,(50247/125000)⟩,
   ⟨areaIndex (2,3,7),true,(147217/1000000)⟩, ⟨areaIndex (1,5,7),false,(107521/200000)⟩, ⟨areaIndex (1,3,7),true,(121887/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 0,[19, 107],⟨areaIndex (0,3,5),true,(736431/1000000)⟩⟩, .regular ⟨.polynomial 24,[137, 136, 8],⟨areaIndex (0,3,4),true,(952/3125)⟩⟩,
   .regular ⟨.polynomial 1,[105, 138, 5],⟨areaIndex (3,5,7),false,(502419/1000000)⟩⟩, .regular ⟨.polynomial 2,[106, 5, 115],⟨areaIndex (0,3,8),false,(604251/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[77, 4, 116],⟨areaIndex (2,3,8),false,(657819/1000000)⟩⟩, .regular ⟨.polynomial 25,[123, 11, 111],⟨areaIndex (2,8,9),true,(315693/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[145, 120, 4, 129, 77],⟨areaIndex (0,3,9),true,(40623/250000)⟩⟩, .regular ⟨.polynomial 35,[19, 61, 6, 25, 80],⟨areaIndex (0,5,9),true,(71683/250000)⟩⟩,
   .regular ⟨.polynomial 9,[7, 115, 11, 120, 5],⟨areaIndex (0,5,8),true,(189019/1000000)⟩⟩, .regular ⟨.polynomial 12,[133, 116, 30, 121, 6],⟨areaIndex (2,5,8),true,(79847/500000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 117, 128, 24, 18],⟨areaIndex (3,7,8),true,(24867/250000)⟩⟩, .regular ⟨.polynomial 14,[118, 150, 129, 10, 1, 147, 7],⟨areaIndex (2,5,7),true,(173323/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(173323/1000000)⟩, ⟨areaIndex (3,7,8),true,(24867/250000)⟩, ⟨areaIndex (2,5,8),true,(79847/500000)⟩,
   ⟨areaIndex (0,5,8),true,(189019/1000000)⟩, ⟨areaIndex (0,5,9),true,(71683/250000)⟩, ⟨areaIndex (0,3,9),true,(40623/250000)⟩,
   ⟨areaIndex (2,8,9),true,(315693/1000000)⟩, ⟨areaIndex (2,3,8),false,(657819/1000000)⟩, ⟨areaIndex (0,3,8),false,(604251/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(502419/1000000)⟩, ⟨areaIndex (0,3,4),true,(952/3125)⟩, ⟨areaIndex (0,3,5),true,(736431/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 42,[148, 6, 43, 25, 5, 130, 7],⟨areaIndex (0,7,9),true,(99539/1000000)⟩⟩, .regular ⟨.polynomial 43,[156, 119, 140, 32, 153, 131, 14],⟨areaIndex (0,2,9),true,(93489/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[153, 121, 13, 132, 26, 3, 87],⟨areaIndex (0,7,8),true,(5573/40000)⟩⟩, .regular ⟨.polynomial 28,[27, 121, 7, 133, 1, 122, 110],⟨areaIndex (2,5,9),true,(61969/250000)⟩⟩,
   .regular ⟨.polynomial 17,[150, 7, 125],⟨areaIndex (0,4,5),true,(375019/1000000)⟩⟩, .regular ⟨.polynomial 31,[90, 7, 129],⟨areaIndex (2,3,8),false,(327153/500000)⟩⟩,
   .regular ⟨.polynomial 19,[27, 136, 7],⟨areaIndex (2,3,8),true,(67937/200000)⟩⟩, .regular ⟨.polynomial 38,[131, 8, 126],⟨areaIndex (3,5,7),true,(71367/250000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (0,2,5),true,(375019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[124, 1, 24, 157, 163, 147],⟨areaIndex (1,3,7),true,(122359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,5, false⟩,[125, 2, 25, 158, 163, 120],⟨areaIndex (1,5,7),false,(534223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[126, 3, 26, 159, 162, 147],⟨areaIndex (2,3,7),true,(29587/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(29587/200000)⟩, ⟨areaIndex (1,5,7),false,(534223/1000000)⟩, ⟨areaIndex (1,3,7),true,(122359/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(375019/1000000)⟩, ⟨areaIndex (3,5,7),true,(71367/250000)⟩, ⟨areaIndex (2,3,8),true,(67937/200000)⟩,
   ⟨areaIndex (2,3,8),false,(327153/500000)⟩, ⟨areaIndex (0,4,5),true,(375019/1000000)⟩, ⟨areaIndex (2,5,9),true,(61969/250000)⟩,
   ⟨areaIndex (0,7,8),true,(5573/40000)⟩, ⟨areaIndex (0,2,9),true,(93489/1000000)⟩, ⟨areaIndex (0,7,9),true,(99539/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[127, 4, 27, 160, 3, 97],⟨areaIndex (2,5,7),false,(197673/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[30, 131, 12, 10, 23, 140, 139],⟨areaIndex (3,4,7),true,(5937/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[30, 15, 151, 4, 153, 149, 20],⟨areaIndex (2,7,9),true,(32819/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[100, 139, 17, 8, 13, 129, 126],⟨areaIndex (0,8,9),false,(190983/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[101, 140, 18, 9, 158, 126],⟨areaIndex (1,3,8),false,(704769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[11, 18, 147, 5, 8, 28, 20],⟨areaIndex (0,5,7),true,(295101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[27, 137, 19, 142, 29, 0],⟨areaIndex (0,5,8),true,(190941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,7, true⟩,[28, 138, 20, 143, 9, 8],⟨areaIndex (1,7,8),false,(1569/5000)⟩⟩,
   .regular ⟨.polynomial 0,[17, 139],⟨areaIndex (0,3,5),true,(29567/40000)⟩⟩, .regular ⟨.polynomial 24,[169, 168, 7],⟨areaIndex (0,3,4),true,(15237/50000)⟩⟩,
   .regular ⟨.polynomial 1,[137, 170, 4],⟨areaIndex (3,5,7),false,(123009/250000)⟩⟩, .regular ⟨.polynomial 2,[138, 4, 147],⟨areaIndex (0,3,8),false,(149049/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(149049/250000)⟩, ⟨areaIndex (3,5,7),false,(123009/250000)⟩, ⟨areaIndex (0,3,4),true,(15237/50000)⟩,
   ⟨areaIndex (0,3,5),true,(29567/40000)⟩, ⟨areaIndex (1,7,8),false,(1569/5000)⟩, ⟨areaIndex (0,5,8),true,(190941/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(295101/1000000)⟩, ⟨areaIndex (1,3,8),false,(704769/1000000)⟩, ⟨areaIndex (0,8,9),false,(190983/250000)⟩,
   ⟨areaIndex (2,7,9),true,(32819/250000)⟩, ⟨areaIndex (3,4,7),true,(5937/50000)⟩, ⟨areaIndex (2,5,7),false,(197673/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 25,[154, 9, 142],⟨areaIndex (2,8,9),true,(79319/250000)⟩⟩, .regular ⟨.polynomial 44,[180, 159, 16, 166, 142],⟨areaIndex (1,2,5),true,(112773/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[177, 152, 4, 161, 109],⟨areaIndex (0,3,9),true,(81261/500000)⟩⟩, .regular ⟨.polynomial 35,[18, 93, 6, 23, 112],⟨areaIndex (0,5,9),true,(300907/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[7, 147, 10, 152, 5],⟨areaIndex (0,5,8),true,(195489/1000000)⟩⟩, .regular ⟨.polynomial 12,[165, 148, 29, 153, 6],⟨areaIndex (2,5,8),true,(163933/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[18, 149, 160, 22, 17],⟨areaIndex (3,7,8),true,(1593/15625)⟩⟩, .regular ⟨.polynomial 14,[150, 182, 161, 10, 1, 179, 7],⟨areaIndex (2,5,7),true,(88377/500000)⟩⟩,
   .regular ⟨.polynomial 45,[180, 28, 75, 23, 5, 0, 117],⟨areaIndex (0,7,9),true,(101917/1000000)⟩⟩, .regular ⟨.polynomial 43,[188, 151, 172, 30, 185, 163, 13],⟨areaIndex (0,2,9),true,(19283/200000)⟩⟩,
   .regular ⟨.polynomial 15,[185, 153, 13, 164, 25, 3, 119],⟨areaIndex (0,7,8),true,(14153/100000)⟩⟩, .regular ⟨.polynomial 28,[26, 153, 7, 165, 1, 154, 142],⟨areaIndex (2,5,9),true,(32033/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(32033/125000)⟩, ⟨areaIndex (0,7,8),true,(14153/100000)⟩, ⟨areaIndex (0,2,9),true,(19283/200000)⟩,
   ⟨areaIndex (0,7,9),true,(101917/1000000)⟩, ⟨areaIndex (2,5,7),true,(88377/500000)⟩, ⟨areaIndex (3,7,8),true,(1593/15625)⟩,
   ⟨areaIndex (2,5,8),true,(163933/1000000)⟩, ⟨areaIndex (0,5,8),true,(195489/1000000)⟩, ⟨areaIndex (0,5,9),true,(300907/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(81261/500000)⟩, ⟨areaIndex (1,2,5),true,(112773/1000000)⟩, ⟨areaIndex (2,8,9),true,(79319/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 46,[178, 155, 174, 166, 10, 5, 121],⟨areaIndex (1,7,8),true,(23343/250000)⟩⟩, .regular ⟨.polynomial 30,[185, 2, 6],⟨areaIndex (0,3,8),true,(168241/500000)⟩⟩,
   .regular ⟨.polynomial 17,[184, 9, 159],⟨areaIndex (0,4,5),true,(381489/1000000)⟩⟩, .regular ⟨.polynomial 31,[124, 9, 163],⟨areaIndex (2,3,8),false,(650067/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[28, 170, 9],⟨areaIndex (2,3,8),true,(342887/1000000)⟩⟩, .regular ⟨.polynomial 38,[165, 10, 160],⟨areaIndex (3,5,7),true,(17997/62500)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (0,2,5),true,(381489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[158, 1, 25, 191, 197, 181],⟨areaIndex (1,3,7),true,(61393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,5, false⟩,[159, 2, 26, 192, 197, 154],⟨areaIndex (1,5,7),false,(265583/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[160, 3, 27, 193, 196, 181],⟨areaIndex (2,3,7),true,(18573/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[161, 4, 28, 194, 3, 131],⟨areaIndex (2,5,7),false,(389611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[162, 171, 18, 9, 162],⟨areaIndex (0,5,8),false,(90131/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(90131/200000)⟩, ⟨areaIndex (2,5,7),false,(389611/1000000)⟩, ⟨areaIndex (2,3,7),true,(18573/125000)⟩,
   ⟨areaIndex (1,5,7),false,(265583/500000)⟩, ⟨areaIndex (1,3,7),true,(61393/500000)⟩, ⟨areaIndex (0,2,5),true,(381489/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(17997/62500)⟩, ⟨areaIndex (2,3,8),true,(342887/1000000)⟩, ⟨areaIndex (2,3,8),false,(650067/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(381489/1000000)⟩, ⟨areaIndex (0,3,8),true,(168241/500000)⟩, ⟨areaIndex (1,7,8),true,(23343/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[32, 166, 15, 13, 26, 175, 174],⟨areaIndex (3,4,7),true,(14847/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[32, 18, 12, 5, 188, 184, 24],⟨areaIndex (2,7,9),true,(132073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[135, 174, 20, 9, 16, 164, 161],⟨areaIndex (0,8,9),false,(763197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[136, 175, 21, 10, 193, 161],⟨areaIndex (1,3,8),false,(350071/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[12, 21, 182, 6, 9, 31, 23],⟨areaIndex (0,5,7),true,(7561/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[30, 172, 22, 177, 32, 0],⟨areaIndex (0,5,8),true,(49219/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,7, true⟩,[31, 173, 23, 178, 10, 9],⟨areaIndex (1,7,8),false,(307167/1000000)⟩⟩, .regular ⟨.polynomial 0,[20, 174],⟨areaIndex (0,3,5),true,(37069/50000)⟩⟩,
   .regular ⟨.polynomial 24,[204, 203, 7],⟨areaIndex (0,3,4),true,(38097/125000)⟩⟩, .regular ⟨.polynomial 1,[172, 205, 4],⟨areaIndex (3,5,7),false,(484697/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[173, 4, 182],⟨areaIndex (0,3,8),false,(590261/1000000)⟩⟩, .regular ⟨.polynomial 25,[189, 9, 177],⟨areaIndex (2,8,9),true,(318073/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(318073/1000000)⟩, ⟨areaIndex (0,3,8),false,(590261/1000000)⟩, ⟨areaIndex (3,5,7),false,(484697/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(38097/125000)⟩, ⟨areaIndex (0,3,5),true,(37069/50000)⟩, ⟨areaIndex (1,7,8),false,(307167/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(49219/250000)⟩, ⟨areaIndex (0,5,7),true,(7561/25000)⟩, ⟨areaIndex (1,3,8),false,(350071/500000)⟩,
   ⟨areaIndex (0,8,9),false,(763197/1000000)⟩, ⟨areaIndex (2,7,9),true,(132073/1000000)⟩, ⟨areaIndex (3,4,7),true,(14847/125000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 44,[215, 194, 17, 201, 177],⟨areaIndex (1,2,5),true,(7091/62500)⟩⟩, .regular ⟨.polynomial 41,[212, 187, 4, 196, 144],⟨areaIndex (0,3,9),true,(162533/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 181, 9, 186, 4],⟨areaIndex (0,5,8),true,(5007/25000)⟩⟩, .regular ⟨.polynomial 12,[199, 182, 31, 187, 5],⟨areaIndex (2,5,8),true,(167073/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[18, 183, 194, 22, 17],⟨areaIndex (3,7,8),true,(521/5000)⟩⟩, .regular ⟨.polynomial 14,[184, 216, 195, 9, 1, 213, 6],⟨areaIndex (2,5,7),true,(179373/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[214, 30, 109, 23, 4, 0, 151],⟨areaIndex (0,7,9),true,(52011/500000)⟩⟩, .regular ⟨.polynomial 43,[222, 185, 206, 32, 219, 197, 12],⟨areaIndex (0,2,9),true,(19833/200000)⟩⟩,
   .regular ⟨.polynomial 15,[219, 187, 12, 198, 25, 3, 153],⟨areaIndex (0,7,8),true,(143429/1000000)⟩⟩, .regular ⟨.polynomial 46,[211, 188, 207, 199, 8, 4, 154],⟨areaIndex (1,7,8),true,(9373/100000)⟩⟩,
   .regular ⟨.polynomial 30,[218, 1, 5],⟨areaIndex (0,3,8),true,(340629/1000000)⟩⟩, .regular ⟨.polynomial 17,[217, 8, 192],⟨areaIndex (0,4,5),true,(9657/25000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(9657/25000)⟩, ⟨areaIndex (0,3,8),true,(340629/1000000)⟩, ⟨areaIndex (1,7,8),true,(9373/100000)⟩,
   ⟨areaIndex (0,7,8),true,(143429/1000000)⟩, ⟨areaIndex (0,2,9),true,(19833/200000)⟩, ⟨areaIndex (0,7,9),true,(52011/500000)⟩,
   ⟨areaIndex (2,5,7),true,(179373/1000000)⟩, ⟨areaIndex (3,7,8),true,(521/5000)⟩, ⟨areaIndex (2,5,8),true,(167073/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(5007/25000)⟩, ⟨areaIndex (0,3,9),true,(162533/1000000)⟩, ⟨areaIndex (1,2,5),true,(7091/62500)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 31,[157, 8, 196],⟨areaIndex (2,3,8),false,(646927/1000000)⟩⟩, .regular ⟨.polynomial 19,[27, 203, 8],⟨areaIndex (2,3,8),true,(43223/125000)⟩⟩,
   .regular ⟨.polynomial 38,[198, 9, 193],⟨areaIndex (3,5,7),true,(1451/5000)⟩⟩, .support 39 ⟨areaIndex (0,2,5), areaIndex (0,5,8), areaIndex (0,2,8), (1023/1000)⟩ [32, 27] ⟨areaIndex (0,2,8),true,(106717/500000)⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (0,2,5),true,(9657/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[192, 2, 24, 225, 231, 215],⟨areaIndex (1,3,7),true,(30793/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,5, false⟩,[193, 3, 25, 226, 231, 188],⟨areaIndex (1,5,7),false,(1321/2500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[194, 4, 26, 227, 230, 215],⟨areaIndex (2,3,7),true,(149171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[195, 5, 27, 228, 3, 165],⟨areaIndex (2,5,7),false,(19237/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[196, 205, 18, 10, 196],⟨areaIndex (0,5,8),false,(111627/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[31, 200, 15, 13, 25, 209, 208],⟨areaIndex (3,4,7),true,(59403/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[31, 18, 13, 5, 222, 218, 23],⟨areaIndex (2,7,9),true,(26519/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(26519/200000)⟩, ⟨areaIndex (3,4,7),true,(59403/500000)⟩, ⟨areaIndex (0,5,8),false,(111627/250000)⟩,
   ⟨areaIndex (2,5,7),false,(19237/50000)⟩, ⟨areaIndex (2,3,7),true,(149171/1000000)⟩, ⟨areaIndex (1,5,7),false,(1321/2500)⟩,
   ⟨areaIndex (1,3,7),true,(30793/250000)⟩, ⟨areaIndex (0,2,5),true,(9657/25000)⟩, ⟨areaIndex (0,2,8),true,(106717/500000)⟩,
   ⟨areaIndex (3,5,7),true,(1451/5000)⟩, ⟨areaIndex (2,3,8),true,(43223/125000)⟩, ⟨areaIndex (2,3,8),false,(646927/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,3, true⟩,[169, 9, 18, 4, 226, 194],⟨areaIndex (1,3,7),false,(447783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[170, 10, 19, 5, 170],⟨areaIndex (2,3,7),false,(437427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[171, 210, 22, 12, 18, 200, 197],⟨areaIndex (0,8,9),false,(762593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[14, 22, 217, 7, 10, 31, 24],⟨areaIndex (0,5,7),true,(12321/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[30, 207, 23, 212, 32, 0],⟨areaIndex (0,5,8),true,(201351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[31, 208, 24, 213, 199, 4],⟨areaIndex (1,3,8),false,(139223/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,7, true⟩,[32, 209, 25, 214, 12, 11],⟨areaIndex (1,7,8),false,(75499/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, true⟩,[33, 210, 26, 215, 176, 5],⟨areaIndex (2,3,8),false,(321437/500000)⟩⟩,
   .regular ⟨.polynomial 0,[23, 211],⟨areaIndex (0,3,5),true,(743279/1000000)⟩⟩, .regular ⟨.polynomial 24,[241, 240, 10],⟨areaIndex (0,3,4),true,(152403/500000)⟩⟩,
   .regular ⟨.polynomial 1,[209, 242, 6],⟨areaIndex (3,5,7),false,(59889/125000)⟩⟩, .regular ⟨.polynomial 2,[210, 6, 219],⟨areaIndex (0,3,8),false,(292893/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(292893/500000)⟩, ⟨areaIndex (3,5,7),false,(59889/125000)⟩, ⟨areaIndex (0,3,4),true,(152403/500000)⟩,
   ⟨areaIndex (0,3,5),true,(743279/1000000)⟩, ⟨areaIndex (2,3,8),false,(321437/500000)⟩, ⟨areaIndex (1,7,8),false,(75499/250000)⟩,
   ⟨areaIndex (1,3,8),false,(139223/200000)⟩, ⟨areaIndex (0,5,8),true,(201351/1000000)⟩, ⟨areaIndex (0,5,7),true,(12321/40000)⟩,
   ⟨areaIndex (0,8,9),false,(762593/1000000)⟩, ⟨areaIndex (2,3,7),false,(437427/1000000)⟩, ⟨areaIndex (1,3,7),false,(447783/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 25,[226, 12, 214],⟨areaIndex (2,8,9),true,(63719/200000)⟩⟩, .regular ⟨.polynomial 44,[252, 231, 20, 238, 214],⟨areaIndex (1,2,5),true,(113961/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[249, 224, 4, 233, 181],⟨areaIndex (0,3,9),true,(162543/1000000)⟩⟩, .regular ⟨.polynomial 9,[6, 218, 11, 223, 4],⟨areaIndex (0,5,8),true,(204067/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[236, 219, 34, 224, 5],⟨areaIndex (2,5,8),true,(169529/1000000)⟩⟩, .regular ⟨.polynomial 36,[21, 220, 231, 26, 20],⟨areaIndex (3,7,8),true,(21241/200000)⟩⟩,
   .regular ⟨.polynomial 14,[221, 253, 232, 9, 1, 250, 6],⟨areaIndex (2,5,7),true,(36287/200000)⟩⟩, .regular ⟨.polynomial 42,[251, 6, 146, 27, 4, 233, 11],⟨areaIndex (0,7,9),true,(52799/500000)⟩⟩,
   .regular ⟨.polynomial 43,[259, 222, 243, 35, 256, 234, 13],⟨areaIndex (0,2,9),true,(12681/125000)⟩⟩, .regular ⟨.polynomial 15,[256, 224, 12, 235, 28, 3, 190],⟨areaIndex (0,7,8),true,(36257/250000)⟩⟩,
   .regular ⟨.polynomial 46,[248, 225, 244, 236, 8, 4, 191],⟨areaIndex (1,7,8),true,(94039/1000000)⟩⟩, .regular ⟨.polynomial 30,[255, 1, 5],⟨areaIndex (0,3,8),true,(344233/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(344233/1000000)⟩, ⟨areaIndex (1,7,8),true,(94039/1000000)⟩, ⟨areaIndex (0,7,8),true,(36257/250000)⟩,
   ⟨areaIndex (0,2,9),true,(12681/125000)⟩, ⟨areaIndex (0,7,9),true,(52799/500000)⟩, ⟨areaIndex (2,5,7),true,(36287/200000)⟩,
   ⟨areaIndex (3,7,8),true,(21241/200000)⟩, ⟨areaIndex (2,5,8),true,(169529/1000000)⟩, ⟨areaIndex (0,5,8),true,(204067/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(162543/1000000)⟩, ⟨areaIndex (1,2,5),true,(113961/1000000)⟩, ⟨areaIndex (2,8,9),true,(63719/200000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 17,[254, 8, 229],⟨areaIndex (0,4,5),true,(390067/1000000)⟩⟩, .regular ⟨.polynomial 19,[29, 239, 7],⟨areaIndex (2,3,8),true,(43547/125000)⟩⟩,
   .regular ⟨.polynomial 38,[234, 8, 229],⟨areaIndex (3,5,7),true,(58441/200000)⟩⟩, .support 39 ⟨areaIndex (0,2,5), areaIndex (0,5,8), areaIndex (0,2,8), (1023/1000)⟩ [34, 29] ⟨areaIndex (0,2,8),true,(2721/12500)⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (0,2,5),true,(390067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[228, 2, 25, 261, 267, 251],⟨areaIndex (1,3,7),true,(30879/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,5, false⟩,[229, 3, 26, 262, 267, 224],⟨areaIndex (1,5,7),false,(131483/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[230, 4, 27, 263, 266, 251],⟨areaIndex (2,3,7),true,(29939/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[231, 5, 28, 264, 3, 201],⟨areaIndex (2,5,7),false,(47567/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[232, 241, 17, 9, 232],⟨areaIndex (0,5,8),false,(55363/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[31, 236, 14, 12, 24, 245, 244],⟨areaIndex (3,4,7),true,(11883/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[29, 17, 12, 5, 258, 254, 22],⟨areaIndex (2,7,9),true,(33257/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(33257/250000)⟩, ⟨areaIndex (3,4,7),true,(11883/100000)⟩, ⟨areaIndex (0,5,8),false,(55363/125000)⟩,
   ⟨areaIndex (2,5,7),false,(47567/125000)⟩, ⟨areaIndex (2,3,7),true,(29939/200000)⟩, ⟨areaIndex (1,5,7),false,(131483/250000)⟩,
   ⟨areaIndex (1,3,7),true,(30879/250000)⟩, ⟨areaIndex (0,2,5),true,(390067/1000000)⟩, ⟨areaIndex (0,2,8),true,(2721/12500)⟩,
   ⟨areaIndex (3,5,7),true,(58441/200000)⟩, ⟨areaIndex (2,3,8),true,(43547/125000)⟩, ⟨areaIndex (0,4,5),true,(390067/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,3, true⟩,[205, 9, 17, 4, 262, 230],⟨areaIndex (1,3,7),false,(443137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[206, 10, 18, 5, 206],⟨areaIndex (2,3,7),false,(5417/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[207, 246, 21, 12, 17, 236, 233],⟨areaIndex (0,8,9),false,(762107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[31, 21, 253, 7, 10, 30, 23],⟨areaIndex (0,5,7),true,(156399/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[29, 243, 22, 248, 31, 0],⟨areaIndex (0,5,8),true,(102497/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[30, 244, 23, 249, 235, 4],⟨areaIndex (1,3,8),false,(345893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,7, true⟩,[31, 245, 24, 250, 12, 11],⟨areaIndex (1,7,8),false,(297781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, true⟩,[32, 246, 25, 251, 212, 5],⟨areaIndex (2,3,8),false,(319503/500000)⟩⟩,
   .regular ⟨.polynomial 0,[22, 247],⟨areaIndex (0,3,5),true,(372439/500000)⟩⟩, .regular ⟨.polynomial 24,[277, 276, 10],⟨areaIndex (0,3,4),true,(30483/100000)⟩⟩,
   .regular ⟨.polynomial 1,[245, 278, 6],⟨areaIndex (3,5,7),false,(474339/1000000)⟩⟩, .regular ⟨.polynomial 2,[246, 6, 255],⟨areaIndex (0,3,8),false,(582143/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(582143/1000000)⟩, ⟨areaIndex (3,5,7),false,(474339/1000000)⟩, ⟨areaIndex (0,3,4),true,(30483/100000)⟩,
   ⟨areaIndex (0,3,5),true,(372439/500000)⟩, ⟨areaIndex (2,3,8),false,(319503/500000)⟩, ⟨areaIndex (1,7,8),false,(297781/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(345893/500000)⟩, ⟨areaIndex (0,5,8),true,(102497/500000)⟩, ⟨areaIndex (0,5,7),true,(156399/500000)⟩,
   ⟨areaIndex (0,8,9),false,(762107/1000000)⟩, ⟨areaIndex (2,3,7),false,(5417/12500)⟩, ⟨areaIndex (1,3,7),false,(443137/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 25,[262, 12, 250],⟨areaIndex (2,8,9),true,(79757/250000)⟩⟩, .regular ⟨.polynomial 44,[288, 267, 20, 274, 250],⟨areaIndex (1,2,5),true,(114361/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[285, 260, 4, 269, 217],⟨areaIndex (0,3,9),true,(3251/20000)⟩⟩, .regular ⟨.polynomial 9,[6, 254, 11, 259, 4],⟨areaIndex (0,5,8),true,(20737/100000)⟩⟩,
   .regular ⟨.polynomial 12,[272, 255, 33, 260, 5],⟨areaIndex (2,5,8),true,(171639/1000000)⟩⟩, .regular ⟨.polynomial 36,[21, 256, 267, 26, 20],⟨areaIndex (3,7,8),true,(26999/250000)⟩⟩,
   .regular ⟨.polynomial 14,[257, 289, 268, 9, 1, 286, 6],⟨areaIndex (2,5,7),true,(183163/1000000)⟩⟩, .regular ⟨.polynomial 42,[287, 6, 182, 27, 4, 269, 11],⟨areaIndex (0,7,9),true,(53511/500000)⟩⟩,
   .regular ⟨.polynomial 43,[295, 258, 279, 34, 292, 270, 13],⟨areaIndex (0,2,9),true,(103383/1000000)⟩⟩, .regular ⟨.polynomial 15,[292, 260, 12, 271, 28, 3, 226],⟨areaIndex (0,7,8),true,(73203/500000)⟩⟩,
   .regular ⟨.polynomial 46,[284, 261, 280, 272, 8, 4, 227],⟨areaIndex (1,7,8),true,(11789/125000)⟩⟩, .regular ⟨.polynomial 30,[291, 1, 5],⟨areaIndex (0,3,8),true,(173701/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(173701/500000)⟩, ⟨areaIndex (1,7,8),true,(11789/125000)⟩, ⟨areaIndex (0,7,8),true,(73203/500000)⟩,
   ⟨areaIndex (0,2,9),true,(103383/1000000)⟩, ⟨areaIndex (0,7,9),true,(53511/500000)⟩, ⟨areaIndex (2,5,7),true,(183163/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(26999/250000)⟩, ⟨areaIndex (2,5,8),true,(171639/1000000)⟩, ⟨areaIndex (0,5,8),true,(20737/100000)⟩,
   ⟨areaIndex (0,3,9),true,(3251/20000)⟩, ⟨areaIndex (1,2,5),true,(114361/1000000)⟩, ⟨areaIndex (2,8,9),true,(79757/250000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 17,[290, 8, 265],⟨areaIndex (0,4,5),true,(39337/100000)⟩⟩, .regular ⟨.polynomial 19,[29, 275, 7],⟨areaIndex (2,3,8),true,(350691/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[270, 8, 265],⟨areaIndex (3,5,7),true,(73499/250000)⟩⟩, .support 39 ⟨areaIndex (0,2,5), areaIndex (0,5,8), areaIndex (0,2,8), (1023/1000)⟩ [34, 29] ⟨areaIndex (0,2,8),true,(55297/250000)⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (0,2,5),true,(39337/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[264, 2, 25, 297, 303, 287],⟨areaIndex (1,3,7),true,(7739/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[265, 3, 26, 298, 301, 286],⟨areaIndex (2,3,7),true,(150163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[266, 4, 27, 299, 2, 236],⟨areaIndex (2,5,7),false,(188397/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[267, 276, 16, 8, 267],⟨areaIndex (0,5,8),false,(87947/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[30, 271, 13, 11, 23, 280, 279],⟨areaIndex (3,4,7),true,(118849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[28, 16, 11, 4, 293, 289, 21],⟨areaIndex (2,7,9),true,(133457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, true⟩,[240, 8, 16, 4, 297, 265],⟨areaIndex (1,3,7),false,(54889/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(54889/125000)⟩, ⟨areaIndex (2,7,9),true,(133457/1000000)⟩, ⟨areaIndex (3,4,7),true,(118849/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(87947/200000)⟩, ⟨areaIndex (2,5,7),false,(188397/500000)⟩, ⟨areaIndex (2,3,7),true,(150163/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(7739/62500)⟩, ⟨areaIndex (0,2,5),true,(39337/100000)⟩, ⟨areaIndex (0,2,8),true,(55297/250000)⟩,
   ⟨areaIndex (3,5,7),true,(73499/250000)⟩, ⟨areaIndex (2,3,8),true,(350691/1000000)⟩, ⟨areaIndex (0,4,5),true,(39337/100000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[241, 9, 17, 5, 241],⟨areaIndex (2,3,7),false,(429841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[242, 281, 20, 11, 16, 271, 268],⟨areaIndex (0,8,9),false,(190423/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[30, 20, 288, 7, 9, 29, 22],⟨areaIndex (0,5,7),true,(317033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[28, 278, 21, 283, 30, 0],⟨areaIndex (0,5,8),true,(1041/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[29, 279, 22, 284, 270, 4],⟨areaIndex (1,3,8),false,(343997/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, true⟩,[30, 280, 23, 285, 246, 4],⟨areaIndex (2,3,8),false,(635619/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[20, 281],⟨areaIndex (0,3,5),true,(46641/62500)⟩⟩, .regular ⟨.polynomial 47,[20, 282],⟨areaIndex (1,3,5),true,(347081/500000)⟩⟩,
   .regular ⟨.polynomial 24,[312, 311, 10],⟨areaIndex (0,3,4),true,(304849/1000000)⟩⟩, .regular ⟨.polynomial 1,[280, 313, 6],⟨areaIndex (3,5,7),false,(58763/125000)⟩⟩,
   .regular ⟨.polynomial 2,[281, 6, 290],⟨areaIndex (0,3,8),false,(578937/1000000)⟩⟩, .regular ⟨.polynomial 25,[297, 12, 285],⟨areaIndex (2,8,9),true,(319457/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(319457/1000000)⟩, ⟨areaIndex (0,3,8),false,(578937/1000000)⟩, ⟨areaIndex (3,5,7),false,(58763/125000)⟩,
   ⟨areaIndex (0,3,4),true,(304849/1000000)⟩, ⟨areaIndex (1,3,5),true,(347081/500000)⟩, ⟨areaIndex (0,3,5),true,(46641/62500)⟩,
   ⟨areaIndex (2,3,8),false,(635619/1000000)⟩, ⟨areaIndex (1,3,8),false,(343997/500000)⟩, ⟨areaIndex (0,5,8),true,(1041/5000)⟩,
   ⟨areaIndex (0,5,7),true,(317033/1000000)⟩, ⟨areaIndex (0,8,9),false,(190423/250000)⟩, ⟨areaIndex (2,3,7),false,(429841/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 44,[323, 302, 19, 309, 285],⟨areaIndex (1,2,5),true,(114709/1000000)⟩⟩, .regular ⟨.polynomial 41,[320, 295, 4, 304, 252],⟨areaIndex (0,3,9),true,(40639/250000)⟩⟩,
   .regular ⟨.polynomial 9,[7, 289, 11, 294, 4],⟨areaIndex (0,5,8),true,(52587/250000)⟩⟩, .regular ⟨.polynomial 12,[307, 290, 32, 295, 5],⟨areaIndex (2,5,8),true,(173527/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[21, 291, 302, 25, 20],⟨areaIndex (3,7,8),true,(54813/500000)⟩⟩, .regular ⟨.polynomial 14,[292, 324, 303, 10, 1, 321, 6],⟨areaIndex (2,5,7),true,(92351/500000)⟩⟩,
   .regular ⟨.polynomial 42,[322, 6, 217, 26, 4, 304, 12],⟨areaIndex (0,7,9),true,(54127/500000)⟩⟩, .regular ⟨.polynomial 15,[326, 294, 12, 305, 26, 2, 260],⟨areaIndex (0,7,8),true,(147647/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[318, 295, 12, 306, 7, 3, 261],⟨areaIndex (1,7,8),true,(5911/62500)⟩⟩, .regular ⟨.polynomial 17,[323, 6, 298],⟨areaIndex (0,4,5),true,(99087/250000)⟩⟩,
   .regular ⟨.polynomial 38,[302, 5, 297],⟨areaIndex (3,5,7),true,(147813/500000)⟩⟩, .support 39 ⟨areaIndex (0,2,5), areaIndex (0,5,8), areaIndex (0,2,8), (1023/1000)⟩ [30, 26] ⟨areaIndex (0,2,8),true,(5607/25000)⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(5607/25000)⟩, ⟨areaIndex (3,5,7),true,(147813/500000)⟩, ⟨areaIndex (0,4,5),true,(99087/250000)⟩,
   ⟨areaIndex (1,7,8),true,(5911/62500)⟩, ⟨areaIndex (0,7,8),true,(147647/1000000)⟩, ⟨areaIndex (0,7,9),true,(54127/500000)⟩,
   ⟨areaIndex (2,5,7),true,(92351/500000)⟩, ⟨areaIndex (3,7,8),true,(54813/500000)⟩, ⟨areaIndex (2,5,8),true,(173527/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(52587/250000)⟩, ⟨areaIndex (0,3,9),true,(40639/250000)⟩, ⟨areaIndex (1,2,5),true,(114709/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 20,[2],⟨areaIndex (0,2,5),true,(99087/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[296, 2, 22, 329, 335, 17],⟨areaIndex (1,3,7),true,(124121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[297, 3, 23, 330, 333, 318],⟨areaIndex (2,3,7),true,(150589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[298, 4, 24, 331, 2, 268],⟨areaIndex (2,5,7),false,(74677/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[26, 302, 9, 8, 19, 311, 310],⟨areaIndex (3,4,7),true,(59433/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[24, 12, 8, 3, 324, 320, 17],⟨areaIndex (2,7,9),true,(26771/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[271, 7, 12, 3, 271],⟨areaIndex (2,3,7),false,(26667/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[25, 14, 317, 4, 6, 24, 16],⟨areaIndex (0,5,7),true,(160419/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, true⟩,[22, 307, 15, 312, 273, 1],⟨areaIndex (2,3,8),false,(632547/1000000)⟩⟩, .regular ⟨.polynomial 0,[13, 308],⟨areaIndex (0,3,5),true,(747497/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[338, 337, 5],⟨areaIndex (0,3,4),true,(152433/500000)⟩⟩, .regular ⟨.polynomial 1,[306, 339, 3],⟨areaIndex (3,5,7),false,(466299/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(466299/1000000)⟩, ⟨areaIndex (0,3,4),true,(152433/500000)⟩, ⟨areaIndex (0,3,5),true,(747497/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(632547/1000000)⟩, ⟨areaIndex (0,5,7),true,(160419/500000)⟩, ⟨areaIndex (2,3,7),false,(26667/62500)⟩,
   ⟨areaIndex (2,7,9),true,(26771/200000)⟩, ⟨areaIndex (3,4,7),true,(59433/500000)⟩, ⟨areaIndex (2,5,7),false,(74677/200000)⟩,
   ⟨areaIndex (2,3,7),true,(150589/1000000)⟩, ⟨areaIndex (1,3,7),true,(124121/1000000)⟩, ⟨areaIndex (0,2,5),true,(99087/250000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 25,[322, 6, 310],⟨areaIndex (2,8,9),true,(63971/200000)⟩⟩, .regular ⟨.polynomial 44,[348, 327, 12, 334, 310],⟨areaIndex (1,2,5),true,(115023/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[345, 320, 3, 329, 277],⟨areaIndex (0,3,9),true,(162561/1000000)⟩⟩, .regular ⟨.polynomial 9,[5, 314, 7, 319, 3],⟨areaIndex (0,5,8),true,(213071/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[13, 315, 326, 17, 12],⟨areaIndex (3,7,8),true,(111139/1000000)⟩⟩, .regular ⟨.polynomial 42,[345, 4, 240, 17, 2, 327, 8],⟨areaIndex (0,7,9),true,(109369/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[349, 317, 8, 328, 17, 1, 283],⟨areaIndex (0,7,8),true,(37199/250000)⟩⟩, .regular ⟨.polynomial 30,[347, 0, 2],⟨areaIndex (0,3,8),true,(70587/200000)⟩⟩,
   .regular ⟨.polynomial 17,[346, 4, 321],⟨areaIndex (0,4,5),true,(399071/1000000)⟩⟩, .regular ⟨.polynomial 48,[2, 3, 319],⟨areaIndex (0,8,9),true,(70233/200000)⟩⟩,
   .regular ⟨.polynomial 38,[326, 5, 321],⟨areaIndex (3,5,7),true,(297139/1000000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (0,2,5),true,(399071/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(399071/1000000)⟩, ⟨areaIndex (3,5,7),true,(297139/1000000)⟩, ⟨areaIndex (0,8,9),true,(70233/200000)⟩,
   ⟨areaIndex (0,4,5),true,(399071/1000000)⟩, ⟨areaIndex (0,3,8),true,(70587/200000)⟩, ⟨areaIndex (0,7,8),true,(37199/250000)⟩,
   ⟨areaIndex (0,7,9),true,(109369/1000000)⟩, ⟨areaIndex (3,7,8),true,(111139/1000000)⟩, ⟨areaIndex (0,5,8),true,(213071/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(162561/1000000)⟩, ⟨areaIndex (1,2,5),true,(115023/1000000)⟩, ⟨areaIndex (2,8,9),true,(63971/200000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,0,5, false⟩,[319, 1, 16, 352, 319],⟨areaIndex (0,5,7),false,(244999/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,2, false⟩,[320, 2, 17, 353, 360, 347, 11],⟨areaIndex (1,2,7),true,(95327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[321, 3, 18, 354, 357, 342],⟨areaIndex (2,3,7),true,(30197/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,4,5, true⟩,[322, 4, 19, 355, 320, 291],⟨areaIndex (4,5,7),false,(261313/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[323, 332, 12, 8, 323],⟨areaIndex (0,5,8),false,(217101/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[324, 333, 13, 9, 364, 351, 15],⟨areaIndex (1,2,8),true,(101831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[21, 13, 340, 3, 6, 20, 14],⟨areaIndex (0,5,7),true,(12973/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[19, 330, 14, 335, 21, 0],⟨areaIndex (0,5,8),true,(213767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[4, 331, 332, 333, 4],⟨areaIndex (4,5,8),false,(168313/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(168313/500000)⟩, ⟨areaIndex (0,5,8),true,(213767/1000000)⟩, ⟨areaIndex (0,5,7),true,(12973/40000)⟩,
   ⟨areaIndex (1,2,8),true,(101831/1000000)⟩, ⟨areaIndex (0,5,8),false,(217101/500000)⟩, ⟨areaIndex (4,5,7),false,(261313/500000)⟩,
   ⟨areaIndex (2,3,7),true,(30197/200000)⟩, ⟨areaIndex (1,2,7),true,(95327/1000000)⟩, ⟨areaIndex (0,5,7),false,(244999/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(399071/1000000)⟩, ⟨areaIndex (0,3,5),true,(747497/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(70587/200000)⟩, ⟨areaIndex (0,3,9),true,(162561/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(399071/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(12973/40000)⟩,
   ⟨areaIndex (0,5,7),false,(244999/500000)⟩, ⟨areaIndex (0,5,8),true,(213767/1000000)⟩, ⟨areaIndex (0,5,8),false,(217101/500000)⟩,
   ⟨areaIndex (0,8,9),true,(70233/200000)⟩, ⟨areaIndex (1,2,7),true,(95327/1000000)⟩, ⟨areaIndex (1,2,8),true,(101831/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (3,5,7),true,(297139/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(119593/500000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),false,(168313/500000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hsub : exported.all (state26.contains) = true := by decide +kernel
  intro e he
  exact hb27 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmpppStage0
