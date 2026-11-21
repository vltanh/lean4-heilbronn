module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rpmmmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmmmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(73251/250000)), ((21139/200000),(35261/62500)), ((52887/125000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(5029/8000)), ((21469/50000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((170127/500000),(907/1000)), ((78403/250000),(875357/1000000)), ((1443/10000),(645551/1000000)), ((441581/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(72619/125000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) false, Bracket.fact (1,4,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (0,3,8) true, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(926484807/1600000000)⟩, ⟨areaIndex (1,4,5),false,(5029/8000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,4),false,(106407176803/125000000000)⟩, ⟨areaIndex (0,1,9),false,(7116521107/15625000000)⟩,
   ⟨areaIndex (0,1,4),false,(145764953699/250000000000)⟩, ⟨areaIndex (0,1,3),false,(9990715739/15625000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83510728909/200000000000)⟩, ⟨areaIndex (1,5,9),true,(8139858563/62500000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(5272644737/12500000000)⟩, ⟨areaIndex (1,3,4),true,(377368757/1000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(82524059349/250000000000)⟩, ⟨areaIndex (0,2,3),true,(15321410737/62500000000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (926484807/1600000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (5029/8000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (106407176803/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (7116521107/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (145764953699/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (9990715739/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83510728909/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (8139858563/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (5272644737/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (377368757/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (82524059349/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (15321410737/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 3 2 4 5 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 4 2 3 5 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 3 5 0 1 4 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 3 5 0 2 4 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 3 5 0 4 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 4 8 0 3 5 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,1,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,2,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,5,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,4,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (2,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (3,4,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[(0,3,4),(0,1,4)]), ((-20164/15625),[(0,3,4)]), ((20164/15625),[(1,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 3) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation23 : Relation := .fan (0,3,5) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (1,3,8) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,3,8) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,4,5) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 0 4 1 3 5 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 2 4 0 3 5 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 7 9 2 3 5 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (3,5,7,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def terms31 : SignedPoly := [((1),[(0,3,5),(2,3,5)]), ((-1023/1000),[(0,3,5)]), ((1023/1000),[(0,2,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation32 : Relation := .fan (0,2,4) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,3,4) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 1 9 2 3 4 5

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 36, 17],⟨areaIndex (0,3,8),false,(662841/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 16, 11],⟨areaIndex (3,4,8),false,(196527/500000)⟩⟩,
   .regular ⟨.polynomial 2,[48, 43, 47, 46, 6],⟨areaIndex (0,1,3),true,(31233/200000)⟩⟩, .regular ⟨.polynomial 3,[49, 35, 48, 37, 10],⟨areaIndex (1,2,4),true,(95467/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[45, 18, 43, 21, 3],⟨areaIndex (3,4,7),true,(5521/50000)⟩⟩, .regular ⟨.polynomial 5,[46, 32, 41, 37, 11],⟨areaIndex (3,4,8),true,(85443/500000)⟩⟩,
   .regular ⟨.polynomial 6,[37, 16, 34, 21, 6],⟨areaIndex (1,5,8),true,(22511/200000)⟩⟩, .regular ⟨.polynomial 7,[28, 46, 18, 51, 27, 47, 10],⟨areaIndex (2,5,7),true,(141709/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[33, 44, 23, 51, 31, 46, 11],⟨areaIndex (2,5,8),true,(112481/1000000)⟩⟩, .regular ⟨.polynomial 9,[54, 24, 36, 49, 45, 40, 9],⟨areaIndex (0,1,8),true,(39341/250000)⟩⟩,
   .regular ⟨.polynomial 10,[53, 25, 29, 50, 46, 35, 10],⟨areaIndex (0,2,8),true,(164887/1000000)⟩⟩, .regular ⟨.polynomial 11,[48, 26, 20, 51, 47, 27, 11],⟨areaIndex (0,7,8),true,(20911/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(20911/200000)⟩, ⟨areaIndex (0,2,8),true,(164887/1000000)⟩, ⟨areaIndex (0,1,8),true,(39341/250000)⟩,
   ⟨areaIndex (2,5,8),true,(112481/1000000)⟩, ⟨areaIndex (2,5,7),true,(141709/1000000)⟩, ⟨areaIndex (1,5,8),true,(22511/200000)⟩,
   ⟨areaIndex (3,4,8),true,(85443/500000)⟩, ⟨areaIndex (3,4,7),true,(5521/50000)⟩, ⟨areaIndex (1,2,4),true,(95467/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(31233/200000)⟩, ⟨areaIndex (3,4,8),false,(196527/500000)⟩, ⟨areaIndex (0,3,8),false,(662841/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[52, 21, 28, 48, 51, 22, 10],⟨areaIndex (0,5,7),true,(110023/1000000)⟩⟩, .regular ⟨.polynomial 13,[3, 49, 40],⟨areaIndex (0,1,4),true,(85841/250000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 50, 33],⟨areaIndex (0,2,4),true,(350887/1000000)⟩⟩, .regular ⟨.polynomial 15,[54, 2, 31],⟨areaIndex (0,3,5),true,(296023/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[55, 4, 30],⟨areaIndex (0,3,8),true,(58111/200000)⟩⟩, .regular ⟨.polynomial 17,[53, 5, 26],⟨areaIndex (0,4,7),true,(58111/200000)⟩⟩,
   .regular ⟨.polynomial 18,[37, 9, 28],⟨areaIndex (2,4,5),true,(298481/1000000)⟩⟩, .regular ⟨.polynomial 19,[13, 34, 29],⟨areaIndex (3,4,5),true,(178443/500000)⟩⟩,
   .regular ⟨.polynomial 20,[0],⟨areaIndex (2,3,5),false,(321557/500000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,4),false,(701519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, true⟩,[28, 49, 58, 12, 19, 25],⟨areaIndex (0,3,8),false,(276573/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[26, 18, 5, 62, 69, 57, 19],⟨areaIndex (1,2,7),true,(9327/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(9327/100000)⟩, ⟨areaIndex (0,3,8),false,(276573/500000)⟩, ⟨areaIndex (2,3,4),false,(701519/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(321557/500000)⟩, ⟨areaIndex (3,4,5),true,(178443/500000)⟩, ⟨areaIndex (2,4,5),true,(298481/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(58111/200000)⟩, ⟨areaIndex (0,3,8),true,(58111/200000)⟩, ⟨areaIndex (0,3,5),true,(296023/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(350887/1000000)⟩, ⟨areaIndex (0,1,4),true,(85841/250000)⟩, ⟨areaIndex (0,5,7),true,(110023/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[27, 18, 60, 7, 70, 58, 20],⟨areaIndex (1,2,8),true,(23461/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[2, 39, 13, 64, 66, 19],⟨areaIndex (3,4,7),true,(36353/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, true⟩,[27, 36, 19, 53, 28, 4, 5],⟨areaIndex (2,3,8),false,(691767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[28, 37, 20, 54, 3, 47, 19],⟨areaIndex (2,7,8),true,(50123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[6, 2, 48, 52, 3, 57, 55],⟨areaIndex (1,7,8),true,(14729/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[2, 43, 1, 53, 71, 13, 64],⟨areaIndex (0,5,7),true,(6121/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[30, 40, 45, 24, 8, 9],⟨areaIndex (2,3,8),false,(114323/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[31, 41, 46, 25, 56, 12],⟨areaIndex (2,5,8),true,(23/200)⟩⟩,
   .support 22 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (20164/15625)⟩ [73, 38] ⟨areaIndex (1,3,4),true,(380443/1000000)⟩, .regular ⟨.polynomial 23,[72, 3, 49],⟨areaIndex (0,3,5),true,(15421/50000)⟩⟩,
   .regular ⟨.polynomial 24,[64, 5, 48],⟨areaIndex (1,3,8),true,(37979/125000)⟩⟩, .regular ⟨.polynomial 25,[59, 7, 49],⟨areaIndex (2,3,8),true,(143123/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(143123/500000)⟩, ⟨areaIndex (1,3,8),true,(37979/125000)⟩, ⟨areaIndex (0,3,5),true,(15421/50000)⟩,
   ⟨areaIndex (1,3,4),true,(380443/1000000)⟩, ⟨areaIndex (2,5,8),true,(23/200)⟩, ⟨areaIndex (2,3,8),false,(114323/200000)⟩,
   ⟨areaIndex (0,5,7),true,(6121/50000)⟩, ⟨areaIndex (1,7,8),true,(14729/125000)⟩, ⟨areaIndex (2,7,8),true,(50123/500000)⟩,
   ⟨areaIndex (2,3,8),false,(691767/1000000)⟩, ⟨areaIndex (3,4,7),true,(36353/250000)⟩, ⟨areaIndex (1,2,8),true,(23461/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 26,[55, 4, 46],⟨areaIndex (2,4,5),true,(301/1000)⟩⟩, .regular ⟨.polynomial 2,[83, 78, 23, 81, 41],⟨areaIndex (0,1,3),true,(1747/10000)⟩⟩,
   .regular ⟨.polynomial 3,[84, 5, 24, 72, 45],⟨areaIndex (1,2,4),true,(4211/40000)⟩⟩, .regular ⟨.polynomial 5,[80, 66, 75, 6, 45],⟨areaIndex (3,4,8),true,(171377/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 79, 51, 84, 60, 6, 43],⟨areaIndex (2,5,7),true,(147343/1000000)⟩⟩, .regular ⟨.polynomial 27,[72, 77, 56, 27, 6, 79, 44],⟨areaIndex (1,5,8),true,(117121/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[67, 78, 57, 27, 6, 80, 45],⟨areaIndex (2,5,8),true,(3611/31250)⟩⟩, .regular ⟨.polynomial 28,[9, 63, 59, 28, 82, 6, 21],⟨areaIndex (0,5,7),true,(127307/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[30, 59, 71, 10, 80, 75, 44],⟨areaIndex (0,1,8),true,(172427/1000000)⟩⟩, .regular ⟨.polynomial 10,[30, 60, 64, 11, 81, 70, 45],⟨areaIndex (0,2,8),true,(172951/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[28, 61, 55, 12, 82, 62, 46],⟨areaIndex (0,7,8),true,(3473/31250)⟩⟩, .regular ⟨.polynomial 29,[72, 55, 62, 65, 4, 60, 16],⟨areaIndex (5,7,9),true,(20373/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(20373/200000)⟩, ⟨areaIndex (0,7,8),true,(3473/31250)⟩, ⟨areaIndex (0,2,8),true,(172951/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(172427/1000000)⟩, ⟨areaIndex (0,5,7),true,(127307/1000000)⟩, ⟨areaIndex (2,5,8),true,(3611/31250)⟩,
   ⟨areaIndex (1,5,8),true,(117121/1000000)⟩, ⟨areaIndex (2,5,7),true,(147343/1000000)⟩, ⟨areaIndex (3,4,8),true,(171377/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(4211/40000)⟩, ⟨areaIndex (0,1,3),true,(1747/10000)⟩, ⟨areaIndex (2,4,5),true,(301/1000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 13,[3, 84, 75],⟨areaIndex (0,1,4),true,(358427/1000000)⟩⟩, .regular ⟨.polynomial 14,[3, 85, 68],⟨areaIndex (0,2,4),true,(358951/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[89, 6, 66],⟨areaIndex (0,3,5),true,(313307/1000000)⟩⟩, .regular ⟨.polynomial 16,[90, 4, 65],⟨areaIndex (0,3,8),true,(18571/62500)⟩⟩,
   .regular ⟨.polynomial 17,[88, 5, 61],⟨areaIndex (0,4,7),true,(18571/62500)⟩⟩, .regular ⟨.polynomial 18,[72, 10, 63],⟨areaIndex (2,4,5),true,(18847/62500)⟩⟩,
   .regular ⟨.polynomial 19,[14, 69, 64],⟨areaIndex (3,4,5),true,(357377/1000000)⟩⟩, .regular ⟨.polynomial 30,[71, 68, 7],⟨areaIndex (3,5,9),true,(57573/200000)⟩⟩,
   .support 31 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [5, 35] ⟨areaIndex (0,2,5),true,(23269/200000)⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,3,5),false,(642623/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,3,4),false,(43653/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, true⟩,[65, 86, 95, 14, 21, 62],⟨areaIndex (0,3,8),false,(55019/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(55019/100000)⟩, ⟨areaIndex (2,3,4),false,(43653/62500)⟩, ⟨areaIndex (2,3,5),false,(642623/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(23269/200000)⟩, ⟨areaIndex (3,5,9),true,(57573/200000)⟩, ⟨areaIndex (3,4,5),true,(357377/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(18847/62500)⟩, ⟨areaIndex (0,4,7),true,(18571/62500)⟩, ⟨areaIndex (0,3,8),true,(18571/62500)⟩,
   ⟨areaIndex (0,3,5),true,(313307/1000000)⟩, ⟨areaIndex (0,2,4),true,(358951/1000000)⟩, ⟨areaIndex (0,1,4),true,(358427/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[63, 34, 7, 99, 106, 94, 21],⟨areaIndex (1,2,7),true,(11793/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[64, 21, 97, 9, 107, 95, 22],⟨areaIndex (1,2,8),true,(6081/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[2, 76, 15, 101, 103, 22],⟨areaIndex (3,4,7),true,(36569/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[64, 73, 21, 90, 2, 83, 22],⟨areaIndex (2,7,8),true,(50619/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[5, 1, 84, 88, 2, 29, 91],⟨areaIndex (1,7,8),true,(30493/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[34, 79, 1, 89, 8, 14, 100],⟨areaIndex (0,5,7),true,(16977/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[66, 76, 81, 26, 110, 16, 9],⟨areaIndex (0,2,8),true,(35199/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[67, 77, 82, 27, 8, 9],⟨areaIndex (2,3,8),false,(569751/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 104, 87],⟨areaIndex (0,2,4),true,(72399/200000)⟩⟩, .regular ⟨.polynomial 23,[108, 3, 85],⟨areaIndex (0,3,5),true,(40227/125000)⟩⟩,
   .regular ⟨.polynomial 24,[100, 5, 84],⟨areaIndex (1,3,8),true,(76993/250000)⟩⟩, .regular ⟨.polynomial 33,[95, 91, 8],⟨areaIndex (2,3,4),true,(83069/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(83069/250000)⟩, ⟨areaIndex (1,3,8),true,(76993/250000)⟩, ⟨areaIndex (0,3,5),true,(40227/125000)⟩,
   ⟨areaIndex (0,2,4),true,(72399/200000)⟩, ⟨areaIndex (2,3,8),false,(569751/1000000)⟩, ⟨areaIndex (0,2,8),true,(35199/200000)⟩,
   ⟨areaIndex (0,5,7),true,(16977/125000)⟩, ⟨areaIndex (1,7,8),true,(30493/250000)⟩, ⟨areaIndex (2,7,8),true,(50619/500000)⟩,
   ⟨areaIndex (3,4,7),true,(36569/250000)⟩, ⟨areaIndex (1,2,8),true,(6081/62500)⟩, ⟨areaIndex (1,2,7),true,(11793/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 25,[96, 8, 86],⟨areaIndex (2,3,8),true,(143619/500000)⟩⟩, .regular ⟨.polynomial 2,[119, 114, 24, 117, 77],⟨areaIndex (0,1,3),true,(89519/500000)⟩⟩,
   .regular ⟨.polynomial 3,[120, 41, 25, 108, 81],⟨areaIndex (1,2,4),true,(53733/500000)⟩⟩, .regular ⟨.polynomial 34,[109, 19, 106, 97, 17],⟨areaIndex (1,3,9),true,(102703/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[22, 115, 87, 120, 96, 6, 79],⟨areaIndex (2,5,7),true,(148871/1000000)⟩⟩, .regular ⟨.polynomial 27,[108, 113, 92, 28, 6, 115, 80],⟨areaIndex (1,5,8),true,(4769/40000)⟩⟩,
   .regular ⟨.polynomial 8,[103, 114, 93, 9, 5, 116, 81],⟨areaIndex (2,5,8),true,(58439/500000)⟩⟩, .regular ⟨.polynomial 35,[7, 105, 24, 112, 25, 3, 21],⟨areaIndex (1,4,9),true,(167253/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[31, 95, 107, 10, 116, 111, 80],⟨areaIndex (0,1,8),true,(176997/1000000)⟩⟩, .regular ⟨.polynomial 10,[12, 96, 100, 11, 117, 106, 81],⟨areaIndex (0,2,8),true,(88443/500000)⟩⟩,
   .regular ⟨.polynomial 11,[29, 97, 91, 12, 118, 98, 82],⟨areaIndex (0,7,8),true,(14293/125000)⟩⟩, .regular ⟨.polynomial 29,[108, 91, 98, 101, 4, 96, 15],⟨areaIndex (5,7,9),true,(20483/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(20483/200000)⟩, ⟨areaIndex (0,7,8),true,(14293/125000)⟩, ⟨areaIndex (0,2,8),true,(88443/500000)⟩,
   ⟨areaIndex (0,1,8),true,(176997/1000000)⟩, ⟨areaIndex (1,4,9),true,(167253/1000000)⟩, ⟨areaIndex (2,5,8),true,(58439/500000)⟩,
   ⟨areaIndex (1,5,8),true,(4769/40000)⟩, ⟨areaIndex (2,5,7),true,(148871/1000000)⟩, ⟨areaIndex (1,3,9),true,(102703/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(53733/500000)⟩, ⟨areaIndex (0,1,3),true,(89519/500000)⟩, ⟨areaIndex (2,3,8),true,(143619/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 13,[3, 120, 111],⟨areaIndex (0,1,4),true,(362997/1000000)⟩⟩, .regular ⟨.polynomial 14,[3, 121, 104],⟨areaIndex (0,2,4),true,(181443/500000)⟩⟩,
   .regular ⟨.polynomial 16,[125, 3, 100],⟨areaIndex (0,3,8),true,(37543/125000)⟩⟩, .regular ⟨.polynomial 17,[123, 4, 96],⟨areaIndex (0,4,7),true,(37543/125000)⟩⟩,
   .regular ⟨.polynomial 18,[107, 9, 98],⟨areaIndex (2,4,5),true,(151439/500000)⟩⟩, .regular ⟨.polynomial 30,[105, 102, 5],⟨areaIndex (3,5,9),true,(57683/200000)⟩⟩,
   .support 31 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [20, 32] ⟨areaIndex (0,2,5),true,(119659/1000000)⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,4),false,(348561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, true⟩,[98, 119, 128, 11, 18, 95],⟨areaIndex (0,3,8),false,(274749/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[96, 30, 5, 132, 139, 127, 18],⟨areaIndex (1,2,7),true,(11823/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[97, 54, 130, 7, 140, 128, 19],⟨areaIndex (1,2,8),true,(49059/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[2, 109, 12, 134, 136, 55],⟨areaIndex (3,4,7),true,(146461/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(146461/1000000)⟩, ⟨areaIndex (1,2,8),true,(49059/500000)⟩, ⟨areaIndex (1,2,7),true,(11823/125000)⟩,
   ⟨areaIndex (0,3,8),false,(274749/500000)⟩, ⟨areaIndex (2,3,4),false,(348561/500000)⟩, ⟨areaIndex (0,2,5),true,(119659/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(57683/200000)⟩, ⟨areaIndex (2,4,5),true,(151439/500000)⟩, ⟨areaIndex (0,4,7),true,(37543/125000)⟩,
   ⟨areaIndex (0,3,8),true,(37543/125000)⟩, ⟨areaIndex (0,2,4),true,(181443/500000)⟩, ⟨areaIndex (0,1,4),true,(362997/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[97, 106, 18, 123, 2, 116, 19],⟨areaIndex (2,7,8),true,(203/2000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[5, 1, 117, 121, 2, 26, 124],⟨areaIndex (1,7,8),true,(122753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[30, 112, 1, 122, 7, 28, 133],⟨areaIndex (0,5,7),true,(69057/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[99, 109, 114, 59, 143, 13, 8],⟨areaIndex (0,2,8),true,(44719/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[100, 110, 115, 60, 8, 42],⟨areaIndex (2,3,8),false,(56903/100000)⟩⟩, .regular ⟨.polynomial 32,[1, 137, 120],⟨areaIndex (0,2,4),true,(91219/250000)⟩⟩,
   .regular ⟨.polynomial 23,[141, 3, 118],⟨areaIndex (0,3,5),true,(162057/500000)⟩⟩, .regular ⟨.polynomial 24,[133, 5, 117],⟨areaIndex (1,3,8),true,(308753/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[128, 124, 8],⟨areaIndex (2,3,4),true,(332461/1000000)⟩⟩, .regular ⟨.polynomial 25,[129, 8, 119],⟨areaIndex (2,3,8),true,(23/80)⟩⟩,
   .regular ⟨.polynomial 2,[152, 147, 21, 150, 110],⟨areaIndex (0,1,3),true,(90177/500000)⟩⟩, .regular ⟨.polynomial 36,[153, 27, 22, 140, 112],⟨areaIndex (1,2,4),true,(108271/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(108271/1000000)⟩, ⟨areaIndex (0,1,3),true,(90177/500000)⟩, ⟨areaIndex (2,3,8),true,(23/80)⟩,
   ⟨areaIndex (2,3,4),true,(332461/1000000)⟩, ⟨areaIndex (1,3,8),true,(308753/1000000)⟩, ⟨areaIndex (0,3,5),true,(162057/500000)⟩,
   ⟨areaIndex (0,2,4),true,(91219/250000)⟩, ⟨areaIndex (2,3,8),false,(56903/100000)⟩, ⟨areaIndex (0,2,8),true,(44719/250000)⟩,
   ⟨areaIndex (0,5,7),true,(69057/500000)⟩, ⟨areaIndex (1,7,8),true,(122753/1000000)⟩, ⟨areaIndex (2,7,8),true,(203/2000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 34,[142, 18, 139, 130, 50],⟨areaIndex (1,3,9),true,(102783/1000000)⟩⟩, .regular ⟨.polynomial 7,[20, 148, 120, 153, 129, 6, 112],⟨areaIndex (2,5,7),true,(37317/250000)⟩⟩,
   .regular ⟨.polynomial 27,[141, 146, 125, 25, 6, 148, 113],⟨areaIndex (1,5,8),true,(119811/1000000)⟩⟩, .regular ⟨.polynomial 8,[136, 147, 126, 9, 5, 149, 114],⟨areaIndex (2,5,8),true,(58611/500000)⟩⟩,
   .regular ⟨.polynomial 35,[7, 138, 57, 145, 23, 3, 54],⟨areaIndex (1,4,9),true,(167541/1000000)⟩⟩, .regular ⟨.polynomial 9,[28, 128, 140, 10, 149, 144, 113],⟨areaIndex (0,1,8),true,(1781/10000)⟩⟩,
   .regular ⟨.polynomial 11,[26, 129, 123, 11, 150, 130, 114],⟨areaIndex (0,7,8),true,(28807/250000)⟩⟩, .regular ⟨.polynomial 29,[140, 123, 130, 133, 3, 128, 14],⟨areaIndex (5,7,9),true,(102601/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[2, 152, 143],⟨areaIndex (0,1,4),true,(3641/10000)⟩⟩, .regular ⟨.polynomial 16,[156, 2, 131],⟨areaIndex (0,3,8),true,(75307/250000)⟩⟩,
   .regular ⟨.polynomial 17,[154, 3, 127],⟨areaIndex (0,4,7),true,(75307/250000)⟩⟩, .regular ⟨.polynomial 18,[138, 7, 129],⟨areaIndex (2,4,5),true,(151611/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(151611/500000)⟩, ⟨areaIndex (0,4,7),true,(75307/250000)⟩, ⟨areaIndex (0,3,8),true,(75307/250000)⟩,
   ⟨areaIndex (0,1,4),true,(3641/10000)⟩, ⟨areaIndex (5,7,9),true,(102601/1000000)⟩, ⟨areaIndex (0,7,8),true,(28807/250000)⟩,
   ⟨areaIndex (0,1,8),true,(1781/10000)⟩, ⟨areaIndex (1,4,9),true,(167541/1000000)⟩, ⟨areaIndex (2,5,8),true,(58611/500000)⟩,
   ⟨areaIndex (1,5,8),true,(119811/1000000)⟩, ⟨areaIndex (2,5,7),true,(37317/250000)⟩, ⟨areaIndex (1,3,9),true,(102783/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 30,[136, 133, 4],⟨areaIndex (3,5,9),true,(288601/1000000)⟩⟩, .support 31 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [18, 63] ⟨areaIndex (0,2,5),true,(120513/1000000)⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,4),false,(348389/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, true⟩,[129, 150, 159, 9, 16, 126],⟨areaIndex (0,3,8),false,(68661/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[127, 28, 5, 163, 170, 158, 16],⟨areaIndex (1,2,7),true,(94673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[128, 85, 161, 7, 171, 159, 17],⟨areaIndex (1,2,8),true,(98419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[2, 140, 11, 165, 167, 86],⟨areaIndex (3,4,7),true,(146517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[128, 137, 16, 154, 2, 147, 17],⟨areaIndex (2,7,8),true,(101571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[5, 1, 148, 152, 2, 24, 155],⟨areaIndex (1,7,8),true,(15367/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[28, 143, 1, 153, 7, 26, 164],⟨areaIndex (0,5,7),true,(111/800)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[130, 140, 145, 90, 174, 28, 8],⟨areaIndex (0,2,8),true,(7191/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[131, 141, 146, 91, 8, 73],⟨areaIndex (2,3,8),false,(568843/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(568843/1000000)⟩, ⟨areaIndex (0,2,8),true,(7191/40000)⟩, ⟨areaIndex (0,5,7),true,(111/800)⟩,
   ⟨areaIndex (1,7,8),true,(15367/125000)⟩, ⟨areaIndex (2,7,8),true,(101571/1000000)⟩, ⟨areaIndex (3,4,7),true,(146517/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(98419/1000000)⟩, ⟨areaIndex (1,2,7),true,(94673/1000000)⟩, ⟨areaIndex (0,3,8),false,(68661/125000)⟩,
   ⟨areaIndex (2,3,4),false,(348389/500000)⟩, ⟨areaIndex (0,2,5),true,(120513/1000000)⟩, ⟨areaIndex (3,5,9),true,(288601/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 32,[1, 168, 151],⟨areaIndex (0,2,4),true,(14631/40000)⟩⟩, .regular ⟨.polynomial 23,[172, 3, 149],⟨areaIndex (0,3,5),true,(1299/4000)⟩⟩,
   .regular ⟨.polynomial 24,[164, 5, 148],⟨areaIndex (1,3,8),true,(38617/125000)⟩⟩, .regular ⟨.polynomial 33,[159, 155, 8],⟨areaIndex (2,3,4),true,(332517/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[160, 8, 150],⟨areaIndex (2,3,8),true,(287571/1000000)⟩⟩, .regular ⟨.polynomial 2,[183, 178, 20, 181, 141],⟨areaIndex (0,1,3),true,(2823/15625)⟩⟩,
   .regular ⟨.polynomial 36,[184, 25, 21, 171, 143],⟨areaIndex (1,2,4),true,(21711/200000)⟩⟩, .regular ⟨.polynomial 34,[173, 18, 170, 161, 81],⟨areaIndex (1,3,9),true,(10281/100000)⟩⟩,
   .regular ⟨.polynomial 7,[20, 179, 151, 184, 160, 6, 143],⟨areaIndex (2,5,7),true,(239/1600)⟩⟩, .regular ⟨.polynomial 27,[172, 177, 156, 24, 6, 179, 144],⟨areaIndex (1,5,8),true,(7497/62500)⟩⟩,
   .regular ⟨.polynomial 8,[167, 178, 157, 9, 5, 180, 145],⟨areaIndex (2,5,8),true,(117329/1000000)⟩⟩, .regular ⟨.polynomial 35,[7, 169, 88, 176, 23, 3, 85],⟨areaIndex (1,4,9),true,(8381/50000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(8381/50000)⟩, ⟨areaIndex (2,5,8),true,(117329/1000000)⟩, ⟨areaIndex (1,5,8),true,(7497/62500)⟩,
   ⟨areaIndex (2,5,7),true,(239/1600)⟩, ⟨areaIndex (1,3,9),true,(10281/100000)⟩, ⟨areaIndex (1,2,4),true,(21711/200000)⟩,
   ⟨areaIndex (0,1,3),true,(2823/15625)⟩, ⟨areaIndex (2,3,8),true,(287571/1000000)⟩, ⟨areaIndex (2,3,4),true,(332517/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(38617/125000)⟩, ⟨areaIndex (0,3,5),true,(1299/4000)⟩, ⟨areaIndex (0,2,4),true,(14631/40000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 9,[27, 159, 171, 10, 180, 175, 144],⟨areaIndex (0,1,8),true,(8919/50000)⟩⟩, .regular ⟨.polynomial 11,[26, 160, 154, 11, 181, 161, 145],⟨areaIndex (0,7,8),true,(7217/62500)⟩⟩,
   .regular ⟨.polynomial 29,[171, 154, 161, 164, 3, 159, 14],⟨areaIndex (5,7,9),true,(25663/250000)⟩⟩, .regular ⟨.polynomial 13,[2, 183, 174],⟨areaIndex (0,1,4),true,(18219/50000)⟩⟩,
   .regular ⟨.polynomial 16,[187, 2, 162],⟨areaIndex (0,3,8),true,(9421/31250)⟩⟩, .regular ⟨.polynomial 17,[185, 3, 158],⟨areaIndex (0,4,7),true,(9421/31250)⟩⟩,
   .regular ⟨.polynomial 18,[169, 7, 160],⟨areaIndex (2,4,5),true,(303329/1000000)⟩⟩, .regular ⟨.polynomial 30,[167, 164, 4],⟨areaIndex (3,5,9),true,(72163/250000)⟩⟩,
   .support 31 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [18, 94] ⟨areaIndex (0,2,5),true,(483/4000)⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,4),false,(696671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, true⟩,[160, 181, 190, 9, 16, 157],⟨areaIndex (0,3,8),false,(549237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[158, 28, 5, 194, 201, 189, 16],⟨areaIndex (1,2,7),true,(5919/62500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(5919/62500)⟩, ⟨areaIndex (0,3,8),false,(549237/1000000)⟩, ⟨areaIndex (2,3,4),false,(696671/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(483/4000)⟩, ⟨areaIndex (3,5,9),true,(72163/250000)⟩, ⟨areaIndex (2,4,5),true,(303329/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(9421/31250)⟩, ⟨areaIndex (0,3,8),true,(9421/31250)⟩, ⟨areaIndex (0,1,4),true,(18219/50000)⟩,
   ⟨areaIndex (5,7,9),true,(25663/250000)⟩, ⟨areaIndex (0,7,8),true,(7217/62500)⟩, ⟨areaIndex (0,1,8),true,(8919/50000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[159, 116, 192, 7, 202, 190, 17],⟨areaIndex (1,2,8),true,(24631/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[2, 171, 11, 196, 198, 117],⟨areaIndex (3,4,7),true,(14653/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[159, 168, 16, 185, 2, 178, 17],⟨areaIndex (2,7,8),true,(12699/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[5, 1, 179, 183, 2, 24, 186],⟨areaIndex (1,7,8),true,(122987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[28, 174, 1, 184, 7, 26, 195],⟨areaIndex (0,5,7),true,(69463/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[161, 171, 176, 121, 205, 28, 8],⟨areaIndex (0,2,8),true,(180081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[162, 172, 177, 122, 8, 104],⟨areaIndex (2,3,8),false,(113757/200000)⟩⟩, .regular ⟨.polynomial 32,[1, 199, 182],⟨areaIndex (0,2,4),true,(366081/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[203, 3, 180],⟨areaIndex (0,3,5),true,(162463/500000)⟩⟩, .regular ⟨.polynomial 24,[195, 5, 179],⟨areaIndex (1,3,8),true,(308987/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[190, 186, 8],⟨areaIndex (2,3,4),true,(33253/100000)⟩⟩, .regular ⟨.polynomial 25,[191, 8, 181],⟨areaIndex (2,3,8),true,(35949/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(35949/125000)⟩, ⟨areaIndex (2,3,4),true,(33253/100000)⟩, ⟨areaIndex (1,3,8),true,(308987/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(162463/500000)⟩, ⟨areaIndex (0,2,4),true,(366081/1000000)⟩, ⟨areaIndex (2,3,8),false,(113757/200000)⟩,
   ⟨areaIndex (0,2,8),true,(180081/1000000)⟩, ⟨areaIndex (0,5,7),true,(69463/500000)⟩, ⟨areaIndex (1,7,8),true,(122987/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(12699/125000)⟩, ⟨areaIndex (3,4,7),true,(14653/100000)⟩, ⟨areaIndex (1,2,8),true,(24631/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 2,[214, 209, 20, 212, 172],⟨areaIndex (0,1,3),true,(11297/62500)⟩⟩, .regular ⟨.polynomial 36,[215, 25, 21, 202, 174],⟨areaIndex (1,2,4),true,(108629/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[204, 18, 201, 192, 112],⟨areaIndex (1,3,9),true,(102817/1000000)⟩⟩, .regular ⟨.polynomial 7,[20, 210, 182, 215, 191, 6, 174],⟨areaIndex (2,5,7),true,(74703/500000)⟩⟩,
   .regular ⟨.polynomial 27,[203, 208, 187, 24, 6, 210, 175],⟨areaIndex (1,5,8),true,(119989/1000000)⟩⟩, .regular ⟨.polynomial 8,[198, 209, 188, 9, 5, 211, 176],⟨areaIndex (2,5,8),true,(29341/250000)⟩⟩,
   .regular ⟨.polynomial 35,[7, 200, 119, 207, 23, 3, 116],⟨areaIndex (1,4,9),true,(167643/1000000)⟩⟩, .regular ⟨.polynomial 9,[27, 190, 202, 10, 211, 206, 175],⟨areaIndex (0,1,8),true,(178453/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[26, 191, 185, 11, 212, 192, 176],⟨areaIndex (0,7,8),true,(5777/50000)⟩⟩, .regular ⟨.polynomial 29,[202, 185, 192, 195, 3, 190, 14],⟨areaIndex (5,7,9),true,(25667/250000)⟩⟩,
   .regular ⟨.polynomial 13,[2, 214, 205],⟨areaIndex (0,1,4),true,(364453/1000000)⟩⟩, .regular ⟨.polynomial 16,[218, 2, 193],⟨areaIndex (0,3,8),true,(15077/50000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(15077/50000)⟩, ⟨areaIndex (0,1,4),true,(364453/1000000)⟩, ⟨areaIndex (5,7,9),true,(25667/250000)⟩,
   ⟨areaIndex (0,7,8),true,(5777/50000)⟩, ⟨areaIndex (0,1,8),true,(178453/1000000)⟩, ⟨areaIndex (1,4,9),true,(167643/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(29341/250000)⟩, ⟨areaIndex (1,5,8),true,(119989/1000000)⟩, ⟨areaIndex (2,5,7),true,(74703/500000)⟩,
   ⟨areaIndex (1,3,9),true,(102817/1000000)⟩, ⟨areaIndex (1,2,4),true,(108629/1000000)⟩, ⟨areaIndex (0,1,3),true,(11297/62500)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 17,[216, 3, 189],⟨areaIndex (0,4,7),true,(15077/50000)⟩⟩, .regular ⟨.polynomial 18,[200, 7, 191],⟨areaIndex (2,4,5),true,(75841/250000)⟩⟩,
   .regular ⟨.polynomial 30,[198, 195, 4],⟨areaIndex (3,5,9),true,(72167/250000)⟩⟩, .support 31 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [18, 125] ⟨areaIndex (0,2,5),true,(24163/200000)⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,4),false,(174159/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, true⟩,[191, 212, 221, 9, 16, 188],⟨areaIndex (0,3,8),false,(21969/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[189, 28, 5, 225, 232, 220, 16],⟨areaIndex (1,2,7),true,(11839/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[190, 147, 223, 7, 233, 221, 17],⟨areaIndex (1,2,8),true,(12319/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[2, 202, 11, 227, 229, 148],⟨areaIndex (3,4,7),true,(146533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[190, 199, 16, 216, 2, 209, 17],⟨areaIndex (2,7,8),true,(50799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[5, 1, 210, 214, 2, 24, 217],⟨areaIndex (1,7,8),true,(123001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[28, 205, 1, 215, 7, 26, 226],⟨areaIndex (0,5,7),true,(5559/40000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(5559/40000)⟩, ⟨areaIndex (1,7,8),true,(123001/1000000)⟩, ⟨areaIndex (2,7,8),true,(50799/500000)⟩,
   ⟨areaIndex (3,4,7),true,(146533/1000000)⟩, ⟨areaIndex (1,2,8),true,(12319/125000)⟩, ⟨areaIndex (1,2,7),true,(11839/125000)⟩,
   ⟨areaIndex (0,3,8),false,(21969/40000)⟩, ⟨areaIndex (2,3,4),false,(174159/250000)⟩, ⟨areaIndex (0,2,5),true,(24163/200000)⟩,
   ⟨areaIndex (3,5,9),true,(72167/250000)⟩, ⟨areaIndex (2,4,5),true,(75841/250000)⟩, ⟨areaIndex (0,4,7),true,(15077/50000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[192, 202, 207, 152, 236, 28, 8],⟨areaIndex (0,2,8),true,(90087/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[193, 203, 208, 153, 8, 135],⟨areaIndex (2,3,8),false,(284383/500000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 230, 213],⟨areaIndex (0,2,4),true,(183087/500000)⟩⟩, .regular ⟨.polynomial 23,[234, 3, 211],⟨areaIndex (0,3,5),true,(12999/40000)⟩⟩,
   .regular ⟨.polynomial 24,[226, 5, 210],⟨areaIndex (1,3,8),true,(309001/1000000)⟩⟩, .regular ⟨.polynomial 33,[221, 217, 8],⟨areaIndex (2,3,4),true,(332533/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[222, 8, 212],⟨areaIndex (2,3,8),true,(143799/500000)⟩⟩, .regular ⟨.polynomial 2,[245, 240, 20, 243, 203],⟨areaIndex (0,1,3),true,(180773/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[246, 25, 21, 233, 205],⟨areaIndex (1,2,4),true,(13581/125000)⟩⟩, .regular ⟨.polynomial 34,[235, 18, 232, 223, 143],⟨areaIndex (1,3,9),true,(5141/50000)⟩⟩,
   .regular ⟨.polynomial 7,[20, 241, 213, 246, 222, 6, 205],⟨areaIndex (2,5,7),true,(29883/200000)⟩⟩, .regular ⟨.polynomial 27,[234, 239, 218, 24, 6, 241, 206],⟨areaIndex (1,5,8),true,(59999/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(59999/500000)⟩, ⟨areaIndex (2,5,7),true,(29883/200000)⟩, ⟨areaIndex (1,3,9),true,(5141/50000)⟩,
   ⟨areaIndex (1,2,4),true,(13581/125000)⟩, ⟨areaIndex (0,1,3),true,(180773/1000000)⟩, ⟨areaIndex (2,3,8),true,(143799/500000)⟩,
   ⟨areaIndex (2,3,4),true,(332533/1000000)⟩, ⟨areaIndex (1,3,8),true,(309001/1000000)⟩, ⟨areaIndex (0,3,5),true,(12999/40000)⟩,
   ⟨areaIndex (0,2,4),true,(183087/500000)⟩, ⟨areaIndex (2,3,8),false,(284383/500000)⟩, ⟨areaIndex (0,2,8),true,(90087/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 8,[229, 240, 219, 9, 5, 242, 207],⟨areaIndex (2,5,8),true,(939/8000)⟩⟩, .regular ⟨.polynomial 35,[7, 231, 150, 238, 23, 3, 147],⟨areaIndex (1,4,9),true,(3353/20000)⟩⟩,
   .regular ⟨.polynomial 9,[27, 221, 233, 10, 242, 237, 206],⟨areaIndex (0,1,8),true,(22309/125000)⟩⟩, .regular ⟨.polynomial 11,[26, 222, 216, 11, 243, 223, 207],⟨areaIndex (0,7,8),true,(115559/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 244, 235],⟨areaIndex (0,1,4),true,(45559/125000)⟩⟩, .regular ⟨.polynomial 16,[248, 1, 223],⟨areaIndex (0,3,8),true,(301559/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[246, 2, 219],⟨areaIndex (0,4,7),true,(301559/1000000)⟩⟩, .regular ⟨.polynomial 18,[230, 6, 221],⟨areaIndex (2,4,5),true,(2427/8000)⟩⟩,
   .support 31 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [16, 154] ⟨areaIndex (0,2,5),true,(120833/1000000)⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (2,3,4),false,(5573/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, true⟩,[220, 241, 250, 7, 14, 217],⟨areaIndex (0,3,8),false,(549221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[218, 26, 4, 254, 261, 249, 14],⟨areaIndex (1,2,7),true,(47357/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(47357/500000)⟩, ⟨areaIndex (0,3,8),false,(549221/1000000)⟩, ⟨areaIndex (2,3,4),false,(5573/8000)⟩,
   ⟨areaIndex (0,2,5),true,(120833/1000000)⟩, ⟨areaIndex (2,4,5),true,(2427/8000)⟩, ⟨areaIndex (0,4,7),true,(301559/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(301559/1000000)⟩, ⟨areaIndex (0,1,4),true,(45559/125000)⟩, ⟨areaIndex (0,7,8),true,(115559/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(22309/125000)⟩, ⟨areaIndex (1,4,9),true,(3353/20000)⟩, ⟨areaIndex (2,5,8),true,(939/8000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[219, 176, 252, 6, 262, 250, 15],⟨areaIndex (1,2,8),true,(98559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[2, 231, 9, 256, 258, 177],⟨areaIndex (3,4,7),true,(73267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[219, 228, 14, 245, 2, 238, 15],⟨areaIndex (2,7,8),true,(101599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[5, 1, 239, 243, 2, 22, 246],⟨areaIndex (1,7,8),true,(24601/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[26, 234, 1, 244, 7, 24, 255],⟨areaIndex (0,5,7),true,(34747/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[221, 231, 236, 181, 265, 26, 8],⟨areaIndex (0,2,8),true,(180201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[222, 232, 237, 182, 8, 164],⟨areaIndex (2,3,8),false,(14219/25000)⟩⟩, .regular ⟨.polynomial 32,[1, 259, 242],⟨areaIndex (0,2,4),true,(366201/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[263, 3, 240],⟨areaIndex (0,3,5),true,(81247/250000)⟩⟩, .regular ⟨.polynomial 24,[255, 5, 239],⟨areaIndex (1,3,8),true,(61801/200000)⟩⟩,
   .regular ⟨.polynomial 25,[250, 7, 240],⟨areaIndex (2,3,8),true,(287599/1000000)⟩⟩, .regular ⟨.polynomial 2,[273, 268, 18, 271, 231],⟨areaIndex (0,1,3),true,(180779/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(180779/1000000)⟩, ⟨areaIndex (2,3,8),true,(287599/1000000)⟩, ⟨areaIndex (1,3,8),true,(61801/200000)⟩,
   ⟨areaIndex (0,3,5),true,(81247/250000)⟩, ⟨areaIndex (0,2,4),true,(366201/1000000)⟩, ⟨areaIndex (2,3,8),false,(14219/25000)⟩,
   ⟨areaIndex (0,2,8),true,(180201/1000000)⟩, ⟨areaIndex (0,5,7),true,(34747/250000)⟩, ⟨areaIndex (1,7,8),true,(24601/200000)⟩,
   ⟨areaIndex (2,7,8),true,(101599/1000000)⟩, ⟨areaIndex (3,4,7),true,(73267/500000)⟩, ⟨areaIndex (1,2,8),true,(98559/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 36,[274, 22, 19, 261, 233],⟨areaIndex (1,2,4),true,(54327/500000)⟩⟩, .regular ⟨.polynomial 7,[17, 268, 240, 273, 249, 4, 232],⟨areaIndex (2,5,7),true,(74709/500000)⟩⟩,
   .regular ⟨.polynomial 27,[261, 266, 245, 21, 4, 268, 233],⟨areaIndex (1,5,8),true,(120001/1000000)⟩⟩, .regular ⟨.polynomial 8,[256, 267, 246, 7, 4, 269, 234],⟨areaIndex (2,5,8),true,(58689/500000)⟩⟩,
   .regular ⟨.polynomial 9,[23, 247, 259, 7, 268, 263, 232],⟨areaIndex (0,1,8),true,(89239/500000)⟩⟩, .regular ⟨.polynomial 11,[22, 248, 242, 8, 269, 249, 233],⟨areaIndex (0,7,8),true,(28891/250000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 270, 261],⟨areaIndex (0,1,4),true,(182239/500000)⟩⟩, .regular ⟨.polynomial 17,[271, 1, 244],⟨areaIndex (0,4,7),true,(75391/250000)⟩⟩,
   .regular ⟨.polynomial 18,[255, 4, 246],⟨areaIndex (2,4,5),true,(151689/500000)⟩⟩, .support 31 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [12, 179] ⟨areaIndex (0,2,5),true,(60419/500000)⟩,
   .regular ⟨.polynomial 21,[1],⟨areaIndex (2,3,4),false,(348311/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, true⟩,[245, 266, 275, 6, 11, 242],⟨areaIndex (0,3,8),false,(27461/50000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(27461/50000)⟩, ⟨areaIndex (2,3,4),false,(348311/500000)⟩, ⟨areaIndex (0,2,5),true,(60419/500000)⟩,
   ⟨areaIndex (2,4,5),true,(151689/500000)⟩, ⟨areaIndex (0,4,7),true,(75391/250000)⟩, ⟨areaIndex (0,1,4),true,(182239/500000)⟩,
   ⟨areaIndex (0,7,8),true,(28891/250000)⟩, ⟨areaIndex (0,1,8),true,(89239/500000)⟩, ⟨areaIndex (2,5,8),true,(58689/500000)⟩,
   ⟨areaIndex (1,5,8),true,(120001/1000000)⟩, ⟨areaIndex (2,5,7),true,(74709/500000)⟩, ⟨areaIndex (1,2,4),true,(54327/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[243, 22, 4, 279, 286, 274, 11],⟨areaIndex (1,2,7),true,(18943/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[1, 255, 7, 280, 282, 201],⟨areaIndex (3,4,7),true,(29307/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[243, 252, 11, 269, 1, 262, 12],⟨areaIndex (2,7,8),true,(127/1250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[20, 257, 0, 267, 5, 18, 278],⟨areaIndex (0,5,7),true,(8687/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[244, 254, 259, 204, 288, 20, 6],⟨areaIndex (0,2,8),true,(180209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[245, 255, 260, 205, 6, 187],⟨areaIndex (2,3,8),false,(568759/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 282, 265],⟨areaIndex (0,2,4),true,(366209/1000000)⟩⟩, .regular ⟨.polynomial 23,[286, 3, 263],⟨areaIndex (0,3,5),true,(5078/15625)⟩⟩,
   .regular ⟨.polynomial 25,[272, 5, 262],⟨areaIndex (2,3,8),true,(719/2500)⟩⟩, .regular ⟨.polynomial 8,[274, 285, 264, 2, 0, 287, 252],⟨areaIndex (2,5,8),true,(117379/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[15, 265, 277, 2, 286, 281, 250],⟨areaIndex (0,1,8),true,(178479/1000000)⟩⟩, .regular ⟨.polynomial 11,[15, 266, 260, 3, 287, 267, 251],⟨areaIndex (0,7,8),true,(23113/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(23113/200000)⟩, ⟨areaIndex (0,1,8),true,(178479/1000000)⟩, ⟨areaIndex (2,5,8),true,(117379/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(719/2500)⟩, ⟨areaIndex (0,3,5),true,(5078/15625)⟩, ⟨areaIndex (0,2,4),true,(366209/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(568759/1000000)⟩, ⟨areaIndex (0,2,8),true,(180209/1000000)⟩, ⟨areaIndex (0,5,7),true,(8687/62500)⟩,
   ⟨areaIndex (2,7,8),true,(127/1250)⟩, ⟨areaIndex (3,4,7),true,(29307/200000)⟩, ⟨areaIndex (1,2,7),true,(18943/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 13,[1, 288, 279],⟨areaIndex (0,1,4),true,(364479/1000000)⟩⟩, .regular ⟨.polynomial 17,[289, 1, 262],⟨areaIndex (0,4,7),true,(60313/200000)⟩⟩,
   .regular ⟨.polynomial 18,[273, 4, 264],⟨areaIndex (2,4,5),true,(303379/1000000)⟩⟩, .support 31 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [7, 197] ⟨areaIndex (0,2,5),true,(3021/25000)⟩,
   .regular ⟨.polynomial 21,[1],⟨areaIndex (2,3,4),false,(696621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[11, 271, 14, 281, 1, 9, 292],⟨areaIndex (0,5,7),true,(69497/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[258, 268, 273, 218, 302, 11, 2],⟨areaIndex (0,2,8),true,(180211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[259, 269, 274, 219, 2, 201],⟨areaIndex (2,3,8),false,(284379/500000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 296, 279],⟨areaIndex (0,2,4),true,(366211/1000000)⟩⟩, .regular ⟨.polynomial 23,[300, 3, 277],⟨areaIndex (0,3,5),true,(162497/500000)⟩⟩,
   .regular ⟨.polynomial 8,[287, 298, 277, 1, 13, 300, 265],⟨areaIndex (2,5,8),true,(5869/50000)⟩⟩, .regular ⟨.polynomial 9,[10, 278, 290, 1, 299, 294, 263],⟨areaIndex (0,1,8),true,(2231/12500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(2231/12500)⟩, ⟨areaIndex (2,5,8),true,(5869/50000)⟩, ⟨areaIndex (0,3,5),true,(162497/500000)⟩,
   ⟨areaIndex (0,2,4),true,(366211/1000000)⟩, ⟨areaIndex (2,3,8),false,(284379/500000)⟩, ⟨areaIndex (0,2,8),true,(180211/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(69497/500000)⟩, ⟨areaIndex (2,3,4),false,(696621/1000000)⟩, ⟨areaIndex (0,2,5),true,(3021/25000)⟩,
   ⟨areaIndex (2,4,5),true,(303379/1000000)⟩, ⟨areaIndex (0,4,7),true,(60313/200000)⟩, ⟨areaIndex (0,1,4),true,(364479/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 11,[10, 279, 273, 2, 300, 280, 264],⟨areaIndex (0,7,8),true,(57783/500000)⟩⟩, .regular ⟨.polynomial 29,[290, 273, 280, 283, 2, 278, 5],⟨areaIndex (5,7,9),true,(25669/250000)⟩⟩,
   .regular ⟨.polynomial 13,[2, 302, 293],⟨areaIndex (0,1,4),true,(1139/3125)⟩⟩, .regular ⟨.polynomial 17,[303, 2, 276],⟨areaIndex (0,4,7),true,(150783/500000)⟩⟩,
   .regular ⟨.polynomial 30,[284, 281, 2],⟨areaIndex (3,5,9),true,(72169/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(72169/250000)⟩, ⟨areaIndex (0,4,7),true,(150783/500000)⟩, ⟨areaIndex (0,1,4),true,(1139/3125)⟩,
   ⟨areaIndex (5,7,9),true,(25669/250000)⟩, ⟨areaIndex (0,7,8),true,(57783/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(1139/3125)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,3,5),true,(162497/500000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(150783/500000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),false,(642623/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(357377/1000000)⟩, ⟨areaIndex (3,4,7),true,(29307/200000)⟩,
   ⟨areaIndex (3,4,8),true,(171377/1000000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(72169/250000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩]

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
  have hb18 := replay_sound hs hx hr hb17 steps17_checked
  have hb19 := replay_sound hs hx hr hb18 steps18_checked
  have hb20 := replay_sound hs hx hr hb19 steps19_checked
  have hb21 := replay_sound hs hx hr hb20 steps20_checked
  have hb22 := replay_sound hs hx hr hb21 steps21_checked
  have hb23 := replay_sound hs hx hr hb22 steps22_checked
  have hsub : exported.all (state22.contains) = true := by decide +kernel
  intro e he
  exact hb23 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmmmpmpStage0
