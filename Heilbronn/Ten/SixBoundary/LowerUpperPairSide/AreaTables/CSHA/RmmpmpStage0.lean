module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((121299/1000000),(692393/1000000)), ((52917/500000),(589857/1000000)), ((93/250),(87253/100000)), ((41603/100000),(907/1000)), ((52917/500000),(87253/100000)), ((214453/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((158757/500000),(907/1000)), ((121299/1000000),(396223/500000)), ((52917/500000),(695331/1000000)), ((7721/62500),(34201/40000)), ((156737/200000),(1)), ((177419/1000000),(119149/157000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (0,4,8) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,9),false,(114544217/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,3,9),false,(326183262223/500000000000)⟩,
   ⟨areaIndex (1,3,5),false,(495078719/500000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(87964404571/100000000000)⟩,
   ⟨areaIndex (0,1,9),false,(114865754018243/157000000000000)⟩, ⟨areaIndex (0,1,5),false,(518307935757/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(818980441199/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(12035595429/100000000000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (114544217/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (326183262223/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (495078719/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (87964404571/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (114865754018243/157000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (518307935757/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (818980441199/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (12035595429/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((-1),[(0,7,8)]), ((-1),[(1,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,1,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 8 2 3 5 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 5 0 1 3 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 5 1 3 7 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 4 7 0 1 2 3

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 5 8 0 1 2 3

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 5 8 0 1 3 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 8 0 1 2 3

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,1,3,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,3,4,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,5,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (2,3,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,3,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def terms20 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms21 : SignedPoly := [((1),[(0,5,7),(0,3,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,3,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 5) (c := 4) (d := 3) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (2,3,4) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,4,5) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨0,1,3,7,8⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨8,0,1,5,7⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,5,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 0 8 1 3 5 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,3,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,1,3,5)

def clause30 : Clause := [(relation30.index facts false).getD []]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 0 8 2 3 4 5

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 1 7 2 3 5 9

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (0,4,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨7,1,5,8,9⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (1,3,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 34],⟨areaIndex (1,7,8),false,(219131/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 41, 31],⟨areaIndex (0,1,7),false,(446981/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 26, 21],⟨areaIndex (3,5,7),false,(148351/250000)⟩⟩, .regular ⟨.polynomial 3,[49, 26, 46, 35, 7],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 4,[50, 21, 46, 36, 8],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 5,[48, 35, 45, 1, 13],⟨areaIndex (2,3,7),true,(22947/200000)⟩⟩,
   .regular ⟨.polynomial 6,[46, 33, 43, 36, 4],⟨areaIndex (3,4,7),true,(58049/500000)⟩⟩, .regular ⟨.polynomial 7,[36, 17, 33, 20, 6],⟨areaIndex (3,5,8),true,(78939/500000)⟩⟩,
   .regular ⟨.polynomial 8,[33, 42, 27, 47, 2, 43, 5],⟨areaIndex (0,2,8),true,(21309/125000)⟩⟩, .regular ⟨.polynomial 9,[7, 10, 39, 51, 49, 4, 54],⟨areaIndex (2,5,7),false,(566923/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[55, 29, 40, 52, 50, 5, 11],⟨areaIndex (0,1,7),true,(120001/500000)⟩⟩, .regular ⟨.polynomial 10,[41, 28, 23, 6, 39, 30, 12],⟨areaIndex (1,7,9),true,(103891/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(103891/1000000)⟩, ⟨areaIndex (0,1,7),true,(120001/500000)⟩, ⟨areaIndex (2,5,7),false,(566923/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(21309/125000)⟩, ⟨areaIndex (3,5,8),true,(78939/500000)⟩, ⟨areaIndex (3,4,7),true,(58049/500000)⟩,
   ⟨areaIndex (2,3,7),true,(22947/200000)⟩, ⟨areaIndex (1,2,5),true,(52731/500000)⟩, ⟨areaIndex (1,2,3),true,(52731/500000)⟩,
   ⟨areaIndex (3,5,7),false,(148351/250000)⟩, ⟨areaIndex (0,1,7),false,(446981/1000000)⟩, ⟨areaIndex (1,7,8),false,(219131/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[58, 5, 8, 49, 57, 33, 17],⟨areaIndex (1,4,7),true,(119097/1000000)⟩⟩, .regular ⟨.polynomial 12,[59, 5, 9, 48, 58, 31, 18],⟨areaIndex (1,5,8),true,(50607/500000)⟩⟩,
   .regular ⟨.polynomial 13,[59, 24, 44, 49, 54, 0, 12],⟨areaIndex (3,5,8),true,(226921/1000000)⟩⟩, .regular ⟨.polynomial 14,[61, 28, 11, 49, 60, 31, 20],⟨areaIndex (1,7,8),true,(18871/200000)⟩⟩,
   .regular ⟨.polynomial 15,[24, 5, 46],⟨areaIndex (0,3,7),false,(485979/1000000)⟩⟩, .regular ⟨.polynomial 16,[47, 4, 10],⟨areaIndex (1,3,4),true,(65639/200000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 2, 28],⟨areaIndex (1,5,7),true,(288569/1000000)⟩⟩, .regular ⟨.polynomial 18,[13, 40, 12],⟨areaIndex (2,3,4),true,(323833/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[14, 36, 33],⟨areaIndex (2,3,8),true,(60147/200000)⟩⟩, .support 20 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [57, 11] ⟨areaIndex (0,2,5),true,(3887/31250)⟩,
   .support 21 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [58, 5] ⟨areaIndex (0,3,5),true,(7323/50000)⟩, .regular ⟨.polynomial 22,[38],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,3,5),true,(7323/50000)⟩, ⟨areaIndex (0,2,5),true,(3887/31250)⟩,
   ⟨areaIndex (2,3,8),true,(60147/200000)⟩, ⟨areaIndex (2,3,4),true,(323833/1000000)⟩, ⟨areaIndex (1,5,7),true,(288569/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(65639/200000)⟩, ⟨areaIndex (0,3,7),false,(485979/1000000)⟩, ⟨areaIndex (1,7,8),true,(18871/200000)⟩,
   ⟨areaIndex (3,5,8),true,(226921/1000000)⟩, ⟨areaIndex (1,5,8),true,(50607/500000)⟩, ⟨areaIndex (1,4,7),true,(119097/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[32, 54, 64, 13, 68, 27],⟨areaIndex (1,5,7),false,(105969/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[33, 55, 65, 14, 3, 20, 1],⟨areaIndex (2,5,7),false,(55621/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[34, 56, 66, 15, 67, 8],⟨areaIndex (3,4,7),true,(3921/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[35, 57, 67, 16, 4, 58],⟨areaIndex (3,5,7),true,(126527/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,1,9, true⟩,[33, 7, 67, 19, 34, 60, 30],⟨areaIndex (1,8,9),false,(125817/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[34, 8, 68, 20, 33, 29],⟨areaIndex (2,8,9),false,(287463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[35, 9, 69, 21, 68, 52, 45],⟨areaIndex (4,5,8),true,(14083/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[34, 3, 12, 61, 63, 54, 48],⟨areaIndex (2,7,9),true,(18681/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[7, 42, 16, 18, 14, 47, 5],⟨areaIndex (3,4,8),true,(28097/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[4, 42, 21, 17, 15, 0, 47],⟨areaIndex (3,4,7),true,(135611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 6, 53, 28, 80, 79, 78],⟨areaIndex (0,1,7),true,(17367/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[11, 7, 54, 29, 11],⟨areaIndex (3,5,7),false,(102653/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(102653/200000)⟩, ⟨areaIndex (0,1,7),true,(17367/62500)⟩, ⟨areaIndex (3,4,7),true,(135611/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(28097/200000)⟩, ⟨areaIndex (2,7,9),true,(18681/125000)⟩, ⟨areaIndex (4,5,8),true,(14083/125000)⟩,
   ⟨areaIndex (2,8,9),false,(287463/500000)⟩, ⟨areaIndex (1,8,9),false,(125817/200000)⟩, ⟨areaIndex (3,5,7),true,(126527/500000)⟩,
   ⟨areaIndex (3,4,7),true,(3921/31250)⟩, ⟨areaIndex (2,5,7),false,(55621/125000)⟩, ⟨areaIndex (1,5,7),false,(105969/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[12, 21, 54, 15, 12],⟨areaIndex (3,5,8),false,(102653/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 47, 53, 55, 17, 52, 3],⟨areaIndex (3,4,8),true,(3003/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[8, 47, 6, 54, 18, 0, 52],⟨areaIndex (3,4,7),true,(29039/200000)⟩⟩, .regular ⟨.polynomial 0,[73, 23],⟨areaIndex (0,1,3),true,(138841/200000)⟩⟩,
   .regular ⟨.polynomial 1,[48, 5, 70],⟨areaIndex (0,3,7),false,(448109/1000000)⟩⟩, .regular ⟨.polynomial 23,[35, 62, 2],⟨areaIndex (2,3,4),true,(35293/100000)⟩⟩,
   .regular ⟨.polynomial 24,[62, 60, 11],⟨areaIndex (2,4,5),true,(37333/125000)⟩⟩, .regular ⟨.polynomial 25,[3, 77, 8, 82, 2],⟨areaIndex (0,1,8),true,(201743/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[90, 61, 22, 76, 48],⟨areaIndex (1,2,5),true,(27417/250000)⟩⟩, .regular ⟨.polynomial 26,[1, 55, 79, 31, 44],⟨areaIndex (0,5,8),true,(2009/15625)⟩⟩,
   .regular ⟨.polynomial 8,[71, 80, 65, 85, 40, 0, 10],⟨areaIndex (0,2,8),true,(102521/500000)⟩⟩, .regular ⟨.polynomial 12,[93, 32, 43, 1, 7, 65, 52],⟨areaIndex (1,5,8),true,(141/1250)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(141/1250)⟩, ⟨areaIndex (0,2,8),true,(102521/500000)⟩, ⟨areaIndex (0,5,8),true,(2009/15625)⟩,
   ⟨areaIndex (1,2,5),true,(27417/250000)⟩, ⟨areaIndex (0,1,8),true,(201743/1000000)⟩, ⟨areaIndex (2,4,5),true,(37333/125000)⟩,
   ⟨areaIndex (2,3,4),true,(35293/100000)⟩, ⟨areaIndex (0,3,7),false,(448109/1000000)⟩, ⟨areaIndex (0,1,3),true,(138841/200000)⟩,
   ⟨areaIndex (3,4,7),true,(29039/200000)⟩, ⟨areaIndex (3,4,8),true,(3003/20000)⟩, ⟨areaIndex (3,5,8),false,(102653/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 13,[8, 58, 78, 2, 88, 0, 46],⟨areaIndex (3,5,8),true,(120799/500000)⟩⟩, .regular ⟨.polynomial 14,[95, 62, 45, 83, 9, 65, 54],⟨areaIndex (1,7,8),true,(11797/125000)⟩⟩,
   .regular ⟨.polynomial 27,[4, 84, 60],⟨areaIndex (0,5,7),true,(19661/62500)⟩⟩, .regular ⟨.polynomial 17,[3, 1, 61],⟨areaIndex (1,5,7),true,(18761/62500)⟩⟩,
   .support 20 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [1, 26] ⟨areaIndex (0,2,5),true,(88873/500000)⟩, .support 21 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [2, 12] ⟨areaIndex (0,3,5),true,(8839/50000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[62, 84, 94, 19, 1, 9, 30],⟨areaIndex (2,5,7),false,(109369/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[63, 85, 95, 20, 1, 86],⟨areaIndex (3,5,7),true,(256497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[61, 35, 95, 9, 60, 56],⟨areaIndex (2,8,9),false,(282829/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[62, 36, 96, 10, 95, 14, 72],⟨areaIndex (4,5,8),true,(114743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[34, 2, 77, 52, 104, 18, 102],⟨areaIndex (0,1,7),true,(55587/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 69, 75, 77, 17, 74, 20],⟨areaIndex (3,4,8),true,(19919/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(19919/125000)⟩, ⟨areaIndex (0,1,7),true,(55587/200000)⟩, ⟨areaIndex (4,5,8),true,(114743/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(282829/500000)⟩, ⟨areaIndex (3,5,7),true,(256497/1000000)⟩, ⟨areaIndex (2,5,7),false,(109369/250000)⟩,
   ⟨areaIndex (0,3,5),true,(8839/50000)⟩, ⟨areaIndex (0,2,5),true,(88873/500000)⟩, ⟨areaIndex (1,5,7),true,(18761/62500)⟩,
   ⟨areaIndex (0,5,7),true,(19661/62500)⟩, ⟨areaIndex (1,7,8),true,(11797/125000)⟩, ⟨areaIndex (3,5,8),true,(120799/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[3, 69, 28, 76, 18, 0, 74],⟨areaIndex (3,4,7),true,(30653/200000)⟩⟩, .regular ⟨.polynomial 0,[95, 11],⟨areaIndex (0,1,3),true,(347113/500000)⟩⟩,
   .regular ⟨.polynomial 1,[70, 3, 92],⟨areaIndex (0,3,7),false,(224023/500000)⟩⟩, .regular ⟨.polynomial 23,[57, 84, 2],⟨areaIndex (2,3,4),true,(361/1000)⟩⟩,
   .regular ⟨.polynomial 24,[84, 82, 6],⟨areaIndex (2,4,5),true,(300743/1000000)⟩⟩, .regular ⟨.polynomial 25,[3, 99, 6, 104, 2],⟨areaIndex (0,1,8),true,(201789/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[112, 83, 13, 98, 70],⟨areaIndex (1,2,5),true,(58409/500000)⟩⟩, .regular ⟨.polynomial 26,[1, 77, 101, 19, 66],⟨areaIndex (0,5,8),true,(16689/125000)⟩⟩,
   .regular ⟨.polynomial 28,[99, 102, 16, 107, 98, 0, 32],⟨areaIndex (0,1,8),true,(204329/1000000)⟩⟩, .regular ⟨.polynomial 8,[94, 103, 88, 108, 63, 1, 33],⟨areaIndex (0,2,8),true,(41229/200000)⟩⟩,
   .regular ⟨.polynomial 12,[116, 21, 66, 2, 8, 88, 75],⟨areaIndex (1,5,8),true,(57473/500000)⟩⟩, .regular ⟨.polynomial 13,[9, 81, 101, 3, 111, 0, 69],⟨areaIndex (3,5,8),true,(243969/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(243969/1000000)⟩, ⟨areaIndex (1,5,8),true,(57473/500000)⟩, ⟨areaIndex (0,2,8),true,(41229/200000)⟩,
   ⟨areaIndex (0,1,8),true,(204329/1000000)⟩, ⟨areaIndex (0,5,8),true,(16689/125000)⟩, ⟨areaIndex (1,2,5),true,(58409/500000)⟩,
   ⟨areaIndex (0,1,8),true,(201789/1000000)⟩, ⟨areaIndex (2,4,5),true,(300743/1000000)⟩, ⟨areaIndex (2,3,4),true,(361/1000)⟩,
   ⟨areaIndex (0,3,7),false,(224023/500000)⟩, ⟨areaIndex (0,1,3),true,(347113/500000)⟩, ⟨areaIndex (3,4,7),true,(30653/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 14,[118, 85, 68, 106, 10, 88, 77],⟨areaIndex (1,7,8),true,(94379/1000000)⟩⟩, .regular ⟨.polynomial 27,[5, 107, 83],⟨areaIndex (0,5,7),true,(39939/125000)⟩⟩,
   .regular ⟨.polynomial 29,[104, 1, 87],⟨areaIndex (1,3,8),true,(280379/1000000)⟩⟩, .regular ⟨.polynomial 17,[4, 2, 85],⟨areaIndex (1,5,7),true,(12093/40000)⟩⟩,
   .support 20 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [2, 21] ⟨areaIndex (0,2,5),true,(1463/8000)⟩, .support 21 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [3, 14] ⟨areaIndex (0,3,5),true,(89787/500000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[86, 108, 118, 19, 1, 11, 54],⟨areaIndex (2,5,7),false,(434457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[87, 109, 119, 20, 1, 110],⟨areaIndex (3,5,7),true,(128407/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[85, 59, 119, 10, 84, 80],⟨areaIndex (2,8,9),false,(282681/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[86, 60, 120, 11, 119, 16, 96],⟨areaIndex (4,5,8),true,(114963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[58, 2, 101, 76, 128, 20, 126],⟨areaIndex (0,1,7),true,(277941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 93, 99, 101, 19, 98, 22],⟨areaIndex (3,4,8),true,(40817/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(40817/250000)⟩, ⟨areaIndex (0,1,7),true,(277941/1000000)⟩, ⟨areaIndex (4,5,8),true,(114963/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(282681/500000)⟩, ⟨areaIndex (3,5,7),true,(128407/500000)⟩, ⟨areaIndex (2,5,7),false,(434457/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(89787/500000)⟩, ⟨areaIndex (0,2,5),true,(1463/8000)⟩, ⟨areaIndex (1,5,7),true,(12093/40000)⟩,
   ⟨areaIndex (1,3,8),true,(280379/1000000)⟩, ⟨areaIndex (0,5,7),true,(39939/125000)⟩, ⟨areaIndex (1,7,8),true,(94379/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[3, 93, 52, 100, 20, 0, 98],⟨areaIndex (3,4,7),true,(155659/1000000)⟩⟩, .regular ⟨.polynomial 0,[119, 12],⟨areaIndex (0,1,3),true,(694229/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[94, 3, 116],⟨areaIndex (0,3,7),false,(11201/25000)⟩⟩, .regular ⟨.polynomial 23,[81, 108, 2],⟨areaIndex (2,3,4),true,(181697/500000)⟩⟩,
   .regular ⟨.polynomial 24,[108, 106, 6],⟨areaIndex (2,4,5),true,(300963/1000000)⟩⟩, .regular ⟨.polynomial 4,[135, 106, 12, 121, 93],⟨areaIndex (1,2,5),true,(58753/500000)⟩⟩,
   .regular ⟨.polynomial 26,[21, 100, 124, 19, 89],⟨areaIndex (0,5,8),true,(135501/1000000)⟩⟩, .regular ⟨.polynomial 28,[122, 125, 15, 130, 121, 0, 55],⟨areaIndex (0,1,8),true,(102539/500000)⟩⟩,
   .regular ⟨.polynomial 8,[117, 126, 111, 131, 86, 1, 56],⟨areaIndex (0,2,8),true,(20659/100000)⟩⟩, .regular ⟨.polynomial 12,[139, 21, 89, 2, 7, 111, 98],⟨areaIndex (1,5,8),true,(28859/250000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 104, 124, 3, 134, 0, 92],⟨areaIndex (3,5,8),true,(244689/1000000)⟩⟩, .regular ⟨.polynomial 30,[9, 102, 98],⟨areaIndex (0,3,5),false,(814237/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,5),false,(814237/1000000)⟩, ⟨areaIndex (3,5,8),true,(244689/1000000)⟩, ⟨areaIndex (1,5,8),true,(28859/250000)⟩,
   ⟨areaIndex (0,2,8),true,(20659/100000)⟩, ⟨areaIndex (0,1,8),true,(102539/500000)⟩, ⟨areaIndex (0,5,8),true,(135501/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(58753/500000)⟩, ⟨areaIndex (2,4,5),true,(300963/1000000)⟩, ⟨areaIndex (2,3,4),true,(181697/500000)⟩,
   ⟨areaIndex (0,3,7),false,(11201/25000)⟩, ⟨areaIndex (0,1,3),true,(694229/1000000)⟩, ⟨areaIndex (3,4,7),true,(155659/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 27,[5, 130, 106],⟨areaIndex (0,5,7),true,(321501/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 24, 107],⟨areaIndex (1,5,7),true,(60563/200000)⟩⟩,
   .support 20 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [1, 19] ⟨areaIndex (0,2,5),true,(184963/1000000)⟩, .support 21 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [2, 12] ⟨areaIndex (0,3,5),true,(90347/500000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[108, 130, 140, 17, 107, 4],⟨areaIndex (0,5,7),false,(620963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[109, 131, 141, 18, 2, 11, 77],⟨areaIndex (2,5,7),false,(216993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[110, 132, 142, 19, 2, 133],⟨areaIndex (3,5,7),true,(128471/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[108, 82, 142, 10, 107, 103],⟨areaIndex (2,8,9),false,(565243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[109, 83, 143, 11, 142, 15, 119],⟨areaIndex (4,5,8),true,(57493/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[81, 2, 124, 99, 151, 19, 149],⟨areaIndex (0,1,7),true,(138971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 116, 122, 124, 18, 121, 21],⟨areaIndex (3,4,8),true,(16437/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[3, 116, 75, 123, 19, 0, 121],⟨areaIndex (3,4,7),true,(78179/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(78179/500000)⟩, ⟨areaIndex (3,4,8),true,(16437/100000)⟩, ⟨areaIndex (0,1,7),true,(138971/500000)⟩,
   ⟨areaIndex (4,5,8),true,(57493/500000)⟩, ⟨areaIndex (2,8,9),false,(565243/1000000)⟩, ⟨areaIndex (3,5,7),true,(128471/500000)⟩,
   ⟨areaIndex (2,5,7),false,(216993/500000)⟩, ⟨areaIndex (0,5,7),false,(620963/1000000)⟩, ⟨areaIndex (0,3,5),true,(90347/500000)⟩,
   ⟨areaIndex (0,2,5),true,(184963/1000000)⟩, ⟨areaIndex (1,5,7),true,(60563/200000)⟩, ⟨areaIndex (0,5,7),true,(321501/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 1,[116, 2, 138],⟨areaIndex (0,3,7),false,(448039/1000000)⟩⟩, .regular ⟨.polynomial 23,[103, 130, 1],⟨areaIndex (2,3,4),true,(364093/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[130, 128, 5],⟨areaIndex (2,4,5),true,(150493/500000)⟩⟩, .regular ⟨.polynomial 4,[157, 128, 12, 143, 115],⟨areaIndex (1,2,5),true,(58893/500000)⟩⟩,
   .regular ⟨.polynomial 26,[20, 122, 146, 18, 111],⟨areaIndex (0,5,8),true,(136027/1000000)⟩⟩, .regular ⟨.polynomial 28,[144, 147, 15, 152, 143, 0, 77],⟨areaIndex (0,1,8),true,(102631/500000)⟩⟩,
   .regular ⟨.polynomial 8,[139, 148, 133, 153, 108, 1, 78],⟨areaIndex (0,2,8),true,(51677/250000)⟩⟩, .regular ⟨.polynomial 12,[161, 20, 111, 2, 29, 133, 120],⟨areaIndex (1,5,8),true,(4623/40000)⟩⟩,
   .regular ⟨.polynomial 13,[30, 126, 146, 3, 156, 0, 114],⟨areaIndex (3,5,8),true,(48977/200000)⟩⟩, .regular ⟨.polynomial 27,[4, 151, 127],⟨areaIndex (0,5,7),true,(322027/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 45, 128],⟨areaIndex (1,5,7),true,(151477/500000)⟩⟩, .support 20 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [1, 17] ⟨areaIndex (0,2,5),true,(185413/1000000)⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(185413/1000000)⟩, ⟨areaIndex (1,5,7),true,(151477/500000)⟩, ⟨areaIndex (0,5,7),true,(322027/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(48977/200000)⟩, ⟨areaIndex (1,5,8),true,(4623/40000)⟩, ⟨areaIndex (0,2,8),true,(51677/250000)⟩,
   ⟨areaIndex (0,1,8),true,(102631/500000)⟩, ⟨areaIndex (0,5,8),true,(136027/1000000)⟩, ⟨areaIndex (1,2,5),true,(58893/500000)⟩,
   ⟨areaIndex (2,4,5),true,(150493/500000)⟩, ⟨areaIndex (2,3,4),true,(364093/1000000)⟩, ⟨areaIndex (0,3,7),false,(448039/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 31,[9],⟨areaIndex (2,3,4),false,(349507/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[129, 151, 161, 15, 1, 9, 97],⟨areaIndex (2,5,7),false,(433839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[127, 101, 161, 7, 126, 122],⟨areaIndex (2,8,9),false,(565211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[128, 102, 162, 8, 161, 12, 138],⟨areaIndex (4,5,8),true,(114989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 134, 140, 142, 14, 139, 16],⟨areaIndex (3,4,8),true,(82347/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[2, 134, 93, 141, 15, 0, 139],⟨areaIndex (3,4,7),true,(78281/500000)⟩⟩,
   .regular ⟨.polynomial 23,[120, 147, 0],⟨areaIndex (2,3,4),true,(364297/1000000)⟩⟩, .regular ⟨.polynomial 24,[147, 145, 3],⟨areaIndex (2,4,5),true,(300989/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[174, 145, 8, 160, 132],⟨areaIndex (1,2,5),true,(58923/500000)⟩⟩, .regular ⟨.polynomial 32,[154, 143, 152, 144, 8],⟨areaIndex (3,5,9),true,(52353/500000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 140, 164, 14, 129],⟨areaIndex (0,5,8),true,(34041/250000)⟩⟩, .regular ⟨.polynomial 28,[162, 165, 12, 170, 161, 0, 95],⟨areaIndex (0,1,8),true,(3208/15625)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(3208/15625)⟩, ⟨areaIndex (0,5,8),true,(34041/250000)⟩, ⟨areaIndex (3,5,9),true,(52353/500000)⟩,
   ⟨areaIndex (1,2,5),true,(58923/500000)⟩, ⟨areaIndex (2,4,5),true,(300989/1000000)⟩, ⟨areaIndex (2,3,4),true,(364297/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(78281/500000)⟩, ⟨areaIndex (3,4,8),true,(82347/500000)⟩, ⟨areaIndex (4,5,8),true,(114989/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(565211/1000000)⟩, ⟨areaIndex (2,5,7),false,(433839/1000000)⟩, ⟨areaIndex (2,3,4),false,(349507/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 8,[157, 166, 151, 171, 126, 1, 96],⟨areaIndex (0,2,8),true,(103369/500000)⟩⟩, .regular ⟨.polynomial 12,[179, 16, 129, 2, 47, 151, 138],⟨areaIndex (1,5,8),true,(28903/250000)⟩⟩,
   .regular ⟨.polynomial 13,[48, 144, 164, 3, 174, 0, 132],⟨areaIndex (3,5,8),true,(244937/1000000)⟩⟩, .regular ⟨.polynomial 27,[4, 169, 145],⟨areaIndex (0,5,7),true,(80541/250000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 63, 146],⟨areaIndex (1,5,7),true,(302991/1000000)⟩⟩, .support 20 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [1, 15] ⟨areaIndex (0,2,5),true,(185539/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[146, 168, 178, 32, 0, 9, 114],⟨areaIndex (2,5,7),false,(86761/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[144, 118, 178, 6, 143, 139],⟨areaIndex (2,8,9),false,(565203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 150, 156, 158, 13, 155, 14],⟨areaIndex (3,4,8),true,(164787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 150, 109, 157, 14, 0, 155],⟨areaIndex (3,4,7),true,(156621/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[136, 163, 0],⟨areaIndex (2,3,4),true,(91089/250000)⟩⟩, .regular ⟨.polynomial 4,[189, 160, 5, 175, 147],⟨areaIndex (1,2,5),true,(117863/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(117863/1000000)⟩, ⟨areaIndex (2,3,4),true,(91089/250000)⟩, ⟨areaIndex (3,4,7),true,(156621/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(164787/1000000)⟩, ⟨areaIndex (2,8,9),false,(565203/1000000)⟩, ⟨areaIndex (2,5,7),false,(86761/200000)⟩,
   ⟨areaIndex (0,2,5),true,(185539/1000000)⟩, ⟨areaIndex (1,5,7),true,(302991/1000000)⟩, ⟨areaIndex (0,5,7),true,(80541/250000)⟩,
   ⟨areaIndex (3,5,8),true,(244937/1000000)⟩, ⟨areaIndex (1,5,8),true,(28903/250000)⟩, ⟨areaIndex (0,2,8),true,(103369/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 26,[12, 154, 178, 10, 143],⟨areaIndex (0,5,8),true,(136201/1000000)⟩⟩, .regular ⟨.polynomial 28,[176, 179, 8, 184, 175, 0, 109],⟨areaIndex (0,1,8),true,(102663/500000)⟩⟩,
   .regular ⟨.polynomial 8,[171, 180, 165, 185, 140, 1, 110],⟨areaIndex (0,2,8),true,(206747/1000000)⟩⟩, .regular ⟨.polynomial 12,[193, 12, 143, 2, 61, 165, 152],⟨areaIndex (1,5,8),true,(57811/500000)⟩⟩,
   .regular ⟨.polynomial 13,[62, 158, 178, 3, 188, 0, 146],⟨areaIndex (3,5,8),true,(244951/1000000)⟩⟩, .regular ⟨.polynomial 27,[4, 183, 159],⟨areaIndex (0,5,7),true,(322201/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 77, 160],⟨areaIndex (1,5,7),true,(303001/1000000)⟩⟩, .support 20 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [1, 12] ⟨areaIndex (0,2,5),true,(185571/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[160, 182, 192, 46, 0, 8, 128],⟨areaIndex (2,5,7),false,(86759/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[158, 132, 192, 6, 157, 153],⟨areaIndex (2,8,9),false,(565201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 164, 170, 172, 11, 169, 12],⟨areaIndex (3,4,8),true,(82407/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 164, 123, 171, 12, 0, 169],⟨areaIndex (3,4,7),true,(78319/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(78319/500000)⟩, ⟨areaIndex (3,4,8),true,(82407/500000)⟩, ⟨areaIndex (2,8,9),false,(565201/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(86759/200000)⟩, ⟨areaIndex (0,2,5),true,(185571/1000000)⟩, ⟨areaIndex (1,5,7),true,(303001/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(322201/1000000)⟩, ⟨areaIndex (3,5,8),true,(244951/1000000)⟩, ⟨areaIndex (1,5,8),true,(57811/500000)⟩,
   ⟨areaIndex (0,2,8),true,(206747/1000000)⟩, ⟨areaIndex (0,1,8),true,(102663/500000)⟩, ⟨areaIndex (0,5,8),true,(136201/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 23,[150, 177, 0],⟨areaIndex (2,3,4),true,(364373/1000000)⟩⟩, .regular ⟨.polynomial 4,[203, 174, 5, 189, 161],⟨areaIndex (1,2,5),true,(117867/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 168, 192, 10, 157],⟨areaIndex (0,5,8),true,(136211/1000000)⟩⟩, .regular ⟨.polynomial 28,[190, 193, 8, 198, 189, 0, 123],⟨areaIndex (0,1,8),true,(20533/100000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 1, 175, 13, 32, 199, 136],⟨areaIndex (0,4,8),true,(106781/1000000)⟩⟩, .regular ⟨.polynomial 8,[186, 195, 180, 200, 155, 2, 125],⟨areaIndex (0,2,8),true,(206749/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[32, 195, 179, 192, 185, 11, 138],⟨areaIndex (1,7,9),true,(28241/250000)⟩⟩, .regular ⟨.polynomial 12,[209, 14, 159, 4, 77, 181, 168],⟨areaIndex (1,5,8),true,(14453/125000)⟩⟩,
   .regular ⟨.polynomial 13,[78, 174, 194, 5, 204, 0, 162],⟨areaIndex (3,5,8),true,(122477/500000)⟩⟩, .regular ⟨.polynomial 35,[4, 199, 176],⟨areaIndex (0,4,7),true,(292781/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 200, 176],⟨areaIndex (0,5,7),true,(322211/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 94, 177],⟨areaIndex (1,5,7),true,(303003/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(303003/1000000)⟩, ⟨areaIndex (0,5,7),true,(322211/1000000)⟩, ⟨areaIndex (0,4,7),true,(292781/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(122477/500000)⟩, ⟨areaIndex (1,5,8),true,(14453/125000)⟩, ⟨areaIndex (1,7,9),true,(28241/250000)⟩,
   ⟨areaIndex (0,2,8),true,(206749/1000000)⟩, ⟨areaIndex (0,4,8),true,(106781/1000000)⟩, ⟨areaIndex (0,1,8),true,(20533/100000)⟩,
   ⟨areaIndex (0,5,8),true,(136211/1000000)⟩, ⟨areaIndex (1,2,5),true,(117867/1000000)⟩, ⟨areaIndex (2,3,4),true,(364373/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.support 20 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [1, 15] ⟨areaIndex (0,2,5),true,(185579/1000000)⟩, .support 21 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [2, 60] ⟨areaIndex (0,3,5),true,(181093/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[178, 200, 210, 64, 1, 12, 146],⟨areaIndex (2,5,7),false,(433793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[179, 201, 211, 65, 1, 202],⟨areaIndex (3,5,7),true,(256987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[177, 151, 211, 10, 176, 172],⟨areaIndex (2,8,9),false,(1413/2500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[72, 183, 207, 14, 219, 15, 206],⟨areaIndex (1,2,8),true,(24181/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 184, 190, 192, 17, 189, 18],⟨areaIndex (3,4,8),true,(82411/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[2, 184, 143, 191, 18, 0, 189],⟨areaIndex (3,4,7),true,(156643/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[170, 197, 0],⟨areaIndex (2,3,4),true,(182189/500000)⟩⟩, .regular ⟨.polynomial 4,[223, 194, 8, 209, 181],⟨areaIndex (1,2,5),true,(29467/250000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 187, 15, 188, 177],⟨areaIndex (5,7,9),true,(176537/1000000)⟩⟩, .regular ⟨.polynomial 26,[19, 189, 213, 15, 178],⟨areaIndex (0,5,8),true,(68107/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(68107/500000)⟩, ⟨areaIndex (5,7,9),true,(176537/1000000)⟩, ⟨areaIndex (1,2,5),true,(29467/250000)⟩,
   ⟨areaIndex (2,3,4),true,(182189/500000)⟩, ⟨areaIndex (3,4,7),true,(156643/1000000)⟩, ⟨areaIndex (3,4,8),true,(82411/500000)⟩,
   ⟨areaIndex (1,2,8),true,(24181/250000)⟩, ⟨areaIndex (2,8,9),false,(1413/2500)⟩, ⟨areaIndex (3,5,7),true,(256987/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(433793/1000000)⟩, ⟨areaIndex (0,3,5),true,(181093/1000000)⟩, ⟨areaIndex (0,2,5),true,(185579/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 11,[226, 4, 176, 14, 94, 201, 185],⟨areaIndex (1,4,7),true,(6253/50000)⟩⟩, .regular ⟨.polynomial 12,[227, 16, 177, 1, 95, 199, 186],⟨areaIndex (1,5,8),true,(37/320)⟩⟩,
   .regular ⟨.polynomial 13,[96, 192, 212, 2, 222, 0, 180],⟨areaIndex (3,5,8),true,(48991/200000)⟩⟩, .regular ⟨.polynomial 27,[3, 217, 193],⟨areaIndex (0,5,7),true,(161107/500000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 111, 194],⟨areaIndex (1,5,7),true,(75751/250000)⟩⟩, .support 20 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [1, 14] ⟨areaIndex (0,2,5),true,(92791/500000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[194, 216, 226, 80, 0, 8, 162],⟨areaIndex (2,5,7),false,(6778/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[0, 197, 203, 205, 10, 202, 11],⟨areaIndex (3,4,8),true,(20603/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[1, 198, 204, 206, 205, 9],⟨areaIndex (5,8,9),true,(186633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[16, 198, 157, 205, 12, 1, 203],⟨areaIndex (3,4,7),true,(39161/250000)⟩⟩,
   .regular ⟨.polynomial 37,[220, 9, 0],⟨areaIndex (1,3,4),true,(23419/62500)⟩⟩, .regular ⟨.polynomial 23,[185, 212, 1],⟨areaIndex (2,3,4),true,(364379/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(364379/1000000)⟩, ⟨areaIndex (1,3,4),true,(23419/62500)⟩, ⟨areaIndex (3,4,7),true,(39161/250000)⟩,
   ⟨areaIndex (5,8,9),true,(186633/1000000)⟩, ⟨areaIndex (3,4,8),true,(20603/125000)⟩, ⟨areaIndex (2,5,7),false,(6778/15625)⟩,
   ⟨areaIndex (0,2,5),true,(92791/500000)⟩, ⟨areaIndex (1,5,7),true,(75751/250000)⟩, ⟨areaIndex (0,5,7),true,(161107/500000)⟩,
   ⟨areaIndex (3,5,8),true,(48991/200000)⟩, ⟨areaIndex (1,5,8),true,(37/320)⟩, ⟨areaIndex (1,4,7),true,(6253/50000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 36,[7, 201, 29, 202, 191],⟨areaIndex (5,7,9),true,(88269/500000)⟩⟩, .regular ⟨.polynomial 31,[1],⟨areaIndex (2,4,5),false,(635621/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(635621/1000000)⟩, ⟨areaIndex (5,7,9),true,(88269/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(694229/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(92791/500000)⟩,
   ⟨areaIndex (0,3,5),false,(814237/1000000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(161107/500000)⟩, ⟨areaIndex (0,5,8),true,(68107/500000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(24181/250000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(23419/62500)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(280379/1000000)⟩, ⟨areaIndex (2,3,4),true,(364379/1000000)⟩, ⟨areaIndex (2,4,5),false,(635621/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,7),true,(256987/1000000)⟩, ⟨areaIndex (3,5,7),false,(102653/200000)⟩,
   ⟨areaIndex (3,5,8),true,(48991/200000)⟩, ⟨areaIndex (3,5,8),false,(102653/200000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(88269/500000)⟩,
   ⟨areaIndex (5,8,9),true,(186633/1000000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmpmpStage0
