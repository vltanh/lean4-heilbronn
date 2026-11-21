module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmpppp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmppppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((72053/500000),(10571/15625)), ((54329/500000),(299233/1000000)), ((93/250),(881789/1000000)), ((104337/250000),(907/1000)), ((54329/500000),(299233/1000000)), ((309867/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((69021/200000),(779649/1000000)), ((160031/1000000),(307643/500000)), ((276379/1000000),(193403/250000)), ((42101/100000),(43567/50000)), ((568617/1000000),(1)), ((12029/100000),(119149/157000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(64986467979/78500000000)⟩, ⟨areaIndex (2,3,8),false,(32605442137/50000000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(433425597/500000000)⟩, ⟨areaIndex (1,3,4),false,(445671/500000)⟩, ⟨areaIndex (0,3,5),false,(427947/500000)⟩,
   ⟨areaIndex (0,3,4),false,(206551017691/250000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,1,3),false,(93188005031/125000000000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(54329/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(700767/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(1514355859/7812500000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(54329/500000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (64986467979/78500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (32605442137/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (433425597/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (445671/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (427947/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (206551017691/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (93188005031/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (54329/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (700767/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (1514355859/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (54329/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,1,2,3,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 3 2 4 7 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 4 0 3 7 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 8 1 3 4 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 4 7 2 3 5 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 8 1 2 3 4

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 8 2 3 4 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 7 9 0 1 3 4

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,1,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,3,4,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,3,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (2,4,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (3,4,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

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

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,3,4) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,3,5) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,3,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,3,5) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,3,8) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,8,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (3,4,7) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 1 3 2 5 7 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 3 5 2 4 7 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,3,4,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,1,3) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 2 7 0 1 3 4

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 3 5 1 4 7 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 7 9 0 1 3 5

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,3,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (0,3,4,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,1,9) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 30, 16],⟨areaIndex (1,3,8),false,(352671/500000)⟩⟩, .regular ⟨.polynomial 1,[4, 27, 23],⟨areaIndex (3,4,7),false,(170213/250000)⟩⟩,
   .regular ⟨.polynomial 2,[52, 34, 51, 38, 10],⟨areaIndex (1,2,4),true,(50487/500000)⟩⟩, .regular ⟨.polynomial 3,[31, 23, 29, 24, 4],⟨areaIndex (2,4,7),true,(112237/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[40, 21, 35, 32, 8],⟨areaIndex (2,3,7),true,(101519/1000000)⟩⟩, .regular ⟨.polynomial 5,[33, 20, 30, 23, 7],⟨areaIndex (3,4,8),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 23, 38, 2, 9],⟨areaIndex (1,4,7),true,(123231/1000000)⟩⟩, .regular ⟨.polynomial 7,[39, 16, 0, 1, 5],⟨areaIndex (1,4,8),true,(22537/200000)⟩⟩,
   .regular ⟨.polynomial 8,[36, 17, 4, 2, 6],⟨areaIndex (2,4,8),true,(110247/1000000)⟩⟩, .regular ⟨.polynomial 9,[18, 45, 29, 41, 0, 40, 8],⟨areaIndex (2,4,7),true,(23839/200000)⟩⟩,
   .regular ⟨.polynomial 10,[23, 56, 47, 38, 50, 0, 10],⟨areaIndex (0,3,7),true,(14141/125000)⟩⟩, .regular ⟨.polynomial 11,[43, 31, 28, 45, 42, 2, 12],⟨areaIndex (1,4,7),true,(155451/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(155451/1000000)⟩, ⟨areaIndex (0,3,7),true,(14141/125000)⟩, ⟨areaIndex (2,4,7),true,(23839/200000)⟩,
   ⟨areaIndex (2,4,8),true,(110247/1000000)⟩, ⟨areaIndex (1,4,8),true,(22537/200000)⟩, ⟨areaIndex (1,4,7),true,(123231/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(93731/1000000)⟩, ⟨areaIndex (2,3,7),true,(101519/1000000)⟩, ⟨areaIndex (2,4,7),true,(112237/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(50487/500000)⟩, ⟨areaIndex (3,4,7),false,(170213/250000)⟩, ⟨areaIndex (1,3,8),false,(352671/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[39, 21, 27, 2, 37, 23, 10],⟨areaIndex (2,5,8),true,(74593/500000)⟩⟩, .regular ⟨.polynomial 13,[49, 22, 45, 33, 10, 27, 16],⟨areaIndex (1,7,8),true,(11999/125000)⟩⟩,
   .regular ⟨.polynomial 14,[32, 34, 37, 28, 41, 23, 17],⟨areaIndex (5,7,8),true,(9609/100000)⟩⟩, .regular ⟨.polynomial 15,[47, 52, 58, 44, 64, 28, 23],⟨areaIndex (4,7,9),true,(67889/500000)⟩⟩,
   .regular ⟨.polynomial 16,[63, 5, 47],⟨areaIndex (0,1,3),true,(37391/125000)⟩⟩, .regular ⟨.polynomial 17,[21, 48, 5],⟨areaIndex (3,4,7),false,(642891/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 38, 32],⟨areaIndex (2,3,8),true,(287519/1000000)⟩⟩, .regular ⟨.polynomial 19,[9, 38, 3],⟨areaIndex (2,4,9),true,(347973/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 34, 29],⟨areaIndex (3,4,7),true,(279731/1000000)⟩⟩, .regular ⟨.polynomial 21,[39],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 22,[50],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[31, 54, 12, 70, 67, 56, 47],⟨areaIndex (2,7,9),true,(116203/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(116203/1000000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279731/1000000)⟩, ⟨areaIndex (2,4,9),true,(347973/1000000)⟩, ⟨areaIndex (2,3,8),true,(287519/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(642891/1000000)⟩, ⟨areaIndex (0,1,3),true,(37391/125000)⟩, ⟨areaIndex (4,7,9),true,(67889/500000)⟩,
   ⟨areaIndex (5,7,8),true,(9609/100000)⟩, ⟨areaIndex (1,7,8),true,(11999/125000)⟩, ⟨areaIndex (2,5,8),true,(74593/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[31, 0, 61, 69, 65, 5, 36],⟨areaIndex (3,7,8),true,(59533/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[31, 19, 63, 66, 62, 38, 9],⟨areaIndex (7,8,9),true,(19563/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[30, 5, 14, 57, 74, 68, 65],⟨areaIndex (0,5,7),true,(62719/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[31, 6, 15, 58, 63, 55],⟨areaIndex (2,3,7),true,(25399/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[32, 7, 16, 59, 61, 52, 8],⟨areaIndex (2,7,9),true,(119603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[32, 8, 19, 1, 7, 47],⟨areaIndex (3,5,7),false,(166271/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[8, 45, 17, 11, 80, 13, 78],⟨areaIndex (0,1,8),true,(15863/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[9, 46, 18, 12, 59, 49],⟨areaIndex (3,4,8),true,(629/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[33, 7, 52, 4, 82, 15, 1],⟨areaIndex (0,1,7),true,(63839/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[34, 8, 53, 5, 30, 65, 25],⟨areaIndex (1,4,7),true,(188337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[35, 9, 54, 6, 61, 21],⟨areaIndex (2,5,7),true,(15277/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[17, 44, 10, 3, 77, 74, 8],⟨areaIndex (0,5,8),true,(15623/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(15623/125000)⟩, ⟨areaIndex (2,5,7),true,(15277/125000)⟩, ⟨areaIndex (1,4,7),true,(188337/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(63839/500000)⟩, ⟨areaIndex (3,4,8),true,(629/6250)⟩, ⟨areaIndex (0,1,8),true,(15863/125000)⟩,
   ⟨areaIndex (3,5,7),false,(166271/250000)⟩, ⟨areaIndex (2,7,9),true,(119603/1000000)⟩, ⟨areaIndex (2,3,7),true,(25399/250000)⟩,
   ⟨areaIndex (0,5,7),true,(62719/500000)⟩, ⟨areaIndex (7,8,9),true,(19563/200000)⟩, ⟨areaIndex (3,7,8),true,(59533/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[18, 45, 11, 4, 68, 2],⟨areaIndex (1,4,8),true,(26171/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[19, 46, 12, 5, 65, 27],⟨areaIndex (2,4,8),true,(29763/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[20, 47, 13, 6, 65, 61, 3],⟨areaIndex (2,5,8),true,(39091/200000)⟩⟩, .regular ⟨.polynomial 23,[25, 24],⟨areaIndex (1,3,5),true,(174733/250000)⟩⟩,
   .regular ⟨.polynomial 24,[60, 25],⟨areaIndex (2,3,5),true,(34797/50000)⟩⟩, .regular ⟨.polynomial 25,[82, 79, 9],⟨areaIndex (0,3,4),true,(3583/12500)⟩⟩,
   .regular ⟨.polynomial 26,[83, 6, 57],⟨areaIndex (0,3,5),true,(38873/125000)⟩⟩, .regular ⟨.polynomial 27,[47, 74, 9],⟨areaIndex (3,4,7),false,(122001/200000)⟩⟩,
   .regular ⟨.polynomial 0,[48, 7, 12],⟨areaIndex (1,3,8),false,(659847/1000000)⟩⟩, .regular ⟨.polynomial 28,[23, 6, 60],⟨areaIndex (2,3,8),false,(123709/200000)⟩⟩,
   .regular ⟨.polynomial 29,[18, 66, 21],⟨areaIndex (2,3,8),true,(156831/500000)⟩⟩, .regular ⟨.polynomial 30,[67, 18, 21],⟨areaIndex (2,8,9),true,(155209/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(155209/500000)⟩, ⟨areaIndex (2,3,8),true,(156831/500000)⟩, ⟨areaIndex (2,3,8),false,(123709/200000)⟩,
   ⟨areaIndex (1,3,8),false,(659847/1000000)⟩, ⟨areaIndex (3,4,7),false,(122001/200000)⟩, ⟨areaIndex (0,3,5),true,(38873/125000)⟩,
   ⟨areaIndex (0,3,4),true,(3583/12500)⟩, ⟨areaIndex (2,3,5),true,(34797/50000)⟩, ⟨areaIndex (1,3,5),true,(174733/250000)⟩,
   ⟨areaIndex (2,5,8),true,(39091/200000)⟩, ⟨areaIndex (2,4,8),true,(29763/250000)⟩, ⟨areaIndex (1,4,8),true,(26171/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[16, 23, 57],⟨areaIndex (3,4,7),true,(156353/500000)⟩⟩, .regular ⟨.polynomial 3,[77, 69, 21, 11, 3],⟨areaIndex (2,4,7),true,(123899/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[86, 1, 81, 78, 54],⟨areaIndex (2,3,7),true,(26259/250000)⟩⟩, .regular ⟨.polynomial 5,[79, 66, 4, 69, 29],⟨areaIndex (3,4,8),true,(103321/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[98, 62, 91, 14, 29],⟨areaIndex (0,4,8),true,(95093/1000000)⟩⟩, .regular ⟨.polynomial 7,[85, 62, 19, 1, 9],⟨areaIndex (1,4,8),true,(138737/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[82, 63, 4, 2, 10],⟨areaIndex (2,4,8),true,(126791/1000000)⟩⟩, .regular ⟨.polynomial 9,[64, 91, 75, 87, 0, 86, 10],⟨areaIndex (2,4,7),true,(25949/200000)⟩⟩,
   .regular ⟨.polynomial 33,[41, 92, 76, 16, 17, 87, 11],⟨areaIndex (2,5,7),true,(139599/1000000)⟩⟩, .regular ⟨.polynomial 10,[70, 103, 94, 85, 97, 1, 57],⟨areaIndex (0,3,7),true,(114313/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 73, 67, 17, 78, 76, 28],⟨areaIndex (2,4,8),true,(128461/1000000)⟩⟩, .regular ⟨.polynomial 13,[95, 68, 91, 79, 56, 34, 62],⟨areaIndex (1,7,8),true,(24757/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(24757/250000)⟩, ⟨areaIndex (2,4,8),true,(128461/1000000)⟩, ⟨areaIndex (0,3,7),true,(114313/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(139599/1000000)⟩, ⟨areaIndex (2,4,7),true,(25949/200000)⟩, ⟨areaIndex (2,4,8),true,(126791/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(138737/1000000)⟩, ⟨areaIndex (0,4,8),true,(95093/1000000)⟩, ⟨areaIndex (3,4,8),true,(103321/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(26259/250000)⟩, ⟨areaIndex (2,4,7),true,(123899/1000000)⟩, ⟨areaIndex (3,4,7),true,(156353/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 14,[78, 80, 83, 35, 19, 69, 63],⟨areaIndex (5,7,8),true,(19913/200000)⟩⟩, .regular ⟨.polynomial 15,[93, 98, 19, 90, 110, 74, 69],⟨areaIndex (4,7,9),true,(136731/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[29, 4, 93],⟨areaIndex (0,1,3),true,(334991/1000000)⟩⟩, .regular ⟨.polynomial 35,[67, 9, 11],⟨areaIndex (1,3,8),false,(162321/250000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 84, 39],⟨areaIndex (2,3,8),true,(158551/500000)⟩⟩, .regular ⟨.polynomial 20,[13, 40, 74],⟨areaIndex (3,4,7),true,(315387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[73, 37, 103, 111, 107, 1, 78],⟨areaIndex (3,7,8),true,(12303/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[73, 15, 14, 108, 104, 80, 5],⟨areaIndex (7,8,9),true,(48961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[72, 2, 34, 99, 116, 25, 107],⟨areaIndex (0,5,7),true,(139059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[73, 3, 35, 100, 105, 97],⟨areaIndex (2,3,7),true,(26329/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[6, 3, 10, 101, 103, 94, 22],⟨areaIndex (2,7,9),true,(124141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[74, 5, 15, 1, 49, 89],⟨areaIndex (3,5,7),false,(324877/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(324877/500000)⟩, ⟨areaIndex (2,7,9),true,(124141/1000000)⟩, ⟨areaIndex (2,3,7),true,(26329/250000)⟩,
   ⟨areaIndex (0,5,7),true,(139059/1000000)⟩, ⟨areaIndex (7,8,9),true,(48961/500000)⟩, ⟨areaIndex (3,7,8),true,(12303/100000)⟩,
   ⟨areaIndex (3,4,7),true,(315387/1000000)⟩, ⟨areaIndex (2,3,8),true,(158551/500000)⟩, ⟨areaIndex (1,3,8),false,(162321/250000)⟩,
   ⟨areaIndex (0,1,3),true,(334991/1000000)⟩, ⟨areaIndex (4,7,9),true,(136731/1000000)⟩, ⟨areaIndex (5,7,8),true,(19913/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[75, 20, 13, 7, 108, 76],⟨areaIndex (1,3,8),false,(641927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[51, 88, 34, 8, 123, 10, 121],⟨areaIndex (0,1,8),true,(36287/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[52, 89, 35, 9, 102, 92],⟨areaIndex (3,4,8),true,(51837/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[29, 8, 95, 5, 125, 12, 1],⟨areaIndex (0,1,7),true,(69131/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[30, 9, 96, 6, 73, 108, 22],⟨areaIndex (1,4,7),true,(12349/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[33, 86, 10, 2, 34, 116, 8],⟨areaIndex (0,5,8),true,(134061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[34, 87, 11, 3, 37, 101, 21],⟨areaIndex (2,5,8),true,(50863/250000)⟩⟩, .regular ⟨.polynomial 23,[19, 18],⟨areaIndex (1,3,5),true,(705443/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[100, 19],⟨areaIndex (2,3,5),true,(139883/200000)⟩⟩, .regular ⟨.polynomial 36,[5, 23, 112],⟨areaIndex (0,1,3),true,(13823/40000)⟩⟩,
   .regular ⟨.polynomial 25,[123, 29, 7],⟨areaIndex (0,3,4),true,(291767/1000000)⟩⟩, .regular ⟨.polynomial 26,[124, 5, 98],⟨areaIndex (0,3,5),true,(320061/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(320061/1000000)⟩, ⟨areaIndex (0,3,4),true,(291767/1000000)⟩, ⟨areaIndex (0,1,3),true,(13823/40000)⟩,
   ⟨areaIndex (2,3,5),true,(139883/200000)⟩, ⟨areaIndex (1,3,5),true,(705443/1000000)⟩, ⟨areaIndex (2,5,8),true,(50863/250000)⟩,
   ⟨areaIndex (0,5,8),true,(134061/1000000)⟩, ⟨areaIndex (1,4,7),true,(12349/62500)⟩, ⟨areaIndex (0,1,7),true,(69131/500000)⟩,
   ⟨areaIndex (3,4,8),true,(51837/500000)⟩, ⟨areaIndex (0,1,8),true,(36287/250000)⟩, ⟨areaIndex (1,3,8),false,(641927/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 27,[88, 115, 7],⟨areaIndex (3,4,7),false,(300379/500000)⟩⟩, .regular ⟨.polynomial 28,[63, 6, 100],⟨areaIndex (2,3,8),false,(152637/250000)⟩⟩,
   .regular ⟨.polynomial 29,[16, 106, 19],⟨areaIndex (2,3,8),true,(160673/500000)⟩⟩, .regular ⟨.polynomial 30,[107, 16, 19],⟨areaIndex (2,8,9),true,(315063/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 21, 97],⟨areaIndex (3,4,7),true,(39963/125000)⟩⟩, .regular ⟨.polynomial 4,[125, 0, 120, 117, 93],⟨areaIndex (2,3,7),true,(52883/500000)⟩⟩,
   .regular ⟨.polynomial 5,[118, 105, 3, 108, 68],⟨areaIndex (3,4,8),true,(104109/1000000)⟩⟩, .regular ⟨.polynomial 32,[137, 101, 130, 32, 68],⟨areaIndex (0,4,8),true,(97953/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[120, 101, 36, 1, 7],⟨areaIndex (2,4,8),true,(64959/500000)⟩⟩, .regular ⟨.polynomial 9,[102, 129, 113, 125, 0, 124, 20],⟨areaIndex (2,4,7),true,(6691/50000)⟩⟩,
   .regular ⟨.polynomial 33,[33, 130, 114, 14, 15, 125, 21],⟨areaIndex (2,5,7),true,(146101/1000000)⟩⟩, .regular ⟨.polynomial 10,[108, 141, 132, 123, 135, 1, 95],⟨areaIndex (0,3,7),true,(114771/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(114771/1000000)⟩, ⟨areaIndex (2,5,7),true,(146101/1000000)⟩, ⟨areaIndex (2,4,7),true,(6691/50000)⟩,
   ⟨areaIndex (2,4,8),true,(64959/500000)⟩, ⟨areaIndex (0,4,8),true,(97953/1000000)⟩, ⟨areaIndex (3,4,8),true,(104109/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(52883/500000)⟩, ⟨areaIndex (3,4,7),true,(39963/125000)⟩, ⟨areaIndex (2,8,9),true,(315063/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(160673/500000)⟩, ⟨areaIndex (2,3,8),false,(152637/250000)⟩, ⟨areaIndex (3,4,7),false,(300379/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 37,[14, 2, 13, 131, 145, 6, 100],⟨areaIndex (0,2,7),true,(95217/1000000)⟩⟩, .regular ⟨.polynomial 38,[20, 112, 106, 17, 37, 115, 25],⟨areaIndex (1,4,8),true,(5737/40000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 113, 107, 17, 118, 116, 26],⟨areaIndex (2,4,8),true,(132573/1000000)⟩⟩, .regular ⟨.polynomial 13,[135, 108, 131, 119, 96, 32, 102],⟨areaIndex (1,7,8),true,(9949/100000)⟩⟩,
   .regular ⟨.polynomial 14,[118, 120, 123, 33, 19, 109, 103],⟨areaIndex (5,7,8),true,(20087/200000)⟩⟩, .regular ⟨.polynomial 39,[21, 138, 17, 130, 149, 114, 109],⟨areaIndex (5,7,9),true,(13953/100000)⟩⟩,
   .regular ⟨.polynomial 16,[26, 6, 133],⟨areaIndex (0,1,3),true,(346033/1000000)⟩⟩, .regular ⟨.polynomial 18,[13, 123, 36],⟨areaIndex (2,3,8),true,(80449/250000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 37, 113],⟨areaIndex (3,4,7),true,(320139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[112, 34, 142, 8, 146, 1, 117],⟨areaIndex (3,7,8),true,(123659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[111, 121, 28, 147, 143, 119, 4],⟨areaIndex (7,8,9),true,(19611/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[111, 2, 30, 138, 155, 23, 146],⟨areaIndex (0,5,7),true,(35833/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(35833/250000)⟩, ⟨areaIndex (7,8,9),true,(19611/200000)⟩, ⟨areaIndex (3,7,8),true,(123659/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(320139/1000000)⟩, ⟨areaIndex (2,3,8),true,(80449/250000)⟩, ⟨areaIndex (0,1,3),true,(346033/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(13953/100000)⟩, ⟨areaIndex (5,7,8),true,(20087/200000)⟩, ⟨areaIndex (1,7,8),true,(9949/100000)⟩,
   ⟨areaIndex (2,4,8),true,(132573/1000000)⟩, ⟨areaIndex (1,4,8),true,(5737/40000)⟩, ⟨areaIndex (0,2,7),true,(95217/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[112, 3, 31, 139, 144, 136],⟨areaIndex (2,3,7),true,(26453/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[36, 3, 9, 140, 142, 133, 21],⟨areaIndex (2,7,9),true,(125171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[113, 5, 16, 1, 88, 128],⟨areaIndex (3,5,7),false,(322459/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[114, 20, 12, 7, 147, 115],⟨areaIndex (1,3,8),false,(159201/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[90, 127, 33, 8, 162, 9, 160],⟨areaIndex (0,1,8),true,(74879/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[91, 128, 34, 9, 141, 131],⟨areaIndex (3,4,8),true,(20831/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[28, 8, 134, 5, 164, 11, 1],⟨areaIndex (0,1,7),true,(141379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[29, 9, 135, 6, 112, 147, 17],⟨areaIndex (1,4,7),true,(49923/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[31, 125, 10, 2, 32, 155, 8],⟨areaIndex (0,5,8),true,(34219/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[32, 126, 11, 3, 36, 140, 22],⟨areaIndex (2,5,8),true,(206601/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[18, 17],⟨areaIndex (1,3,5),true,(28271/40000)⟩⟩, .regular ⟨.polynomial 24,[139, 18],⟨areaIndex (2,3,5),true,(140057/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(140057/200000)⟩, ⟨areaIndex (1,3,5),true,(28271/40000)⟩, ⟨areaIndex (2,5,8),true,(206601/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(34219/250000)⟩, ⟨areaIndex (1,4,7),true,(49923/250000)⟩, ⟨areaIndex (0,1,7),true,(141379/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(20831/200000)⟩, ⟨areaIndex (0,1,8),true,(74879/500000)⟩, ⟨areaIndex (1,3,8),false,(159201/250000)⟩,
   ⟨areaIndex (3,5,7),false,(322459/500000)⟩, ⟨areaIndex (2,7,9),true,(125171/1000000)⟩, ⟨areaIndex (2,3,7),true,(26453/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 36,[5, 24, 151],⟨areaIndex (0,1,3),true,(6983/20000)⟩⟩, .regular ⟨.polynomial 25,[162, 29, 7],⟨areaIndex (0,3,4),true,(73777/250000)⟩⟩,
   .regular ⟨.polynomial 26,[163, 5, 137],⟨areaIndex (0,3,5),true,(80719/250000)⟩⟩, .regular ⟨.polynomial 27,[127, 154, 7],⟨areaIndex (3,4,7),false,(11973/20000)⟩⟩,
   .regular ⟨.polynomial 28,[102, 6, 139],⟨areaIndex (2,3,8),false,(607399/1000000)⟩⟩, .regular ⟨.polynomial 29,[16, 145, 19],⟨areaIndex (2,3,8),true,(322471/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[146, 16, 19],⟨areaIndex (2,8,9),true,(158113/500000)⟩⟩, .regular ⟨.polynomial 31,[13, 21, 136],⟨areaIndex (3,4,7),true,(160407/500000)⟩⟩,
   .regular ⟨.polynomial 4,[164, 0, 159, 156, 132],⟨areaIndex (2,3,7),true,(52941/500000)⟩⟩, .regular ⟨.polynomial 5,[157, 144, 3, 147, 107],⟨areaIndex (3,4,8),true,(3257/31250)⟩⟩,
   .regular ⟨.polynomial 32,[176, 140, 169, 31, 107],⟨areaIndex (0,4,8),true,(99203/1000000)⟩⟩, .regular ⟨.polynomial 9,[140, 167, 151, 163, 32, 162, 19],⟨areaIndex (2,4,7),true,(33821/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(33821/250000)⟩, ⟨areaIndex (0,4,8),true,(99203/1000000)⟩, ⟨areaIndex (3,4,8),true,(3257/31250)⟩,
   ⟨areaIndex (2,3,7),true,(52941/500000)⟩, ⟨areaIndex (3,4,7),true,(160407/500000)⟩, ⟨areaIndex (2,8,9),true,(158113/500000)⟩,
   ⟨areaIndex (2,3,8),true,(322471/1000000)⟩, ⟨areaIndex (2,3,8),false,(607399/1000000)⟩, ⟨areaIndex (3,4,7),false,(11973/20000)⟩,
   ⟨areaIndex (0,3,5),true,(80719/250000)⟩, ⟨areaIndex (0,3,4),true,(73777/250000)⟩, ⟨areaIndex (0,1,3),true,(6983/20000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 33,[31, 168, 152, 13, 14, 163, 20],⟨areaIndex (2,5,7),true,(74029/500000)⟩⟩, .regular ⟨.polynomial 10,[146, 179, 170, 161, 173, 1, 133],⟨areaIndex (0,3,7),true,(14367/125000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 2, 12, 169, 183, 5, 138],⟨areaIndex (0,2,7),true,(9669/100000)⟩⟩, .regular ⟨.polynomial 38,[19, 150, 144, 16, 35, 153, 24],⟨areaIndex (1,4,8),true,(145063/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 151, 145, 16, 156, 154, 25],⟨areaIndex (2,4,8),true,(133903/1000000)⟩⟩, .regular ⟨.polynomial 13,[173, 146, 169, 157, 134, 31, 140],⟨areaIndex (1,7,8),true,(99563/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[156, 158, 161, 32, 18, 147, 141],⟨areaIndex (5,7,8),true,(100607/1000000)⟩⟩, .regular ⟨.polynomial 39,[20, 176, 16, 168, 187, 152, 147],⟨areaIndex (5,7,9),true,(8753/62500)⟩⟩,
   .regular ⟨.polynomial 16,[25, 6, 171],⟨areaIndex (0,1,3),true,(69863/200000)⟩⟩, .regular ⟨.polynomial 18,[12, 161, 35],⟨areaIndex (2,3,8),true,(322541/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 36, 151],⟨areaIndex (3,4,7),true,(320883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[150, 33, 180, 8, 184, 1, 155],⟨areaIndex (3,7,8),true,(123759/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(123759/1000000)⟩, ⟨areaIndex (3,4,7),true,(320883/1000000)⟩, ⟨areaIndex (2,3,8),true,(322541/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(69863/200000)⟩, ⟨areaIndex (5,7,9),true,(8753/62500)⟩, ⟨areaIndex (5,7,8),true,(100607/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(99563/1000000)⟩, ⟨areaIndex (2,4,8),true,(133903/1000000)⟩, ⟨areaIndex (1,4,8),true,(145063/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(9669/100000)⟩, ⟨areaIndex (0,3,7),true,(14367/125000)⟩, ⟨areaIndex (2,5,7),true,(74029/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[149, 159, 27, 185, 181, 157, 4],⟨areaIndex (7,8,9),true,(1533/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[149, 2, 29, 176, 193, 22, 184],⟨areaIndex (0,5,7),true,(289/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[150, 3, 30, 177, 182, 174],⟨areaIndex (2,3,7),true,(105889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[35, 3, 9, 178, 180, 171, 20],⟨areaIndex (2,7,9),true,(157/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[151, 5, 16, 1, 126, 166],⟨areaIndex (3,5,7),false,(643297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[152, 19, 12, 7, 185, 153],⟨areaIndex (1,3,8),false,(317653/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[128, 165, 32, 8, 200, 9, 198],⟨areaIndex (0,1,8),true,(18923/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[129, 166, 33, 9, 179, 169],⟨areaIndex (3,4,8),true,(104231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[27, 8, 172, 5, 202, 11, 1],⟨areaIndex (0,1,7),true,(142423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[28, 9, 173, 6, 150, 185, 17],⟨areaIndex (1,4,7),true,(40099/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[30, 163, 10, 2, 13, 203, 1],⟨areaIndex (0,1,8),true,(75961/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[31, 164, 11, 3, 32, 194, 9],⟨areaIndex (0,5,8),true,(137677/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(137677/1000000)⟩, ⟨areaIndex (0,1,8),true,(75961/500000)⟩, ⟨areaIndex (1,4,7),true,(40099/200000)⟩,
   ⟨areaIndex (0,1,7),true,(142423/1000000)⟩, ⟨areaIndex (3,4,8),true,(104231/1000000)⟩, ⟨areaIndex (0,1,8),true,(18923/125000)⟩,
   ⟨areaIndex (1,3,8),false,(317653/500000)⟩, ⟨areaIndex (3,5,7),false,(643297/1000000)⟩, ⟨areaIndex (2,7,9),true,(157/1250)⟩,
   ⟨areaIndex (2,3,7),true,(105889/1000000)⟩, ⟨areaIndex (0,5,7),true,(289/2000)⟩, ⟨areaIndex (7,8,9),true,(1533/15625)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[32, 165, 12, 4, 36, 179, 23],⟨areaIndex (2,5,8),true,(103713/500000)⟩⟩, .regular ⟨.polynomial 23,[19, 18],⟨areaIndex (1,3,5),true,(35351/50000)⟩⟩,
   .regular ⟨.polynomial 24,[178, 19],⟨areaIndex (2,3,5),true,(700457/1000000)⟩⟩, .regular ⟨.polynomial 36,[6, 25, 190],⟨areaIndex (0,1,3),true,(350359/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[201, 29, 8],⟨areaIndex (0,3,4),true,(148217/500000)⟩⟩, .regular ⟨.polynomial 26,[202, 5, 176],⟨areaIndex (0,3,5),true,(323677/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[166, 193, 8],⟨areaIndex (3,4,7),false,(597847/1000000)⟩⟩, .regular ⟨.polynomial 28,[141, 6, 178],⟨areaIndex (2,3,8),false,(303287/500000)⟩⟩,
   .regular ⟨.polynomial 29,[17, 184, 20],⟨areaIndex (2,3,8),true,(40331/125000)⟩⟩, .regular ⟨.polynomial 30,[185, 17, 20],⟨areaIndex (2,8,9),true,(39589/125000)⟩⟩,
   .regular ⟨.polynomial 31,[14, 22, 175],⟨areaIndex (3,4,7),true,(32099/100000)⟩⟩, .regular ⟨.polynomial 4,[203, 0, 198, 195, 171],⟨areaIndex (2,3,7),true,(105901/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(105901/1000000)⟩, ⟨areaIndex (3,4,7),true,(32099/100000)⟩, ⟨areaIndex (2,8,9),true,(39589/125000)⟩,
   ⟨areaIndex (2,3,8),true,(40331/125000)⟩, ⟨areaIndex (2,3,8),false,(303287/500000)⟩, ⟨areaIndex (3,4,7),false,(597847/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(323677/1000000)⟩, ⟨areaIndex (0,3,4),true,(148217/500000)⟩, ⟨areaIndex (0,1,3),true,(350359/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(700457/1000000)⟩, ⟨areaIndex (1,3,5),true,(35351/50000)⟩, ⟨areaIndex (2,5,8),true,(103713/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 5,[196, 183, 3, 186, 146],⟨areaIndex (3,4,8),true,(52121/500000)⟩⟩, .regular ⟨.polynomial 32,[215, 179, 208, 32, 146],⟨areaIndex (0,4,8),true,(99607/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[179, 206, 190, 202, 33, 201, 20],⟨areaIndex (2,4,7),true,(67899/500000)⟩⟩, .regular ⟨.polynomial 33,[32, 207, 191, 13, 14, 202, 21],⟨areaIndex (2,5,7),true,(148589/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[185, 218, 209, 200, 212, 1, 172],⟨areaIndex (0,3,7),true,(114993/1000000)⟩⟩, .regular ⟨.polynomial 37,[13, 2, 12, 208, 222, 5, 177],⟨areaIndex (0,2,7),true,(1519/15625)⟩⟩,
   .regular ⟨.polynomial 38,[20, 189, 183, 16, 36, 192, 25],⟨areaIndex (1,4,8),true,(145591/1000000)⟩⟩, .regular ⟨.polynomial 34,[4, 190, 184, 16, 195, 193, 26],⟨areaIndex (2,4,8),true,(6717/50000)⟩⟩,
   .regular ⟨.polynomial 13,[212, 185, 208, 196, 173, 32, 179],⟨areaIndex (1,7,8),true,(3983/40000)⟩⟩, .regular ⟨.polynomial 14,[195, 197, 200, 33, 18, 186, 180],⟨areaIndex (5,7,8),true,(50319/500000)⟩⟩,
   .regular ⟨.polynomial 39,[20, 215, 16, 207, 226, 191, 186],⟨areaIndex (5,7,9),true,(70089/500000)⟩⟩, .regular ⟨.polynomial 16,[26, 6, 210],⟨areaIndex (0,1,3),true,(21901/62500)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(21901/62500)⟩, ⟨areaIndex (5,7,9),true,(70089/500000)⟩, ⟨areaIndex (5,7,8),true,(50319/500000)⟩,
   ⟨areaIndex (1,7,8),true,(3983/40000)⟩, ⟨areaIndex (2,4,8),true,(6717/50000)⟩, ⟨areaIndex (1,4,8),true,(145591/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(1519/15625)⟩, ⟨areaIndex (0,3,7),true,(114993/1000000)⟩, ⟨areaIndex (2,5,7),true,(148589/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(67899/500000)⟩, ⟨areaIndex (0,4,8),true,(99607/1000000)⟩, ⟨areaIndex (3,4,8),true,(52121/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 18,[12, 200, 36],⟨areaIndex (2,3,8),true,(16133/50000)⟩⟩, .regular ⟨.polynomial 20,[12, 37, 190],⟨areaIndex (3,4,7),true,(321001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[189, 34, 219, 8, 223, 1, 194],⟨areaIndex (3,7,8),true,(4951/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[188, 198, 27, 224, 220, 196, 4],⟨areaIndex (7,8,9),true,(49063/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[188, 2, 30, 215, 232, 22, 223],⟨areaIndex (0,5,7),true,(144887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[189, 3, 31, 216, 221, 213],⟨areaIndex (2,3,7),true,(52951/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[36, 3, 9, 217, 219, 210, 20],⟨areaIndex (2,7,9),true,(31437/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[190, 5, 16, 1, 165, 205],⟨areaIndex (3,5,7),false,(80343/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[191, 19, 12, 7, 224, 192],⟨areaIndex (1,3,8),false,(158709/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[167, 204, 32, 8, 217, 207],⟨areaIndex (3,4,8),true,(26061/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[26, 7, 210, 4, 240, 10, 35],⟨areaIndex (0,1,7),true,(71377/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[27, 8, 211, 5, 188, 223, 16],⟨areaIndex (1,4,7),true,(50181/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(50181/250000)⟩, ⟨areaIndex (0,1,7),true,(71377/500000)⟩, ⟨areaIndex (3,4,8),true,(26061/250000)⟩,
   ⟨areaIndex (1,3,8),false,(158709/250000)⟩, ⟨areaIndex (3,5,7),false,(80343/125000)⟩, ⟨areaIndex (2,7,9),true,(31437/250000)⟩,
   ⟨areaIndex (2,3,7),true,(52951/500000)⟩, ⟨areaIndex (0,5,7),true,(144887/1000000)⟩, ⟨areaIndex (7,8,9),true,(49063/500000)⟩,
   ⟨areaIndex (3,7,8),true,(4951/40000)⟩, ⟨areaIndex (3,4,7),true,(321001/1000000)⟩, ⟨areaIndex (2,3,8),true,(16133/50000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[29, 201, 9, 2, 12, 241, 1],⟨areaIndex (0,1,8),true,(15221/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[30, 202, 10, 3, 31, 232, 8],⟨areaIndex (0,5,8),true,(137931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[31, 203, 11, 4, 35, 217, 22],⟨areaIndex (2,5,8),true,(207679/1000000)⟩⟩, .regular ⟨.polynomial 23,[18, 17],⟨areaIndex (1,3,5),true,(707063/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[216, 18],⟨areaIndex (2,3,5),true,(87561/125000)⟩⟩, .regular ⟨.polynomial 36,[6, 24, 228],⟨areaIndex (0,1,3),true,(350747/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[239, 28, 8],⟨areaIndex (0,3,4),true,(296851/1000000)⟩⟩, .regular ⟨.polynomial 26,[240, 5, 214],⟨areaIndex (0,3,5),true,(323931/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[204, 231, 8],⟨areaIndex (3,4,7),false,(298809/500000)⟩⟩, .regular ⟨.polynomial 28,[179, 6, 216],⟨areaIndex (2,3,8),false,(606321/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[16, 222, 19],⟨areaIndex (2,3,8),true,(322677/1000000)⟩⟩, .regular ⟨.polynomial 30,[223, 16, 19],⟨areaIndex (2,8,9),true,(158437/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(158437/500000)⟩, ⟨areaIndex (2,3,8),true,(322677/1000000)⟩, ⟨areaIndex (2,3,8),false,(606321/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(298809/500000)⟩, ⟨areaIndex (0,3,5),true,(323931/1000000)⟩, ⟨areaIndex (0,3,4),true,(296851/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(350747/1000000)⟩, ⟨areaIndex (2,3,5),true,(87561/125000)⟩, ⟨areaIndex (1,3,5),true,(707063/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(207679/1000000)⟩, ⟨areaIndex (0,5,8),true,(137931/1000000)⟩, ⟨areaIndex (0,1,8),true,(15221/100000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 31,[14, 21, 213],⟨areaIndex (3,4,7),true,(321019/1000000)⟩⟩, .regular ⟨.polynomial 4,[241, 0, 236, 233, 209],⟨areaIndex (2,3,7),true,(6619/62500)⟩⟩,
   .regular ⟨.polynomial 5,[234, 221, 3, 224, 184],⟨areaIndex (3,4,8),true,(20849/200000)⟩⟩, .regular ⟨.polynomial 9,[216, 243, 227, 239, 31, 238, 18],⟨areaIndex (2,4,7),true,(67981/500000)⟩⟩,
   .regular ⟨.polynomial 33,[30, 244, 228, 12, 13, 239, 19],⟨areaIndex (2,5,7),true,(148747/1000000)⟩⟩, .regular ⟨.polynomial 10,[222, 255, 246, 237, 249, 1, 209],⟨areaIndex (0,3,7),true,(28753/250000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 2, 11, 245, 259, 4, 214],⟨areaIndex (0,2,7),true,(12173/125000)⟩⟩, .regular ⟨.polynomial 38,[19, 226, 220, 15, 34, 229, 23],⟨areaIndex (1,4,8),true,(145757/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 227, 221, 15, 232, 230, 24],⟨areaIndex (2,4,8),true,(33621/250000)⟩⟩, .regular ⟨.polynomial 13,[249, 222, 245, 233, 210, 30, 216],⟨areaIndex (1,7,8),true,(12447/125000)⟩⟩,
   .regular ⟨.polynomial 14,[232, 234, 237, 31, 17, 223, 217],⟨areaIndex (5,7,8),true,(25161/250000)⟩⟩, .regular ⟨.polynomial 39,[19, 252, 15, 244, 263, 228, 223],⟨areaIndex (5,7,9),true,(28043/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(28043/200000)⟩, ⟨areaIndex (5,7,8),true,(25161/250000)⟩, ⟨areaIndex (1,7,8),true,(12447/125000)⟩,
   ⟨areaIndex (2,4,8),true,(33621/250000)⟩, ⟨areaIndex (1,4,8),true,(145757/1000000)⟩, ⟨areaIndex (0,2,7),true,(12173/125000)⟩,
   ⟨areaIndex (0,3,7),true,(28753/250000)⟩, ⟨areaIndex (2,5,7),true,(148747/1000000)⟩, ⟨areaIndex (2,4,7),true,(67981/500000)⟩,
   ⟨areaIndex (3,4,8),true,(20849/200000)⟩, ⟨areaIndex (2,3,7),true,(6619/62500)⟩, ⟨areaIndex (3,4,7),true,(321019/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 16,[25, 6, 247],⟨areaIndex (0,1,3),true,(175383/500000)⟩⟩, .regular ⟨.polynomial 18,[11, 237, 34],⟨areaIndex (2,3,8),true,(322679/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 35, 227],⟨areaIndex (3,4,7),true,(16051/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[226, 32, 256, 8, 260, 1, 231],⟨areaIndex (3,7,8),true,(61889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[225, 235, 26, 261, 257, 233, 4],⟨areaIndex (7,8,9),true,(9813/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[225, 2, 29, 252, 269, 21, 260],⟨areaIndex (0,5,7),true,(36251/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[33, 2, 8, 253, 255, 246, 18],⟨areaIndex (2,7,9),true,(31449/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[226, 4, 15, 17, 201, 241],⟨areaIndex (3,5,7),false,(64257/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[227, 17, 11, 6, 260, 228],⟨areaIndex (1,3,8),false,(126937/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[203, 240, 30, 7, 253, 243],⟨areaIndex (3,4,8),true,(52123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[24, 6, 246, 20, 276, 9, 33],⟨areaIndex (0,1,7),true,(142879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[25, 7, 247, 21, 224, 259, 15],⟨areaIndex (1,4,7),true,(100397/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(100397/500000)⟩, ⟨areaIndex (0,1,7),true,(142879/1000000)⟩, ⟨areaIndex (3,4,8),true,(52123/500000)⟩,
   ⟨areaIndex (1,3,8),false,(126937/200000)⟩, ⟨areaIndex (3,5,7),false,(64257/100000)⟩, ⟨areaIndex (2,7,9),true,(31449/250000)⟩,
   ⟨areaIndex (0,5,7),true,(36251/250000)⟩, ⟨areaIndex (7,8,9),true,(9813/100000)⟩, ⟨areaIndex (3,7,8),true,(61889/500000)⟩,
   ⟨areaIndex (3,4,7),true,(16051/50000)⟩, ⟨areaIndex (2,3,8),true,(322679/1000000)⟩, ⟨areaIndex (0,1,3),true,(175383/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[27, 237, 8, 2, 11, 277, 1],⟨areaIndex (0,1,8),true,(152303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[28, 238, 9, 3, 29, 268, 7],⟨areaIndex (0,5,8),true,(17251/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[29, 239, 10, 4, 33, 253, 21],⟨areaIndex (2,5,8),true,(831/4000)⟩⟩, .regular ⟨.polynomial 23,[17, 16],⟨areaIndex (1,3,5),true,(70707/100000)⟩⟩,
   .regular ⟨.polynomial 24,[252, 17],⟨areaIndex (2,3,5),true,(350247/500000)⟩⟩, .regular ⟨.polynomial 26,[274, 3, 248],⟨areaIndex (0,3,5),true,(40501/125000)⟩⟩,
   .regular ⟨.polynomial 27,[238, 265, 6],⟨areaIndex (3,4,7),false,(149387/250000)⟩⟩, .regular ⟨.polynomial 28,[213, 4, 250],⟨areaIndex (2,3,8),false,(97/160)⟩⟩,
   .regular ⟨.polynomial 29,[30, 256, 16],⟨areaIndex (2,3,8),true,(161341/500000)⟩⟩, .regular ⟨.polynomial 30,[257, 14, 16],⟨areaIndex (2,8,9),true,(158463/500000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 18, 247],⟨areaIndex (3,4,7),true,(5016/15625)⟩⟩, .regular ⟨.polynomial 9,[248, 275, 259, 271, 26, 270, 14],⟨areaIndex (2,4,7),true,(8501/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(8501/62500)⟩, ⟨areaIndex (3,4,7),true,(5016/15625)⟩, ⟨areaIndex (2,8,9),true,(158463/500000)⟩,
   ⟨areaIndex (2,3,8),true,(161341/500000)⟩, ⟨areaIndex (2,3,8),false,(97/160)⟩, ⟨areaIndex (3,4,7),false,(149387/250000)⟩,
   ⟨areaIndex (0,3,5),true,(40501/125000)⟩, ⟨areaIndex (2,3,5),true,(350247/500000)⟩, ⟨areaIndex (1,3,5),true,(70707/100000)⟩,
   ⟨areaIndex (2,5,8),true,(831/4000)⟩, ⟨areaIndex (0,5,8),true,(17251/125000)⟩, ⟨areaIndex (0,1,8),true,(152303/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 33,[25, 276, 260, 8, 9, 271, 15],⟨areaIndex (2,5,7),true,(29759/200000)⟩⟩, .regular ⟨.polynomial 10,[254, 287, 278, 269, 281, 1, 241],⟨areaIndex (0,3,7),true,(57509/500000)⟩⟩,
   .regular ⟨.polynomial 38,[14, 257, 251, 10, 28, 260, 18],⟨areaIndex (1,4,8),true,(9113/62500)⟩⟩, .regular ⟨.polynomial 34,[3, 258, 252, 10, 263, 261, 19],⟨areaIndex (2,4,8),true,(134529/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[280, 253, 276, 264, 241, 24, 247],⟨areaIndex (1,7,8),true,(99577/1000000)⟩⟩, .regular ⟨.polynomial 14,[263, 265, 268, 25, 12, 254, 248],⟨areaIndex (5,7,8),true,(20129/200000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 283, 12, 275, 294, 259, 254],⟨areaIndex (5,7,9),true,(70113/500000)⟩⟩, .regular ⟨.polynomial 16,[20, 5, 278],⟨areaIndex (0,1,3),true,(350897/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[252, 279, 9],⟨areaIndex (1,4,7),false,(238659/500000)⟩⟩, .regular ⟨.polynomial 40,[280, 4, 29],⟨areaIndex (1,3,8),true,(63271/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[255, 265, 20, 291, 287, 263, 3],⟨areaIndex (7,8,9),true,(98131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[255, 12, 23, 282, 299, 17, 290],⟨areaIndex (0,5,7),true,(145039/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(145039/1000000)⟩, ⟨areaIndex (7,8,9),true,(98131/1000000)⟩, ⟨areaIndex (1,3,8),true,(63271/200000)⟩,
   ⟨areaIndex (1,4,7),false,(238659/500000)⟩, ⟨areaIndex (0,1,3),true,(350897/1000000)⟩, ⟨areaIndex (5,7,9),true,(70113/500000)⟩,
   ⟨areaIndex (5,7,8),true,(20129/200000)⟩, ⟨areaIndex (1,7,8),true,(99577/1000000)⟩, ⟨areaIndex (2,4,8),true,(134529/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(9113/62500)⟩, ⟨areaIndex (0,3,7),true,(57509/500000)⟩, ⟨areaIndex (2,5,7),true,(29759/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,1,4, false⟩,[256, 26, 9, 2, 256],⟨areaIndex (1,4,8),false,(470741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[28, 33, 8, 284, 286, 277, 15],⟨areaIndex (2,7,9),true,(125811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[257, 15, 14, 48, 232, 272],⟨areaIndex (3,5,7),false,(321257/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[258, 29, 11, 18, 291, 259],⟨areaIndex (1,3,8),false,(634637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[20, 36, 276, 50, 306, 8, 27],⟨areaIndex (0,1,7),true,(142921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[21, 37, 277, 51, 254, 289, 14],⟨areaIndex (1,4,7),true,(40163/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[23, 267, 38, 32, 10, 307, 1],⟨areaIndex (0,1,8),true,(9521/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[24, 268, 39, 33, 25, 298, 7],⟨areaIndex (0,5,8),true,(138031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[25, 269, 40, 34, 27, 283, 19],⟨areaIndex (2,5,8),true,(207771/1000000)⟩⟩, .regular ⟨.polynomial 23,[16, 15],⟨areaIndex (1,3,5),true,(11048/15625)⟩⟩,
   .regular ⟨.polynomial 24,[282, 16],⟨areaIndex (2,3,5),true,(140099/200000)⟩⟩, .regular ⟨.polynomial 26,[304, 3, 278],⟨areaIndex (0,3,5),true,(324031/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(324031/1000000)⟩, ⟨areaIndex (2,3,5),true,(140099/200000)⟩, ⟨areaIndex (1,3,5),true,(11048/15625)⟩,
   ⟨areaIndex (2,5,8),true,(207771/1000000)⟩, ⟨areaIndex (0,5,8),true,(138031/1000000)⟩, ⟨areaIndex (0,1,8),true,(9521/62500)⟩,
   ⟨areaIndex (1,4,7),true,(40163/200000)⟩, ⟨areaIndex (0,1,7),true,(142921/1000000)⟩, ⟨areaIndex (1,3,8),false,(634637/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(321257/500000)⟩, ⟨areaIndex (2,7,9),true,(125811/1000000)⟩, ⟨areaIndex (1,4,8),false,(470741/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 27,[268, 295, 6],⟨areaIndex (3,4,7),false,(597527/1000000)⟩⟩, .regular ⟨.polynomial 28,[243, 4, 280],⟨areaIndex (2,3,8),false,(606229/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[286, 12, 15],⟨areaIndex (2,8,9),true,(158471/500000)⟩⟩, .regular ⟨.polynomial 32,[313, 277, 306, 23, 244],⟨areaIndex (0,4,8),true,(99797/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[277, 304, 288, 300, 24, 299, 12],⟨areaIndex (2,4,7),true,(4251/31250)⟩⟩, .regular ⟨.polynomial 33,[23, 305, 289, 7, 8, 300, 13],⟨areaIndex (2,5,7),true,(14881/100000)⟩⟩,
   .regular ⟨.polynomial 10,[283, 316, 307, 298, 310, 1, 270],⟨areaIndex (0,3,7),true,(5751/50000)⟩⟩, .regular ⟨.polynomial 38,[13, 286, 280, 9, 26, 289, 16],⟨areaIndex (1,4,8),true,(4557/31250)⟩⟩,
   .regular ⟨.polynomial 34,[3, 287, 281, 9, 292, 290, 17],⟨areaIndex (2,4,8),true,(134543/1000000)⟩⟩, .regular ⟨.polynomial 16,[16, 2, 304],⟨areaIndex (0,1,3),true,(350941/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[315, 6, 48],⟨areaIndex (0,3,4),true,(297043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[279, 36, 17, 306, 323, 11, 314],⟨areaIndex (0,5,7),true,(2901/20000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(2901/20000)⟩, ⟨areaIndex (0,3,4),true,(297043/1000000)⟩, ⟨areaIndex (0,1,3),true,(350941/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(134543/1000000)⟩, ⟨areaIndex (1,4,8),true,(4557/31250)⟩, ⟨areaIndex (0,3,7),true,(5751/50000)⟩,
   ⟨areaIndex (2,5,7),true,(14881/100000)⟩, ⟨areaIndex (2,4,7),true,(4251/31250)⟩, ⟨areaIndex (0,4,8),true,(99797/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(158471/500000)⟩, ⟨areaIndex (2,3,8),false,(606229/1000000)⟩, ⟨areaIndex (3,4,7),false,(597527/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[20, 56, 31, 307, 309, 300, 9],⟨areaIndex (2,7,9),true,(15727/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[280, 38, 8, 71, 255, 295],⟨areaIndex (3,5,7),false,(642497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[281, 52, 5, 41, 314, 282],⟨areaIndex (1,3,8),false,(634623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[13, 59, 299, 73, 329, 5, 20],⟨areaIndex (0,1,7),true,(28587/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[14, 60, 300, 74, 277, 312, 8],⟨areaIndex (1,4,7),true,(200821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[16, 290, 61, 55, 7, 330, 1],⟨areaIndex (0,1,8),true,(152347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[17, 291, 62, 56, 18, 321, 6],⟨areaIndex (0,5,8),true,(69019/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[18, 292, 63, 57, 20, 306, 13],⟨areaIndex (2,5,8),true,(207777/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 13, 315],⟨areaIndex (0,1,3),true,(70191/200000)⟩⟩, .regular ⟨.polynomial 26,[326, 2, 300],⟨areaIndex (0,3,5),true,(162019/500000)⟩⟩,
   .regular ⟨.polynomial 27,[290, 317, 5],⟨areaIndex (3,4,7),false,(597521/1000000)⟩⟩, .regular ⟨.polynomial 28,[265, 3, 302],⟨areaIndex (2,3,8),false,(606223/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(606223/1000000)⟩, ⟨areaIndex (3,4,7),false,(597521/1000000)⟩, ⟨areaIndex (0,3,5),true,(162019/500000)⟩,
   ⟨areaIndex (0,1,3),true,(70191/200000)⟩, ⟨areaIndex (2,5,8),true,(207777/1000000)⟩, ⟨areaIndex (0,5,8),true,(69019/500000)⟩,
   ⟨areaIndex (0,1,8),true,(152347/1000000)⟩, ⟨areaIndex (1,4,7),true,(200821/1000000)⟩, ⟨areaIndex (0,1,7),true,(28587/200000)⟩,
   ⟨areaIndex (1,3,8),false,(634623/1000000)⟩, ⟨areaIndex (3,5,7),false,(642497/1000000)⟩, ⟨areaIndex (2,7,9),true,(15727/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 30,[308, 11, 37],⟨areaIndex (2,8,9),true,(316947/1000000)⟩⟩, .regular ⟨.polynomial 9,[298, 325, 309, 321, 16, 320, 10],⟨areaIndex (2,4,7),true,(136037/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 305, 299, 27, 310, 308, 12],⟨areaIndex (2,4,8),true,(134547/1000000)⟩⟩, .regular ⟨.polynomial 15,[323, 328, 16, 320, 340, 304, 299],⟨areaIndex (4,7,9),true,(138029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[296, 53, 11, 323, 340, 6, 331],⟨areaIndex (0,5,7),true,(145053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[14, 73, 48, 324, 326, 317, 4],⟨areaIndex (2,7,9),true,(62909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[297, 55, 4, 88, 272, 312],⟨areaIndex (3,5,7),false,(160623/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[298, 69, 4, 58, 331, 299],⟨areaIndex (1,3,8),false,(634619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[8, 76, 316, 90, 346, 11, 14],⟨areaIndex (0,1,7),true,(7147/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[10, 306, 77, 71, 11, 336, 4],⟨areaIndex (0,5,8),true,(3451/25000)⟩⟩,
   .regular ⟨.polynomial 42,[1, 335, 327],⟨areaIndex (0,1,9),true,(16447/50000)⟩⟩, .regular ⟨.polynomial 26,[340, 1, 314],⟨areaIndex (0,3,5),true,(8101/25000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(8101/25000)⟩, ⟨areaIndex (0,1,9),true,(16447/50000)⟩, ⟨areaIndex (0,5,8),true,(3451/25000)⟩,
   ⟨areaIndex (0,1,7),true,(7147/50000)⟩, ⟨areaIndex (1,3,8),false,(634619/1000000)⟩, ⟨areaIndex (3,5,7),false,(160623/250000)⟩,
   ⟨areaIndex (2,7,9),true,(62909/500000)⟩, ⟨areaIndex (0,5,7),true,(145053/1000000)⟩, ⟨areaIndex (4,7,9),true,(138029/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(134547/1000000)⟩, ⟨areaIndex (2,4,7),true,(136037/1000000)⟩, ⟨areaIndex (2,8,9),true,(316947/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 9,[309, 336, 320, 332, 9, 331, 4],⟨areaIndex (2,4,7),true,(136039/1000000)⟩⟩, .regular ⟨.polynomial 34,[0, 316, 310, 38, 321, 319, 6],⟨areaIndex (2,4,8),true,(134549/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 8, 10],⟨areaIndex (2,4,9),true,(199943/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(199943/500000)⟩, ⟨areaIndex (2,4,8),true,(134549/1000000)⟩, ⟨areaIndex (2,4,7),true,(136039/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(16447/50000)⟩, ⟨areaIndex (0,3,5),true,(8101/25000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(11048/15625)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(63271/200000)⟩, ⟨areaIndex (1,4,7),false,(238659/500000)⟩,
   ⟨areaIndex (1,4,8),false,(470741/1000000)⟩, ⟨areaIndex (2,4,7),true,(136039/1000000)⟩, ⟨areaIndex (2,4,8),true,(134549/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(199943/500000)⟩, ⟨areaIndex (3,4,7),true,(5016/15625)⟩, ⟨areaIndex (3,4,8),true,(52123/500000)⟩]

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
  have hb24 := replay_sound hs hx hr hb23 steps23_checked
  have hb25 := replay_sound hs hx hr hb24 steps24_checked
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  have hsub : exported.all (state25.contains) = true := by decide +kernel
  intro e he
  exact hb26 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmppppStage1
