module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(201211/500000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(907/1000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(788577/1000000)), ((119863/1000000),(117717/200000)), ((21133/200000),(143449/250000)), ((10339/31250),(223627/250000)), ((365581/500000),(1)), ((119863/1000000),(689673/1000000))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(411279987123/500000000000)⟩, ⟨areaIndex (3,4,5),false,(393939/1000000)⟩, ⟨areaIndex (2,5,9),false,(32898787259/40000000000)⟩,
   ⟨areaIndex (2,4,9),false,(17117/40000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(37871881/40000000)⟩,
   ⟨areaIndex (1,4,9),false,(41920164703/50000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(440267532403/500000000000)⟩, ⟨areaIndex (0,1,4),false,(72993498391/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(19417486459/50000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(22883/40000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(8079835297/50000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (411279987123/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (393939/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (32898787259/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (17117/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (37871881/40000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (41920164703/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (440267532403/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (72993498391/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (19417486459/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (22883/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (8079835297/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 7 0 2 3 4

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 7 0 2 4 5

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 7 2 3 4 5

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 4 0 1 3 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 4 1 3 5 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 7 3 4 5 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,4,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,2,4,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,4,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (3,4,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def terms20 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms21 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,4,5) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,2,3) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,4,5) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,4,8) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 2 5 1 3 4 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 3 5 2 4 7 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,2,3,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,4,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (1,2,4) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,8,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨2,4,7,8,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 7 8 2 3 4 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (1,3,5,7)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (2,7,8,9)

def clause48 : Clause := [(relation48.index facts false).getD []]

def terms49 : SignedPoly := [((-1),[(4,7,8),(3,4,8)]), ((1023/1000),[(4,7,8)]), ((-1023/1000),[(3,7,8)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation50 : Relation := .fan (2,3,8) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨2,3,4,8,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨7,2,3,8,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 2 7 3 4 5 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (1,3,4,7)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (4,5,7) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨3,4,5,7,9⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 2 8 3 4 5 9

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 3 5 2 4 7 9

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 4 9 1 3 5 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 7 9 2 3 4 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (1,3,4,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (2,3,4,9)

def clause66 : Clause := [(relation66.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 23, 15],⟨areaIndex (2,5,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 17, 16],⟨areaIndex (3,4,8),false,(207939/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[46, 40, 43, 41, 15],⟨areaIndex (0,2,5),true,(54217/500000)⟩⟩, .regular ⟨.polynomial 3,[42, 22, 41, 33, 7],⟨areaIndex (0,3,4),true,(218527/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 23, 42, 33, 8],⟨areaIndex (0,3,5),true,(113061/500000)⟩⟩, .regular ⟨.polynomial 5,[0, 20, 43, 21, 6],⟨areaIndex (0,5,8),true,(119247/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[40, 21, 38, 22, 7],⟨areaIndex (1,5,8),true,(234757/1000000)⟩⟩, .regular ⟨.polynomial 7,[36, 22, 32, 23, 8],⟨areaIndex (2,5,8),true,(153457/500000)⟩⟩,
   .regular ⟨.polynomial 8,[35, 23, 31, 24, 7],⟨areaIndex (3,4,8),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 9,[39, 49, 5, 44, 48, 42, 21],⟨areaIndex (1,4,7),true,(96009/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[35, 50, 48, 45, 7, 0, 21],⟨areaIndex (1,5,7),true,(114453/1000000)⟩⟩, .regular ⟨.polynomial 11,[41, 0, 30, 46, 36, 44, 16],⟨areaIndex (1,4,7),true,(109889/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(109889/1000000)⟩, ⟨areaIndex (1,5,7),true,(114453/1000000)⟩, ⟨areaIndex (1,4,7),true,(96009/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(101837/1000000)⟩, ⟨areaIndex (2,5,8),true,(153457/500000)⟩, ⟨areaIndex (1,5,8),true,(234757/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(119247/1000000)⟩, ⟨areaIndex (0,3,5),true,(113061/500000)⟩, ⟨areaIndex (0,3,4),true,(218527/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(54217/500000)⟩, ⟨areaIndex (3,4,8),false,(207939/1000000)⟩, ⟨areaIndex (2,5,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[55, 36, 45, 51, 52, 42, 20],⟨areaIndex (0,3,7),true,(25823/250000)⟩⟩, .regular ⟨.polynomial 13,[47, 37, 2, 43, 46, 38, 21],⟨areaIndex (3,5,7),true,(86649/500000)⟩⟩,
   .regular ⟨.polynomial 14,[33, 36, 29, 42, 30, 38, 12],⟨areaIndex (2,5,7),true,(207969/1000000)⟩⟩, .regular ⟨.polynomial 15,[52, 9, 30],⟨areaIndex (0,4,5),true,(305247/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[51, 4, 40],⟨areaIndex (1,2,4),true,(295889/1000000)⟩⟩, .regular ⟨.polynomial 17,[48, 10, 32],⟨areaIndex (1,4,5),true,(420757/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[22, 10, 33],⟨areaIndex (2,4,8),false,(481663/1000000)⟩⟩, .regular ⟨.polynomial 19,[10, 35, 34],⟨areaIndex (3,4,5),true,(287837/1000000)⟩⟩,
   .support 20 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [40, 1] ⟨areaIndex (2,4,9),true,(147637/1000000)⟩, .regular ⟨.polynomial 21,[57],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 22,[6],⟨areaIndex (0,2,5),true,(305247/1000000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (2,3,5),false,(712163/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(712163/1000000)⟩, ⟨areaIndex (0,2,5),true,(305247/1000000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(147637/1000000)⟩, ⟨areaIndex (3,4,5),true,(287837/1000000)⟩, ⟨areaIndex (2,4,8),false,(481663/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(420757/1000000)⟩, ⟨areaIndex (1,2,4),true,(295889/1000000)⟩, ⟨areaIndex (0,4,5),true,(305247/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(207969/1000000)⟩, ⟨areaIndex (3,5,7),true,(86649/500000)⟩, ⟨areaIndex (0,3,7),true,(25823/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[49],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[35, 40, 19, 62, 12, 43, 11],⟨areaIndex (3,7,8),true,(51929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[35, 54, 59, 61, 57, 49, 17],⟨areaIndex (4,7,8),true,(119109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[36, 55, 60, 62, 20, 19, 43],⟨areaIndex (5,7,8),true,(140661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, true⟩,[35, 43, 21, 59, 37, 3, 4],⟨areaIndex (2,3,8),false,(602089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[5, 15, 14, 57, 73, 72, 70],⟨areaIndex (0,1,7),true,(115851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[6, 16, 15, 58, 66, 8],⟨areaIndex (1,2,7),true,(29477/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[2, 5, 53, 59, 9, 65, 24],⟨areaIndex (1,5,7),true,(299741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[36, 47, 24, 55, 9, 16],⟨areaIndex (0,5,8),true,(13847/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[37, 48, 25, 56, 36, 35],⟨areaIndex (2,8,9),false,(149587/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[38, 49, 26, 57, 64, 14],⟨areaIndex (3,4,8),true,(51793/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[16, 8, 57, 59, 11, 15, 51],⟨areaIndex (3,5,7),false,(363621/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(363621/1000000)⟩, ⟨areaIndex (3,4,8),true,(51793/500000)⟩, ⟨areaIndex (2,8,9),false,(149587/250000)⟩,
   ⟨areaIndex (0,5,8),true,(13847/100000)⟩, ⟨areaIndex (1,5,7),true,(299741/1000000)⟩, ⟨areaIndex (1,2,7),true,(29477/250000)⟩,
   ⟨areaIndex (0,1,7),true,(115851/1000000)⟩, ⟨areaIndex (2,3,8),false,(602089/1000000)⟩, ⟨areaIndex (5,7,8),true,(140661/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(119109/1000000)⟩, ⟨areaIndex (3,7,8),true,(51929/500000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[2, 50, 57, 58, 66, 1, 53],⟨areaIndex (3,4,7),true,(24649/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[38, 52, 53, 2, 73, 20, 15],⟨areaIndex (1,2,8),true,(282987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[39, 53, 54, 3, 72, 20],⟨areaIndex (1,5,8),true,(30301/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[40, 54, 55, 4, 14, 15],⟨areaIndex (2,3,8),false,(56019/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[41, 55, 56, 5, 70, 44],⟨areaIndex (2,4,8),false,(21869/50000)⟩⟩, .regular ⟨.polynomial 25,[63, 13],⟨areaIndex (2,4,5),true,(740511/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[79, 9, 57],⟨areaIndex (0,4,5),true,(32447/100000)⟩⟩, .regular ⟨.polynomial 27,[12, 76, 71],⟨areaIndex (1,2,3),true,(75977/250000)⟩⟩,
   .regular ⟨.polynomial 28,[75, 5, 59],⟨areaIndex (1,4,5),true,(53551/125000)⟩⟩, .regular ⟨.polynomial 29,[69, 67, 18],⟨areaIndex (2,4,8),true,(305109/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[11, 62, 61],⟨areaIndex (3,4,5),true,(144793/500000)⟩⟩, .regular ⟨.polynomial 30,[3, 5, 25, 77, 23],⟨areaIndex (1,2,4),true,(362399/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(362399/1000000)⟩, ⟨areaIndex (3,4,5),true,(144793/500000)⟩, ⟨areaIndex (2,4,8),true,(305109/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(53551/125000)⟩, ⟨areaIndex (1,2,3),true,(75977/250000)⟩, ⟨areaIndex (0,4,5),true,(32447/100000)⟩,
   ⟨areaIndex (2,4,5),true,(740511/1000000)⟩, ⟨areaIndex (2,4,8),false,(21869/50000)⟩, ⟨areaIndex (2,3,8),false,(56019/125000)⟩,
   ⟨areaIndex (1,5,8),true,(30301/125000)⟩, ⟨areaIndex (1,2,8),true,(282987/1000000)⟩, ⟨areaIndex (3,4,7),true,(24649/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[0, 70, 10, 72, 7],⟨areaIndex (1,2,7),true,(34307/250000)⟩⟩, .regular ⟨.polynomial 32,[7, 71, 73, 41, 8],⟨areaIndex (2,5,7),true,(222713/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[84, 13, 83, 3, 14],⟨areaIndex (1,3,4),true,(119199/500000)⟩⟩, .regular ⟨.polynomial 34,[93, 5, 88, 3, 62],⟨areaIndex (1,4,8),true,(47079/500000)⟩⟩,
   .regular ⟨.polynomial 35,[82, 67, 6, 5, 56],⟨areaIndex (3,4,8),true,(28179/250000)⟩⟩, .regular ⟨.polynomial 36,[11, 70, 32, 6, 53],⟨areaIndex (2,3,4),true,(135699/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[31, 7, 11, 83, 58],⟨areaIndex (0,3,5),true,(161667/500000)⟩⟩, .regular ⟨.polynomial 5,[0, 70, 12, 71, 56],⟨areaIndex (0,5,8),true,(152931/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[90, 71, 11, 72, 57],⟨areaIndex (1,5,8),true,(122107/500000)⟩⟩, .regular ⟨.polynomial 7,[86, 72, 15, 73, 58],⟨areaIndex (2,5,8),true,(158947/500000)⟩⟩,
   .regular ⟨.polynomial 12,[101, 82, 91, 97, 28, 4, 66],⟨areaIndex (0,3,7),true,(109359/1000000)⟩⟩, .regular ⟨.polynomial 13,[93, 83, 27, 5, 92, 17, 67],⟨areaIndex (3,5,7),true,(53457/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(53457/250000)⟩, ⟨areaIndex (0,3,7),true,(109359/1000000)⟩, ⟨areaIndex (2,5,8),true,(158947/500000)⟩,
   ⟨areaIndex (1,5,8),true,(122107/500000)⟩, ⟨areaIndex (0,5,8),true,(152931/1000000)⟩, ⟨areaIndex (0,3,5),true,(161667/500000)⟩,
   ⟨areaIndex (2,3,4),true,(135699/1000000)⟩, ⟨areaIndex (3,4,8),true,(28179/250000)⟩, ⟨areaIndex (1,4,8),true,(47079/500000)⟩,
   ⟨areaIndex (1,3,4),true,(119199/500000)⟩, ⟨areaIndex (2,5,7),true,(222713/1000000)⟩, ⟨areaIndex (1,2,7),true,(34307/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 13,[94, 84, 28, 6, 93, 18, 24],⟨areaIndex (1,2,4),true,(22813/50000)⟩⟩, .regular ⟨.polynomial 37,[10, 11, 24, 39, 94, 19, 37],⟨areaIndex (1,4,7),true,(209881/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[86, 78, 84, 15, 16, 2, 38],⟨areaIndex (4,7,8),true,(14157/100000)⟩⟩, .regular ⟨.polynomial 39,[14, 96, 91],⟨areaIndex (1,2,3),true,(80807/250000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 7, 79],⟨areaIndex (1,4,5),true,(107843/250000)⟩⟩, .regular ⟨.polynomial 40,[89, 87, 2],⟨areaIndex (2,4,8),true,(32757/100000)⟩⟩,
   .regular ⟨.polynomial 19,[13, 82, 81],⟨areaIndex (3,4,5),true,(74679/250000)⟩⟩, .support 20 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [87, 26] ⟨areaIndex (2,4,9),true,(79857/500000)⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (1,2,5),true,(80807/250000)⟩⟩, .regular ⟨.polynomial 23,[2],⟨areaIndex (2,3,5),false,(175321/250000)⟩⟩,
   .regular ⟨.polynomial 24,[16],⟨areaIndex (2,4,5),false,(864301/1000000)⟩⟩, .regular ⟨.polynomial 24,[29],⟨areaIndex (2,3,4),false,(259489/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(259489/1000000)⟩, ⟨areaIndex (2,4,5),false,(864301/1000000)⟩, ⟨areaIndex (2,3,5),false,(175321/250000)⟩,
   ⟨areaIndex (1,2,5),true,(80807/250000)⟩, ⟨areaIndex (2,4,9),true,(79857/500000)⟩, ⟨areaIndex (3,4,5),true,(74679/250000)⟩,
   ⟨areaIndex (2,4,8),true,(32757/100000)⟩, ⟨areaIndex (1,4,5),true,(107843/250000)⟩, ⟨areaIndex (1,2,3),true,(80807/250000)⟩,
   ⟨areaIndex (4,7,8),true,(14157/100000)⟩, ⟨areaIndex (1,4,7),true,(209881/1000000)⟩, ⟨areaIndex (1,2,4),true,(22813/50000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[82, 87, 16, 109, 13, 35, 12],⟨areaIndex (3,7,8),true,(113697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[82, 101, 106, 24, 16, 15, 89],⟨areaIndex (5,7,8),true,(717/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[34, 1, 96, 102, 5, 108, 17],⟨areaIndex (1,5,7),true,(6787/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[4, 90, 17, 9, 14, 6],⟨areaIndex (1,2,8),true,(290317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[5, 91, 18, 10, 22, 9],⟨areaIndex (3,4,8),true,(63907/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[36, 14, 99, 101, 16, 1],⟨areaIndex (1,2,7),true,(19843/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[37, 15, 100, 102, 36, 20],⟨areaIndex (2,5,7),true,(28131/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,9, false⟩,[38, 16, 101, 103, 11, 99],⟨areaIndex (2,7,9),true,(93283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[39, 17, 102, 104, 8, 78],⟨areaIndex (3,4,7),false,(193353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[40, 18, 103, 105, 11, 14, 97],⟨areaIndex (3,5,7),false,(159883/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[83, 97, 98, 5, 18, 21, 13],⟨areaIndex (1,2,8),true,(354633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[84, 98, 99, 6, 117, 18],⟨areaIndex (1,5,8),true,(122457/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(122457/500000)⟩, ⟨areaIndex (1,2,8),true,(354633/1000000)⟩, ⟨areaIndex (3,5,7),false,(159883/500000)⟩,
   ⟨areaIndex (3,4,7),false,(193353/1000000)⟩, ⟨areaIndex (2,7,9),true,(93283/1000000)⟩, ⟨areaIndex (2,5,7),true,(28131/125000)⟩,
   ⟨areaIndex (1,2,7),true,(19843/125000)⟩, ⟨areaIndex (3,4,8),true,(63907/500000)⟩, ⟨areaIndex (1,2,8),true,(290317/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(6787/20000)⟩, ⟨areaIndex (5,7,8),true,(717/5000)⟩, ⟨areaIndex (3,7,8),true,(113697/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[85, 99, 100, 7, 30, 13],⟨areaIndex (2,4,8),false,(424183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,7, false⟩,[86, 100, 101, 8, 4, 3],⟨areaIndex (3,7,8),false,(107217/500000)⟩⟩,
   .regular ⟨.polynomial 25,[108, 12],⟨areaIndex (2,4,5),true,(2973/4000)⟩⟩, .regular ⟨.polynomial 41,[9, 25, 111],⟨areaIndex (1,2,4),true,(3693/8000)⟩⟩,
   .regular ⟨.polynomial 28,[36, 4, 103],⟨areaIndex (1,4,5),true,(54009/125000)⟩⟩, .regular ⟨.polynomial 42,[111, 9, 103],⟨areaIndex (2,8,9),true,(279283/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[13, 106, 105],⟨areaIndex (3,4,5),true,(156907/500000)⟩⟩, .regular ⟨.polynomial 30,[99, 21, 22, 37, 4],⟨areaIndex (1,2,3),false,(673061/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[4, 114, 9, 116, 7],⟨areaIndex (1,2,7),true,(2237/12500)⟩⟩, .regular ⟨.polynomial 43,[39, 14, 122, 117, 22],⟨areaIndex (2,3,7),true,(50273/500000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 116, 118, 36, 9],⟨areaIndex (2,5,7),true,(4653/20000)⟩⟩, .regular ⟨.polynomial 44,[119, 5, 27, 117, 10],⟨areaIndex (2,7,9),true,(96247/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(96247/1000000)⟩, ⟨areaIndex (2,5,7),true,(4653/20000)⟩, ⟨areaIndex (2,3,7),true,(50273/500000)⟩,
   ⟨areaIndex (1,2,7),true,(2237/12500)⟩, ⟨areaIndex (1,2,3),false,(673061/1000000)⟩, ⟨areaIndex (3,4,5),true,(156907/500000)⟩,
   ⟨areaIndex (2,8,9),true,(279283/1000000)⟩, ⟨areaIndex (1,4,5),true,(54009/125000)⟩, ⟨areaIndex (1,2,4),true,(3693/8000)⟩,
   ⟨areaIndex (2,4,5),true,(2973/4000)⟩, ⟨areaIndex (3,7,8),false,(107217/500000)⟩, ⟨areaIndex (2,4,8),false,(424183/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 45,[125, 113, 122, 5, 24],⟨areaIndex (3,5,9),true,(4121/12500)⟩⟩, .regular ⟨.polynomial 34,[139, 31, 134, 9, 108],⟨areaIndex (1,4,8),true,(108743/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[44, 113, 32, 7, 27],⟨areaIndex (3,4,8),true,(4173/31250)⟩⟩, .regular ⟨.polynomial 36,[12, 116, 31, 8, 99],⟨areaIndex (2,3,4),true,(28993/200000)⟩⟩,
   .regular ⟨.polynomial 6,[134, 115, 11, 116, 101],⟨areaIndex (1,5,8),true,(245079/1000000)⟩⟩, .regular ⟨.polynomial 7,[130, 116, 14, 117, 102],⟨areaIndex (2,5,8),true,(318541/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[136, 126, 27, 2, 135, 15, 110],⟨areaIndex (3,5,7),true,(225137/1000000)⟩⟩, .regular ⟨.polynomial 13,[137, 127, 28, 3, 136, 16, 21],⟨areaIndex (1,2,4),true,(546273/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[128, 120, 126, 13, 38, 1, 34],⟨areaIndex (4,7,8),true,(15911/100000)⟩⟩, .regular ⟨.polynomial 46,[5, 119, 122, 127, 131, 0, 19],⟨areaIndex (2,4,9),true,(172211/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 139, 12],⟨areaIndex (1,2,3),true,(186253/500000)⟩⟩, .regular ⟨.polynomial 47,[141, 140, 25],⟨areaIndex (1,5,7),true,(75859/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(75859/200000)⟩, ⟨areaIndex (1,2,3),true,(186253/500000)⟩, ⟨areaIndex (2,4,9),true,(172211/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(15911/100000)⟩, ⟨areaIndex (1,2,4),true,(546273/1000000)⟩, ⟨areaIndex (3,5,7),true,(225137/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(318541/1000000)⟩, ⟨areaIndex (1,5,8),true,(245079/1000000)⟩, ⟨areaIndex (2,3,4),true,(28993/200000)⟩,
   ⟨areaIndex (3,4,8),true,(4173/31250)⟩, ⟨areaIndex (1,4,8),true,(108743/1000000)⟩, ⟨areaIndex (3,5,9),true,(4121/12500)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 17,[10, 7, 123],⟨areaIndex (1,4,5),true,(223411/500000)⟩⟩, .regular ⟨.polynomial 40,[133, 131, 4],⟨areaIndex (2,4,8),true,(34511/100000)⟩⟩,
   .regular ⟨.polynomial 48,[132, 14, 124],⟨areaIndex (2,8,9),true,(282247/1000000)⟩⟩, .regular ⟨.polynomial 19,[12, 127, 126],⟨areaIndex (3,4,5),true,(19971/62500)⟩⟩,
   .support 49 ⟨areaIndex (4,7,8), areaIndex (3,4,8), areaIndex (3,7,8), (1023/1000)⟩ [7, 110] ⟨areaIndex (3,7,8),true,(7923/62500)⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (1,2,5),true,(186253/500000)⟩⟩,
   .regular ⟨.polynomial 23,[2],⟨areaIndex (2,3,5),false,(42529/62500)⟩⟩, .regular ⟨.polynomial 24,[15],⟨areaIndex (2,4,5),false,(171007/200000)⟩⟩,
   .regular ⟨.polynomial 24,[29],⟨areaIndex (2,3,4),false,(1027/4000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[25, 23, 150, 24, 8, 30, 5],⟨areaIndex (4,5,7),true,(397097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[2, 0, 23, 142, 18, 147],⟨areaIndex (2,3,7),true,(105363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[3, 1, 24, 143, 145, 136, 22],⟨areaIndex (3,7,9),true,(118743/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(118743/1000000)⟩, ⟨areaIndex (2,3,7),true,(105363/1000000)⟩, ⟨areaIndex (4,5,7),true,(397097/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(1027/4000)⟩, ⟨areaIndex (2,4,5),false,(171007/200000)⟩, ⟨areaIndex (2,3,5),false,(42529/62500)⟩,
   ⟨areaIndex (1,2,5),true,(186253/500000)⟩, ⟨areaIndex (3,7,8),true,(7923/62500)⟩, ⟨areaIndex (3,4,5),true,(19971/62500)⟩,
   ⟨areaIndex (2,8,9),true,(282247/1000000)⟩, ⟨areaIndex (2,4,8),true,(34511/100000)⟩, ⟨areaIndex (1,4,5),true,(223411/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[4, 135, 18, 10, 4],⟨areaIndex (2,5,8),false,(16677/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[5, 136, 19, 11, 21, 9],⟨areaIndex (3,4,8),true,(72369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,4, false⟩,[37, 17, 144, 146, 130, 24],⟨areaIndex (1,4,7),false,(16473/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[38, 18, 145, 147, 36, 21],⟨areaIndex (2,5,7),true,(29099/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,9, false⟩,[39, 19, 146, 148, 18, 13],⟨areaIndex (2,7,9),true,(99637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[40, 20, 147, 149, 8, 123],⟨areaIndex (3,4,7),false,(94879/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[41, 21, 148, 150, 11, 14, 142],⟨areaIndex (3,5,7),false,(291641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[128, 142, 143, 5, 20, 23, 13],⟨areaIndex (1,2,8),true,(51691/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[129, 143, 144, 6, 162, 19],⟨areaIndex (1,5,8),true,(248561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[130, 144, 145, 7, 12, 14],⟨areaIndex (2,3,8),false,(419793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[131, 145, 146, 8, 30, 14],⟨areaIndex (2,4,8),false,(26069/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,7, false⟩,[132, 146, 147, 9, 5, 4],⟨areaIndex (3,7,8),false,(198739/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(198739/1000000)⟩, ⟨areaIndex (2,4,8),false,(26069/62500)⟩, ⟨areaIndex (2,3,8),false,(419793/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(248561/1000000)⟩, ⟨areaIndex (1,2,8),true,(51691/125000)⟩, ⟨areaIndex (3,5,7),false,(291641/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(94879/500000)⟩, ⟨areaIndex (2,7,9),true,(99637/1000000)⟩, ⟨areaIndex (2,5,7),true,(29099/125000)⟩,
   ⟨areaIndex (1,4,7),false,(16473/40000)⟩, ⟨areaIndex (3,4,8),true,(72369/500000)⟩, ⟨areaIndex (2,5,8),false,(16677/40000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 28,[34, 3, 147],⟨areaIndex (1,4,5),true,(7036/15625)⟩⟩, .regular ⟨.polynomial 50,[14, 155, 20],⟨areaIndex (2,3,8),true,(325131/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[24, 32, 149],⟨areaIndex (2,4,5),true,(756651/1000000)⟩⟩, .regular ⟨.polynomial 42,[157, 10, 149],⟨areaIndex (2,8,9),true,(285637/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[14, 152, 151],⟨areaIndex (3,4,5),true,(165369/500000)⟩⟩, .regular ⟨.polynomial 30,[145, 22, 23, 37, 2],⟨areaIndex (1,2,3),false,(78299/125000)⟩⟩,
   .regular ⟨.polynomial 31,[34, 160, 10, 162, 7],⟨areaIndex (1,2,7),true,(107001/500000)⟩⟩, .regular ⟨.polynomial 43,[39, 15, 168, 163, 23],⟨areaIndex (2,3,7),true,(105387/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[40, 4, 166, 30, 10],⟨areaIndex (2,4,9),true,(43773/250000)⟩⟩, .regular ⟨.polynomial 32,[6, 163, 165, 39, 10],⟨areaIndex (2,5,7),true,(239731/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[176, 22, 175, 45, 15],⟨areaIndex (1,3,9),true,(35189/100000)⟩⟩, .regular ⟨.polynomial 45,[172, 160, 169, 6, 26],⟨areaIndex (3,5,9),true,(339327/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(339327/1000000)⟩, ⟨areaIndex (1,3,9),true,(35189/100000)⟩, ⟨areaIndex (2,5,7),true,(239731/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(43773/250000)⟩, ⟨areaIndex (2,3,7),true,(105387/1000000)⟩, ⟨areaIndex (1,2,7),true,(107001/500000)⟩,
   ⟨areaIndex (1,2,3),false,(78299/125000)⟩, ⟨areaIndex (3,4,5),true,(165369/500000)⟩, ⟨areaIndex (2,8,9),true,(285637/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(756651/1000000)⟩, ⟨areaIndex (2,3,8),true,(325131/1000000)⟩, ⟨areaIndex (1,4,5),true,(7036/15625)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 34,[186, 34, 181, 40, 155],⟨areaIndex (1,4,8),true,(120887/1000000)⟩⟩, .regular ⟨.polynomial 36,[10, 162, 4, 8, 145],⟨areaIndex (2,3,4),true,(155949/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[180, 161, 13, 162, 147],⟨areaIndex (1,5,8),true,(249383/1000000)⟩⟩, .regular ⟨.polynomial 7,[176, 162, 12, 163, 148],⟨areaIndex (2,5,8),true,(64341/200000)⟩⟩,
   .regular ⟨.polynomial 53,[8, 162, 170, 28, 16],⟨areaIndex (2,7,9),true,(104881/1000000)⟩⟩, .regular ⟨.polynomial 8,[15, 164, 39, 165, 28],⟨areaIndex (3,4,8),true,(29901/200000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 42, 13, 11, 15, 183, 35],⟨areaIndex (1,4,7),true,(147177/500000)⟩⟩, .regular ⟨.polynomial 13,[185, 175, 43, 5, 184, 16, 159],⟨areaIndex (3,5,7),true,(29947/125000)⟩⟩,
   .regular ⟨.polynomial 54,[15, 3, 8, 176, 169, 10, 152],⟨areaIndex (2,3,7),true,(2691/25000)⟩⟩, .regular ⟨.polynomial 38,[177, 169, 175, 16, 43, 1, 38],⟨areaIndex (4,7,8),true,(89709/500000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 168, 171, 176, 180, 0, 22],⟨areaIndex (2,4,9),true,(100227/500000)⟩⟩, .regular ⟨.polynomial 55,[188, 32, 29],⟨areaIndex (1,3,4),false,(508583/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(508583/1000000)⟩, ⟨areaIndex (2,4,9),true,(100227/500000)⟩, ⟨areaIndex (4,7,8),true,(89709/500000)⟩,
   ⟨areaIndex (2,3,7),true,(2691/25000)⟩, ⟨areaIndex (3,5,7),true,(29947/125000)⟩, ⟨areaIndex (1,4,7),true,(147177/500000)⟩,
   ⟨areaIndex (3,4,8),true,(29901/200000)⟩, ⟨areaIndex (2,7,9),true,(104881/1000000)⟩, ⟨areaIndex (2,5,8),true,(64341/200000)⟩,
   ⟨areaIndex (1,5,8),true,(249383/1000000)⟩, ⟨areaIndex (2,3,4),true,(155949/1000000)⟩, ⟨areaIndex (1,4,8),true,(120887/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 47,[190, 189, 29],⟨areaIndex (1,5,7),true,(20371/50000)⟩⟩, .regular ⟨.polynomial 17,[12, 10, 172],⟨areaIndex (1,4,5),true,(46327/100000)⟩⟩,
   .regular ⟨.polynomial 18,[48, 10, 173],⟨areaIndex (2,4,5),true,(151963/200000)⟩⟩, .regular ⟨.polynomial 40,[183, 181, 5],⟨areaIndex (2,4,8),true,(182709/500000)⟩⟩,
   .regular ⟨.polynomial 48,[182, 11, 174],⟨areaIndex (2,8,9),true,(290881/1000000)⟩⟩, .regular ⟨.polynomial 19,[11, 177, 176],⟨areaIndex (3,4,5),true,(67101/200000)⟩⟩,
   .support 49 ⟨areaIndex (4,7,8), areaIndex (3,4,8), areaIndex (3,7,8), (1023/1000)⟩ [8, 160] ⟨areaIndex (3,7,8),true,(35737/250000)⟩, .regular ⟨.polynomial 23,[1],⟨areaIndex (2,3,5),false,(132899/200000)⟩⟩,
   .regular ⟨.polynomial 24,[18],⟨areaIndex (2,4,5),false,(844051/1000000)⟩⟩, .regular ⟨.polynomial 24,[6],⟨areaIndex (2,3,4),false,(48037/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[28, 13, 199, 27, 8, 7, 4],⟨areaIndex (4,5,7),true,(420457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[175, 191, 16, 28, 24, 193, 184],⟨areaIndex (3,7,9),true,(124031/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(124031/1000000)⟩, ⟨areaIndex (4,5,7),true,(420457/1000000)⟩, ⟨areaIndex (2,3,4),false,(48037/200000)⟩,
   ⟨areaIndex (2,4,5),false,(844051/1000000)⟩, ⟨areaIndex (2,3,5),false,(132899/200000)⟩, ⟨areaIndex (3,7,8),true,(35737/250000)⟩,
   ⟨areaIndex (3,4,5),true,(67101/200000)⟩, ⟨areaIndex (2,8,9),true,(290881/1000000)⟩, ⟨areaIndex (2,4,8),true,(182709/500000)⟩,
   ⟨areaIndex (2,4,5),true,(151963/200000)⟩, ⟨areaIndex (1,4,5),true,(46327/100000)⟩, ⟨areaIndex (1,5,7),true,(20371/50000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[38, 5, 190, 15, 2, 166],⟨areaIndex (3,4,7),false,(178707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[4, 2, 27, 193, 23, 198],⟨areaIndex (2,3,7),true,(11107/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[5, 185, 22, 10, 5],⟨areaIndex (2,5,8),false,(385633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[6, 186, 23, 11, 25, 9],⟨areaIndex (3,4,8),true,(81217/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,4, false⟩,[41, 18, 194, 196, 180, 27],⟨areaIndex (1,4,7),false,(201469/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,9, false⟩,[42, 19, 195, 197, 18, 12],⟨areaIndex (2,7,9),true,(2191/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[43, 20, 196, 198, 10, 12, 190],⟨areaIndex (3,5,7),false,(136317/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[176, 190, 191, 3, 9, 11],⟨areaIndex (2,3,8),false,(203727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[177, 191, 192, 4, 30, 11],⟨areaIndex (2,4,8),false,(408713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[178, 192, 193, 5, 206, 18],⟨areaIndex (2,5,8),true,(80613/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,7, false⟩,[179, 193, 194, 6, 9, 3],⟨areaIndex (3,7,8),false,(93049/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,7, false⟩,[180, 194, 195, 7, 27, 12],⟨areaIndex (5,7,8),true,(77909/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(77909/500000)⟩, ⟨areaIndex (3,7,8),false,(93049/500000)⟩, ⟨areaIndex (2,5,8),true,(80613/250000)⟩,
   ⟨areaIndex (2,4,8),false,(408713/1000000)⟩, ⟨areaIndex (2,3,8),false,(203727/500000)⟩, ⟨areaIndex (3,5,7),false,(136317/500000)⟩,
   ⟨areaIndex (2,7,9),true,(2191/20000)⟩, ⟨areaIndex (1,4,7),false,(201469/500000)⟩, ⟨areaIndex (3,4,8),true,(81217/500000)⟩,
   ⟨areaIndex (2,5,8),false,(385633/1000000)⟩, ⟨areaIndex (2,3,7),true,(11107/100000)⟩, ⟨areaIndex (3,4,7),false,(178707/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 50,[10, 202, 17],⟨areaIndex (2,3,8),true,(173509/500000)⟩⟩, .regular ⟨.polynomial 0,[21, 3, 196],⟨areaIndex (2,4,5),true,(78087/100000)⟩⟩,
   .regular ⟨.polynomial 42,[204, 8, 196],⟨areaIndex (2,8,9),true,(5911/20000)⟩⟩, .regular ⟨.polynomial 1,[11, 199, 198],⟨areaIndex (3,4,5),true,(174217/500000)⟩⟩,
   .regular ⟨.polynomial 56,[199, 30, 4],⟨areaIndex (4,5,7),true,(107059/250000)⟩⟩, .regular ⟨.polynomial 57,[39, 207, 4, 209, 8],⟨areaIndex (2,3,7),true,(57223/500000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 208, 210, 8, 9],⟨areaIndex (2,5,7),true,(251053/1000000)⟩⟩, .regular ⟨.polynomial 33,[31, 12, 220, 3, 221],⟨areaIndex (3,4,7),false,(175317/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[4, 20, 205, 36, 0],⟨areaIndex (3,5,9),true,(46699/125000)⟩⟩, .regular ⟨.polynomial 36,[7, 206, 34, 5, 189],⟨areaIndex (2,3,4),true,(86599/500000)⟩⟩,
   .regular ⟨.polynomial 7,[219, 205, 8, 206, 191],⟨areaIndex (2,5,8),true,(163711/500000)⟩⟩, .regular ⟨.polynomial 59,[224, 4, 34, 5, 16],⟨areaIndex (1,2,7),true,(32083/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(32083/125000)⟩, ⟨areaIndex (2,5,8),true,(163711/500000)⟩, ⟨areaIndex (2,3,4),true,(86599/500000)⟩,
   ⟨areaIndex (3,5,9),true,(46699/125000)⟩, ⟨areaIndex (3,4,7),false,(175317/1000000)⟩, ⟨areaIndex (2,5,7),true,(251053/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(57223/500000)⟩, ⟨areaIndex (4,5,7),true,(107059/250000)⟩, ⟨areaIndex (3,4,5),true,(174217/500000)⟩,
   ⟨areaIndex (2,8,9),true,(5911/20000)⟩, ⟨areaIndex (2,4,5),true,(78087/100000)⟩, ⟨areaIndex (2,3,8),true,(173509/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 60,[19, 17, 225, 7, 35],⟨areaIndex (3,4,7),false,(42971/250000)⟩⟩, .regular ⟨.polynomial 53,[7, 207, 215, 25, 14],⟨areaIndex (2,7,9),true,(4767/40000)⟩⟩,
   .regular ⟨.polynomial 8,[13, 209, 34, 210, 23],⟨areaIndex (3,4,8),true,(42953/250000)⟩⟩, .regular ⟨.polynomial 11,[5, 38, 11, 3, 13, 228, 31],⟨areaIndex (1,4,7),true,(350063/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[230, 220, 39, 6, 229, 14, 204],⟨areaIndex (3,5,7),true,(257189/1000000)⟩⟩, .regular ⟨.polynomial 13,[22, 205, 231, 221, 230, 15, 40],⟨areaIndex (2,3,4),false,(20261/100000)⟩⟩,
   .regular ⟨.polynomial 61,[14, 15, 9, 38, 215, 7, 22],⟨areaIndex (4,5,9),true,(662521/1000000)⟩⟩, .regular ⟨.polynomial 38,[223, 215, 221, 15, 39, 2, 35],⟨areaIndex (4,7,8),true,(101607/500000)⟩⟩,
   .regular ⟨.polynomial 62,[224, 11, 6, 16, 45, 3, 36],⟨areaIndex (4,7,9),true,(192361/1000000)⟩⟩, .regular ⟨.polynomial 63,[26, 207, 44, 218, 234, 2, 235],⟨areaIndex (4,7,9),false,(21297/100000)⟩⟩,
   .regular ⟨.polynomial 63,[236, 1, 45, 219, 235, 3, 27],⟨areaIndex (1,4,9),true,(79259/100000)⟩⟩, .regular ⟨.polynomial 46,[13, 217, 220, 225, 229, 3, 24],⟨areaIndex (2,4,9),true,(117291/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(117291/500000)⟩, ⟨areaIndex (1,4,9),true,(79259/100000)⟩, ⟨areaIndex (4,7,9),false,(21297/100000)⟩,
   ⟨areaIndex (4,7,9),true,(192361/1000000)⟩, ⟨areaIndex (4,7,8),true,(101607/500000)⟩, ⟨areaIndex (4,5,9),true,(662521/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(20261/100000)⟩, ⟨areaIndex (3,5,7),true,(257189/1000000)⟩, ⟨areaIndex (1,4,7),true,(350063/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(42953/250000)⟩, ⟨areaIndex (2,7,9),true,(4767/40000)⟩, ⟨areaIndex (3,4,7),false,(42971/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 64,[28, 2, 14, 218, 9, 10, 44],⟨areaIndex (3,7,9),false,(137357/1000000)⟩⟩, .regular ⟨.polynomial 55,[238, 32, 12],⟨areaIndex (1,3,4),false,(240911/500000)⟩⟩,
   .regular ⟨.polynomial 65,[0, 3, 223],⟨areaIndex (1,3,9),true,(50471/125000)⟩⟩, .regular ⟨.polynomial 66,[9, 3, 224],⟨areaIndex (2,3,9),true,(31243/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[216, 232, 12, 16, 1, 0, 225],⟨areaIndex (3,7,9),true,(72337/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(72337/500000)⟩, ⟨areaIndex (2,3,9),true,(31243/250000)⟩, ⟨areaIndex (1,3,9),true,(50471/125000)⟩,
   ⟨areaIndex (1,3,4),false,(240911/500000)⟩, ⟨areaIndex (3,7,9),false,(137357/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 4)
    (index := areaIndex (3,7,9)) (low := (72337/500000))
    (high := (137357/1000000)) hb18
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmpmStage0
