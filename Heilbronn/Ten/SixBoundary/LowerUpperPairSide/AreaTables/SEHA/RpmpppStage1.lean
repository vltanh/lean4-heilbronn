module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rpmppp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmpppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((125053/1000000),(153/500)), ((137617/1000000),(288579/500000)), ((347/500),(881061/1000000)), ((559077/1000000),(907/1000)), ((347/500),(881061/1000000)), ((819053/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((376249/1000000),(719111/1000000)), ((190677/500000),(77307/100000)), ((35637/250000),(507781/1000000)), ((232961/500000),(826101/1000000)), ((419369/500000),(1)), ((12509/100000),(543587/1000000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) true, Bracket.fact (2,4,7) true, Bracket.fact (1,4,7) true,
   Bracket.fact (1,3,7) true, Bracket.fact (0,3,8) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true,
   Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(341624689/500000000)⟩, ⟨areaIndex (2,5,7),false,(28081079/50000000)⟩, ⟨areaIndex (2,4,5),false,(881061/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(467729/500000)⟩, ⟨areaIndex (1,4,8),false,(685664572203/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(881061/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(371750734521/500000000000)⟩, ⟨areaIndex (0,4,5),false,(770881678767/1000000000000)⟩, ⟨areaIndex (0,3,8),false,(19974335839/31250000000)⟩,
   ⟨areaIndex (0,3,5),false,(874947/1000000)⟩, ⟨areaIndex (0,2,9),false,(515328639807/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881061/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(335076159/500000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118939/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(147201979/1000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(58421/500000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(178029391/500000000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,2,5),true,(178029391/500000000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(53283207/125000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (341624689/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (28081079/50000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (467729/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,8) true false
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (685664572203/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (371750734521/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (770881678767/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (19974335839/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (874947/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (515328639807/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (335076159/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118939/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (147201979/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (58421/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,5) true true
      [((-1),[4, 5]), ((1),[0, 4])] (178029391/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (178029391/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (347/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (53283207/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 4 2 5 7 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 4 2 3 5 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 4 3 5 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 5 0 1 4 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 5 1 3 4 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 7 8 2 3 4 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,1,4,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,3,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (2,5,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation18 : Relation := .fan (0,1,4) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (2,4,5) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (3,8,9) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,5,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (2,3,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,4,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def terms27 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (2,3,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨7,1,3,5,8⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (2,4,5,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (1,5,7) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (0,4,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,3,8) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[47, 24, 42, 34, 11],⟨areaIndex (1,2,5),true,(120473/1000000)⟩⟩, .regular ⟨.polynomial 1,[48, 24, 44, 34, 11],⟨areaIndex (1,2,4),true,(142027/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 27, 35, 28, 2],⟨areaIndex (1,2,3),true,(110861/1000000)⟩⟩, .regular ⟨.polynomial 3,[44, 19, 43, 20, 11],⟨areaIndex (3,5,7),true,(114507/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[47, 34, 41, 2, 16],⟨areaIndex (2,4,7),true,(116019/1000000)⟩⟩, .regular ⟨.polynomial 5,[43, 35, 42, 36, 17],⟨areaIndex (4,5,7),true,(145721/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[32, 20, 27, 2, 7],⟨areaIndex (3,5,8),true,(66941/500000)⟩⟩, .regular ⟨.polynomial 7,[31, 21, 28, 1, 8],⟨areaIndex (4,5,8),true,(139051/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[30, 44, 22, 51, 29, 45, 15],⟨areaIndex (2,7,8),true,(128603/1000000)⟩⟩, .regular ⟨.polynomial 9,[35, 39, 5, 7, 31, 41, 14],⟨areaIndex (2,3,7),true,(69163/500000)⟩⟩,
   .regular ⟨.polynomial 10,[24, 42, 26, 41, 3, 40, 14],⟨areaIndex (3,5,7),true,(26451/200000)⟩⟩, .regular ⟨.polynomial 11,[57, 33, 41, 53, 48, 10, 13],⟨areaIndex (0,1,7),true,(138649/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(138649/1000000)⟩, ⟨areaIndex (3,5,7),true,(26451/200000)⟩, ⟨areaIndex (2,3,7),true,(69163/500000)⟩,
   ⟨areaIndex (2,7,8),true,(128603/1000000)⟩, ⟨areaIndex (4,5,8),true,(139051/1000000)⟩, ⟨areaIndex (3,5,8),true,(66941/500000)⟩,
   ⟨areaIndex (4,5,7),true,(145721/1000000)⟩, ⟨areaIndex (2,4,7),true,(116019/1000000)⟩, ⟨areaIndex (3,5,7),true,(114507/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(110861/1000000)⟩, ⟨areaIndex (1,2,4),true,(142027/1000000)⟩, ⟨areaIndex (1,2,5),true,(120473/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[44, 34, 31, 11, 42, 38, 14],⟨areaIndex (1,3,7),true,(16573/125000)⟩⟩, .regular ⟨.polynomial 13,[40, 27, 33, 4, 37, 29, 16],⟨areaIndex (4,7,8),true,(23401/250000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 51, 44],⟨areaIndex (0,1,4),true,(324649/1000000)⟩⟩, .regular ⟨.polynomial 15,[5, 6, 31],⟨areaIndex (2,3,8),true,(359929/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[37, 7, 30],⟨areaIndex (2,5,7),true,(314603/1000000)⟩⟩, .regular ⟨.polynomial 17,[37],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 17,[44],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[25, 35, 47, 6, 50, 39, 11],⟨areaIndex (4,5,7),true,(176387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[25, 0, 49, 50, 17, 47, 46],⟨areaIndex (2,3,7),true,(174971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[3, 14, 42, 5, 65, 30],⟨areaIndex (0,3,8),false,(296581/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[4, 15, 43, 6, 4],⟨areaIndex (2,3,8),false,(340059/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[5, 16, 44, 7, 50, 25],⟨areaIndex (2,4,8),false,(648473/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(648473/1000000)⟩, ⟨areaIndex (2,3,8),false,(340059/500000)⟩, ⟨areaIndex (0,3,8),false,(296581/500000)⟩,
   ⟨areaIndex (2,3,7),true,(174971/1000000)⟩, ⟨areaIndex (4,5,7),true,(176387/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,5,7),true,(314603/1000000)⟩, ⟨areaIndex (2,3,8),true,(359929/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(324649/1000000)⟩, ⟨areaIndex (4,7,8),true,(23401/250000)⟩, ⟨areaIndex (1,3,7),true,(16573/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,3, true⟩,[1, 40, 15, 3, 68, 2],⟨areaIndex (0,3,7),false,(85401/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[2, 41, 16, 4, 49, 45, 17],⟨areaIndex (4,5,7),true,(46757/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[28, 0, 9, 21, 73, 11, 71],⟨areaIndex (0,1,7),true,(35143/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,4, true⟩,[29, 1, 10, 22, 25, 32],⟨areaIndex (1,4,7),false,(174641/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[4, 14, 19, 23, 53, 46, 43],⟨areaIndex (3,7,9),true,(126277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,3, true⟩,[30, 43, 20, 50, 73, 38, 4],⟨areaIndex (0,3,8),false,(14279/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,4, true⟩,[31, 44, 21, 51, 28, 35, 2],⟨areaIndex (1,4,8),false,(155897/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[32, 45, 22, 52, 57, 20],⟨areaIndex (3,5,8),true,(136821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[33, 46, 23, 53, 56, 6],⟨areaIndex (4,5,8),true,(145891/1000000)⟩⟩, .regular ⟨.polynomial 18,[6, 70, 63],⟨areaIndex (0,1,4),true,(72343/200000)⟩⟩,
   .regular ⟨.polynomial 19,[36, 55, 1],⟨areaIndex (2,4,8),false,(64217/100000)⟩⟩, .regular ⟨.polynomial 20,[51, 6, 48],⟨areaIndex (3,8,9),true,(312277/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(312277/1000000)⟩, ⟨areaIndex (2,4,8),false,(64217/100000)⟩, ⟨areaIndex (0,1,4),true,(72343/200000)⟩,
   ⟨areaIndex (4,5,8),true,(145891/1000000)⟩, ⟨areaIndex (3,5,8),true,(136821/1000000)⟩, ⟨areaIndex (1,4,8),false,(155897/250000)⟩,
   ⟨areaIndex (0,3,8),false,(14279/25000)⟩, ⟨areaIndex (3,7,9),true,(126277/1000000)⟩, ⟨areaIndex (1,4,7),false,(174641/500000)⟩,
   ⟨areaIndex (0,1,7),true,(35143/200000)⟩, ⟨areaIndex (4,5,7),true,(46757/250000)⟩, ⟨areaIndex (0,3,7),false,(85401/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 0,[83, 60, 78, 34, 47],⟨areaIndex (1,2,5),true,(130651/1000000)⟩⟩, .regular ⟨.polynomial 2,[0, 62, 70, 63, 37],⟨areaIndex (1,2,3),true,(56123/500000)⟩⟩,
   .regular ⟨.polynomial 3,[79, 54, 78, 6, 8],⟨areaIndex (3,5,7),true,(135279/1000000)⟩⟩, .regular ⟨.polynomial 21,[81, 7, 80, 60, 21],⟨areaIndex (0,5,8),true,(124871/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 7, 71, 61, 42],⟨areaIndex (1,5,8),true,(11861/125000)⟩⟩, .regular ⟨.polynomial 6,[67, 55, 62, 2, 42],⟨areaIndex (3,5,8),true,(137321/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[25, 78, 56, 85, 63, 79, 49],⟨areaIndex (2,7,8),true,(66449/500000)⟩⟩, .regular ⟨.polynomial 10,[57, 75, 59, 74, 1, 73, 12],⟨areaIndex (3,5,7),true,(145933/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[10, 27, 74, 86, 81, 7, 46],⟨areaIndex (0,1,7),true,(180533/1000000)⟩⟩, .regular ⟨.polynomial 12,[77, 28, 64, 8, 75, 71, 47],⟨areaIndex (1,3,7),true,(139607/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[73, 60, 66, 3, 70, 62, 28],⟨areaIndex (4,7,8),true,(48491/500000)⟩⟩, .regular ⟨.polynomial 14,[2, 84, 77],⟨areaIndex (0,1,4),true,(366533/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(366533/1000000)⟩, ⟨areaIndex (4,7,8),true,(48491/500000)⟩, ⟨areaIndex (1,3,7),true,(139607/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(180533/1000000)⟩, ⟨areaIndex (3,5,7),true,(145933/1000000)⟩, ⟨areaIndex (2,7,8),true,(66449/500000)⟩,
   ⟨areaIndex (3,5,8),true,(137321/1000000)⟩, ⟨areaIndex (1,5,8),true,(11861/125000)⟩, ⟨areaIndex (0,5,8),true,(124871/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(135279/1000000)⟩, ⟨areaIndex (1,2,3),true,(56123/500000)⟩, ⟨areaIndex (1,2,5),true,(130651/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 23,[84, 8, 15],⟨areaIndex (0,4,5),true,(181881/500000)⟩⟩, .regular ⟨.polynomial 24,[8, 77, 63],⟨areaIndex (1,5,7),true,(35111/125000)⟩⟩,
   .regular ⟨.polynomial 25,[32, 71, 8],⟨areaIndex (2,3,8),false,(676679/1000000)⟩⟩, .regular ⟨.polynomial 26,[46, 8, 4],⟨areaIndex (2,4,8),true,(345899/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[73, 9, 66],⟨areaIndex (2,5,7),true,(159449/500000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (0,2,5),true,(181881/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[59, 28, 4, 84, 16, 81, 80],⟨areaIndex (2,3,7),true,(87893/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[37, 11, 2, 0, 37],⟨areaIndex (3,5,7),false,(103079/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[5, 72, 13, 1, 80, 76, 23],⟨areaIndex (4,5,7),true,(94669/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[59, 0, 4, 52, 104, 9, 102],⟨areaIndex (0,1,7),true,(48001/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[60, 25, 79, 6, 56, 63],⟨areaIndex (1,4,8),false,(618653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[24, 12, 16, 54, 84, 77, 23],⟨areaIndex (3,7,9),true,(16577/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(16577/125000)⟩, ⟨areaIndex (1,4,8),false,(618653/1000000)⟩, ⟨areaIndex (0,1,7),true,(48001/250000)⟩,
   ⟨areaIndex (4,5,7),true,(94669/500000)⟩, ⟨areaIndex (3,5,7),false,(103079/250000)⟩, ⟨areaIndex (2,3,7),true,(87893/500000)⟩,
   ⟨areaIndex (0,2,5),true,(181881/500000)⟩, ⟨areaIndex (2,5,7),true,(159449/500000)⟩, ⟨areaIndex (2,4,8),true,(345899/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(676679/1000000)⟩, ⟨areaIndex (1,5,7),true,(35111/125000)⟩, ⟨areaIndex (0,4,5),true,(181881/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[61, 74, 17, 81, 86, 16],⟨areaIndex (3,5,8),true,(69543/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[62, 75, 18, 82, 85, 4],⟨areaIndex (4,5,8),true,(146273/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 76],⟨areaIndex (1,4,5),true,(10888/15625)⟩⟩, .regular ⟨.polynomial 29,[16, 77],⟨areaIndex (2,4,5),true,(10888/15625)⟩⟩,
   .regular ⟨.polynomial 18,[6, 101, 94],⟨areaIndex (0,1,4),true,(94501/250000)⟩⟩, .regular ⟨.polynomial 30,[47, 86, 4],⟨areaIndex (2,3,8),false,(337457/500000)⟩⟩,
   .regular ⟨.polynomial 20,[82, 6, 79],⟨areaIndex (3,8,9),true,(39827/125000)⟩⟩, .regular ⟨.polynomial 0,[114, 3, 13, 65, 78],⟨areaIndex (1,2,5),true,(4131/31250)⟩⟩,
   .regular ⟨.polynomial 2,[0, 93, 101, 94, 68],⟨areaIndex (1,2,3),true,(14057/125000)⟩⟩, .regular ⟨.polynomial 21,[15, 8, 110, 90, 51],⟨areaIndex (0,5,8),true,(126941/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 8, 7, 91, 72],⟨areaIndex (1,5,8),true,(191/2000)⟩⟩, .regular ⟨.polynomial 7,[7, 85, 92, 14, 72],⟨areaIndex (4,5,8),true,(73371/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(73371/500000)⟩, ⟨areaIndex (1,5,8),true,(191/2000)⟩, ⟨areaIndex (0,5,8),true,(126941/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(14057/125000)⟩, ⟨areaIndex (1,2,5),true,(4131/31250)⟩, ⟨areaIndex (3,8,9),true,(39827/125000)⟩,
   ⟨areaIndex (2,3,8),false,(337457/500000)⟩, ⟨areaIndex (0,1,4),true,(94501/250000)⟩, ⟨areaIndex (2,4,5),true,(10888/15625)⟩,
   ⟨areaIndex (1,4,5),true,(10888/15625)⟩, ⟨areaIndex (4,5,8),true,(146273/1000000)⟩, ⟨areaIndex (3,5,8),true,(69543/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 31,[26, 86, 22, 88, 16],⟨areaIndex (1,7,8),true,(23711/250000)⟩⟩, .regular ⟨.polynomial 8,[20, 109, 87, 116, 94, 110, 80],⟨areaIndex (2,7,8),true,(16677/125000)⟩⟩,
   .regular ⟨.polynomial 10,[88, 106, 90, 11, 13, 104, 15],⟨areaIndex (3,5,7),true,(147789/1000000)⟩⟩, .regular ⟨.polynomial 12,[107, 22, 94, 7, 105, 101, 77],⟨areaIndex (1,3,7),true,(140487/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[103, 90, 96, 2, 12, 92, 58],⟨areaIndex (4,7,8),true,(3893/40000)⟩⟩, .regular ⟨.polynomial 23,[113, 7, 5],⟨areaIndex (0,4,5),true,(366683/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 5, 92],⟨areaIndex (1,5,7),true,(17709/62500)⟩⟩, .regular ⟨.polynomial 32,[81, 100, 7],⟨areaIndex (2,4,8),false,(641319/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[75, 6, 3],⟨areaIndex (2,4,8),true,(8669/25000)⟩⟩, .regular ⟨.polynomial 16,[102, 7, 95],⟨areaIndex (2,5,7),true,(39927/125000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (0,2,5),true,(366683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[88, 26, 4, 113, 14, 110, 109],⟨areaIndex (2,3,7),true,(7037/40000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(7037/40000)⟩, ⟨areaIndex (0,2,5),true,(366683/1000000)⟩, ⟨areaIndex (2,5,7),true,(39927/125000)⟩,
   ⟨areaIndex (2,4,8),true,(8669/25000)⟩, ⟨areaIndex (2,4,8),false,(641319/1000000)⟩, ⟨areaIndex (1,5,7),true,(17709/62500)⟩,
   ⟨areaIndex (0,4,5),true,(366683/1000000)⟩, ⟨areaIndex (4,7,8),true,(3893/40000)⟩, ⟨areaIndex (1,3,7),true,(140487/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(147789/1000000)⟩, ⟨areaIndex (2,7,8),true,(16677/125000)⟩, ⟨areaIndex (1,7,8),true,(23711/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[66, 9, 2, 0, 66],⟨areaIndex (3,5,7),false,(411659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[19, 101, 11, 1, 21, 105, 13],⟨areaIndex (4,5,7),true,(190213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[88, 0, 4, 81, 133, 21, 131],⟨areaIndex (0,1,7),true,(49081/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[89, 15, 108, 6, 85, 92],⟨areaIndex (1,4,8),false,(123533/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[90, 16, 109, 7, 20, 25],⟨areaIndex (1,5,8),true,(9557/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[9, 12, 15, 84, 114, 107, 22],⟨areaIndex (3,7,9),true,(26763/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[91, 104, 16, 111, 116, 15],⟨areaIndex (3,5,8),true,(139393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[92, 105, 17, 112, 27, 5],⟨areaIndex (4,5,8),true,(146887/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 106],⟨areaIndex (1,4,5),true,(27887/40000)⟩⟩, .regular ⟨.polynomial 29,[16, 107],⟨areaIndex (2,4,5),true,(27887/40000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 131, 124],⟨areaIndex (0,1,4),true,(95581/250000)⟩⟩, .regular ⟨.polynomial 33,[6, 22, 109],⟨areaIndex (1,5,7),true,(141707/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(141707/500000)⟩, ⟨areaIndex (0,1,4),true,(95581/250000)⟩, ⟨areaIndex (2,4,5),true,(27887/40000)⟩,
   ⟨areaIndex (1,4,5),true,(27887/40000)⟩, ⟨areaIndex (4,5,8),true,(146887/1000000)⟩, ⟨areaIndex (3,5,8),true,(139393/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(26763/200000)⟩, ⟨areaIndex (1,5,8),true,(9557/100000)⟩, ⟨areaIndex (1,4,8),false,(123533/200000)⟩,
   ⟨areaIndex (0,1,7),true,(49081/250000)⟩, ⟨areaIndex (4,5,7),true,(190213/1000000)⟩, ⟨areaIndex (3,5,7),false,(411659/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 30,[78, 117, 5],⟨areaIndex (2,3,8),false,(674607/1000000)⟩⟩, .regular ⟨.polynomial 20,[113, 7, 110],⟨areaIndex (3,8,9),true,(63963/200000)⟩⟩,
   .regular ⟨.polynomial 0,[145, 4, 15, 96, 109],⟨areaIndex (1,2,5),true,(132699/1000000)⟩⟩, .regular ⟨.polynomial 2,[0, 124, 132, 125, 99],⟨areaIndex (1,2,3),true,(4501/40000)⟩⟩,
   .regular ⟨.polynomial 21,[17, 9, 141, 121, 82],⟨areaIndex (0,5,8),true,(127513/1000000)⟩⟩, .regular ⟨.polynomial 22,[2, 9, 8, 122, 103],⟨areaIndex (1,5,8),true,(95713/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[8, 116, 123, 16, 103],⟨areaIndex (4,5,8),true,(2296/15625)⟩⟩, .regular ⟨.polynomial 31,[27, 117, 7, 119, 18],⟨areaIndex (1,7,8),true,(19153/200000)⟩⟩,
   .regular ⟨.polynomial 8,[22, 140, 118, 147, 125, 141, 111],⟨areaIndex (2,7,8),true,(133479/1000000)⟩⟩, .regular ⟨.polynomial 10,[119, 137, 121, 12, 14, 135, 17],⟨areaIndex (3,5,7),true,(148123/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[138, 24, 125, 7, 136, 132, 108],⟨areaIndex (1,3,7),true,(140627/1000000)⟩⟩, .regular ⟨.polynomial 13,[134, 121, 127, 2, 13, 123, 89],⟨areaIndex (4,7,8),true,(97367/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(97367/1000000)⟩, ⟨areaIndex (1,3,7),true,(140627/1000000)⟩, ⟨areaIndex (3,5,7),true,(148123/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(133479/1000000)⟩, ⟨areaIndex (1,7,8),true,(19153/200000)⟩, ⟨areaIndex (4,5,8),true,(2296/15625)⟩,
   ⟨areaIndex (1,5,8),true,(95713/1000000)⟩, ⟨areaIndex (0,5,8),true,(127513/1000000)⟩, ⟨areaIndex (1,2,3),true,(4501/40000)⟩,
   ⟨areaIndex (1,2,5),true,(132699/1000000)⟩, ⟨areaIndex (3,8,9),true,(63963/200000)⟩, ⟨areaIndex (2,3,8),false,(674607/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 23,[144, 7, 5],⟨areaIndex (0,4,5),true,(367457/1000000)⟩⟩, .regular ⟨.polynomial 24,[7, 5, 123],⟨areaIndex (1,5,7),true,(142239/500000)⟩⟩,
   .regular ⟨.polynomial 32,[112, 131, 7],⟨areaIndex (2,4,8),false,(641117/1000000)⟩⟩, .regular ⟨.polynomial 26,[106, 6, 3],⟨areaIndex (2,4,8),true,(69373/200000)⟩⟩,
   .regular ⟨.polynomial 16,[133, 7, 126],⟨areaIndex (2,5,7),true,(319479/1000000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (0,2,5),true,(367457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[119, 28, 4, 144, 14, 141, 140],⟨areaIndex (2,3,7),true,(175973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[97, 9, 2, 0, 97],⟨areaIndex (3,5,7),false,(102887/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[19, 132, 11, 1, 22, 136, 13],⟨areaIndex (4,5,7),true,(190361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[119, 0, 4, 112, 164, 22, 162],⟨areaIndex (0,1,7),true,(19791/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[120, 15, 139, 6, 116, 123],⟨areaIndex (1,4,8),false,(61743/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[121, 16, 140, 7, 20, 26],⟨areaIndex (1,5,8),true,(95721/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(95721/1000000)⟩, ⟨areaIndex (1,4,8),false,(61743/100000)⟩, ⟨areaIndex (0,1,7),true,(19791/100000)⟩,
   ⟨areaIndex (4,5,7),true,(190361/1000000)⟩, ⟨areaIndex (3,5,7),false,(102887/250000)⟩, ⟨areaIndex (2,3,7),true,(175973/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(367457/1000000)⟩, ⟨areaIndex (2,5,7),true,(319479/1000000)⟩, ⟨areaIndex (2,4,8),true,(69373/200000)⟩,
   ⟨areaIndex (2,4,8),false,(641117/1000000)⟩, ⟨areaIndex (1,5,7),true,(142239/500000)⟩, ⟨areaIndex (0,4,5),true,(367457/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[9, 12, 15, 115, 145, 138, 22],⟨areaIndex (3,7,9),true,(26809/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[122, 135, 16, 142, 147, 15],⟨areaIndex (3,5,8),true,(17431/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[123, 136, 17, 143, 28, 5],⟨areaIndex (4,5,8),true,(18371/125000)⟩⟩, .regular ⟨.polynomial 28,[15, 137],⟨areaIndex (1,4,5),true,(697217/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[16, 138],⟨areaIndex (2,4,5),true,(697217/1000000)⟩⟩, .regular ⟨.polynomial 18,[7, 162, 155],⟨areaIndex (0,1,4),true,(38391/100000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 22, 140],⟨areaIndex (1,5,7),true,(142243/500000)⟩⟩, .regular ⟨.polynomial 30,[109, 148, 5],⟨areaIndex (2,3,8),false,(84319/125000)⟩⟩,
   .regular ⟨.polynomial 20,[144, 7, 141],⟨areaIndex (3,8,9),true,(64009/200000)⟩⟩, .regular ⟨.polynomial 0,[176, 4, 15, 127, 140],⟨areaIndex (1,2,5),true,(33207/250000)⟩⟩,
   .regular ⟨.polynomial 2,[0, 155, 163, 156, 130],⟨areaIndex (1,2,3),true,(112543/1000000)⟩⟩, .regular ⟨.polynomial 21,[17, 9, 172, 152, 113],⟨areaIndex (0,5,8),true,(25531/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(25531/200000)⟩, ⟨areaIndex (1,2,3),true,(112543/1000000)⟩, ⟨areaIndex (1,2,5),true,(33207/250000)⟩,
   ⟨areaIndex (3,8,9),true,(64009/200000)⟩, ⟨areaIndex (2,3,8),false,(84319/125000)⟩, ⟨areaIndex (1,5,7),true,(142243/500000)⟩,
   ⟨areaIndex (0,1,4),true,(38391/100000)⟩, ⟨areaIndex (2,4,5),true,(697217/1000000)⟩, ⟨areaIndex (1,4,5),true,(697217/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(18371/125000)⟩, ⟨areaIndex (3,5,8),true,(17431/125000)⟩, ⟨areaIndex (3,7,9),true,(26809/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 22,[2, 9, 8, 153, 134],⟨areaIndex (1,5,8),true,(95751/1000000)⟩⟩, .regular ⟨.polynomial 7,[8, 147, 154, 16, 134],⟨areaIndex (4,5,8),true,(5879/40000)⟩⟩,
   .regular ⟨.polynomial 31,[27, 148, 7, 150, 18],⟨areaIndex (1,7,8),true,(19213/200000)⟩⟩, .regular ⟨.polynomial 8,[22, 171, 149, 178, 156, 172, 142],⟨areaIndex (2,7,8),true,(66743/500000)⟩⟩,
   .regular ⟨.polynomial 10,[150, 168, 152, 12, 14, 166, 17],⟨areaIndex (3,5,7),true,(74097/500000)⟩⟩, .regular ⟨.polynomial 12,[169, 24, 156, 7, 167, 163, 139],⟨areaIndex (1,3,7),true,(140651/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[165, 152, 158, 2, 13, 154, 120],⟨areaIndex (4,7,8),true,(24343/250000)⟩⟩, .regular ⟨.polynomial 23,[175, 7, 5],⟨areaIndex (0,4,5),true,(36763/100000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 5, 154],⟨areaIndex (1,5,7),true,(17801/62500)⟩⟩, .regular ⟨.polynomial 32,[143, 162, 7],⟨areaIndex (2,4,8),false,(320543/500000)⟩⟩,
   .regular ⟨.polynomial 26,[137, 6, 3],⟨areaIndex (2,4,8),true,(346877/1000000)⟩⟩, .regular ⟨.polynomial 16,[164, 7, 157],⟨areaIndex (2,5,7),true,(159743/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(159743/500000)⟩, ⟨areaIndex (2,4,8),true,(346877/1000000)⟩, ⟨areaIndex (2,4,8),false,(320543/500000)⟩,
   ⟨areaIndex (1,5,7),true,(17801/62500)⟩, ⟨areaIndex (0,4,5),true,(36763/100000)⟩, ⟨areaIndex (4,7,8),true,(24343/250000)⟩,
   ⟨areaIndex (1,3,7),true,(140651/1000000)⟩, ⟨areaIndex (3,5,7),true,(74097/500000)⟩, ⟨areaIndex (2,7,8),true,(66743/500000)⟩,
   ⟨areaIndex (1,7,8),true,(19213/200000)⟩, ⟨areaIndex (4,5,8),true,(5879/40000)⟩, ⟨areaIndex (1,5,8),true,(95751/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 27,[4],⟨areaIndex (0,2,5),true,(36763/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[150, 28, 4, 175, 14, 172, 171],⟨areaIndex (2,3,7),true,(87993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[128, 9, 2, 0, 128],⟨areaIndex (3,5,7),false,(51441/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[19, 163, 11, 1, 22, 167, 13],⟨areaIndex (4,5,7),true,(11899/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[150, 0, 4, 143, 195, 22, 193],⟨areaIndex (0,1,7),true,(24811/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[151, 15, 170, 6, 147, 154],⟨areaIndex (1,4,8),false,(308697/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[152, 16, 171, 7, 20, 26],⟨areaIndex (1,5,8),true,(11969/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[9, 12, 15, 146, 176, 169, 22],⟨areaIndex (3,7,9),true,(16761/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[153, 166, 16, 173, 178, 15],⟨areaIndex (3,5,8),true,(6973/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[154, 167, 17, 174, 28, 5],⟨areaIndex (4,5,8),true,(146979/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 168],⟨areaIndex (1,4,5),true,(348611/500000)⟩⟩, .regular ⟨.polynomial 29,[16, 169],⟨areaIndex (2,4,5),true,(348611/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(348611/500000)⟩, ⟨areaIndex (1,4,5),true,(348611/500000)⟩, ⟨areaIndex (4,5,8),true,(146979/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(6973/50000)⟩, ⟨areaIndex (3,7,9),true,(16761/125000)⟩, ⟨areaIndex (1,5,8),true,(11969/125000)⟩,
   ⟨areaIndex (1,4,8),false,(308697/500000)⟩, ⟨areaIndex (0,1,7),true,(24811/125000)⟩, ⟨areaIndex (4,5,7),true,(11899/62500)⟩,
   ⟨areaIndex (3,5,7),false,(51441/125000)⟩, ⟨areaIndex (2,3,7),true,(87993/500000)⟩, ⟨areaIndex (0,2,5),true,(36763/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 18,[7, 193, 186],⟨areaIndex (0,1,4),true,(48061/125000)⟩⟩, .regular ⟨.polynomial 33,[6, 22, 171],⟨areaIndex (1,5,7),true,(284817/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[140, 179, 5],⟨areaIndex (2,3,8),false,(33727/50000)⟩⟩, .regular ⟨.polynomial 20,[175, 7, 172],⟨areaIndex (3,8,9),true,(40011/125000)⟩⟩,
   .regular ⟨.polynomial 0,[207, 4, 15, 158, 171],⟨areaIndex (1,2,5),true,(16607/125000)⟩⟩, .regular ⟨.polynomial 2,[0, 186, 194, 187, 161],⟨areaIndex (1,2,3),true,(56273/500000)⟩⟩,
   .regular ⟨.polynomial 21,[17, 9, 203, 183, 144],⟨areaIndex (0,5,8),true,(63843/500000)⟩⟩, .regular ⟨.polynomial 22,[2, 9, 8, 184, 165],⟨areaIndex (1,5,8),true,(47879/500000)⟩⟩,
   .regular ⟨.polynomial 7,[8, 178, 185, 16, 165],⟨areaIndex (4,5,8),true,(7349/50000)⟩⟩, .regular ⟨.polynomial 31,[27, 179, 7, 181, 18],⟨areaIndex (1,7,8),true,(1923/20000)⟩⟩,
   .regular ⟨.polynomial 8,[22, 202, 180, 209, 187, 203, 173],⟨areaIndex (2,7,8),true,(133487/1000000)⟩⟩, .regular ⟨.polynomial 10,[181, 199, 183, 12, 14, 197, 17],⟨areaIndex (3,5,7),true,(29641/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(29641/200000)⟩, ⟨areaIndex (2,7,8),true,(133487/1000000)⟩, ⟨areaIndex (1,7,8),true,(1923/20000)⟩,
   ⟨areaIndex (4,5,8),true,(7349/50000)⟩, ⟨areaIndex (1,5,8),true,(47879/500000)⟩, ⟨areaIndex (0,5,8),true,(63843/500000)⟩,
   ⟨areaIndex (1,2,3),true,(56273/500000)⟩, ⟨areaIndex (1,2,5),true,(16607/125000)⟩, ⟨areaIndex (3,8,9),true,(40011/125000)⟩,
   ⟨areaIndex (2,3,8),false,(33727/50000)⟩, ⟨areaIndex (1,5,7),true,(284817/1000000)⟩, ⟨areaIndex (0,1,4),true,(48061/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 12,[200, 24, 187, 7, 198, 194, 170],⟨areaIndex (1,3,7),true,(8791/62500)⟩⟩, .regular ⟨.polynomial 23,[205, 6, 4],⟨areaIndex (0,4,5),true,(183833/500000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 4, 184],⟨areaIndex (1,5,7),true,(71227/250000)⟩⟩, .regular ⟨.polynomial 15,[25, 4, 187],⟨areaIndex (2,3,8),true,(402473/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[174, 193, 7],⟨areaIndex (2,4,8),false,(641081/1000000)⟩⟩, .regular ⟨.polynomial 16,[194, 6, 187],⟨areaIndex (2,5,7),true,(319487/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (0,2,5),true,(183833/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[180, 27, 4, 205, 13, 202, 201],⟨areaIndex (2,3,7),true,(43997/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[158, 8, 2, 0, 158],⟨areaIndex (3,5,7),false,(16461/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[159, 24, 198, 5, 2, 218],⟨areaIndex (0,5,8),true,(31923/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[19, 194, 11, 2, 22, 198, 13],⟨areaIndex (4,5,7),true,(47597/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[181, 0, 5, 174, 226, 22, 224],⟨areaIndex (0,1,7),true,(99349/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(99349/500000)⟩, ⟨areaIndex (4,5,7),true,(47597/250000)⟩, ⟨areaIndex (0,5,8),true,(31923/250000)⟩,
   ⟨areaIndex (3,5,7),false,(16461/40000)⟩, ⟨areaIndex (2,3,7),true,(43997/250000)⟩, ⟨areaIndex (0,2,5),true,(183833/500000)⟩,
   ⟨areaIndex (2,5,7),true,(319487/1000000)⟩, ⟨areaIndex (2,4,8),false,(641081/1000000)⟩, ⟨areaIndex (2,3,8),true,(402473/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(71227/250000)⟩, ⟨areaIndex (0,4,5),true,(183833/500000)⟩, ⟨areaIndex (1,3,7),true,(8791/62500)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[7, 41, 13, 175, 205, 198, 20],⟨areaIndex (3,7,9),true,(134097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[182, 195, 14, 202, 207, 13],⟨areaIndex (3,5,8),true,(69731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[183, 196, 15, 203, 26, 3],⟨areaIndex (4,5,8),true,(146981/1000000)⟩⟩, .regular ⟨.polynomial 18,[3, 220, 213],⟨areaIndex (0,1,4),true,(192349/500000)⟩⟩,
   .regular ⟨.polynomial 34,[220, 6, 1],⟨areaIndex (0,4,5),true,(367673/1000000)⟩⟩, .regular ⟨.polynomial 30,[167, 206, 3],⟨areaIndex (2,3,8),false,(337269/500000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 19, 202],⟨areaIndex (2,3,8),true,(16099/40000)⟩⟩, .regular ⟨.polynomial 19,[189, 208, 4],⟨areaIndex (2,4,8),false,(16027/25000)⟩⟩,
   .regular ⟨.polynomial 20,[204, 7, 201],⟨areaIndex (3,8,9),true,(320097/1000000)⟩⟩, .regular ⟨.polynomial 0,[236, 33, 14, 187, 200],⟨areaIndex (1,2,5),true,(66431/500000)⟩⟩,
   .regular ⟨.polynomial 2,[0, 215, 223, 216, 190],⟨areaIndex (1,2,3),true,(112547/1000000)⟩⟩, .regular ⟨.polynomial 22,[1, 8, 36, 212, 193],⟨areaIndex (1,5,8),true,(95759/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(95759/1000000)⟩, ⟨areaIndex (1,2,3),true,(112547/1000000)⟩, ⟨areaIndex (1,2,5),true,(66431/500000)⟩,
   ⟨areaIndex (3,8,9),true,(320097/1000000)⟩, ⟨areaIndex (2,4,8),false,(16027/25000)⟩, ⟨areaIndex (2,3,8),true,(16099/40000)⟩,
   ⟨areaIndex (2,3,8),false,(337269/500000)⟩, ⟨areaIndex (0,4,5),true,(367673/1000000)⟩, ⟨areaIndex (0,1,4),true,(192349/500000)⟩,
   ⟨areaIndex (4,5,8),true,(146981/1000000)⟩, ⟨areaIndex (3,5,8),true,(69731/500000)⟩, ⟨areaIndex (3,7,9),true,(134097/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 31,[23, 206, 21, 208, 15],⟨areaIndex (1,7,8),true,(24043/250000)⟩⟩, .regular ⟨.polynomial 24,[1, 0, 207],⟨areaIndex (1,5,7),true,(284931/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[9],⟨areaIndex (0,2,5),true,(367673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[200, 16, 1, 225, 4, 222, 221],⟨areaIndex (2,3,7),true,(175989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[178, 14, 217, 9, 1, 237],⟨areaIndex (0,5,8),true,(127693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[11, 213, 30, 1, 41, 217, 14],⟨areaIndex (4,5,7),true,(190389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[200, 0, 24, 193, 245, 14, 243],⟨areaIndex (0,1,7),true,(99387/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[11, 60, 32, 194, 224, 217, 10],⟨areaIndex (3,7,9),true,(67049/500000)⟩⟩,
   .regular ⟨.polynomial 18,[1, 237, 230],⟨areaIndex (0,1,4),true,(192387/500000)⟩⟩, .regular ⟨.polynomial 34,[237, 4, 18],⟨areaIndex (0,4,5),true,(183837/500000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 35, 218],⟨areaIndex (2,3,8),true,(100619/250000)⟩⟩, .regular ⟨.polynomial 20,[219, 3, 216],⟨areaIndex (3,8,9),true,(160049/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(160049/500000)⟩, ⟨areaIndex (2,3,8),true,(100619/250000)⟩, ⟨areaIndex (0,4,5),true,(183837/500000)⟩,
   ⟨areaIndex (0,1,4),true,(192387/500000)⟩, ⟨areaIndex (3,7,9),true,(67049/500000)⟩, ⟨areaIndex (0,1,7),true,(99387/500000)⟩,
   ⟨areaIndex (4,5,7),true,(190389/1000000)⟩, ⟨areaIndex (0,5,8),true,(127693/1000000)⟩, ⟨areaIndex (2,3,7),true,(175989/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(367673/1000000)⟩, ⟨areaIndex (1,5,7),true,(284931/1000000)⟩, ⟨areaIndex (1,7,8),true,(24043/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 27,[2],⟨areaIndex (0,2,5),true,(183837/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[187, 23, 226, 2, 0, 246],⟨areaIndex (0,5,8),true,(63847/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[208, 8, 32, 201, 253, 5, 251],⟨areaIndex (0,1,7),true,(198801/1000000)⟩⟩, .regular ⟨.polynomial 18,[0, 244, 237],⟨areaIndex (0,1,4),true,(384801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[210, 10, 34, 203, 255, 0, 253],⟨areaIndex (0,1,7),true,(198811/1000000)⟩⟩, .regular ⟨.polynomial 18,[0, 246, 239],⟨areaIndex (0,1,4),true,(384811/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(384811/1000000)⟩, ⟨areaIndex (0,1,7),true,(198811/1000000)⟩, ⟨areaIndex (0,1,4),true,(384801/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(198801/1000000)⟩, ⟨areaIndex (0,5,8),true,(63847/500000)⟩, ⟨areaIndex (0,2,5),true,(183837/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(384811/1000000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,5),false,(874947/1000000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(63847/500000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(348611/500000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(319487/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(160049/500000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state17.contains) = true := by decide +kernel
  intro e he
  exact hb18 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmpppStage1
