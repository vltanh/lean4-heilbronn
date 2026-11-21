module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_FH/rmpmmmppmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmmppmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(325511/500000)), ((21139/200000),(274909/1000000)), ((712363/1000000),(881577/1000000)), ((806633/1000000),(907/1000)), ((309169/1000000),(32329/62500)), ((806633/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((67113/100000),(427853/500000)), ((96967/250000),(293587/500000)), ((167169/500000),(5061/10000)), ((166659/250000),(822363/1000000)), ((855587/1000000),(1)), ((119863/1000000),(205467/1000000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,8) true, Bracket.fact (1,4,8) false,
   Bracket.fact (4,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(261983594847/500000000000)⟩, ⟨areaIndex (3,5,9),false,(800567409/1000000000)⟩, ⟨areaIndex (3,4,9),false,(557209049847/1000000000000)⟩,
   ⟨areaIndex (2,4,5),false,(587710111871/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(933750241/1000000000)⟩, ⟨areaIndex (2,3,4),false,(326666979/500000000)⟩,
   ⟨areaIndex (1,7,9),false,(91467581733/200000000000)⟩, ⟨areaIndex (1,4,7),false,(83886243321/125000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,2,7),false,(113894434367/250000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(66921228861/500000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(806633/1000000)⟩, ⟨areaIndex (2,3,4),true,(412289888129/1000000000000)⟩, ⟨areaIndex (1,5,9),true,(501345454641/1000000000000)⟩,
   ⟨areaIndex (1,4,9),true,(106176409043/200000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(134911921521/500000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(806633/1000000)⟩, ⟨areaIndex (1,3,4),true,(101055003/200000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(36452823093/125000000000)⟩, ⟨areaIndex (1,2,7),true,(21209301009/125000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (261983594847/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (800567409/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (557209049847/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (587710111871/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (933750241/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (326666979/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,7,9) false false
      [((-1),[8, 13]), ((1),[1, 13]), ((1),[9, 12]), ((-1),[1, 9])] (91467581733/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (83886243321/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,7) true false
      [((1),[2, 9]), ((-1),[1, 9])] (113894434367/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (66921228861/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (806633/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (412289888129/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (501345454641/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (106176409043/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (134911921521/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (806633/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (101055003/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,8) true true
      [((-1),[2, 11]), ((1),[1, 11])] (36452823093/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (21209301009/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (3,4,9) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,2,5,7,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨9,1,2,4,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨9,3,4,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 3 2 4 7 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 4 5 7 8 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 3 4 5 7 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 4 3 5 7 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 4 7 2 3 5 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 4 8 2 3 5 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 4 9 2 3 5 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 5 8 2 3 4 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,4,7,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (3,5,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (4,5,8,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def terms21 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((-1),[(5,7,8)]), ((-1),[(7,8,9)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (4,5,9) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨7,3,4,5,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,3,4,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,3,4) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨2,1,4,7,9⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 3 5 2 4 7 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 4 9 3 5 7 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 5 7 1 2 4 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (1,2,4,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (3,5,7,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (3,5,7) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (3,5,9) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 2 8 4 5 7 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (2,3,7,8)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (2,3,8) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨2,1,5,7,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨8,3,4,5,7⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 5 8 3 4 7 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   clause21_holds S hbox hs,
   clause22_holds S hbox hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[41, 36, 29],⟨areaIndex (1,2,3),true,(177837/500000)⟩⟩, .regular ⟨.polynomial 1,[41, 35, 28],⟨areaIndex (1,2,4),true,(238811/500000)⟩⟩,
   .regular ⟨.polynomial 1,[13, 36, 29],⟨areaIndex (1,2,8),false,(294941/500000)⟩⟩, .regular ⟨.polynomial 2,[6, 30, 21],⟨areaIndex (2,5,8),false,(401711/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 24, 19],⟨areaIndex (3,4,7),false,(37121/100000)⟩⟩, .regular ⟨.polynomial 4,[34, 26, 33, 28, 9],⟨areaIndex (3,7,9),true,(96909/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[44, 33, 40, 37, 17],⟨areaIndex (3,4,8),true,(54991/500000)⟩⟩, .regular ⟨.polynomial 6,[46, 28, 39, 35, 15],⟨areaIndex (2,5,9),true,(157921/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[47, 23, 41, 34, 14],⟨areaIndex (2,4,9),true,(63433/500000)⟩⟩, .regular ⟨.polynomial 8,[30, 24, 3, 26, 11],⟨areaIndex (5,7,9),true,(82177/500000)⟩⟩,
   .regular ⟨.polynomial 9,[25, 9, 36, 48, 1, 46, 18],⟨areaIndex (2,4,7),true,(130503/1000000)⟩⟩, .regular ⟨.polynomial 10,[25, 44, 24, 46, 1, 45, 18],⟨areaIndex (5,8,9),true,(66869/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(66869/500000)⟩, ⟨areaIndex (2,4,7),true,(130503/1000000)⟩, ⟨areaIndex (5,7,9),true,(82177/500000)⟩,
   ⟨areaIndex (2,4,9),true,(63433/500000)⟩, ⟨areaIndex (2,5,9),true,(157921/1000000)⟩, ⟨areaIndex (3,4,8),true,(54991/500000)⟩,
   ⟨areaIndex (3,7,9),true,(96909/1000000)⟩, ⟨areaIndex (3,4,7),false,(37121/100000)⟩, ⟨areaIndex (2,5,8),false,(401711/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(294941/500000)⟩, ⟨areaIndex (1,2,4),true,(238811/500000)⟩, ⟨areaIndex (1,2,3),true,(177837/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[31, 40, 27, 42, 29, 41, 17],⟨areaIndex (5,7,9),true,(194251/1000000)⟩⟩, .regular ⟨.polynomial 12,[36, 40, 27, 44, 35, 2, 16],⟨areaIndex (3,7,8),true,(130041/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[44, 29, 6, 38, 42, 33, 15],⟨areaIndex (2,4,7),true,(152517/1000000)⟩⟩, .regular ⟨.polynomial 14,[36, 42, 7, 8, 43, 33, 19],⟨areaIndex (4,8,9),true,(12123/125000)⟩⟩,
   .regular ⟨.polynomial 15,[46, 31, 39, 7, 45, 33, 18],⟨areaIndex (2,5,7),true,(122359/500000)⟩⟩, .regular ⟨.polynomial 16,[48, 31, 2, 39, 46, 35, 13],⟨areaIndex (3,4,7),true,(4759/31250)⟩⟩,
   .regular ⟨.polynomial 16,[49, 32, 3, 40, 47, 36, 13],⟨areaIndex (2,5,8),true,(164801/1000000)⟩⟩, .regular ⟨.polynomial 17,[46, 0, 37],⟨areaIndex (2,4,5),true,(350801/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 14, 35],⟨areaIndex (3,4,9),true,(342197/1000000)⟩⟩, .regular ⟨.polynomial 19,[43, 7, 35],⟨areaIndex (3,5,7),true,(316041/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[40, 6, 10],⟨areaIndex (4,5,9),true,(161861/500000)⟩⟩, .regular ⟨.polynomial 21,[0],⟨areaIndex (3,4,9),false,(111283/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(111283/200000)⟩, ⟨areaIndex (4,5,9),true,(161861/500000)⟩, ⟨areaIndex (3,5,7),true,(316041/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(342197/1000000)⟩, ⟨areaIndex (2,4,5),true,(350801/1000000)⟩, ⟨areaIndex (2,5,8),true,(164801/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(4759/31250)⟩, ⟨areaIndex (2,5,7),true,(122359/500000)⟩, ⟨areaIndex (4,8,9),true,(12123/125000)⟩,
   ⟨areaIndex (2,4,7),true,(152517/1000000)⟩, ⟨areaIndex (3,7,8),true,(130041/1000000)⟩, ⟨areaIndex (5,7,9),true,(194251/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 21,[3],⟨areaIndex (4,5,9),false,(26897/50000)⟩⟩, .regular ⟨.polynomial 22,[50],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[47],⟨areaIndex (3,4,5),false,(186137/1000000)⟩⟩, .regular ⟨.polynomial 23,[26],⟨areaIndex (1,2,5),true,(177837/500000)⟩⟩,
   .regular ⟨.polynomial 24,[53],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 25,[9],⟨areaIndex (2,3,4),false,(649199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[1, 8, 13, 59, 61, 55],⟨areaIndex (3,4,7),true,(38299/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[2, 9, 14, 60, 59, 52],⟨areaIndex (3,7,9),true,(20713/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[35, 50, 13, 59, 58, 47, 19],⟨areaIndex (7,8,9),true,(54511/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[9, 48, 1, 2, 32, 31, 72],⟨areaIndex (1,2,7),true,(208493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[10, 49, 2, 3, 64, 14, 26],⟨areaIndex (2,5,7),true,(37781/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,3,5, true⟩,[11, 50, 3, 4, 60, 9],⟨areaIndex (3,5,7),false,(98351/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(98351/200000)⟩, ⟨areaIndex (2,5,7),true,(37781/125000)⟩, ⟨areaIndex (1,2,7),true,(208493/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(54511/500000)⟩, ⟨areaIndex (3,7,9),true,(20713/200000)⟩, ⟨areaIndex (3,4,7),true,(38299/250000)⟩,
   ⟨areaIndex (2,3,4),false,(649199/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(177837/500000)⟩,
   ⟨areaIndex (3,4,5),false,(186137/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(26897/50000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,4,5, true⟩,[12, 51, 4, 5, 9, 11],⟨areaIndex (4,5,7),false,(379013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 51, 23, 59, 67, 2],⟨areaIndex (2,5,8),true,(209709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[2, 52, 24, 60, 59, 25],⟨areaIndex (5,8,9),true,(10499/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[13, 26, 7, 17, 13],⟨areaIndex (3,5,7),false,(489321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[14, 27, 8, 18, 14],⟨areaIndex (5,7,9),false,(367531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[41, 8, 9, 27, 71, 3, 33],⟨areaIndex (2,5,7),true,(151567/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 56, 58, 60, 40, 14, 8],⟨areaIndex (1,2,8),true,(77661/250000)⟩⟩, .regular ⟨.polynomial 26,[57, 10],⟨areaIndex (3,5,9),true,(88609/125000)⟩⟩,
   .regular ⟨.polynomial 0,[10, 80, 73],⟨areaIndex (1,2,3),true,(394493/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 79, 72],⟨areaIndex (1,2,4),true,(124161/250000)⟩⟩,
   .regular ⟨.polynomial 27,[64, 30, 7],⟨areaIndex (4,5,9),true,(22373/62500)⟩⟩, .regular ⟨.polynomial 4,[76, 3, 75, 25, 18],⟨areaIndex (3,7,9),true,(10509/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(10509/100000)⟩, ⟨areaIndex (4,5,9),true,(22373/62500)⟩, ⟨areaIndex (1,2,4),true,(124161/250000)⟩,
   ⟨areaIndex (1,2,3),true,(394493/1000000)⟩, ⟨areaIndex (3,5,9),true,(88609/125000)⟩, ⟨areaIndex (1,2,8),true,(77661/250000)⟩,
   ⟨areaIndex (2,5,7),true,(151567/500000)⟩, ⟨areaIndex (5,7,9),false,(367531/1000000)⟩, ⟨areaIndex (3,5,7),false,(489321/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(10499/62500)⟩, ⟨areaIndex (2,5,8),true,(209709/1000000)⟩, ⟨areaIndex (4,5,7),false,(379013/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[78, 62, 6, 70, 8],⟨areaIndex (2,5,8),true,(210921/1000000)⟩⟩, .regular ⟨.polynomial 29,[71, 36, 5, 63, 9],⟨areaIndex (5,8,9),true,(85823/500000)⟩⟩,
   .regular ⟨.polynomial 30,[28, 65, 2, 69, 9],⟨areaIndex (3,4,7),true,(79873/500000)⟩⟩, .regular ⟨.polynomial 6,[90, 7, 83, 79, 59],⟨areaIndex (2,5,9),true,(31977/200000)⟩⟩,
   .regular ⟨.polynomial 11,[71, 80, 67, 82, 5, 81, 22],⟨areaIndex (5,7,9),true,(517/2500)⟩⟩, .regular ⟨.polynomial 12,[31, 80, 67, 84, 75, 38, 56],⟨areaIndex (3,7,8),true,(69693/500000)⟩⟩,
   .regular ⟨.polynomial 13,[84, 69, 2, 3, 82, 73, 28],⟨areaIndex (2,4,7),true,(32143/200000)⟩⟩, .regular ⟨.polynomial 14,[11, 82, 3, 48, 83, 73, 26],⟨areaIndex (4,8,9),true,(12701/125000)⟩⟩,
   .regular ⟨.polynomial 31,[85, 1, 5],⟨areaIndex (2,3,4),true,(413461/1000000)⟩⟩, .regular ⟨.polynomial 17,[84, 8, 75],⟨areaIndex (2,4,5),true,(396921/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 10, 73],⟨areaIndex (3,4,9),true,(89459/250000)⟩⟩, .regular ⟨.polynomial 19,[81, 5, 73],⟨areaIndex (3,5,7),true,(162693/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(162693/500000)⟩, ⟨areaIndex (3,4,9),true,(89459/250000)⟩, ⟨areaIndex (2,4,5),true,(396921/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(413461/1000000)⟩, ⟨areaIndex (4,8,9),true,(12701/125000)⟩, ⟨areaIndex (2,4,7),true,(32143/200000)⟩,
   ⟨areaIndex (3,7,8),true,(69693/500000)⟩, ⟨areaIndex (5,7,9),true,(517/2500)⟩, ⟨areaIndex (2,5,9),true,(31977/200000)⟩,
   ⟨areaIndex (3,4,7),true,(79873/500000)⟩, ⟨areaIndex (5,8,9),true,(85823/500000)⟩, ⟨areaIndex (2,5,8),true,(210921/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 20,[78, 4, 10],⟨areaIndex (4,5,9),true,(183127/500000)⟩⟩, .regular ⟨.polynomial 21,[0],⟨areaIndex (3,4,9),false,(513883/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[3],⟨areaIndex (4,5,9),false,(522301/1000000)⟩⟩, .regular ⟨.polynomial 22,[19],⟨areaIndex (3,4,5),false,(34253/200000)⟩⟩,
   .regular ⟨.polynomial 23,[19],⟨areaIndex (1,2,5),true,(394493/1000000)⟩⟩, .regular ⟨.polynomial 25,[8],⟨areaIndex (2,4,5),false,(586539/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[8],⟨areaIndex (2,3,4),false,(603079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[0, 16, 12, 96, 2, 104, 102],⟨areaIndex (1,5,7),true,(445901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[39, 8, 26, 97, 96, 24],⟨areaIndex (3,7,9),true,(1657/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[3, 87, 20, 96, 95, 84, 16],⟨areaIndex (7,8,9),true,(111043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[8, 85, 1, 19, 25, 24, 109],⟨areaIndex (1,2,7),true,(230861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[9, 86, 2, 20, 101, 13, 19],⟨areaIndex (2,5,7),true,(162923/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(162923/500000)⟩, ⟨areaIndex (1,2,7),true,(230861/1000000)⟩, ⟨areaIndex (7,8,9),true,(111043/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(1657/15625)⟩, ⟨areaIndex (1,5,7),true,(445901/1000000)⟩, ⟨areaIndex (2,3,4),false,(603079/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(586539/1000000)⟩, ⟨areaIndex (1,2,5),true,(394493/1000000)⟩, ⟨areaIndex (3,4,5),false,(34253/200000)⟩,
   ⟨areaIndex (4,5,9),false,(522301/1000000)⟩, ⟨areaIndex (3,4,9),false,(513883/1000000)⟩, ⟨areaIndex (4,5,9),true,(183127/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,3,5, true⟩,[10, 87, 3, 21, 97, 46],⟨areaIndex (3,5,7),false,(92611/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,4,5, true⟩,[11, 88, 4, 22, 9, 10],⟨areaIndex (4,5,7),false,(87747/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 88, 20, 96, 104, 2],⟨areaIndex (2,5,8),true,(227447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[2, 89, 21, 97, 31, 22],⟨areaIndex (5,8,9),true,(183903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, false⟩,[50, 23, 7, 16, 101, 17],⟨areaIndex (3,4,7),true,(160451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[51, 24, 8, 17, 51],⟨areaIndex (5,7,9),false,(355703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 92, 94, 96, 32, 13, 7],⟨areaIndex (1,2,8),true,(344641/1000000)⟩⟩, .regular ⟨.polynomial 26,[93, 9],⟨areaIndex (3,5,9),true,(710893/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[9, 116, 109],⟨areaIndex (1,2,3),true,(416861/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 115, 108],⟨areaIndex (1,2,4),true,(530641/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[111, 27, 5],⟨areaIndex (2,3,4),true,(207083/500000)⟩⟩, .regular ⟨.polynomial 2,[110, 8, 101],⟨areaIndex (2,4,5),true,(413447/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(413447/1000000)⟩, ⟨areaIndex (2,3,4),true,(207083/500000)⟩, ⟨areaIndex (1,2,4),true,(530641/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(416861/1000000)⟩, ⟨areaIndex (3,5,9),true,(710893/1000000)⟩, ⟨areaIndex (1,2,8),true,(344641/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(355703/1000000)⟩, ⟨areaIndex (3,4,7),true,(160451/1000000)⟩, ⟨areaIndex (5,8,9),true,(183903/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(227447/1000000)⟩, ⟨areaIndex (4,5,7),false,(87747/250000)⟩, ⟨areaIndex (3,5,7),false,(92611/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 3,[7, 15, 99],⟨areaIndex (3,4,9),true,(359499/1000000)⟩⟩, .regular ⟨.polynomial 27,[103, 29, 9],⟨areaIndex (4,5,9),true,(378511/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 114, 125, 116, 98],⟨areaIndex (2,5,9),true,(160957/1000000)⟩⟩, .regular ⟨.polynomial 34,[5, 113, 126, 32, 96],⟨areaIndex (2,4,9),true,(14113/100000)⟩⟩,
   .regular ⟨.polynomial 4,[117, 8, 116, 28, 59],⟨areaIndex (3,7,9),true,(21251/200000)⟩⟩, .regular ⟨.polynomial 5,[127, 116, 123, 6, 100],⟨areaIndex (3,4,8),true,(110207/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[112, 37, 10, 104, 17],⟨areaIndex (5,8,9),true,(184309/1000000)⟩⟩, .regular ⟨.polynomial 30,[31, 106, 2, 110, 13],⟨areaIndex (3,4,7),true,(33683/200000)⟩⟩,
   .regular ⟨.polynomial 11,[111, 120, 107, 122, 6, 121, 25],⟨areaIndex (5,7,9),true,(225783/1000000)⟩⟩, .regular ⟨.polynomial 35,[108, 123, 119, 118, 5, 33, 67],⟨areaIndex (2,4,7),true,(164631/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[14, 121, 7, 4, 122, 112, 65],⟨areaIndex (4,8,9),true,(20397/200000)⟩⟩, .regular ⟨.polynomial 36,[35, 0, 109, 10, 117, 110, 32],⟨areaIndex (3,7,8),true,(72053/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(72053/500000)⟩, ⟨areaIndex (4,8,9),true,(20397/200000)⟩, ⟨areaIndex (2,4,7),true,(164631/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(225783/1000000)⟩, ⟨areaIndex (3,4,7),true,(33683/200000)⟩, ⟨areaIndex (5,8,9),true,(184309/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(110207/1000000)⟩, ⟨areaIndex (3,7,9),true,(21251/200000)⟩, ⟨areaIndex (2,4,9),true,(14113/100000)⟩,
   ⟨areaIndex (2,5,9),true,(160957/1000000)⟩, ⟨areaIndex (4,5,9),true,(378511/1000000)⟩, ⟨areaIndex (3,4,9),true,(359499/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 37,[14, 110, 123, 28, 130, 24, 22],⟨areaIndex (1,2,8),true,(5392/15625)⟩⟩, .regular ⟨.polynomial 38,[0, 131, 124],⟨areaIndex (1,2,4),true,(33193/62500)⟩⟩,
   .regular ⟨.polynomial 31,[127, 4, 6],⟨areaIndex (2,3,4),true,(213023/500000)⟩⟩, .regular ⟨.polynomial 18,[7, 10, 114],⟨areaIndex (3,4,9),true,(36767/100000)⟩⟩,
   .regular ⟨.polynomial 19,[122, 4, 114],⟨areaIndex (3,5,7),true,(165053/500000)⟩⟩, .regular ⟨.polynomial 20,[119, 6, 10],⟨areaIndex (4,5,9),true,(189647/500000)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (3,4,9),false,(500843/1000000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (4,5,9),false,(512467/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[24],⟨areaIndex (3,4,5),false,(42311/250000)⟩⟩, .regular ⟨.polynomial 23,[24],⟨areaIndex (1,2,5),true,(416861/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[7],⟨areaIndex (2,4,5),false,(286977/500000)⟩⟩, .regular ⟨.polynomial 25,[23],⟨areaIndex (2,3,4),false,(586553/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(586553/1000000)⟩, ⟨areaIndex (2,4,5),false,(286977/500000)⟩, ⟨areaIndex (1,2,5),true,(416861/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(42311/250000)⟩, ⟨areaIndex (4,5,9),false,(512467/1000000)⟩, ⟨areaIndex (3,4,9),false,(500843/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(189647/500000)⟩, ⟨areaIndex (3,5,7),true,(165053/500000)⟩, ⟨areaIndex (3,4,9),true,(36767/100000)⟩,
   ⟨areaIndex (2,3,4),true,(213023/500000)⟩, ⟨areaIndex (1,2,4),true,(33193/62500)⟩, ⟨areaIndex (1,2,8),true,(5392/15625)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[119, 135, 142, 11, 146, 9],⟨areaIndex (3,4,8),true,(111631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[80, 8, 37, 138, 137, 29],⟨areaIndex (3,7,9),true,(106739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[3, 128, 35, 137, 136, 125, 17],⟨areaIndex (7,8,9),true,(22903/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[8, 126, 1, 19, 30, 13, 150],⟨areaIndex (1,2,7),true,(246501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[9, 127, 2, 20, 142, 28, 25],⟨areaIndex (2,5,7),true,(16733/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,3,5, true⟩,[10, 128, 3, 21, 138, 87],⟨areaIndex (3,5,7),false,(453403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,4,5, true⟩,[11, 129, 4, 22, 9, 10],⟨areaIndex (4,5,7),false,(339519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 129, 19, 137, 145, 2],⟨areaIndex (2,5,8),true,(14631/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[2, 130, 20, 138, 36, 23],⟨areaIndex (5,8,9),true,(96063/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[91, 24, 7, 16, 91],⟨areaIndex (5,7,9),false,(87573/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 132, 134, 136, 20, 12, 6],⟨areaIndex (1,2,8),true,(185559/500000)⟩⟩, .regular ⟨.polynomial 26,[133, 8],⟨areaIndex (3,5,9),true,(142873/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(142873/200000)⟩, ⟨areaIndex (1,2,8),true,(185559/500000)⟩, ⟨areaIndex (5,7,9),false,(87573/250000)⟩,
   ⟨areaIndex (5,8,9),true,(96063/500000)⟩, ⟨areaIndex (2,5,8),true,(14631/62500)⟩, ⟨areaIndex (4,5,7),false,(339519/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(453403/1000000)⟩, ⟨areaIndex (2,5,7),true,(16733/50000)⟩, ⟨areaIndex (1,2,7),true,(246501/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(22903/200000)⟩, ⟨areaIndex (3,7,9),true,(106739/1000000)⟩, ⟨areaIndex (3,4,8),true,(111631/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 0,[8, 156, 149],⟨areaIndex (1,2,3),true,(432501/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 155, 148],⟨areaIndex (1,2,4),true,(278559/500000)⟩⟩,
   .regular ⟨.polynomial 2,[149, 6, 140],⟨areaIndex (2,4,5),true,(6564/15625)⟩⟩, .regular ⟨.polynomial 3,[31, 13, 138],⟨areaIndex (3,4,9),true,(184077/500000)⟩⟩,
   .regular ⟨.polynomial 27,[142, 29, 7],⟨areaIndex (4,5,9),true,(387111/1000000)⟩⟩, .regular ⟨.polynomial 33,[19, 153, 164, 155, 137],⟨areaIndex (2,5,9),true,(32791/200000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 152, 165, 32, 135],⟨areaIndex (2,4,9),true,(29467/200000)⟩⟩, .regular ⟨.polynomial 4,[156, 7, 155, 26, 98],⟨areaIndex (3,7,9),true,(21419/200000)⟩⟩,
   .regular ⟨.polynomial 29,[150, 35, 8, 142, 14],⟨areaIndex (5,8,9),true,(96419/500000)⟩⟩, .regular ⟨.polynomial 30,[28, 144, 1, 148, 11],⟨areaIndex (3,4,7),true,(172939/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[149, 158, 145, 160, 5, 159, 22],⟨areaIndex (5,7,9),true,(58377/250000)⟩⟩, .regular ⟨.polynomial 35,[146, 161, 157, 156, 4, 30, 105],⟨areaIndex (2,4,7),true,(2101/12500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(2101/12500)⟩, ⟨areaIndex (5,7,9),true,(58377/250000)⟩, ⟨areaIndex (3,4,7),true,(172939/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(96419/500000)⟩, ⟨areaIndex (3,7,9),true,(21419/200000)⟩, ⟨areaIndex (2,4,9),true,(29467/200000)⟩,
   ⟨areaIndex (2,5,9),true,(32791/200000)⟩, ⟨areaIndex (4,5,9),true,(387111/1000000)⟩, ⟨areaIndex (3,4,9),true,(184077/500000)⟩,
   ⟨areaIndex (2,4,5),true,(6564/15625)⟩, ⟨areaIndex (1,2,4),true,(278559/500000)⟩, ⟨areaIndex (1,2,3),true,(432501/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 14,[12, 159, 6, 23, 160, 150, 103],⟨areaIndex (4,8,9),true,(51481/500000)⟩⟩, .regular ⟨.polynomial 36,[32, 0, 147, 9, 155, 148, 29],⟨areaIndex (3,7,8),true,(150011/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[163, 2, 4],⟨areaIndex (2,3,4),true,(434019/1000000)⟩⟩, .regular ⟨.polynomial 18,[5, 7, 150],⟨areaIndex (3,4,9),true,(186517/500000)⟩⟩,
   .regular ⟨.polynomial 19,[158, 2, 150],⟨areaIndex (3,5,7),true,(336011/1000000)⟩⟩, .regular ⟨.polynomial 20,[155, 4, 8],⟨areaIndex (4,5,9),true,(243/625)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (3,4,9),false,(491337/1000000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (4,5,9),false,(507103/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[20],⟨areaIndex (3,4,5),false,(41443/250000)⟩⟩, .regular ⟨.polynomial 23,[20],⟨areaIndex (1,2,5),true,(432501/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[7],⟨areaIndex (2,4,5),false,(565981/1000000)⟩⟩, .regular ⟨.polynomial 25,[20],⟨areaIndex (2,3,4),false,(9061/15625)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(9061/15625)⟩, ⟨areaIndex (2,4,5),false,(565981/1000000)⟩, ⟨areaIndex (1,2,5),true,(432501/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(41443/250000)⟩, ⟨areaIndex (4,5,9),false,(507103/1000000)⟩, ⟨areaIndex (3,4,9),false,(491337/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(243/625)⟩, ⟨areaIndex (3,5,7),true,(336011/1000000)⟩, ⟨areaIndex (3,4,9),true,(186517/500000)⟩,
   ⟨areaIndex (2,3,4),true,(434019/1000000)⟩, ⟨areaIndex (3,7,8),true,(150011/1000000)⟩, ⟨areaIndex (4,8,9),true,(51481/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[155, 171, 178, 25, 182, 9],⟨areaIndex (3,4,8),true,(112587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[116, 8, 32, 174, 116],⟨areaIndex (2,5,7),false,(477989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[117, 9, 33, 175, 174, 26],⟨areaIndex (3,7,9),true,(107701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[4, 165, 31, 174, 173, 162, 16],⟨areaIndex (7,8,9),true,(116087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[9, 163, 1, 18, 27, 26, 187],⟨areaIndex (1,2,7),true,(51799/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[10, 164, 2, 19, 179, 26, 23],⟨areaIndex (2,5,7),true,(170873/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,3,5, true⟩,[11, 165, 3, 20, 175, 124],⟨areaIndex (3,5,7),false,(445223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,4,5, true⟩,[12, 166, 4, 21, 10, 11],⟨areaIndex (4,5,7),false,(16567/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 166, 18, 174, 182, 2],⟨areaIndex (2,5,8),true,(119939/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[2, 167, 19, 175, 33, 22],⟨areaIndex (5,8,9),true,(39599/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[128, 23, 7, 17, 128],⟨areaIndex (5,7,9),false,(13737/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 169, 171, 173, 33, 13, 6],⟨areaIndex (1,2,8),true,(391371/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(391371/1000000)⟩, ⟨areaIndex (5,7,9),false,(13737/40000)⟩, ⟨areaIndex (5,8,9),true,(39599/200000)⟩,
   ⟨areaIndex (2,5,8),true,(119939/500000)⟩, ⟨areaIndex (4,5,7),false,(16567/50000)⟩, ⟨areaIndex (3,5,7),false,(445223/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(170873/500000)⟩, ⟨areaIndex (1,2,7),true,(51799/200000)⟩, ⟨areaIndex (7,8,9),true,(116087/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(107701/1000000)⟩, ⟨areaIndex (2,5,7),false,(477989/1000000)⟩, ⟨areaIndex (3,4,8),true,(112587/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 26,[170, 8],⟨areaIndex (3,5,9),true,(715937/1000000)⟩⟩, .regular ⟨.polynomial 0,[8, 193, 186],⟨areaIndex (1,2,3),true,(88999/200000)⟩⟩,
   .regular ⟨.polynomial 1,[2, 192, 185],⟨areaIndex (1,2,4),true,(577371/1000000)⟩⟩, .regular ⟨.polynomial 2,[186, 6, 177],⟨areaIndex (2,4,5),true,(212939/500000)⟩⟩,
   .regular ⟨.polynomial 3,[30, 13, 175],⟨areaIndex (3,4,9),true,(9341/25000)⟩⟩, .regular ⟨.polynomial 27,[179, 28, 7],⟨areaIndex (4,5,9),true,(393957/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[20, 190, 201, 192, 174],⟨areaIndex (2,5,9),true,(166051/1000000)⟩⟩, .regular ⟨.polynomial 34,[4, 189, 202, 31, 172],⟨areaIndex (2,4,9),true,(152173/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[186, 33, 7, 178, 13],⟨areaIndex (5,8,9),true,(198323/1000000)⟩⟩, .regular ⟨.polynomial 39,[194, 34, 191, 28, 19],⟨areaIndex (3,7,9),true,(13851/125000)⟩⟩,
   .regular ⟨.polynomial 30,[29, 181, 0, 185, 11],⟨areaIndex (3,4,7),true,(181013/1000000)⟩⟩, .regular ⟨.polynomial 11,[186, 195, 182, 197, 5, 196, 23],⟨areaIndex (5,7,9),true,(237283/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(237283/1000000)⟩, ⟨areaIndex (3,4,7),true,(181013/1000000)⟩, ⟨areaIndex (3,7,9),true,(13851/125000)⟩,
   ⟨areaIndex (5,8,9),true,(198323/1000000)⟩, ⟨areaIndex (2,4,9),true,(152173/1000000)⟩, ⟨areaIndex (2,5,9),true,(166051/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(393957/1000000)⟩, ⟨areaIndex (3,4,9),true,(9341/25000)⟩, ⟨areaIndex (2,4,5),true,(212939/500000)⟩,
   ⟨areaIndex (1,2,4),true,(577371/1000000)⟩, ⟨areaIndex (1,2,3),true,(88999/200000)⟩, ⟨areaIndex (3,5,9),true,(715937/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 35,[183, 198, 194, 193, 4, 31, 142],⟨areaIndex (2,4,7),true,(137/800)⟩⟩, .regular ⟨.polynomial 14,[12, 196, 6, 24, 197, 187, 140],⟨areaIndex (4,8,9),true,(103557/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[33, 0, 184, 9, 192, 185, 30],⟨areaIndex (3,7,8),true,(154197/1000000)⟩⟩, .regular ⟨.polynomial 31,[200, 2, 4],⟨areaIndex (2,3,4),true,(445263/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 6, 187],⟨areaIndex (3,4,9),true,(384821/1000000)⟩⟩, .regular ⟨.polynomial 19,[195, 2, 187],⟨areaIndex (3,5,7),true,(340197/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[0, 148, 8],⟨areaIndex (5,7,9),false,(84033/250000)⟩⟩, .regular ⟨.polynomial 20,[193, 5, 10],⟨areaIndex (4,5,9),true,(1234/3125)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (3,4,9),false,(485257/1000000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(123829/250000)⟩⟩,
   .regular ⟨.polynomial 22,[21],⟨areaIndex (3,4,5),false,(821/5000)⟩⟩, .regular ⟨.polynomial 23,[21],⟨areaIndex (1,2,5),true,(88999/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(88999/200000)⟩, ⟨areaIndex (3,4,5),false,(821/5000)⟩, ⟨areaIndex (4,5,9),false,(123829/250000)⟩,
   ⟨areaIndex (3,4,9),false,(485257/1000000)⟩, ⟨areaIndex (4,5,9),true,(1234/3125)⟩, ⟨areaIndex (5,7,9),false,(84033/250000)⟩,
   ⟨areaIndex (3,5,7),true,(340197/1000000)⟩, ⟨areaIndex (3,4,9),true,(384821/1000000)⟩, ⟨areaIndex (2,3,4),true,(445263/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(154197/1000000)⟩, ⟨areaIndex (4,8,9),true,(103557/1000000)⟩, ⟨areaIndex (2,4,7),true,(137/800)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 25,[8],⟨areaIndex (2,4,5),false,(554737/1000000)⟩⟩, .regular ⟨.polynomial 25,[21],⟨areaIndex (2,3,4),false,(287061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[193, 209, 216, 26, 220, 10],⟨areaIndex (3,4,8),true,(56967/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[1, 16, 14, 212, 3, 220, 218],⟨areaIndex (1,5,7),true,(485173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, true⟩,[155, 10, 34, 213, 196, 194],⟨areaIndex (1,2,7),false,(454013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[156, 11, 35, 214, 156],⟨areaIndex (2,5,7),false,(473803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[5, 204, 33, 213, 212, 201, 18],⟨areaIndex (7,8,9),true,(29297/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[10, 202, 21, 20, 29, 28, 226],⟨areaIndex (1,2,7),true,(54213/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[11, 203, 22, 21, 218, 28, 25],⟨areaIndex (2,5,7),true,(6963/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,3,5, true⟩,[12, 204, 23, 22, 214, 163],⟨areaIndex (3,5,7),false,(435303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,4,5, true⟩,[13, 205, 24, 23, 11, 12],⟨areaIndex (4,5,7),false,(318753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 205, 20, 213, 221, 2],⟨areaIndex (2,5,8),true,(30839/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(30839/125000)⟩, ⟨areaIndex (4,5,7),false,(318753/1000000)⟩, ⟨areaIndex (3,5,7),false,(435303/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(6963/20000)⟩, ⟨areaIndex (1,2,7),true,(54213/200000)⟩, ⟨areaIndex (7,8,9),true,(29297/250000)⟩,
   ⟨areaIndex (2,5,7),false,(473803/1000000)⟩, ⟨areaIndex (1,2,7),false,(454013/1000000)⟩, ⟨areaIndex (1,5,7),true,(485173/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(56967/500000)⟩, ⟨areaIndex (2,3,4),false,(287061/500000)⟩, ⟨areaIndex (2,4,5),false,(554737/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[2, 206, 21, 214, 35, 24],⟨areaIndex (5,8,9),true,(4073/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 207, 209, 211, 34, 13, 5],⟨areaIndex (1,2,8),true,(411179/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[208, 7],⟨areaIndex (3,5,9),true,(358519/500000)⟩⟩, .regular ⟨.polynomial 0,[7, 231, 224],⟨areaIndex (1,2,3),true,(91413/200000)⟩⟩,
   .regular ⟨.polynomial 1,[2, 230, 223],⟨areaIndex (1,2,4),true,(597179/1000000)⟩⟩, .regular ⟨.polynomial 2,[224, 5, 215],⟨areaIndex (2,4,5),true,(54089/125000)⟩⟩,
   .regular ⟨.polynomial 27,[216, 28, 5],⟨areaIndex (4,5,9),true,(400207/1000000)⟩⟩, .regular ⟨.polynomial 33,[19, 227, 238, 229, 211],⟨areaIndex (2,5,9),true,(6709/40000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 226, 239, 31, 15],⟨areaIndex (2,4,9),true,(39351/250000)⟩⟩, .regular ⟨.polynomial 29,[223, 33, 6, 215, 11],⟨areaIndex (5,8,9),true,(40777/200000)⟩⟩,
   .regular ⟨.polynomial 39,[231, 34, 228, 28, 16],⟨areaIndex (3,7,9),true,(2267/20000)⟩⟩, .regular ⟨.polynomial 30,[29, 218, 0, 222, 28],⟨areaIndex (3,4,7),true,(11763/62500)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(11763/62500)⟩, ⟨areaIndex (3,7,9),true,(2267/20000)⟩, ⟨areaIndex (5,8,9),true,(40777/200000)⟩,
   ⟨areaIndex (2,4,9),true,(39351/250000)⟩, ⟨areaIndex (2,5,9),true,(6709/40000)⟩, ⟨areaIndex (4,5,9),true,(400207/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(54089/125000)⟩, ⟨areaIndex (1,2,4),true,(597179/1000000)⟩, ⟨areaIndex (1,2,3),true,(91413/200000)⟩,
   ⟨areaIndex (3,5,9),true,(358519/500000)⟩, ⟨areaIndex (1,2,8),true,(411179/1000000)⟩, ⟨areaIndex (5,8,9),true,(4073/20000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 11,[223, 232, 219, 234, 5, 233, 22],⟨areaIndex (5,7,9),true,(48137/200000)⟩⟩, .regular ⟨.polynomial 35,[220, 235, 231, 230, 4, 31, 179],⟨areaIndex (2,4,7),true,(2179/12500)⟩⟩,
   .regular ⟨.polynomial 14,[11, 233, 6, 23, 234, 224, 177],⟨areaIndex (4,8,9),true,(52063/500000)⟩⟩, .regular ⟨.polynomial 36,[33, 0, 221, 34, 229, 222, 29],⟨areaIndex (3,7,8),true,(161231/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 222, 235, 24, 242, 19, 17],⟨areaIndex (1,2,8),true,(208683/500000)⟩⟩, .regular ⟨.polynomial 38,[0, 243, 236],⟨areaIndex (1,2,4),true,(301683/500000)⟩⟩,
   .regular ⟨.polynomial 31,[239, 4, 6],⟨areaIndex (2,3,4),true,(56941/125000)⟩⟩, .regular ⟨.polynomial 18,[7, 8, 226],⟨areaIndex (3,4,9),true,(197279/500000)⟩⟩,
   .regular ⟨.polynomial 19,[234, 4, 226],⟨areaIndex (3,5,7),true,(347231/1000000)⟩⟩, .regular ⟨.polynomial 20,[231, 6, 11],⟨areaIndex (4,5,9),true,(401011/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (3,4,9),false,(239563/500000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (4,5,9),false,(485579/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(485579/1000000)⟩, ⟨areaIndex (3,4,9),false,(239563/500000)⟩, ⟨areaIndex (4,5,9),true,(401011/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(347231/1000000)⟩, ⟨areaIndex (3,4,9),true,(197279/500000)⟩, ⟨areaIndex (2,3,4),true,(56941/125000)⟩,
   ⟨areaIndex (1,2,4),true,(301683/500000)⟩, ⟨areaIndex (1,2,8),true,(208683/500000)⟩, ⟨areaIndex (3,7,8),true,(161231/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(52063/500000)⟩, ⟨areaIndex (2,4,7),true,(2179/12500)⟩, ⟨areaIndex (5,7,9),true,(48137/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 22,[21],⟨areaIndex (3,4,5),false,(163099/1000000)⟩⟩, .regular ⟨.polynomial 23,[21],⟨areaIndex (1,2,5),true,(91413/200000)⟩⟩,
   .regular ⟨.polynomial 25,[7],⟨areaIndex (2,4,5),false,(68059/125000)⟩⟩, .regular ⟨.polynomial 25,[21],⟨areaIndex (2,3,4),false,(70911/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[231, 247, 254, 11, 258, 9],⟨areaIndex (3,4,8),true,(23033/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, true⟩,[192, 8, 32, 250, 233, 231],⟨areaIndex (1,2,7),false,(223709/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[193, 9, 33, 251, 193],⟨areaIndex (2,5,7),false,(466769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[4, 241, 31, 250, 249, 238, 18],⟨areaIndex (7,8,9),true,(4729/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[9, 239, 21, 20, 28, 14, 263],⟨areaIndex (1,2,7),true,(142203/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[10, 240, 22, 21, 255, 27, 25],⟨areaIndex (2,5,7),true,(88607/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,3,5, true⟩,[11, 241, 23, 22, 251, 200],⟨areaIndex (3,5,7),false,(106533/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,4,5, true⟩,[12, 242, 24, 23, 10, 11],⟨areaIndex (4,5,7),false,(77027/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(77027/250000)⟩, ⟨areaIndex (3,5,7),false,(106533/250000)⟩, ⟨areaIndex (2,5,7),true,(88607/250000)⟩,
   ⟨areaIndex (1,2,7),true,(142203/500000)⟩, ⟨areaIndex (7,8,9),true,(4729/40000)⟩, ⟨areaIndex (2,5,7),false,(466769/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(223709/500000)⟩, ⟨areaIndex (3,4,8),true,(23033/200000)⟩, ⟨areaIndex (2,3,4),false,(70911/125000)⟩,
   ⟨areaIndex (2,4,5),false,(68059/125000)⟩, ⟨areaIndex (1,2,5),true,(91413/200000)⟩, ⟨areaIndex (3,4,5),false,(163099/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 242, 20, 250, 258, 2],⟨areaIndex (2,5,8),true,(15837/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[2, 243, 21, 251, 34, 24],⟨areaIndex (5,8,9),true,(41803/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 244, 246, 248, 20, 12, 5],⟨areaIndex (1,2,8),true,(432797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[3, 245, 247, 249, 30, 31, 257],⟨areaIndex (2,8,9),true,(26999/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,7, true⟩,[4, 246, 248, 250, 28, 19],⟨areaIndex (3,7,8),true,(80809/500000)⟩⟩, .regular ⟨.polynomial 26,[247, 9],⟨areaIndex (3,5,9),true,(28723/40000)⟩⟩,
   .regular ⟨.polynomial 0,[9, 270, 263],⟨areaIndex (1,2,3),true,(235203/500000)⟩⟩, .regular ⟨.polynomial 1,[4, 269, 262],⟨areaIndex (1,2,4),true,(618797/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[263, 7, 254],⟨areaIndex (2,4,5),true,(13731/31250)⟩⟩, .regular ⟨.polynomial 41,[259, 4, 251],⟨areaIndex (3,5,7),true,(173809/500000)⟩⟩,
   .regular ⟨.polynomial 42,[212, 0, 35],⟨areaIndex (5,7,9),false,(326169/1000000)⟩⟩, .regular ⟨.polynomial 27,[257, 32, 9],⟨areaIndex (4,5,9),true,(406141/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(406141/1000000)⟩, ⟨areaIndex (5,7,9),false,(326169/1000000)⟩, ⟨areaIndex (3,5,7),true,(173809/500000)⟩,
   ⟨areaIndex (2,4,5),true,(13731/31250)⟩, ⟨areaIndex (1,2,4),true,(618797/1000000)⟩, ⟨areaIndex (1,2,3),true,(235203/500000)⟩,
   ⟨areaIndex (3,5,9),true,(28723/40000)⟩, ⟨areaIndex (3,7,8),true,(80809/500000)⟩, ⟨areaIndex (2,8,9),true,(26999/200000)⟩,
   ⟨areaIndex (1,2,8),true,(432797/1000000)⟩, ⟨areaIndex (5,8,9),true,(41803/200000)⟩, ⟨areaIndex (2,5,8),true,(15837/62500)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 33,[22, 268, 279, 270, 252],⟨areaIndex (2,5,9),true,(84671/500000)⟩⟩, .regular ⟨.polynomial 34,[5, 267, 280, 35, 19],⟨areaIndex (2,4,9),true,(20607/125000)⟩⟩,
   .regular ⟨.polynomial 29,[264, 37, 8, 256, 15],⟨areaIndex (5,8,9),true,(209241/1000000)⟩⟩, .regular ⟨.polynomial 39,[272, 38, 269, 5, 20],⟨areaIndex (3,7,9),true,(58607/500000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 259, 0, 263, 5],⟨areaIndex (3,4,7),true,(99689/500000)⟩⟩, .regular ⟨.polynomial 11,[264, 273, 260, 275, 5, 274, 25],⟨areaIndex (5,7,9),true,(122279/500000)⟩⟩,
   .regular ⟨.polynomial 43,[265, 14, 0, 273, 261, 17, 30],⟨areaIndex (2,7,8),true,(172933/1000000)⟩⟩, .regular ⟨.polynomial 14,[13, 274, 6, 26, 275, 265, 218],⟨areaIndex (4,8,9),true,(52333/500000)⟩⟩,
   .regular ⟨.polynomial 15,[278, 263, 10, 6, 277, 8, 33],⟨areaIndex (2,5,7),true,(35501/100000)⟩⟩, .regular ⟨.polynomial 36,[11, 1, 263, 37, 271, 264, 33],⟨areaIndex (3,7,8),true,(168307/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[279, 3, 0],⟨areaIndex (2,3,8),true,(1357/3125)⟩⟩, .regular ⟨.polynomial 18,[6, 7, 266],⟨areaIndex (3,4,9),true,(51199/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(51199/125000)⟩, ⟨areaIndex (2,3,8),true,(1357/3125)⟩, ⟨areaIndex (3,7,8),true,(168307/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(35501/100000)⟩, ⟨areaIndex (4,8,9),true,(52333/500000)⟩, ⟨areaIndex (2,7,8),true,(172933/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(122279/500000)⟩, ⟨areaIndex (3,4,7),true,(99689/500000)⟩, ⟨areaIndex (3,7,9),true,(58607/500000)⟩,
   ⟨areaIndex (5,8,9),true,(209241/1000000)⟩, ⟨areaIndex (2,4,9),true,(20607/125000)⟩, ⟨areaIndex (2,5,9),true,(84671/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 19,[274, 2, 266],⟨areaIndex (3,5,7),true,(354307/1000000)⟩⟩, .regular ⟨.polynomial 20,[271, 5, 10],⟨areaIndex (4,5,9),true,(406907/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (3,4,9),false,(47323/100000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (4,5,9),false,(94109/200000)⟩⟩,
   .regular ⟨.polynomial 22,[22],⟨areaIndex (3,4,5),false,(81031/500000)⟩⟩, .regular ⟨.polynomial 23,[22],⟨areaIndex (1,2,5),true,(235203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, true⟩,[229, 5, 9, 287, 270, 268],⟨areaIndex (1,2,7),false,(88149/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[230, 6, 10, 288, 230],⟨areaIndex (2,5,7),false,(459693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[5, 275, 16, 15, 290, 23, 19],⟨areaIndex (2,5,7),true,(5648/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[6, 276, 17, 16, 10, 288, 29],⟨areaIndex (2,7,8),true,(88877/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,3,4, true⟩,[7, 277, 18, 17, 7],⟨areaIndex (3,4,7),false,(32877/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,4,5, true⟩,[8, 278, 19, 18, 6, 7],⟨areaIndex (4,5,7),false,(293373/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(293373/1000000)⟩, ⟨areaIndex (3,4,7),false,(32877/125000)⟩, ⟨areaIndex (2,7,8),true,(88877/500000)⟩,
   ⟨areaIndex (2,5,7),true,(5648/15625)⟩, ⟨areaIndex (2,5,7),false,(459693/1000000)⟩, ⟨areaIndex (1,2,7),false,(88149/200000)⟩,
   ⟨areaIndex (1,2,5),true,(235203/500000)⟩, ⟨areaIndex (3,4,5),false,(81031/500000)⟩, ⟨areaIndex (4,5,9),false,(94109/200000)⟩,
   ⟨areaIndex (3,4,9),false,(47323/100000)⟩, ⟨areaIndex (4,5,9),true,(406907/1000000)⟩, ⟨areaIndex (3,5,7),true,(354307/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,3, false⟩,[238, 18, 20, 11, 301, 272],⟨areaIndex (1,3,7),false,(260289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[1, 279, 281, 283, 303, 302, 0],⟨areaIndex (1,3,8),true,(320613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,7, true⟩,[2, 280, 282, 284, 21, 13],⟨areaIndex (3,7,8),true,(175519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[3, 281, 283, 285, 3],⟨areaIndex (4,5,8),false,(107373/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[297, 6, 1],⟨areaIndex (2,3,8),true,(446273/1000000)⟩⟩, .regular ⟨.polynomial 41,[291, 2, 283],⟨areaIndex (3,5,7),true,(361519/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[0, 26, 24],⟨areaIndex (3,5,9),true,(723291/1000000)⟩⟩, .regular ⟨.polynomial 42,[245, 1, 27],⟨areaIndex (5,7,9),false,(77101/250000)⟩⟩,
   .regular ⟨.polynomial 46,[14, 298, 311, 11, 13],⟨areaIndex (2,5,9),true,(175531/1000000)⟩⟩, .regular ⟨.polynomial 39,[302, 27, 299, 3, 13],⟨areaIndex (3,7,9),true,(61307/500000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 289, 0, 293, 2],⟨areaIndex (3,4,7),true,(10997/50000)⟩⟩, .regular ⟨.polynomial 30,[5, 290, 1, 294, 12],⟨areaIndex (5,7,9),true,(51579/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(51579/200000)⟩, ⟨areaIndex (3,4,7),true,(10997/50000)⟩, ⟨areaIndex (3,7,9),true,(61307/500000)⟩,
   ⟨areaIndex (2,5,9),true,(175531/1000000)⟩, ⟨areaIndex (5,7,9),false,(77101/250000)⟩, ⟨areaIndex (3,5,9),true,(723291/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(361519/1000000)⟩, ⟨areaIndex (2,3,8),true,(446273/1000000)⟩, ⟨areaIndex (4,5,8),false,(107373/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(175519/1000000)⟩, ⟨areaIndex (1,3,8),true,(320613/1000000)⟩, ⟨areaIndex (1,3,7),false,(260289/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 47,[10, 303, 310, 7, 273],⟨areaIndex (3,4,8),true,(60453/500000)⟩⟩, .regular ⟨.polynomial 48,[0, 291, 299, 293, 9],⟨areaIndex (3,7,8),true,(23159/125000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 305, 5, 1, 306, 296, 249],⟨areaIndex (4,8,9),true,(107097/1000000)⟩⟩, .regular ⟨.polynomial 49,[294, 301, 5, 297, 27, 293, 16],⟨areaIndex (5,8,9),true,(110533/500000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 6, 295],⟨areaIndex (3,4,9),true,(217777/500000)⟩⟩, .regular ⟨.polynomial 19,[303, 3, 295],⟨areaIndex (3,5,7),true,(46409/125000)⟩⟩,
   .regular ⟨.polynomial 40,[0, 8, 6],⟨areaIndex (3,5,9),true,(751781/1000000)⟩⟩, .regular ⟨.polynomial 20,[301, 4, 3],⟨areaIndex (4,5,9),true,(421163/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (3,4,9),false,(229487/500000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(444583/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (3,4,5),false,(32089/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,4,5, true⟩,[2, 302, 13, 12, 0, 1],⟨areaIndex (4,5,7),false,(130869/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(130869/500000)⟩, ⟨areaIndex (3,4,5),false,(32089/250000)⟩, ⟨areaIndex (4,5,9),false,(444583/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(229487/500000)⟩, ⟨areaIndex (4,5,9),true,(421163/1000000)⟩, ⟨areaIndex (3,5,9),true,(751781/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(46409/125000)⟩, ⟨areaIndex (3,4,9),true,(217777/500000)⟩, ⟨areaIndex (5,8,9),true,(110533/500000)⟩,
   ⟨areaIndex (4,8,9),true,(107097/1000000)⟩, ⟨areaIndex (3,7,8),true,(23159/125000)⟩, ⟨areaIndex (3,4,8),true,(60453/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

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
  exact false_of_endpoints (l := 307) (u := 0)
    (index := areaIndex (4,5,7)) (low := (279/1000))
    (high := (130869/500000)) hb24
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmmppmmStage1
