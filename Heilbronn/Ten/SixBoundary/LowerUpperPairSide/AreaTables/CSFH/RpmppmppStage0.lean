module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rpmppmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmppmppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((24701/200000),(156089/250000)), ((13263/125000),(102733/200000)), ((699047/1000000),(857899/1000000)), ((43259/100000),(95613/125000)), ((699047/1000000),(857899/1000000)), ((65751/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((44853/125000),(163777/250000)), ((81853/250000),(134333/200000)), ((32993/250000),(534041/1000000)), ((283559/500000),(891697/1000000)), ((866377/1000000),(1)), ((30893/250000),(469017/1000000))]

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
   Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) false, Bracket.fact (1,4,7) true,
   Bracket.fact (5,7,9) true, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(277067604391/500000000000)⟩, ⟨areaIndex (2,5,9),false,(628817926799/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(300953/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(857899/1000000)⟩, ⟨areaIndex (2,3,5),false,(104457105811/125000000000)⟩, ⟨areaIndex (2,3,4),false,(300953/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(857899/1000000)⟩, ⟨areaIndex (0,3,8),false,(36370071719/50000000000)⟩, ⟨areaIndex (0,1,4),false,(91073695413/125000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(371182073201/1000000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(94332084771/1000000000000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),true,(699047/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(58771597823/500000000000)⟩,
   ⟨areaIndex (2,3,5),true,(222932395609/500000000000)⟩, ⟨areaIndex (2,3,4),true,(142101/1000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,5),true,(47802244303/100000000000)⟩, ⟨areaIndex (1,3,4),true,(13939314779/62500000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(26283367269/250000000000)⟩, ⟨areaIndex (1,2,4),true,(92691/500000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(67913988399/200000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (277067604391/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (628817926799/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (300953/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (857899/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (104457105811/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (300953/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (857899/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (36370071719/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (91073695413/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (371182073201/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (94332084771/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (699047/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,7) true true
      [((-1),[9]), ((1),[2, 9]), ((1),[3, 8]), ((-1),[2, 3])] (58771597823/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (222932395609/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (142101/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (47802244303/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (13939314779/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,8) true true
      [((-1),[2, 11]), ((1),[1, 11])] (26283367269/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (92691/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (67913988399/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,1,3,5,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 3 2 7 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 4 2 5 7 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 8 1 4 5 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 5 7 2 3 4 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 5 8 2 3 4 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 5 9 2 4 7 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 8 1 2 4 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 8 2 3 4 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,4,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,4,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (2,3,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (2,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,4,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (2,5,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,7,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (3,4,5,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (4,5,7,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def terms29 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (2,3,5) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,3,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,4,8) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,5,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (3,4,5) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 1 4 2 3 7 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 3 5 2 4 7 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,3,5,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def terms43 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   clause29_holds S hbox hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   clause43_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[39, 38, 17],⟨areaIndex (0,3,4),true,(70083/250000)⟩⟩, .regular ⟨.polynomial 1,[7, 30, 14],⟨areaIndex (1,4,8),false,(671899/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 24, 15],⟨areaIndex (2,4,8),false,(671899/1000000)⟩⟩, .regular ⟨.polynomial 3,[45, 35, 44, 40, 11],⟨areaIndex (1,2,5),true,(112247/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 29, 39, 32, 6],⟨areaIndex (1,2,3),true,(50599/500000)⟩⟩, .regular ⟨.polynomial 5,[33, 26, 30, 29, 9],⟨areaIndex (2,4,9),true,(125239/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[46, 22, 5, 31, 11],⟨areaIndex (0,3,9),true,(191561/1000000)⟩⟩, .regular ⟨.polynomial 7,[34, 23, 32, 25, 12],⟨areaIndex (3,5,9),true,(55999/250000)⟩⟩,
   .regular ⟨.polynomial 8,[45, 22, 39, 32, 14],⟨areaIndex (2,4,7),true,(34017/250000)⟩⟩, .regular ⟨.polynomial 9,[43, 22, 39, 27, 15],⟨areaIndex (3,4,8),true,(114911/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[43, 23, 42, 25, 10],⟨areaIndex (1,5,8),true,(196699/1000000)⟩⟩, .regular ⟨.polynomial 11,[38, 24, 35, 26, 11],⟨areaIndex (2,5,8),true,(192149/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(192149/1000000)⟩, ⟨areaIndex (1,5,8),true,(196699/1000000)⟩, ⟨areaIndex (3,4,8),true,(114911/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(34017/250000)⟩, ⟨areaIndex (3,5,9),true,(55999/250000)⟩, ⟨areaIndex (0,3,9),true,(191561/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(125239/1000000)⟩, ⟨areaIndex (1,2,3),true,(50599/500000)⟩, ⟨areaIndex (1,2,5),true,(112247/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(671899/1000000)⟩, ⟨areaIndex (1,4,8),false,(671899/1000000)⟩, ⟨areaIndex (0,3,4),true,(70083/250000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[32, 5, 21, 52, 31, 51, 19],⟨areaIndex (2,7,9),true,(103577/1000000)⟩⟩, .regular ⟨.polynomial 13,[24, 50, 33, 45, 1, 44, 11],⟨areaIndex (2,5,7),true,(74157/500000)⟩⟩,
   .regular ⟨.polynomial 14,[46, 34, 28, 50, 45, 2, 11],⟨areaIndex (1,5,7),true,(16631/100000)⟩⟩, .regular ⟨.polynomial 15,[43, 25, 31, 1, 40, 29, 17],⟨areaIndex (3,5,7),true,(175959/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[32, 4, 10, 31, 41, 29, 21],⟨areaIndex (5,8,9),true,(126817/1000000)⟩⟩, .regular ⟨.polynomial 17,[8, 0, 37, 29, 40, 27, 18],⟨areaIndex (4,7,8),true,(123601/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[55, 29, 50, 38, 14, 0, 21],⟨areaIndex (1,7,8),true,(223/2000)⟩⟩, .regular ⟨.polynomial 19,[47, 28, 35, 39, 44, 1, 21],⟨areaIndex (3,7,8),true,(22169/200000)⟩⟩,
   .regular ⟨.polynomial 20,[26, 9, 33],⟨areaIndex (1,4,8),false,(2841/5000)⟩⟩, .regular ⟨.polynomial 21,[52, 2, 3],⟨areaIndex (1,4,8),true,(328101/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[48, 42, 2],⟨areaIndex (2,3,8),true,(80347/250000)⟩⟩, .regular ⟨.polynomial 23,[26, 11, 36],⟨areaIndex (2,4,8),false,(2291/4000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(2291/4000)⟩, ⟨areaIndex (2,3,8),true,(80347/250000)⟩, ⟨areaIndex (1,4,8),true,(328101/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(2841/5000)⟩, ⟨areaIndex (3,7,8),true,(22169/200000)⟩, ⟨areaIndex (1,7,8),true,(223/2000)⟩,
   ⟨areaIndex (4,7,8),true,(123601/1000000)⟩, ⟨areaIndex (5,8,9),true,(126817/1000000)⟩, ⟨areaIndex (3,5,7),true,(175959/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(16631/100000)⟩, ⟨areaIndex (2,5,7),true,(74157/500000)⟩, ⟨areaIndex (2,7,9),true,(103577/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[15, 44, 6],⟨areaIndex (2,4,8),true,(352669/1000000)⟩⟩, .regular ⟨.polynomial 25,[11, 12, 35],⟨areaIndex (2,5,9),true,(344891/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[46, 13, 35],⟨areaIndex (2,8,9),true,(289577/1000000)⟩⟩, .regular ⟨.polynomial 27,[17, 42, 40],⟨areaIndex (3,4,5),true,(300911/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[41, 10, 39],⟨areaIndex (4,5,7),true,(309601/1000000)⟩⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (4,5,9),false,(655109/1000000)⟩⟩,
   .support 30 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [3, 6] ⟨areaIndex (2,4,9),true,(2549/20000)⟩, .regular ⟨.polynomial 31,[3],⟨areaIndex (2,3,5),false,(699089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[38, 3, 17, 63, 27, 60, 59],⟨areaIndex (2,3,7),true,(14649/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[39, 4, 18, 64, 70, 57],⟨areaIndex (2,4,7),true,(3567/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[40, 47, 23, 12, 68, 6],⟨areaIndex (3,4,8),true,(139259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[14, 17, 16, 66, 70, 4, 8],⟨areaIndex (2,7,9),true,(65967/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(65967/500000)⟩, ⟨areaIndex (3,4,8),true,(139259/1000000)⟩, ⟨areaIndex (2,4,7),true,(3567/25000)⟩,
   ⟨areaIndex (2,3,7),true,(14649/100000)⟩, ⟨areaIndex (2,3,5),false,(699089/1000000)⟩, ⟨areaIndex (2,4,9),true,(2549/20000)⟩,
   ⟨areaIndex (4,5,9),false,(655109/1000000)⟩, ⟨areaIndex (4,5,7),true,(309601/1000000)⟩, ⟨areaIndex (3,4,5),true,(300911/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(289577/1000000)⟩, ⟨areaIndex (2,5,9),true,(344891/1000000)⟩, ⟨areaIndex (2,4,8),true,(352669/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[39, 49, 24, 11, 39],⟨areaIndex (2,5,8),false,(41223/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[40, 50, 25, 12, 62, 53, 29],⟨areaIndex (3,8,9),true,(2937/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[14, 20, 58, 4, 34, 70, 27],⟨areaIndex (1,5,7),true,(227747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[15, 21, 59, 5, 63, 27],⟨areaIndex (2,5,7),true,(80687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[16, 22, 60, 6, 8, 12, 55],⟨areaIndex (3,5,7),false,(67879/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[42, 51, 5, 1, 18, 56, 3],⟨areaIndex (3,7,8),true,(140597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, true⟩,[42, 55, 57, 7, 76, 48],⟨areaIndex (1,4,8),false,(133127/250000)⟩⟩, .regular ⟨.polynomial 32,[24, 54],⟨areaIndex (1,4,5),true,(14227/20000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 4, 28],⟨areaIndex (2,3,5),true,(483823/1000000)⟩⟩, .regular ⟨.polynomial 34,[12, 65, 3],⟨areaIndex (2,3,8),true,(380087/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[12, 66, 28],⟨areaIndex (2,4,8),true,(359281/1000000)⟩⟩, .regular ⟨.polynomial 36,[7, 11, 57],⟨areaIndex (2,5,9),true,(96577/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(96577/250000)⟩, ⟨areaIndex (2,4,8),true,(359281/1000000)⟩, ⟨areaIndex (2,3,8),true,(380087/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(483823/1000000)⟩, ⟨areaIndex (1,4,5),true,(14227/20000)⟩, ⟨areaIndex (1,4,8),false,(133127/250000)⟩,
   ⟨areaIndex (3,7,8),true,(140597/1000000)⟩, ⟨areaIndex (3,5,7),false,(67879/200000)⟩, ⟨areaIndex (2,5,7),true,(80687/500000)⟩,
   ⟨areaIndex (1,5,7),true,(227747/1000000)⟩, ⟨areaIndex (3,8,9),true,(2937/20000)⟩, ⟨areaIndex (2,5,8),false,(41223/100000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 37,[13, 63, 61],⟨areaIndex (3,4,5),true,(325259/1000000)⟩⟩, .regular ⟨.polynomial 5,[77, 1, 74, 73, 17],⟨areaIndex (2,4,9),true,(171517/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[74, 66, 0, 1, 20],⟨areaIndex (2,3,4),true,(92197/500000)⟩⟩, .regular ⟨.polynomial 11,[6, 64, 75, 66, 51],⟨areaIndex (2,5,8),true,(198519/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 65, 5, 67, 15],⟨areaIndex (3,4,8),true,(166803/1000000)⟩⟩, .regular ⟨.polynomial 40,[11, 90, 73, 87, 7, 84, 10],⟨areaIndex (2,3,7),true,(154277/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[65, 91, 74, 10, 2, 85, 11],⟨areaIndex (2,5,7),true,(2391/12500)⟩⟩, .regular ⟨.polynomial 41,[21, 70, 75, 6, 8, 39, 23],⟨areaIndex (4,7,8),true,(3817/25000)⟩⟩,
   .regular ⟨.polynomial 15,[5, 66, 72, 1, 81, 27, 15],⟨areaIndex (2,4,9),true,(187777/1000000)⟩⟩, .regular ⟨.polynomial 15,[6, 67, 73, 2, 82, 28, 59],⟨areaIndex (3,5,7),true,(105881/500000)⟩⟩,
   .regular ⟨.polynomial 42,[4, 3, 0],⟨areaIndex (2,3,5),true,(557319/1000000)⟩⟩, .regular ⟨.polynomial 24,[25, 79, 3],⟨areaIndex (2,4,8),true,(9709/25000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(9709/25000)⟩, ⟨areaIndex (2,3,5),true,(557319/1000000)⟩, ⟨areaIndex (3,5,7),true,(105881/500000)⟩,
   ⟨areaIndex (2,4,9),true,(187777/1000000)⟩, ⟨areaIndex (4,7,8),true,(3817/25000)⟩, ⟨areaIndex (2,5,7),true,(2391/12500)⟩,
   ⟨areaIndex (2,3,7),true,(154277/1000000)⟩, ⟨areaIndex (3,4,8),true,(166803/1000000)⟩, ⟨areaIndex (2,5,8),true,(198519/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(92197/500000)⟩, ⟨areaIndex (2,4,9),true,(171517/1000000)⟩, ⟨areaIndex (3,4,5),true,(325259/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 27,[7, 75, 73],⟨areaIndex (3,4,5),true,(352803/1000000)⟩⟩, .regular ⟨.polynomial 28,[74, 5, 72],⟨areaIndex (4,5,7),true,(8467/25000)⟩⟩,
   .regular ⟨.polynomial 43,[5],⟨areaIndex (2,4,5),false,(812223/1000000)⟩⟩, .regular ⟨.polynomial 31,[2],⟨areaIndex (2,3,5),false,(647197/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[5],⟨areaIndex (3,4,5),false,(442681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[71, 3, 26, 96, 60, 14, 6],⟨areaIndex (2,3,7),true,(172729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[72, 4, 27, 97, 103, 90],⟨areaIndex (2,4,7),true,(37241/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[3, 9, 12, 1, 3],⟨areaIndex (2,5,7),false,(131353/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[5, 81, 16, 8, 17, 7],⟨areaIndex (3,4,8),true,(47451/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,7, true⟩,[4, 82, 84, 0, 3, 2, 1],⟨areaIndex (2,7,8),false,(10593/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(10593/125000)⟩, ⟨areaIndex (3,4,8),true,(47451/250000)⟩, ⟨areaIndex (2,5,7),false,(131353/500000)⟩,
   ⟨areaIndex (2,4,7),true,(37241/250000)⟩, ⟨areaIndex (2,3,7),true,(172729/1000000)⟩, ⟨areaIndex (3,4,5),false,(442681/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(647197/1000000)⟩, ⟨areaIndex (2,4,5),false,(812223/1000000)⟩, ⟨areaIndex (4,5,7),true,(8467/25000)⟩,
   ⟨areaIndex (3,4,5),true,(352803/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  exact false_of_endpoints (l := 90) (u := 0)
    (index := areaIndex (2,7,8)) (low := (93/1000))
    (high := (10593/125000)) hb6
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmppmppStage0
