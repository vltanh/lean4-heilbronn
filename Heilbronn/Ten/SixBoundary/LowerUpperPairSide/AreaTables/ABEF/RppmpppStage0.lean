module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rppmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((61429/500000),(139439/500000)), ((64719/500000),(109963/200000)), ((456573/1000000),(4407/5000)), ((42731/100000),(907/1000)), ((187223/1000000),(568249/1000000)), ((165549/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((14939/62500),(698189/1000000)), ((288077/1000000),(166329/250000)), ((395841/1000000),(175201/200000)), ((130999/250000),(870989/1000000)), ((316359/500000),(1)), ((61429/500000),(91983/125000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (1,4,7) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (0,7,9) false, Bracket.fact (0,3,8) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(573817147171/1000000000000)⟩, ⟨areaIndex (2,5,9),false,(109925329259/125000000000)⟩, ⟨areaIndex (2,4,5),false,(124438165101/200000000000)⟩,
   ⟨areaIndex (2,3,8),false,(1359253271/2500000000)⟩, ⟨areaIndex (2,3,5),false,(957538711/1000000000)⟩, ⟨areaIndex (1,4,5),false,(568249/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(493981133/500000000)⟩, ⟨areaIndex (0,3,5),false,(438571/500000)⟩, ⟨areaIndex (0,2,4),false,(421463447221/500000000000)⟩,
   ⟨areaIndex (0,1,8),false,(113970006371/200000000000)⟩, ⟨areaIndex (0,1,5),false,(48226582873/100000000000)⟩, ⟨areaIndex (0,1,4),false,(138738959263/250000000000)⟩,
   ⟨areaIndex (0,1,3),false,(62422889743/100000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(216732681/500000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(217264062147/1000000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(102760526341/1000000000000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,5),true,(250597852791/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(3814572107/10000000000)⟩, ⟨areaIndex (0,2,3),true,(65465640749/250000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,7) true false
      [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((1),[]), ((1),[3, 8])] (573817147171/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (109925329259/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (124438165101/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (1359253271/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (957538711/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (568249/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (493981133/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (438571/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (421463447221/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (113970006371/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (48226582873/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (138738959263/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (62422889743/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (216732681/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (217264062147/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,5) true true
      [((-1),[4, 5]), ((1),[0, 4])] (102760526341/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (250597852791/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (3814572107/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (65465640749/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,4,5,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,3,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 7 2 3 5 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 8 1 4 5 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 4 0 3 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 4 0 5 7 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 5 0 1 4 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 5 1 3 4 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 4 7 1 2 3 5

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,1,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,3,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (1,4,5,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,3,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,5,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,5,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,5,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,1,4) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,1,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,3,4) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (1,4,5) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,5,8) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (2,4,5) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,5,8) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (3,4,7) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨7,0,3,4,8⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨8,0,1,3,5⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨8,0,3,4,7⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨8,1,2,4,7⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 0 4 1 2 3 5

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 2 4 0 3 5 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 2 5 0 1 7 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 2 5 1 3 7 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 4 7 0 1 2 3

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 5 7 0 1 2 3

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (0,1,4,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,1,5,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,2,7,8)

def clause53 : Clause := [(relation53.index facts false).getD []]

def terms54 : SignedPoly := [((-1),[(0,1,5),(0,5,7)]), ((-1023/1000),[(0,1,5)]), ((1023/1000),[(0,1,7)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 7) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms55 : SignedPoly := [((-1),[(0,5,7),(0,1,5)]), ((1023/1000),[(0,5,7)]), ((-1023/1000),[(1,5,7)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation56 : Relation := .fan (2,3,5) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨7,0,1,3,8⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   clause54_holds S hs,
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 35, 15],⟨areaIndex (0,3,8),false,(283439/500000)⟩⟩, .regular ⟨.polynomial 1,[48, 42, 47, 45, 9],⟨areaIndex (0,1,3),true,(81621/500000)⟩⟩,
   .regular ⟨.polynomial 2,[43, 36, 41, 38, 1],⟨areaIndex (0,4,7),true,(16139/125000)⟩⟩, .regular ⟨.polynomial 3,[50, 33, 48, 36, 15],⟨areaIndex (1,2,5),true,(469/4000)⟩⟩,
   .regular ⟨.polynomial 4,[47, 25, 46, 27, 6],⟨areaIndex (0,2,7),true,(47237/500000)⟩⟩, .regular ⟨.polynomial 5,[49, 20, 43, 30, 12],⟨areaIndex (2,3,8),true,(24851/100000)⟩⟩,
   .regular ⟨.polynomial 6,[47, 21, 44, 24, 13],⟨areaIndex (3,4,8),true,(103163/1000000)⟩⟩, .regular ⟨.polynomial 7,[48, 20, 4, 0, 7],⟨areaIndex (0,4,8),true,(13569/100000)⟩⟩,
   .regular ⟨.polynomial 8,[50, 23, 48, 28, 12],⟨areaIndex (0,5,8),true,(226551/1000000)⟩⟩, .regular ⟨.polynomial 9,[5, 25, 39, 30, 13],⟨areaIndex (1,5,7),true,(101567/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[35, 44, 25, 5, 30, 49, 13],⟨areaIndex (0,5,7),true,(182591/1000000)⟩⟩, .regular ⟨.polynomial 11,[40, 45, 1, 3, 39, 2, 20],⟨areaIndex (4,5,7),true,(10669/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(10669/100000)⟩, ⟨areaIndex (0,5,7),true,(182591/1000000)⟩, ⟨areaIndex (1,5,7),true,(101567/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(226551/1000000)⟩, ⟨areaIndex (0,4,8),true,(13569/100000)⟩, ⟨areaIndex (3,4,8),true,(103163/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(24851/100000)⟩, ⟨areaIndex (0,2,7),true,(47237/500000)⟩, ⟨areaIndex (1,2,5),true,(469/4000)⟩,
   ⟨areaIndex (0,4,7),true,(16139/125000)⟩, ⟨areaIndex (0,1,3),true,(81621/500000)⟩, ⟨areaIndex (0,3,8),false,(283439/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[51, 39, 46, 43, 50, 40, 23],⟨areaIndex (3,7,8),true,(6749/50000)⟩⟩, .regular ⟨.polynomial 13,[2, 40, 47, 42, 4, 41, 24],⟨areaIndex (5,7,8),true,(115319/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[60, 35, 42, 56, 11, 10, 16],⟨areaIndex (0,1,7),true,(10349/100000)⟩⟩, .regular ⟨.polynomial 15,[46, 36, 32, 11, 43, 40, 17],⟨areaIndex (1,3,7),true,(221101/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[49, 4, 41, 44, 12, 33, 22],⟨areaIndex (2,4,7),true,(54241/500000)⟩⟩, .regular ⟨.polynomial 17,[2, 51, 43],⟨areaIndex (0,1,8),true,(28949/100000)⟩⟩,
   .regular ⟨.polynomial 18,[25, 9, 33],⟨areaIndex (0,3,8),false,(557591/1000000)⟩⟩, .regular ⟨.polynomial 19,[58, 53, 6],⟨areaIndex (0,3,8),true,(16049/50000)⟩⟩,
   .regular ⟨.polynomial 20,[48, 10, 8],⟨areaIndex (1,4,5),true,(301257/1000000)⟩⟩, .regular ⟨.polynomial 21,[15, 43, 14],⟨areaIndex (2,3,4),true,(444673/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 43, 10],⟨areaIndex (2,4,5),true,(77043/250000)⟩⟩, .regular ⟨.polynomial 23,[44, 42, 9],⟨areaIndex (2,5,8),true,(301319/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(301319/1000000)⟩, ⟨areaIndex (2,4,5),true,(77043/250000)⟩, ⟨areaIndex (2,3,4),true,(444673/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(301257/1000000)⟩, ⟨areaIndex (0,3,8),true,(16049/50000)⟩, ⟨areaIndex (0,3,8),false,(557591/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(28949/100000)⟩, ⟨areaIndex (2,4,7),true,(54241/500000)⟩, ⟨areaIndex (1,3,7),true,(221101/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(10349/100000)⟩, ⟨areaIndex (5,7,8),true,(115319/1000000)⟩, ⟨areaIndex (3,7,8),true,(6749/50000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[39, 11, 10],⟨areaIndex (3,5,7),true,(343299/1000000)⟩⟩, .regular ⟨.polynomial 25,[43],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (2,4,5),false,(555327/1000000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (2,3,4),false,(172957/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[37, 54, 62, 13, 65, 7, 42],⟨areaIndex (4,5,7),true,(6429/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,2, false⟩,[36, 4, 18, 68, 76, 62, 25],⟨areaIndex (1,2,7),true,(95571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[37, 45, 21, 10, 42, 40],⟨areaIndex (0,1,8),false,(101219/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[38, 46, 22, 11, 38],⟨areaIndex (0,5,8),false,(231581/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[39, 47, 23, 12, 79, 65, 28],⟨areaIndex (1,2,8),true,(50937/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[40, 48, 24, 13, 31, 63],⟨areaIndex (1,3,8),true,(271269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[41, 49, 25, 14, 79, 40],⟨areaIndex (1,5,8),false,(511819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[42, 50, 26, 15, 79, 60],⟨areaIndex (2,3,8),true,(11269/40000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(11269/40000)⟩, ⟨areaIndex (1,5,8),false,(511819/1000000)⟩, ⟨areaIndex (1,3,8),true,(271269/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(50937/500000)⟩, ⟨areaIndex (0,5,8),false,(231581/500000)⟩, ⟨areaIndex (0,1,8),false,(101219/200000)⟩,
   ⟨areaIndex (1,2,7),true,(95571/1000000)⟩, ⟨areaIndex (4,5,7),true,(6429/50000)⟩, ⟨areaIndex (2,3,4),false,(172957/250000)⟩,
   ⟨areaIndex (2,4,5),false,(555327/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,7),true,(343299/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[43, 51, 27, 16, 78, 10],⟨areaIndex (2,5,8),false,(452359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[44, 52, 28, 17, 78, 55],⟨areaIndex (3,4,8),true,(53807/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[19, 25, 72, 77, 79, 30],⟨areaIndex (0,4,7),true,(138383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[44, 10, 29, 67, 72, 17, 64],⟨areaIndex (2,3,7),true,(31777/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[45, 11, 30, 68, 7, 62, 16],⟨areaIndex (2,7,8),true,(129101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[6, 27, 67, 31, 51, 9],⟨areaIndex (0,5,7),false,(78169/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[14, 4, 64, 6, 12, 26, 70],⟨areaIndex (1,7,8),true,(5531/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[15, 5, 65, 7, 15],⟨areaIndex (2,3,8),false,(245607/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[18, 19, 65, 4, 40, 74],⟨areaIndex (1,5,7),true,(57769/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[19, 20, 66, 5, 23, 18],⟨areaIndex (2,4,7),false,(242601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,8, true⟩,[20, 21, 67, 6, 10, 9],⟨areaIndex (2,7,8),false,(12867/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[10, 33, 6, 68, 94, 92, 29],⟨areaIndex (0,1,7),true,(33349/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(33349/250000)⟩, ⟨areaIndex (2,7,8),false,(12867/62500)⟩, ⟨areaIndex (2,4,7),false,(242601/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(57769/500000)⟩, ⟨areaIndex (2,3,8),false,(245607/500000)⟩, ⟨areaIndex (1,7,8),true,(5531/50000)⟩,
   ⟨areaIndex (0,5,7),false,(78169/200000)⟩, ⟨areaIndex (2,7,8),true,(129101/1000000)⟩, ⟨areaIndex (2,3,7),true,(31777/125000)⟩,
   ⟨areaIndex (0,4,7),true,(138383/1000000)⟩, ⟨areaIndex (3,4,8),true,(53807/500000)⟩, ⟨areaIndex (2,5,8),false,(452359/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[11, 34, 7, 69, 4, 63],⟨areaIndex (3,7,8),false,(44699/200000)⟩⟩, .regular ⟨.polynomial 27,[83, 35],⟨areaIndex (0,3,5),true,(715169/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 37],⟨areaIndex (1,3,5),true,(15049/20000)⟩⟩, .regular ⟨.polynomial 29,[10, 38],⟨areaIndex (2,3,5),true,(770931/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 13, 80],⟨areaIndex (0,1,4),true,(364779/1000000)⟩⟩, .regular ⟨.polynomial 31,[5, 87, 10],⟨areaIndex (0,1,8),true,(42127/125000)⟩⟩,
   .regular ⟨.polynomial 32,[20, 81, 16],⟨areaIndex (1,3,4),true,(471883/1000000)⟩⟩, .regular ⟨.polynomial 33,[83, 10, 26],⟨areaIndex (1,4,5),true,(168559/500000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 13, 42],⟨areaIndex (1,5,8),true,(341477/1000000)⟩⟩, .regular ⟨.polynomial 34,[22, 14, 43],⟨areaIndex (1,5,7),false,(7147/25000)⟩⟩,
   .regular ⟨.polynomial 35,[41, 79, 29],⟨areaIndex (2,4,5),true,(165031/500000)⟩⟩, .regular ⟨.polynomial 36,[80, 18, 45],⟨areaIndex (2,5,8),true,(16871/50000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(16871/50000)⟩, ⟨areaIndex (2,4,5),true,(165031/500000)⟩, ⟨areaIndex (1,5,7),false,(7147/25000)⟩,
   ⟨areaIndex (1,5,8),true,(341477/1000000)⟩, ⟨areaIndex (1,4,5),true,(168559/500000)⟩, ⟨areaIndex (1,3,4),true,(471883/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(42127/125000)⟩, ⟨areaIndex (0,1,4),true,(364779/1000000)⟩, ⟨areaIndex (2,3,5),true,(770931/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(15049/20000)⟩, ⟨areaIndex (0,3,5),true,(715169/1000000)⟩, ⟨areaIndex (3,7,8),false,(44699/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[22, 47, 73],⟨areaIndex (3,4,7),true,(167797/500000)⟩⟩, .regular ⟨.polynomial 3,[108, 10, 106, 94, 73],⟨areaIndex (1,2,5),true,(62979/500000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 86, 94, 10, 63],⟨areaIndex (1,2,3),true,(94849/1000000)⟩⟩, .regular ⟨.polynomial 39,[11, 22, 27, 84, 26],⟨areaIndex (2,3,7),true,(277939/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[108, 79, 44, 12, 71],⟨areaIndex (2,3,8),true,(309877/1000000)⟩⟩, .regular ⟨.polynomial 8,[107, 80, 15, 5, 39],⟨areaIndex (0,5,8),true,(1167/4000)⟩⟩,
   .regular ⟨.polynomial 9,[4, 41, 15, 87, 40],⟨areaIndex (1,5,7),true,(31207/250000)⟩⟩, .regular ⟨.polynomial 40,[106, 26, 101, 3, 18],⟨areaIndex (0,2,7),true,(5293/31250)⟩⟩,
   .regular ⟨.polynomial 41,[107, 81, 102, 7, 19],⟨areaIndex (0,4,7),true,(35669/200000)⟩⟩, .regular ⟨.polynomial 42,[15, 84, 49, 12, 37],⟨areaIndex (1,3,8),true,(951/3125)⟩⟩,
   .regular ⟨.polynomial 43,[50, 83, 104, 32, 21],⟨areaIndex (0,4,8),true,(35669/200000)⟩⟩, .regular ⟨.polynomial 44,[38, 84, 28, 93, 24],⟨areaIndex (1,4,8),true,(95991/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(95991/1000000)⟩, ⟨areaIndex (0,4,8),true,(35669/200000)⟩, ⟨areaIndex (1,3,8),true,(951/3125)⟩,
   ⟨areaIndex (0,4,7),true,(35669/200000)⟩, ⟨areaIndex (0,2,7),true,(5293/31250)⟩, ⟨areaIndex (1,5,7),true,(31207/250000)⟩,
   ⟨areaIndex (0,5,8),true,(1167/4000)⟩, ⟨areaIndex (2,3,8),true,(309877/1000000)⟩, ⟨areaIndex (2,3,7),true,(277939/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(94849/1000000)⟩, ⟨areaIndex (1,2,5),true,(62979/500000)⟩, ⟨areaIndex (3,4,7),true,(167797/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[9, 109, 20, 19, 10, 113, 78],⟨areaIndex (0,2,4),true,(382991/1000000)⟩⟩, .regular ⟨.polynomial 10,[21, 107, 88, 5, 13, 112, 29],⟨areaIndex (0,5,7),true,(60477/250000)⟩⟩,
   .regular ⟨.polynomial 11,[18, 108, 7, 3, 102, 8, 43],⟨areaIndex (4,5,7),true,(159549/1000000)⟩⟩, .regular ⟨.polynomial 12,[114, 3, 109, 20, 55, 103, 86],⟨areaIndex (3,7,8),true,(74477/500000)⟩⟩,
   .regular ⟨.polynomial 13,[2, 4, 110, 20, 10, 104, 87],⟨areaIndex (5,7,8),true,(147229/1000000)⟩⟩, .regular ⟨.polynomial 46,[27, 99, 92, 4, 57, 18, 49],⟨areaIndex (0,5,8),true,(300757/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[35, 120, 112, 16, 24, 99, 41],⟨areaIndex (0,1,7),true,(156463/1000000)⟩⟩, .regular ⟨.polynomial 48,[3, 17, 36, 27, 9, 100, 42],⟨areaIndex (1,3,7),true,(73141/250000)⟩⟩,
   .regular ⟨.polynomial 49,[127, 19, 17, 11, 124, 108, 34],⟨areaIndex (0,1,3),true,(298759/1000000)⟩⟩, .regular ⟨.polynomial 16,[18, 6, 29, 109, 19, 20, 87],⟨areaIndex (2,4,7),true,(130673/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[129, 57, 19, 8, 1, 103, 24],⟨areaIndex (0,2,3),true,(36141/125000)⟩⟩, .regular ⟨.polynomial 51,[94, 14, 111],⟨areaIndex (0,1,7),false,(283611/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,7),false,(283611/1000000)⟩, ⟨areaIndex (0,2,3),true,(36141/125000)⟩, ⟨areaIndex (2,4,7),true,(130673/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(298759/1000000)⟩, ⟨areaIndex (1,3,7),true,(73141/250000)⟩, ⟨areaIndex (0,1,7),true,(156463/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(300757/1000000)⟩, ⟨areaIndex (5,7,8),true,(147229/1000000)⟩, ⟨areaIndex (3,7,8),true,(74477/500000)⟩,
   ⟨areaIndex (4,5,7),true,(159549/1000000)⟩, ⟨areaIndex (0,5,7),true,(60477/250000)⟩, ⟨areaIndex (0,2,4),true,(382991/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 52,[30, 6, 49],⟨areaIndex (0,1,5),true,(62977/500000)⟩⟩, .regular ⟨.polynomial 53,[17, 119, 44],⟨areaIndex (0,2,8),true,(391477/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[125, 120, 10],⟨areaIndex (0,3,8),true,(167477/500000)⟩⟩, .regular ⟨.polynomial 21,[22, 109, 49],⟨areaIndex (2,3,4),true,(510491/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 109, 13],⟨areaIndex (2,4,5),true,(191611/500000)⟩⟩, .regular ⟨.polynomial 24,[104, 13, 12],⟨areaIndex (3,5,7),true,(389183/1000000)⟩⟩,
   .support 54 ⟨areaIndex (0,1,5), areaIndex (0,5,7), areaIndex (0,1,7), (1023/1000)⟩ [6, 48] ⟨areaIndex (0,1,5),false,(458961/1000000)⟩, .support 55 ⟨areaIndex (0,5,7), areaIndex (0,1,5), areaIndex (1,5,7), (1023/1000)⟩ [17, 0] ⟨areaIndex (1,5,7),true,(133377/1000000)⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (2,4,5),false,(489509/1000000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (2,3,4),false,(308389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[105, 122, 25, 15, 8, 61, 116],⟨areaIndex (2,7,8),true,(14587/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,2, false⟩,[102, 5, 21, 134, 142, 32, 33],⟨areaIndex (1,2,7),true,(24251/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(24251/250000)⟩, ⟨areaIndex (2,7,8),true,(14587/100000)⟩, ⟨areaIndex (2,3,4),false,(308389/500000)⟩,
   ⟨areaIndex (2,4,5),false,(489509/1000000)⟩, ⟨areaIndex (1,5,7),true,(133377/1000000)⟩, ⟨areaIndex (0,1,5),false,(458961/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(389183/1000000)⟩, ⟨areaIndex (2,4,5),true,(191611/500000)⟩, ⟨areaIndex (2,3,4),true,(510491/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(167477/500000)⟩, ⟨areaIndex (0,2,8),true,(391477/1000000)⟩, ⟨areaIndex (0,1,5),true,(62977/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[103, 111, 18, 9, 108, 5],⟨areaIndex (0,1,8),false,(247467/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[104, 112, 19, 10, 12, 103],⟨areaIndex (1,5,8),false,(246293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[105, 113, 20, 11, 15, 46],⟨areaIndex (2,3,8),true,(6501/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[106, 114, 21, 12, 141, 73],⟨areaIndex (2,5,8),false,(437909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[107, 115, 22, 13, 141, 118],⟨areaIndex (3,4,8),true,(13637/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[3, 24, 58, 9, 38, 49, 2],⟨areaIndex (2,3,7),true,(309007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 1, 124, 3, 6, 22, 130],⟨areaIndex (1,7,8),true,(123799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[9, 2, 125, 4, 9],⟨areaIndex (2,3,8),false,(207341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[78, 14, 125, 2, 16, 11],⟨areaIndex (2,4,7),false,(176931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[5, 28, 10, 126, 53, 6],⟨areaIndex (2,3,7),true,(325833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[6, 29, 11, 127, 2, 121],⟨areaIndex (3,7,8),false,(157503/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 141, 4],⟨areaIndex (0,1,7),false,(55627/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,7),false,(55627/200000)⟩, ⟨areaIndex (3,7,8),false,(157503/1000000)⟩, ⟨areaIndex (2,3,7),true,(325833/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(176931/1000000)⟩, ⟨areaIndex (2,3,8),false,(207341/500000)⟩, ⟨areaIndex (1,7,8),true,(123799/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(309007/1000000)⟩, ⟨areaIndex (3,4,8),true,(13637/125000)⟩, ⟨areaIndex (2,5,8),false,(437909/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(6501/20000)⟩, ⟨areaIndex (1,5,8),false,(246293/500000)⟩, ⟨areaIndex (0,1,8),false,(247467/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 56,[2, 129, 18],⟨areaIndex (2,3,5),true,(50501/62500)⟩⟩, .regular ⟨.polynomial 37,[8, 33, 122],⟨areaIndex (3,4,7),true,(7021/20000)⟩⟩,
   .regular ⟨.polynomial 39,[1, 15, 11, 131, 10],⟨areaIndex (2,3,7),true,(169093/500000)⟩⟩, .regular ⟨.polynomial 57,[3, 4, 150, 8, 145],⟨areaIndex (1,3,7),false,(173623/500000)⟩⟩,
   .regular ⟨.polynomial 58,[16, 2, 140, 1, 7],⟨areaIndex (1,3,7),true,(185113/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(185113/500000)⟩, ⟨areaIndex (1,3,7),false,(173623/500000)⟩, ⟨areaIndex (2,3,7),true,(169093/500000)⟩,
   ⟨areaIndex (3,4,7),true,(7021/20000)⟩, ⟨areaIndex (2,3,5),true,(50501/62500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (1,3,7)) (low := (185113/500000))
    (high := (173623/500000)) hb10
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpppStage0
