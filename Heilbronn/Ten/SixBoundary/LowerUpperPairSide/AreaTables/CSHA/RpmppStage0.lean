module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rpmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RpmppStage0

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) true, Bracket.fact (2,4,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,4,5),false,(87253/100000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (1,5,9),false,(76497038633/78500000000)⟩, ⟨areaIndex (1,3,5),false,(495078719/500000000)⟩, ⟨areaIndex (0,5,9),false,(878701/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(878701/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,1,3),false,(818980441199/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(12747/100000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,3),true,(57734733/250000000)⟩, ⟨areaIndex (0,1,9),true,(20199922179/200000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(76245780327/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (35729857/39250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (87253/100000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (76497038633/78500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (878701/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (878701/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (818980441199/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (12747/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (57734733/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (20199922179/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (76245780327/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,5,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (2,4,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,3,5,7,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,2,5,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,0,5,7,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 3 2 5 7 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 4 5 7 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 5 0 3 7 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 7 0 1 3 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 5 9 0 2 3 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 7 8 0 3 5 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 8 2 4 5 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 8 9 0 3 5 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,2,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,5,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,4,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,7,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (2,3,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (2,7,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def terms29 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (0,2,4) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,3,4) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,8,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 0 3 5 7 8 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 5 9 0 1 3 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,5,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (0,5,7,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def terms45 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation47 : Relation := .fan (0,3,5) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (2,3,5) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨5,0,2,3,7⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨7,0,5,8,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨7,2,5,8,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 7 8 2 3 4 5

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,2,5,9)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (2,5,7,8)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (2,5,7,9)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (0,5,7) 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (0,5,9) 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨8,0,5,7,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,3,5,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (0,3,7,8)

def clause62 : Clause := [(relation62.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62]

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
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   clause45_holds S hs,
   clause46_holds S hs,
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 37, 10],⟨areaIndex (0,8,9),false,(692701/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 27, 16],⟨areaIndex (2,5,7),false,(68653/100000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 26, 16],⟨areaIndex (2,4,8),false,(68653/100000)⟩⟩, .regular ⟨.polynomial 3,[52, 46, 50, 48, 11],⟨areaIndex (0,2,5),true,(13129/125000)⟩⟩,
   .regular ⟨.polynomial 4,[46, 40, 45, 42, 10],⟨areaIndex (0,7,9),true,(5149/50000)⟩⟩, .regular ⟨.polynomial 5,[54, 28, 1, 38, 12],⟨areaIndex (1,2,5),true,(53537/500000)⟩⟩,
   .regular ⟨.polynomial 6,[36, 31, 35, 32, 7],⟨areaIndex (2,3,7),true,(11473/100000)⟩⟩, .regular ⟨.polynomial 7,[37, 30, 35, 34, 9],⟨areaIndex (2,4,9),true,(158489/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[35, 21, 34, 22, 5],⟨areaIndex (4,5,7),true,(10661/100000)⟩⟩, .regular ⟨.polynomial 9,[56, 32, 45, 3, 12],⟨areaIndex (0,2,5),true,(71243/500000)⟩⟩,
   .regular ⟨.polynomial 10,[37, 28, 33, 31, 12],⟨areaIndex (4,5,9),true,(133709/1000000)⟩⟩, .regular ⟨.polynomial 11,[38, 23, 35, 2, 9],⟨areaIndex (4,5,8),true,(108453/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(108453/1000000)⟩, ⟨areaIndex (4,5,9),true,(133709/1000000)⟩, ⟨areaIndex (0,2,5),true,(71243/500000)⟩,
   ⟨areaIndex (4,5,7),true,(10661/100000)⟩, ⟨areaIndex (2,4,9),true,(158489/1000000)⟩, ⟨areaIndex (2,3,7),true,(11473/100000)⟩,
   ⟨areaIndex (1,2,5),true,(53537/500000)⟩, ⟨areaIndex (0,7,9),true,(5149/50000)⟩, ⟨areaIndex (0,2,5),true,(13129/125000)⟩,
   ⟨areaIndex (2,4,8),false,(68653/100000)⟩, ⟨areaIndex (2,5,7),false,(68653/100000)⟩, ⟨areaIndex (0,8,9),false,(692701/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[36, 23, 35, 24, 10],⟨areaIndex (5,8,9),true,(10661/100000)⟩⟩, .regular ⟨.polynomial 13,[59, 36, 49, 46, 16],⟨areaIndex (0,2,9),true,(1727/12500)⟩⟩,
   .regular ⟨.polynomial 14,[50, 23, 9, 1, 13],⟨areaIndex (5,7,9),true,(109023/1000000)⟩⟩, .regular ⟨.polynomial 15,[40, 56, 0, 60, 38, 57, 21],⟨areaIndex (2,7,9),true,(131633/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[28, 8, 25, 43, 3, 42, 13],⟨areaIndex (5,7,9),true,(129923/1000000)⟩⟩, .regular ⟨.polynomial 17,[59, 40, 34, 7, 58, 42, 19],⟨areaIndex (0,7,9),true,(107457/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[66, 43, 61, 52, 65, 11, 22],⟨areaIndex (0,2,7),true,(118927/1000000)⟩⟩, .regular ⟨.polynomial 19,[64, 2, 61, 42, 0, 37, 24],⟨areaIndex (2,3,7),true,(15023/125000)⟩⟩,
   .regular ⟨.polynomial 20,[63, 29, 38, 55, 61, 32, 25],⟨areaIndex (3,7,8),true,(93137/1000000)⟩⟩, .regular ⟨.polynomial 21,[48, 30, 10, 43, 13, 33, 21],⟨areaIndex (4,7,8),true,(6297/62500)⟩⟩,
   .regular ⟨.polynomial 22,[65, 31, 60, 38, 64, 9, 21],⟨areaIndex (3,5,7),true,(28989/200000)⟩⟩, .regular ⟨.polynomial 23,[4, 63, 49],⟨areaIndex (0,2,4),true,(304927/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(304927/1000000)⟩, ⟨areaIndex (3,5,7),true,(28989/200000)⟩, ⟨areaIndex (4,7,8),true,(6297/62500)⟩,
   ⟨areaIndex (3,7,8),true,(93137/1000000)⟩, ⟨areaIndex (2,3,7),true,(15023/125000)⟩, ⟨areaIndex (0,2,7),true,(118927/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(107457/1000000)⟩, ⟨areaIndex (5,7,9),true,(129923/1000000)⟩, ⟨areaIndex (2,7,9),true,(131633/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(109023/1000000)⟩, ⟨areaIndex (0,2,9),true,(1727/12500)⟩, ⟨areaIndex (5,8,9),true,(10661/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[30, 66, 1],⟨areaIndex (0,5,7),false,(160189/250000)⟩⟩, .regular ⟨.polynomial 25,[64, 62, 13],⟨areaIndex (0,4,5),true,(294453/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[61, 8, 35],⟨areaIndex (0,8,9),true,(293457/1000000)⟩⟩, .regular ⟨.polynomial 27,[7, 49, 6],⟨areaIndex (2,3,8),true,(306321/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[50, 12, 37],⟨areaIndex (2,8,9),true,(317633/1000000)⟩⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (0,2,5),true,(294453/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[51],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 31,[58],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[38, 9, 70, 74, 18, 60, 55],⟨areaIndex (2,7,9),true,(164057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[8, 45, 68, 70, 77, 54, 53],⟨areaIndex (3,4,8),true,(29999/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,5, false⟩,[9, 46, 69, 71, 77, 11],⟨areaIndex (3,5,8),true,(24353/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,5,9, true⟩,[10, 47, 70, 72, 71, 18],⟨areaIndex (5,8,9),true,(23917/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(23917/200000)⟩, ⟨areaIndex (3,5,8),true,(24353/200000)⟩, ⟨areaIndex (3,4,8),true,(29999/250000)⟩,
   ⟨areaIndex (2,7,9),true,(164057/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(294453/1000000)⟩, ⟨areaIndex (2,8,9),true,(317633/1000000)⟩, ⟨areaIndex (2,3,8),true,(306321/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(293457/1000000)⟩, ⟨areaIndex (0,4,5),true,(294453/1000000)⟩, ⟨areaIndex (0,5,7),false,(160189/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,0,9, true⟩,[41, 0, 9, 73, 41],⟨areaIndex (0,8,9),false,(166529/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[0, 46, 19, 72, 81, 3, 56],⟨areaIndex (3,4,7),true,(123323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[1, 47, 20, 73, 81, 3, 56],⟨areaIndex (3,5,7),true,(181549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 0, 64, 19, 88, 87, 86],⟨areaIndex (0,1,7),true,(1113/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[9, 5, 64, 12, 9],⟨areaIndex (2,3,8),false,(138447/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[0, 20, 63, 21, 68, 62, 29],⟨areaIndex (4,5,7),true,(5517/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[43, 0, 67, 68, 18, 12],⟨areaIndex (0,2,7),true,(16111/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[44, 1, 68, 69, 44],⟨areaIndex (2,5,7),false,(301493/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[0, 56, 66, 68, 73, 5],⟨areaIndex (3,5,8),true,(67519/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[1, 57, 67, 69, 72, 3],⟨areaIndex (4,5,8),true,(67133/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[2, 58, 68, 70, 69, 29],⟨areaIndex (5,8,9),true,(5083/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,3, true⟩,[47, 0, 18, 71, 92, 53, 88],⟨areaIndex (0,3,8),false,(62453/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(62453/100000)⟩, ⟨areaIndex (5,8,9),true,(5083/40000)⟩, ⟨areaIndex (4,5,8),true,(67133/500000)⟩,
   ⟨areaIndex (3,5,8),true,(67519/500000)⟩, ⟨areaIndex (2,5,7),false,(301493/500000)⟩, ⟨areaIndex (0,2,7),true,(16111/125000)⟩,
   ⟨areaIndex (4,5,7),true,(5517/31250)⟩, ⟨areaIndex (2,3,8),false,(138447/200000)⟩, ⟨areaIndex (0,1,7),true,(1113/10000)⟩,
   ⟨areaIndex (3,5,7),true,(181549/1000000)⟩, ⟨areaIndex (3,4,7),true,(123323/1000000)⟩, ⟨areaIndex (0,8,9),false,(166529/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[48, 1, 19, 72, 48],⟨areaIndex (2,8,9),false,(2157/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[0, 58, 16, 71, 78, 4, 67],⟨areaIndex (3,5,7),true,(183967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[1, 59, 17, 72, 77, 4, 39],⟨areaIndex (4,5,7),true,(52333/250000)⟩⟩, .regular ⟨.polynomial 32,[29, 63],⟨areaIndex (2,4,5),true,(350301/500000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 92, 78],⟨areaIndex (0,2,4),true,(39361/125000)⟩⟩, .regular ⟨.polynomial 34,[95, 93, 15],⟨areaIndex (0,3,4),true,(309323/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[55, 80, 3],⟨areaIndex (2,5,7),false,(285099/500000)⟩⟩, .regular ⟨.polynomial 35,[77, 22, 64],⟨areaIndex (2,8,9),true,(350057/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 81, 26, 82, 57],⟨areaIndex (0,2,7),true,(132073/1000000)⟩⟩, .regular ⟨.polynomial 7,[87, 80, 85, 5, 26],⟨areaIndex (2,4,9),true,(169371/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[103, 77, 4, 86, 26],⟨areaIndex (0,3,9),true,(164197/1000000)⟩⟩, .regular ⟨.polynomial 38,[88, 78, 87, 80, 27],⟨areaIndex (3,5,9),true,(119593/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(119593/500000)⟩, ⟨areaIndex (0,3,9),true,(164197/1000000)⟩, ⟨areaIndex (2,4,9),true,(169371/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(132073/1000000)⟩, ⟨areaIndex (2,8,9),true,(350057/1000000)⟩, ⟨areaIndex (2,5,7),false,(285099/500000)⟩,
   ⟨areaIndex (0,3,4),true,(309323/1000000)⟩, ⟨areaIndex (0,2,4),true,(39361/125000)⟩, ⟨areaIndex (2,4,5),true,(350301/500000)⟩,
   ⟨areaIndex (4,5,7),true,(52333/250000)⟩, ⟨areaIndex (3,5,7),true,(183967/1000000)⟩, ⟨areaIndex (2,8,9),false,(2157/3125)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[8, 79, 2, 81, 28],⟨areaIndex (4,5,9),true,(264403/1000000)⟩⟩, .regular ⟨.polynomial 40,[31, 16, 104, 85, 30],⟨areaIndex (0,5,8),true,(114999/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[10, 74, 86, 11, 7],⟨areaIndex (4,5,8),true,(148411/1000000)⟩⟩, .regular ⟨.polynomial 12,[87, 46, 86, 75, 8],⟨areaIndex (5,8,9),true,(67191/500000)⟩⟩,
   .regular ⟨.polynomial 41,[76, 5, 73, 107, 0, 106, 16],⟨areaIndex (5,7,9),true,(73903/500000)⟩⟩, .regular ⟨.polynomial 17,[107, 88, 82, 35, 6, 90, 34],⟨areaIndex (0,7,9),true,(7593/50000)⟩⟩,
   .regular ⟨.polynomial 42,[114, 1, 108, 97, 26, 6, 71],⟨areaIndex (1,3,7),true,(64699/500000)⟩⟩, .regular ⟨.polynomial 19,[112, 2, 109, 90, 10, 7, 72],⟨areaIndex (2,3,7),true,(18531/125000)⟩⟩,
   .regular ⟨.polynomial 20,[111, 77, 8, 103, 9, 80, 73],⟨areaIndex (3,7,8),true,(7259/62500)⟩⟩, .regular ⟨.polynomial 21,[17, 78, 8, 91, 11, 81, 69],⟨areaIndex (4,7,8),true,(11589/100000)⟩⟩,
   .regular ⟨.polynomial 23,[13, 110, 96],⟨areaIndex (0,2,4),true,(318073/1000000)⟩⟩, .regular ⟨.polynomial 25,[110, 9, 8],⟨areaIndex (0,4,5),true,(35641/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(35641/100000)⟩, ⟨areaIndex (0,2,4),true,(318073/1000000)⟩, ⟨areaIndex (4,7,8),true,(11589/100000)⟩,
   ⟨areaIndex (3,7,8),true,(7259/62500)⟩, ⟨areaIndex (2,3,7),true,(18531/125000)⟩, ⟨areaIndex (1,3,7),true,(64699/500000)⟩,
   ⟨areaIndex (0,7,9),true,(7593/50000)⟩, ⟨areaIndex (5,7,9),true,(73903/500000)⟩, ⟨areaIndex (5,8,9),true,(67191/500000)⟩,
   ⟨areaIndex (4,5,8),true,(148411/1000000)⟩, ⟨areaIndex (0,5,8),true,(114999/1000000)⟩, ⟨areaIndex (4,5,9),true,(264403/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 43,[10, 107, 84],⟨areaIndex (0,5,7),true,(300999/1000000)⟩⟩, .regular ⟨.polynomial 44,[78, 7, 8],⟨areaIndex (0,5,7),false,(115807/200000)⟩⟩,
   .regular ⟨.polynomial 26,[109, 8, 83],⟨areaIndex (0,8,9),true,(16893/50000)⟩⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (0,2,5),true,(35641/100000)⟩⟩,
   .regular ⟨.polynomial 31,[24],⟨areaIndex (2,3,4),false,(149699/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,5,9, false⟩,[83, 27, 4, 119, 82, 17],⟨areaIndex (5,7,9),false,(402769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[4, 90, 113, 16, 24, 99, 40],⟨areaIndex (3,4,8),true,(66883/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,5, false⟩,[5, 91, 114, 17, 122, 29],⟨areaIndex (3,5,8),true,(148001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,5,9, true⟩,[6, 92, 115, 18, 116, 15],⟨areaIndex (5,8,9),true,(140819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,0,9, true⟩,[86, 0, 6, 19, 86],⟨areaIndex (0,8,9),false,(622883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[0, 91, 16, 117, 28, 3, 101],⟨areaIndex (3,4,7),true,(135237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[1, 92, 17, 118, 126, 3, 23],⟨areaIndex (3,5,7),true,(3799/15625)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(3799/15625)⟩, ⟨areaIndex (3,4,7),true,(135237/1000000)⟩, ⟨areaIndex (0,8,9),false,(622883/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(140819/1000000)⟩, ⟨areaIndex (3,5,8),true,(148001/1000000)⟩, ⟨areaIndex (3,4,8),true,(66883/500000)⟩,
   ⟨areaIndex (5,7,9),false,(402769/1000000)⟩, ⟨areaIndex (2,3,4),false,(149699/500000)⟩, ⟨areaIndex (0,2,5),true,(35641/100000)⟩,
   ⟨areaIndex (0,8,9),true,(16893/50000)⟩, ⟨areaIndex (0,5,7),false,(115807/200000)⟩, ⟨areaIndex (0,5,7),true,(300999/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[88, 0, 116, 17, 117, 112, 107],⟨areaIndex (2,7,9),true,(171541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, true⟩,[54, 1, 110, 17, 130, 91],⟨areaIndex (0,3,7),false,(6219/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[55, 2, 111, 18, 55],⟨areaIndex (2,5,7),false,(16113/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[56, 3, 112, 19, 35, 108],⟨areaIndex (4,5,7),true,(43283/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[89, 0, 113, 114, 17, 12],⟨areaIndex (0,2,7),true,(27939/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[90, 1, 114, 115, 117, 108, 29],⟨areaIndex (3,7,9),true,(108581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,3, true⟩,[3, 102, 112, 114, 135, 96, 4],⟨areaIndex (0,3,8),false,(144039/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 103, 113, 115, 120, 7],⟨areaIndex (3,5,8),true,(42257/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[5, 104, 114, 116, 40, 4],⟨areaIndex (4,5,8),true,(165399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[6, 105, 115, 117, 116, 28],⟨areaIndex (5,8,9),true,(151833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[94, 0, 38, 118, 94],⟨areaIndex (2,8,9),false,(332741/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[0, 104, 10, 117, 124, 3, 35],⟨areaIndex (3,5,7),true,(63049/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(63049/250000)⟩, ⟨areaIndex (2,8,9),false,(332741/500000)⟩, ⟨areaIndex (5,8,9),true,(151833/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(165399/1000000)⟩, ⟨areaIndex (3,5,8),true,(42257/250000)⟩, ⟨areaIndex (0,3,8),false,(144039/250000)⟩,
   ⟨areaIndex (3,7,9),true,(108581/1000000)⟩, ⟨areaIndex (0,2,7),true,(27939/200000)⟩, ⟨areaIndex (4,5,7),true,(43283/200000)⟩,
   ⟨areaIndex (2,5,7),false,(16113/31250)⟩, ⟨areaIndex (0,3,7),false,(6219/20000)⟩, ⟨areaIndex (2,7,9),true,(171541/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[1, 105, 11, 118, 44, 3, 35],⟨areaIndex (4,5,7),true,(63507/250000)⟩⟩, .regular ⟨.polynomial 45,[28, 109],⟨areaIndex (0,3,5),true,(357997/500000)⟩⟩,
   .regular ⟨.polynomial 46,[29, 110],⟨areaIndex (2,3,5),true,(357997/500000)⟩⟩, .regular ⟨.polynomial 32,[29, 111],⟨areaIndex (2,4,5),true,(35787/50000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 140, 126],⟨areaIndex (0,2,4),true,(65139/200000)⟩⟩, .regular ⟨.polynomial 34,[143, 141, 18],⟨areaIndex (0,3,4),true,(321237/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[108, 144, 6],⟨areaIndex (0,5,7),false,(106701/200000)⟩⟩, .regular ⟨.polynomial 48,[72, 35, 7],⟨areaIndex (2,5,7),false,(126639/250000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 129, 28, 130, 105],⟨areaIndex (0,2,7),true,(35533/250000)⟩⟩, .regular ⟨.polynomial 7,[135, 128, 133, 5, 74],⟨areaIndex (2,4,9),true,(170923/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[151, 125, 4, 134, 29],⟨areaIndex (0,3,9),true,(85759/500000)⟩⟩, .regular ⟨.polynomial 38,[8, 126, 135, 128, 30],⟨areaIndex (3,5,9),true,(62823/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(62823/250000)⟩, ⟨areaIndex (0,3,9),true,(85759/500000)⟩, ⟨areaIndex (2,4,9),true,(170923/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(35533/250000)⟩, ⟨areaIndex (2,5,7),false,(126639/250000)⟩, ⟨areaIndex (0,5,7),false,(106701/200000)⟩,
   ⟨areaIndex (0,3,4),true,(321237/1000000)⟩, ⟨areaIndex (0,2,4),true,(65139/200000)⟩, ⟨areaIndex (2,4,5),true,(35787/50000)⟩,
   ⟨areaIndex (2,3,5),true,(357997/500000)⟩, ⟨areaIndex (0,3,5),true,(357997/500000)⟩, ⟨areaIndex (4,5,7),true,(63507/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 39,[8, 127, 2, 129, 31],⟨areaIndex (4,5,9),true,(137709/500000)⟩⟩, .regular ⟨.polynomial 49,[33, 13, 11, 134, 78],⟨areaIndex (0,5,7),true,(159673/500000)⟩⟩,
   .regular ⟨.polynomial 40,[34, 18, 12, 134, 79],⟨areaIndex (0,5,8),true,(27967/200000)⟩⟩, .regular ⟨.polynomial 50,[13, 123, 0, 15, 8],⟨areaIndex (3,5,8),true,(190913/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[1, 47, 148, 124, 9],⟨areaIndex (5,8,9),true,(79859/500000)⟩⟩, .regular ⟨.polynomial 11,[13, 125, 137, 16, 9],⟨areaIndex (4,5,8),true,(89021/500000)⟩⟩,
   .regular ⟨.polynomial 52,[4, 123, 48, 126, 36],⟨areaIndex (0,7,8),true,(54401/500000)⟩⟩, .regular ⟨.polynomial 53,[140, 124, 30, 127, 37],⟨areaIndex (2,7,8),true,(10403/100000)⟩⟩,
   .regular ⟨.polynomial 41,[128, 9, 125, 18, 3, 158, 25],⟨areaIndex (5,7,9),true,(84519/500000)⟩⟩, .regular ⟨.polynomial 17,[159, 140, 27, 41, 10, 142, 86],⟨areaIndex (0,7,9),true,(166587/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[163, 1, 160, 141, 13, 10, 123],⟨areaIndex (2,3,7),true,(6341/40000)⟩⟩, .regular ⟨.polynomial 20,[21, 128, 11, 4, 12, 131, 124],⟨areaIndex (3,7,8),true,(125047/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(125047/1000000)⟩, ⟨areaIndex (2,3,7),true,(6341/40000)⟩, ⟨areaIndex (0,7,9),true,(166587/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(84519/500000)⟩, ⟨areaIndex (2,7,8),true,(10403/100000)⟩, ⟨areaIndex (0,7,8),true,(54401/500000)⟩,
   ⟨areaIndex (4,5,8),true,(89021/500000)⟩, ⟨areaIndex (5,8,9),true,(79859/500000)⟩, ⟨areaIndex (3,5,8),true,(190913/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(27967/200000)⟩, ⟨areaIndex (0,5,7),true,(159673/500000)⟩, ⟨areaIndex (4,5,9),true,(137709/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 54,[150, 132, 141, 4, 20, 0, 89],⟨areaIndex (4,7,8),true,(24483/200000)⟩⟩, .regular ⟨.polynomial 55,[45, 126, 144],⟨areaIndex (0,2,9),true,(171709/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[161, 11, 8],⟨areaIndex (0,4,5),true,(410877/1000000)⟩⟩, .regular ⟨.polynomial 43,[12, 8, 135],⟨areaIndex (0,5,7),true,(341637/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 6, 133],⟨areaIndex (0,8,9),true,(368389/1000000)⟩⟩, .regular ⟨.polynomial 56,[149, 9, 137],⟨areaIndex (2,5,7),true,(29003/100000)⟩⟩,
   .regular ⟨.polynomial 57,[0, 126, 9],⟨areaIndex (2,7,9),false,(451247/1000000)⟩⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (0,2,5),true,(410877/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[28],⟨areaIndex (2,3,4),false,(14213/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[135, 33, 5, 171, 1, 98],⟨areaIndex (2,5,7),false,(432761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[136, 34, 6, 172, 8, 158, 153],⟨areaIndex (2,7,9),true,(89599/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[28, 143, 16, 20, 29, 152, 48],⟨areaIndex (3,4,8),true,(8991/62500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(8991/62500)⟩, ⟨areaIndex (2,7,9),true,(89599/500000)⟩, ⟨areaIndex (2,5,7),false,(432761/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(14213/50000)⟩, ⟨areaIndex (0,2,5),true,(410877/1000000)⟩, ⟨areaIndex (2,7,9),false,(451247/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(29003/100000)⟩, ⟨areaIndex (0,8,9),true,(368389/1000000)⟩, ⟨areaIndex (0,5,7),true,(341637/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(410877/1000000)⟩, ⟨areaIndex (0,2,9),true,(171709/1000000)⟩, ⟨areaIndex (4,7,8),true,(24483/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,5,9, true⟩,[29, 144, 17, 21, 168, 15],⟨areaIndex (5,8,9),true,(165283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,0,9, true⟩,[138, 0, 8, 22, 138],⟨areaIndex (0,8,9),false,(573583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[0, 143, 16, 19, 32, 2, 153],⟨areaIndex (3,4,7),true,(18097/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[1, 144, 17, 20, 37, 23, 27],⟨areaIndex (3,5,7),true,(143751/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, true⟩,[105, 0, 10, 17, 8, 38],⟨areaIndex (0,5,7),true,(44899/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[106, 1, 11, 18, 37, 158],⟨areaIndex (4,5,7),true,(128307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[8, 150, 22, 162, 10, 1],⟨areaIndex (0,5,8),true,(165487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[9, 151, 23, 163, 139, 12],⟨areaIndex (2,8,9),false,(154009/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 152, 24, 164, 41, 4],⟨areaIndex (3,5,8),true,(4313/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[11, 153, 25, 165, 41, 3],⟨areaIndex (4,5,8),true,(104479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[2, 151, 11, 26, 43, 1, 34],⟨areaIndex (3,5,7),true,(297203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[3, 152, 12, 27, 43, 1, 34],⟨areaIndex (4,5,7),true,(296687/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(296687/1000000)⟩, ⟨areaIndex (3,5,7),true,(297203/1000000)⟩, ⟨areaIndex (4,5,8),true,(104479/500000)⟩,
   ⟨areaIndex (3,5,8),true,(4313/20000)⟩, ⟨areaIndex (2,8,9),false,(154009/250000)⟩, ⟨areaIndex (0,5,8),true,(165487/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(128307/500000)⟩, ⟨areaIndex (0,5,7),true,(44899/125000)⟩, ⟨areaIndex (3,5,7),true,(143751/500000)⟩,
   ⟨areaIndex (3,4,7),true,(18097/125000)⟩, ⟨areaIndex (0,8,9),false,(573583/1000000)⟩, ⟨areaIndex (5,8,9),true,(165283/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 32,[23, 156],⟨areaIndex (2,4,5),true,(144453/200000)⟩⟩, .regular ⟨.polynomial 34,[187, 185, 10],⟨areaIndex (0,3,4),true,(41347/125000)⟩⟩,
   .regular ⟨.polynomial 47,[188, 9, 3],⟨areaIndex (0,3,5),true,(149879/200000)⟩⟩, .regular ⟨.polynomial 47,[153, 189, 4],⟨areaIndex (0,5,7),false,(244249/500000)⟩⟩,
   .regular ⟨.polynomial 58,[9, 33, 160],⟨areaIndex (0,5,7),true,(367289/1000000)⟩⟩, .regular ⟨.polynomial 59,[154, 0, 31],⟨areaIndex (5,7,9),false,(13793/40000)⟩⟩,
   .regular ⟨.polynomial 0,[155, 11, 25],⟨areaIndex (5,8,9),false,(13793/40000)⟩⟩, .regular ⟨.polynomial 48,[32, 25, 8],⟨areaIndex (2,3,5),true,(372879/500000)⟩⟩,
   .regular ⟨.polynomial 37,[197, 171, 6, 180, 23],⟨areaIndex (0,3,9),true,(183773/1000000)⟩⟩, .regular ⟨.polynomial 38,[1, 172, 181, 174, 24],⟨areaIndex (3,5,9),true,(68603/250000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 123, 26, 11, 7],⟨areaIndex (2,5,7),false,(107071/250000)⟩⟩, .regular ⟨.polynomial 40,[27, 14, 8, 179, 124],⟨areaIndex (0,5,8),true,(17453/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(17453/100000)⟩, ⟨areaIndex (2,5,7),false,(107071/250000)⟩, ⟨areaIndex (3,5,9),true,(68603/250000)⟩,
   ⟨areaIndex (0,3,9),true,(183773/1000000)⟩, ⟨areaIndex (2,3,5),true,(372879/500000)⟩, ⟨areaIndex (5,8,9),false,(13793/40000)⟩,
   ⟨areaIndex (5,7,9),false,(13793/40000)⟩, ⟨areaIndex (0,5,7),true,(367289/1000000)⟩, ⟨areaIndex (0,5,7),false,(244249/500000)⟩,
   ⟨areaIndex (0,3,5),true,(149879/200000)⟩, ⟨areaIndex (0,3,4),true,(41347/125000)⟩, ⟨areaIndex (2,4,5),true,(144453/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 50,[9, 168, 0, 13, 8],⟨areaIndex (3,5,8),true,(248853/1000000)⟩⟩, .regular ⟨.polynomial 11,[12, 169, 181, 13, 2],⟨areaIndex (4,5,8),true,(11063/50000)⟩⟩,
   .regular ⟨.polynomial 53,[32, 167, 27, 170, 8],⟨areaIndex (2,7,8),true,(126551/1000000)⟩⟩, .regular ⟨.polynomial 60,[3, 168, 34, 171, 8],⟨areaIndex (0,7,8),true,(73213/500000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 169, 6, 0, 7, 172, 165],⟨areaIndex (3,7,8),true,(36123/250000)⟩⟩, .regular ⟨.polynomial 61,[167, 5, 4],⟨areaIndex (0,3,8),false,(227659/500000)⟩⟩,
   .regular ⟨.polynomial 62,[204, 2, 1],⟨areaIndex (0,3,8),true,(191959/500000)⟩⟩, .regular ⟨.polynomial 25,[202, 7, 5],⟨areaIndex (0,4,5),true,(48879/100000)⟩⟩,
   .regular ⟨.polynomial 56,[188, 5, 176],⟨areaIndex (2,5,7),true,(312551/1000000)⟩⟩, .regular ⟨.polynomial 29,[1],⟨areaIndex (0,2,5),true,(48879/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[172, 9, 10, 3, 0, 135],⟨areaIndex (2,5,8),false,(115423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,5, false⟩,[5, 6, 7, 209, 1, 136, 0],⟨areaIndex (2,5,7),false,(151187/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(151187/500000)⟩, ⟨areaIndex (2,5,8),false,(115423/1000000)⟩, ⟨areaIndex (0,2,5),true,(48879/100000)⟩,
   ⟨areaIndex (2,5,7),true,(312551/1000000)⟩, ⟨areaIndex (0,4,5),true,(48879/100000)⟩, ⟨areaIndex (0,3,8),true,(191959/500000)⟩,
   ⟨areaIndex (0,3,8),false,(227659/500000)⟩, ⟨areaIndex (3,7,8),true,(36123/250000)⟩, ⟨areaIndex (0,7,8),true,(73213/500000)⟩,
   ⟨areaIndex (2,7,8),true,(126551/1000000)⟩, ⟨areaIndex (4,5,8),true,(11063/50000)⟩, ⟨areaIndex (3,5,8),true,(248853/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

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
  have hb11 := replay_sound hs hx hr hb10 steps10_checked
  have hb12 := replay_sound hs hx hr hb11 steps11_checked
  have hb13 := replay_sound hs hx hr hb12 steps12_checked
  have hb14 := replay_sound hs hx hr hb13 steps13_checked
  exact false_of_endpoints (l := 3) (u := 0)
    (index := areaIndex (2,5,7)) (low := (312551/1000000))
    (high := (151187/500000)) hb14
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RpmppStage0
