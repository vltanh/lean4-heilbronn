module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmmmppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmmmppmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((120403/1000000),(163687/250000)), ((109411/1000000),(147311/500000)), ((208509/500000),(88177/100000)), ((18881/25000),(907/1000)), ((109411/1000000),(147311/500000)), ((18881/25000),(242597/250000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((486199/1000000),(211387/250000)), ((64421/500000),(508631/1000000)), ((384541/1000000),(317841/500000)), ((1267/3125),(722101/1000000)), ((336901/500000),(1)), ((12041/100000),(729711/1000000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (1,3,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (3,5,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(448207472049/1000000000000)⟩, ⟨areaIndex (2,3,8),false,(53636070423/100000000000)⟩, ⟨areaIndex (2,3,4),false,(861981549/1000000000)⟩,
   ⟨areaIndex (1,4,5),false,(147311/500000)⟩, ⟨areaIndex (1,3,5),false,(240863163883/250000000000)⟩, ⟨areaIndex (1,3,4),false,(890589/1000000)⟩,
   ⟨areaIndex (1,2,9),false,(563598858249/1000000000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,3),false,(21929406151/25000000000)⟩, ⟨areaIndex (0,1,4),false,(147311/500000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(29629964621/250000000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(18881/25000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(109411/1000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(18881/25000)⟩,
   ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(36769596847/200000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(33866626407/125000000000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(53903232991/250000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(109411/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (448207472049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (53636070423/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (861981549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (147311/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (240863163883/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (890589/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (563598858249/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (21929406151/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (147311/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (29629964621/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (18881/25000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (109411/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (18881/25000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (36769596847/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (33866626407/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (53903232991/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (109411/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,3,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨8,0,2,3,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 1 2 3 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 3 2 4 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 7 0 2 3 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 8 1 3 4 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 4 7 0 2 3 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 8 0 2 3 4

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 8 2 3 4 5

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,1,3,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,3,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,3,8,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,2,3,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,3,4,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (3,5,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def terms27 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,1,3) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,3,5) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,3,8) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨2,1,3,5,8⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨2,1,7,8,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 0 2 1 3 7 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 1 3 4 5 7 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 1 5 0 2 3 4

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 7 8 1 2 3 5

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 7 8 1 3 4 5

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 7 9 1 2 3 5

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,2,3,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (2,3,4,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (0,3,9) 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (1,2,3) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (2,8,9) 7

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨2,1,3,7,8⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨5,1,2,3,4⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (0,3,5,8)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (2,3,7,8)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (2,3,4) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 3 8 0 1 4 5

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (2,3,5,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 2 8 0 3 4 5

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (3,5,7) 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨8,0,2,4,7⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨8,3,4,5,7⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 0 3 2 5 7 8

def clause74 : Clause := [(relation74.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 39, 23],⟨areaIndex (0,3,7),false,(691177/1000000)⟩⟩, .regular ⟨.polynomial 1,[10, 38, 23],⟨areaIndex (0,2,8),false,(505177/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 25, 21],⟨areaIndex (3,4,7),false,(337991/500000)⟩⟩, .regular ⟨.polynomial 3,[48, 38, 46, 41, 13],⟨areaIndex (0,3,5),true,(173591/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[45, 22, 44, 26, 6],⟨areaIndex (0,2,8),true,(18083/125000)⟩⟩, .regular ⟨.polynomial 5,[46, 22, 0, 28, 6],⟨areaIndex (0,2,7),true,(18177/125000)⟩⟩,
   .regular ⟨.polynomial 6,[30, 24, 28, 26, 8],⟨areaIndex (2,5,8),true,(23969/200000)⟩⟩, .regular ⟨.polynomial 7,[32, 24, 30, 25, 8],⟨areaIndex (2,4,7),true,(68229/500000)⟩⟩,
   .regular ⟨.polynomial 8,[32, 25, 31, 1, 9],⟨areaIndex (2,5,7),true,(151731/1000000)⟩⟩, .regular ⟨.polynomial 9,[47, 31, 46, 34, 18],⟨areaIndex (3,4,8),true,(159753/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 32, 47, 34, 19],⟨areaIndex (3,5,8),true,(27057/200000)⟩⟩, .regular ⟨.polynomial 11,[36, 22, 3, 1, 8],⟨areaIndex (2,4,8),true,(127727/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(127727/1000000)⟩, ⟨areaIndex (3,5,8),true,(27057/200000)⟩, ⟨areaIndex (3,4,8),true,(159753/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(151731/1000000)⟩, ⟨areaIndex (2,4,7),true,(68229/500000)⟩, ⟨areaIndex (2,5,8),true,(23969/200000)⟩,
   ⟨areaIndex (0,2,7),true,(18177/125000)⟩, ⟨areaIndex (0,2,8),true,(18083/125000)⟩, ⟨areaIndex (0,3,5),true,(173591/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(337991/500000)⟩, ⟨areaIndex (0,2,8),false,(505177/1000000)⟩, ⟨areaIndex (0,3,7),false,(691177/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[55, 26, 47, 41, 15],⟨areaIndex (0,3,5),true,(133877/500000)⟩⟩, .regular ⟨.polynomial 13,[50, 28, 46, 35, 11],⟨areaIndex (3,8,9),true,(25681/250000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 60, 2, 59, 36, 58, 16],⟨areaIndex (0,1,8),true,(93991/1000000)⟩⟩, .regular ⟨.polynomial 15,[7, 52, 26, 56, 32, 53, 14],⟨areaIndex (2,4,8),true,(29639/200000)⟩⟩,
   .regular ⟨.polynomial 16,[57, 42, 37, 58, 52, 48, 24],⟨areaIndex (1,3,7),true,(2857/20000)⟩⟩, .regular ⟨.polynomial 17,[31, 48, 44, 39, 46, 1, 22],⟨areaIndex (2,5,8),true,(8483/50000)⟩⟩,
   .regular ⟨.polynomial 18,[59, 29, 40, 52, 55, 10, 15],⟨areaIndex (0,2,8),true,(47533/250000)⟩⟩, .regular ⟨.polynomial 19,[60, 30, 57, 36, 59, 32, 21],⟨areaIndex (0,7,8),true,(12737/100000)⟩⟩,
   .regular ⟨.polynomial 20,[34, 37, 40, 33, 44, 31, 22],⟨areaIndex (5,7,8),true,(6519/62500)⟩⟩, .regular ⟨.polynomial 21,[6, 58, 49],⟨areaIndex (0,1,3),true,(279991/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[59, 2, 35],⟨areaIndex (0,3,7),true,(31337/100000)⟩⟩, .regular ⟨.polynomial 23,[60, 56, 9],⟨areaIndex (0,3,9),true,(72181/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(72181/250000)⟩, ⟨areaIndex (0,3,7),true,(31337/100000)⟩, ⟨areaIndex (0,1,3),true,(279991/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(6519/62500)⟩, ⟨areaIndex (0,7,8),true,(12737/100000)⟩, ⟨areaIndex (0,2,8),true,(47533/250000)⟩,
   ⟨areaIndex (2,5,8),true,(8483/50000)⟩, ⟨areaIndex (1,3,7),true,(2857/20000)⟩, ⟨areaIndex (2,4,8),true,(29639/200000)⟩,
   ⟨areaIndex (0,1,8),true,(93991/1000000)⟩, ⟨areaIndex (3,8,9),true,(25681/250000)⟩, ⟨areaIndex (0,3,5),true,(133877/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[56, 7, 47],⟨areaIndex (1,2,3),true,(6577/20000)⟩⟩, .regular ⟨.polynomial 25,[27, 48, 17],⟨areaIndex (3,4,7),false,(158131/250000)⟩⟩,
   .regular ⟨.polynomial 26,[15, 39, 5],⟨areaIndex (3,5,7),true,(332589/1000000)⟩⟩, .regular ⟨.polynomial 27,[2],⟨areaIndex (1,2,5),true,(6577/20000)⟩⟩,
   .regular ⟨.polynomial 28,[42],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 29,[54],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[39, 53, 7, 24, 65, 50, 44],⟨areaIndex (4,5,7),true,(25529/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[40, 53, 68, 12, 18, 55],⟨areaIndex (3,5,8),true,(33047/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[41, 54, 69, 13, 67, 52, 46],⟨areaIndex (4,5,8),true,(19141/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[39, 49, 59, 65, 61, 55, 19],⟨areaIndex (3,7,8),true,(7831/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[36, 24, 18, 56, 80, 12, 78],⟨areaIndex (0,1,8),true,(130459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[37, 25, 19, 57, 7, 64, 62],⟨areaIndex (1,5,8),true,(261113/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(261113/1000000)⟩, ⟨areaIndex (0,1,8),true,(130459/1000000)⟩, ⟨areaIndex (3,7,8),true,(7831/62500)⟩,
   ⟨areaIndex (4,5,8),true,(19141/200000)⟩, ⟨areaIndex (3,5,8),true,(33047/200000)⟩, ⟨areaIndex (4,5,7),true,(25529/250000)⟩,
   ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(6577/20000)⟩,
   ⟨areaIndex (3,5,7),true,(332589/1000000)⟩, ⟨areaIndex (3,4,7),false,(158131/250000)⟩, ⟨areaIndex (1,2,3),true,(6577/20000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[7, 9, 27, 59, 45, 23],⟨areaIndex (0,3,7),false,(613039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[38, 3, 54, 60, 83, 15, 2],⟨areaIndex (0,1,7),true,(131917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[39, 4, 55, 61, 79, 19],⟨areaIndex (0,2,7),true,(1533/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[40, 5, 56, 62, 11, 68, 3],⟨areaIndex (1,5,7),true,(362613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[41, 6, 57, 63, 64, 22],⟨areaIndex (2,5,7),true,(160369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[15, 52, 7, 31, 19, 85, 3],⟨areaIndex (0,1,8),true,(5607/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[16, 53, 8, 32, 83, 82, 3],⟨areaIndex (0,2,8),true,(122571/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[17, 54, 9, 33, 72, 70, 3],⟨areaIndex (1,5,8),true,(268317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[18, 55, 10, 34, 68, 64, 3],⟨areaIndex (2,5,8),true,(111353/500000)⟩⟩, .regular ⟨.polynomial 30,[25, 62],⟨areaIndex (0,2,3),true,(36361/50000)⟩⟩,
   .regular ⟨.polynomial 31,[4, 83, 74],⟨areaIndex (0,1,3),true,(13047/40000)⟩⟩, .regular ⟨.polynomial 32,[18, 2, 15],⟨areaIndex (2,3,8),false,(519059/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(519059/1000000)⟩, ⟨areaIndex (0,1,3),true,(13047/40000)⟩, ⟨areaIndex (0,2,3),true,(36361/50000)⟩,
   ⟨areaIndex (2,5,8),true,(111353/500000)⟩, ⟨areaIndex (1,5,8),true,(268317/1000000)⟩, ⟨areaIndex (0,2,8),true,(122571/500000)⟩,
   ⟨areaIndex (0,1,8),true,(5607/40000)⟩, ⟨areaIndex (2,5,7),true,(160369/1000000)⟩, ⟨areaIndex (1,5,7),true,(362613/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(1533/10000)⟩, ⟨areaIndex (0,1,7),true,(131917/1000000)⟩, ⟨areaIndex (0,3,7),false,(613039/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 33,[71, 65, 14],⟨areaIndex (2,3,8),true,(4864/15625)⟩⟩, .regular ⟨.polynomial 5,[3, 66, 6, 72, 1],⟨areaIndex (0,2,7),true,(87109/500000)⟩⟩,
   .regular ⟨.polynomial 34,[25, 5, 22, 1, 21],⟨areaIndex (1,2,8),true,(48403/250000)⟩⟩, .regular ⟨.polynomial 35,[0, 67, 81, 68, 51],⟨areaIndex (1,2,7),true,(98063/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[77, 69, 75, 36, 4],⟨areaIndex (2,4,7),true,(9431/62500)⟩⟩, .regular ⟨.polynomial 8,[77, 70, 76, 8, 5],⟨areaIndex (2,5,7),true,(87609/500000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 75, 30, 29, 63],⟨areaIndex (1,3,9),true,(142823/1000000)⟩⟩, .regular ⟨.polynomial 37,[9, 69, 42, 80, 26],⟨areaIndex (0,3,4),true,(3493/12500)⟩⟩,
   .regular ⟨.polynomial 9,[0, 7, 93, 81, 65],⟨areaIndex (3,4,8),true,(43187/250000)⟩⟩, .regular ⟨.polynomial 10,[44, 8, 94, 81, 66],⟨areaIndex (3,5,8),true,(175093/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[95, 79, 34, 9, 67],⟨areaIndex (3,8,9),true,(112323/1000000)⟩⟩, .regular ⟨.polynomial 39,[102, 83, 46, 31, 63],⟨areaIndex (0,2,5),true,(41073/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(41073/250000)⟩, ⟨areaIndex (3,8,9),true,(112323/1000000)⟩, ⟨areaIndex (3,5,8),true,(175093/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(43187/250000)⟩, ⟨areaIndex (0,3,4),true,(3493/12500)⟩, ⟨areaIndex (1,3,9),true,(142823/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(87609/500000)⟩, ⟨areaIndex (2,4,7),true,(9431/62500)⟩, ⟨areaIndex (1,2,7),true,(98063/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(48403/250000)⟩, ⟨areaIndex (0,2,7),true,(87109/500000)⟩, ⟨areaIndex (2,3,8),true,(4864/15625)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[0, 74, 95, 84, 30],⟨areaIndex (0,3,5),true,(55893/200000)⟩⟩, .regular ⟨.polynomial 41,[73, 107, 87, 15, 6, 11, 69],⟨areaIndex (1,3,7),true,(145767/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 99, 73, 16, 79, 6, 25],⟨areaIndex (2,4,8),true,(43901/250000)⟩⟩, .regular ⟨.polynomial 42,[32, 91, 74, 92, 30, 1, 68],⟨areaIndex (5,7,8),true,(52597/500000)⟩⟩,
   .regular ⟨.polynomial 43,[18, 91, 89, 107, 8, 36, 68],⟨areaIndex (0,2,4),true,(122477/500000)⟩⟩, .regular ⟨.polynomial 16,[19, 91, 86, 27, 41, 13, 73],⟨areaIndex (1,3,7),true,(77963/500000)⟩⟩,
   .regular ⟨.polynomial 19,[20, 77, 10, 83, 1, 32, 68],⟨areaIndex (0,7,8),true,(28843/200000)⟩⟩, .regular ⟨.polynomial 44,[42, 3, 96, 84, 39, 33, 38],⟨areaIndex (1,7,8),true,(161007/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[82, 0, 95, 34, 97, 79, 73],⟨areaIndex (5,7,8),true,(3471/31250)⟩⟩, .regular ⟨.polynomial 46,[93, 95, 98, 85, 41, 81, 76],⟨areaIndex (5,7,9),true,(3081/12500)⟩⟩,
   .regular ⟨.polynomial 47,[79, 107, 21],⟨areaIndex (0,2,8),false,(472881/1000000)⟩⟩, .regular ⟨.polynomial 23,[108, 104, 12],⟨areaIndex (0,3,9),true,(298323/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(298323/1000000)⟩, ⟨areaIndex (0,2,8),false,(472881/1000000)⟩, ⟨areaIndex (5,7,9),true,(3081/12500)⟩,
   ⟨areaIndex (5,7,8),true,(3471/31250)⟩, ⟨areaIndex (1,7,8),true,(161007/1000000)⟩, ⟨areaIndex (0,7,8),true,(28843/200000)⟩,
   ⟨areaIndex (1,3,7),true,(77963/500000)⟩, ⟨areaIndex (0,2,4),true,(122477/500000)⟩, ⟨areaIndex (5,7,8),true,(52597/500000)⟩,
   ⟨areaIndex (2,4,8),true,(43901/250000)⟩, ⟨areaIndex (1,3,7),true,(145767/1000000)⟩, ⟨areaIndex (0,3,5),true,(55893/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 24,[20, 6, 95],⟨areaIndex (1,2,3),true,(346989/1000000)⟩⟩, .regular ⟨.polynomial 48,[75, 24, 10],⟨areaIndex (3,4,8),false,(187541/500000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 40, 5],⟨areaIndex (3,5,7),true,(411461/1000000)⟩⟩, .regular ⟨.polynomial 27,[2],⟨areaIndex (1,2,5),true,(346989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[85, 27, 113, 33, 15, 100],⟨areaIndex (3,5,8),true,(179249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[86, 28, 114, 34, 5, 98],⟨areaIndex (3,8,9),true,(11573/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[84, 94, 104, 26, 106, 29, 0],⟨areaIndex (3,7,8),true,(8311/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[83, 2, 35, 107, 105, 91, 9],⟨areaIndex (7,8,9),true,(21563/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[82, 23, 17, 31, 4, 109, 107],⟨areaIndex (1,5,8),true,(18037/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[52, 6, 27, 104, 90, 20],⟨areaIndex (0,3,7),false,(589123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[53, 7, 28, 105, 9, 6],⟨areaIndex (1,2,7),true,(102611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[54, 6, 38, 34, 129, 36, 126],⟨areaIndex (0,1,8),true,(75127/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(75127/500000)⟩, ⟨areaIndex (1,2,7),true,(102611/1000000)⟩, ⟨areaIndex (0,3,7),false,(589123/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(18037/62500)⟩, ⟨areaIndex (7,8,9),true,(21563/200000)⟩, ⟨areaIndex (3,7,8),true,(8311/62500)⟩,
   ⟨areaIndex (3,8,9),true,(11573/100000)⟩, ⟨areaIndex (3,5,8),true,(179249/1000000)⟩, ⟨areaIndex (1,2,5),true,(346989/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(411461/1000000)⟩, ⟨areaIndex (3,4,8),false,(187541/500000)⟩, ⟨areaIndex (1,2,3),true,(346989/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[55, 7, 39, 35, 55],⟨areaIndex (2,3,8),false,(101009/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[0, 6, 102, 108, 131, 38, 1],⟨areaIndex (0,1,7),true,(1831/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[1, 7, 103, 109, 40, 43],⟨areaIndex (0,2,7),true,(44763/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[2, 8, 104, 110, 111, 42],⟨areaIndex (2,5,7),true,(2251/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[3, 9, 105, 111, 90, 14],⟨areaIndex (3,4,7),false,(153399/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[0, 100, 10, 32, 42, 133, 3],⟨areaIndex (0,1,8),true,(152701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[1, 101, 11, 33, 44, 25, 3],⟨areaIndex (0,2,8),true,(276417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[2, 102, 12, 34, 115, 111, 3],⟨areaIndex (2,5,8),true,(46471/200000)⟩⟩,
   .regular ⟨.polynomial 30,[25, 109],⟨areaIndex (0,2,3),true,(148813/200000)⟩⟩, .regular ⟨.polynomial 31,[3, 130, 121],⟨areaIndex (0,1,3),true,(338701/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[131, 127, 16],⟨areaIndex (0,3,9),true,(30173/100000)⟩⟩, .regular ⟨.polynomial 50,[12, 29, 118],⟨areaIndex (1,2,3),true,(351537/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(351537/1000000)⟩, ⟨areaIndex (0,3,9),true,(30173/100000)⟩, ⟨areaIndex (0,1,3),true,(338701/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(148813/200000)⟩, ⟨areaIndex (2,5,8),true,(46471/200000)⟩, ⟨areaIndex (0,2,8),true,(276417/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(152701/1000000)⟩, ⟨areaIndex (3,4,7),false,(153399/250000)⟩, ⟨areaIndex (2,5,7),true,(2251/12500)⟩,
   ⟨areaIndex (0,2,7),true,(44763/250000)⟩, ⟨areaIndex (0,1,7),true,(1831/12500)⟩, ⟨areaIndex (2,3,8),false,(101009/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 32,[67, 4, 19],⟨areaIndex (2,3,8),false,(123849/250000)⟩⟩, .regular ⟨.polynomial 33,[120, 114, 18],⟨areaIndex (2,3,8),true,(4984/15625)⟩⟩,
   .regular ⟨.polynomial 51,[115, 114, 18],⟨areaIndex (2,8,9),true,(58763/200000)⟩⟩, .regular ⟨.polynomial 34,[3, 7, 23, 1, 70],⟨areaIndex (1,2,8),true,(106043/500000)⟩⟩,
   .regular ⟨.polynomial 52,[4, 117, 0, 123, 3],⟨areaIndex (1,2,7),true,(6613/62500)⟩⟩, .regular ⟨.polynomial 7,[126, 118, 124, 38, 4],⟨areaIndex (2,4,7),true,(163249/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[126, 119, 125, 10, 5],⟨areaIndex (2,5,7),true,(185399/1000000)⟩⟩, .regular ⟨.polynomial 37,[10, 117, 42, 128, 74],⟨areaIndex (0,3,4),true,(18133/62500)⟩⟩,
   .regular ⟨.polynomial 9,[0, 6, 141, 129, 113],⟨areaIndex (3,4,8),true,(179081/1000000)⟩⟩, .regular ⟨.polynomial 10,[44, 7, 142, 129, 114],⟨areaIndex (3,5,8),true,(2839/15625)⟩⟩,
   .regular ⟨.polynomial 39,[149, 130, 45, 30, 110],⟨areaIndex (0,2,5),true,(173551/1000000)⟩⟩, .regular ⟨.polynomial 40,[0, 121, 142, 131, 77],⟨areaIndex (0,3,5),true,(282279/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(282279/1000000)⟩, ⟨areaIndex (0,2,5),true,(173551/1000000)⟩, ⟨areaIndex (3,5,8),true,(2839/15625)⟩,
   ⟨areaIndex (3,4,8),true,(179081/1000000)⟩, ⟨areaIndex (0,3,4),true,(18133/62500)⟩, ⟨areaIndex (2,5,7),true,(185399/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(163249/1000000)⟩, ⟨areaIndex (1,2,7),true,(6613/62500)⟩, ⟨areaIndex (1,2,8),true,(106043/500000)⟩,
   ⟨areaIndex (2,8,9),true,(58763/200000)⟩, ⟨areaIndex (2,3,8),true,(4984/15625)⟩, ⟨areaIndex (2,3,8),false,(123849/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 53,[32, 122, 135, 132, 112],⟨areaIndex (2,4,5),true,(5963/50000)⟩⟩, .regular ⟨.polynomial 13,[146, 10, 142, 11, 38],⟨areaIndex (3,8,9),true,(24103/200000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 147, 121, 17, 127, 6, 28],⟨areaIndex (2,4,8),true,(18903/100000)⟩⟩, .regular ⟨.polynomial 43,[18, 138, 136, 154, 7, 35, 115],⟨areaIndex (0,2,4),true,(255977/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[19, 138, 133, 26, 17, 11, 120],⟨areaIndex (1,3,7),true,(8267/50000)⟩⟩, .regular ⟨.polynomial 19,[20, 124, 9, 130, 1, 34, 115],⟨areaIndex (0,7,8),true,(151069/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[18, 45, 143, 131, 38, 35, 85],⟨areaIndex (1,7,8),true,(171361/1000000)⟩⟩, .regular ⟨.polynomial 45,[129, 0, 142, 36, 144, 126, 120],⟨areaIndex (5,7,8),true,(14137/125000)⟩⟩,
   .regular ⟨.polynomial 46,[140, 142, 145, 132, 40, 128, 123],⟨areaIndex (5,7,9),true,(248911/1000000)⟩⟩, .regular ⟨.polynomial 47,[126, 154, 19],⟨areaIndex (0,2,8),false,(465201/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[155, 151, 8],⟨areaIndex (0,3,9),true,(61303/200000)⟩⟩, .regular ⟨.polynomial 24,[18, 6, 142],⟨areaIndex (1,2,3),true,(91037/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(91037/250000)⟩, ⟨areaIndex (0,3,9),true,(61303/200000)⟩, ⟨areaIndex (0,2,8),false,(465201/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(248911/1000000)⟩, ⟨areaIndex (5,7,8),true,(14137/125000)⟩, ⟨areaIndex (1,7,8),true,(171361/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(151069/1000000)⟩, ⟨areaIndex (1,3,7),true,(8267/50000)⟩, ⟨areaIndex (0,2,4),true,(255977/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(18903/100000)⟩, ⟨areaIndex (3,8,9),true,(24103/200000)⟩, ⟨areaIndex (2,4,5),true,(5963/50000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 48,[122, 22, 9],⟨areaIndex (3,4,8),false,(44247/125000)⟩⟩, .regular ⟨.polynomial 26,[15, 42, 5],⟨areaIndex (3,5,7),true,(53471/125000)⟩⟩,
   .regular ⟨.polynomial 27,[2],⟨areaIndex (1,2,5),true,(91037/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[132, 25, 160, 32, 15, 147],⟨areaIndex (3,5,8),true,(182719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[133, 26, 161, 33, 5, 145],⟨areaIndex (3,8,9),true,(121321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[131, 141, 151, 24, 153, 27, 0],⟨areaIndex (3,7,8),true,(27121/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[130, 2, 45, 154, 152, 138, 9],⟨areaIndex (7,8,9),true,(108049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[129, 22, 16, 29, 4, 156, 154],⟨areaIndex (1,5,8),true,(151981/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[130, 23, 17, 30, 99, 142],⟨areaIndex (3,5,8),false,(5282/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[100, 7, 26, 152, 138, 21],⟨areaIndex (0,3,7),false,(144747/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[101, 8, 27, 153, 10, 7],⟨areaIndex (1,2,7),true,(111773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[102, 7, 39, 33, 177, 37, 174],⟨areaIndex (0,1,8),true,(155943/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(155943/1000000)⟩, ⟨areaIndex (1,2,7),true,(111773/1000000)⟩, ⟨areaIndex (0,3,7),false,(144747/250000)⟩,
   ⟨areaIndex (3,5,8),false,(5282/15625)⟩, ⟨areaIndex (1,5,8),true,(151981/500000)⟩, ⟨areaIndex (7,8,9),true,(108049/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(27121/200000)⟩, ⟨areaIndex (3,8,9),true,(121321/1000000)⟩, ⟨areaIndex (3,5,8),true,(182719/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(91037/250000)⟩, ⟨areaIndex (3,5,7),true,(53471/125000)⟩, ⟨areaIndex (3,4,8),false,(44247/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[103, 8, 40, 34, 103],⟨areaIndex (2,3,8),false,(245963/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[104, 9, 41, 35, 135, 24],⟨areaIndex (2,4,8),false,(343247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[1, 8, 151, 157, 180, 40, 2],⟨areaIndex (0,1,7),true,(3027/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[2, 9, 152, 158, 42, 44],⟨areaIndex (0,2,7),true,(7717/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[3, 10, 153, 159, 160, 44],⟨areaIndex (2,5,7),true,(186707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[4, 11, 154, 160, 139, 16],⟨areaIndex (3,4,7),false,(301491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[0, 149, 12, 33, 44, 182, 3],⟨areaIndex (0,1,8),true,(15723/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[1, 150, 13, 34, 46, 27, 3],⟨areaIndex (0,2,8),true,(292109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[2, 151, 14, 35, 164, 31, 3],⟨areaIndex (2,5,8),true,(11869/50000)⟩⟩, .regular ⟨.polynomial 30,[27, 158],⟨areaIndex (0,2,3),true,(750919/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 179, 170],⟨areaIndex (0,1,3),true,(34323/100000)⟩⟩, .regular ⟨.polynomial 49,[180, 176, 18],⟨areaIndex (0,3,9),true,(307321/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(307321/1000000)⟩, ⟨areaIndex (0,1,3),true,(34323/100000)⟩, ⟨areaIndex (0,2,3),true,(750919/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(11869/50000)⟩, ⟨areaIndex (0,2,8),true,(292109/1000000)⟩, ⟨areaIndex (0,1,8),true,(15723/100000)⟩,
   ⟨areaIndex (3,4,7),false,(301491/500000)⟩, ⟨areaIndex (2,5,7),true,(186707/1000000)⟩, ⟨areaIndex (0,2,7),true,(7717/40000)⟩,
   ⟨areaIndex (0,1,7),true,(3027/20000)⟩, ⟨areaIndex (2,4,8),false,(343247/1000000)⟩, ⟨areaIndex (2,3,8),false,(245963/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 50,[13, 31, 167],⟨areaIndex (1,2,3),true,(370113/1000000)⟩⟩, .regular ⟨.polynomial 32,[116, 4, 21],⟨areaIndex (2,3,8),false,(486901/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[169, 163, 20],⟨areaIndex (2,3,8),true,(64321/200000)⟩⟩, .regular ⟨.polynomial 51,[164, 163, 20],⟨areaIndex (2,8,9),true,(294049/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 7, 25, 1, 119],⟨areaIndex (1,2,8),true,(45197/200000)⟩⟩, .regular ⟨.polynomial 52,[4, 166, 0, 172, 3],⟨areaIndex (1,2,7),true,(113857/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[175, 167, 173, 39, 4],⟨areaIndex (2,4,7),true,(84331/500000)⟩⟩, .regular ⟨.polynomial 8,[175, 168, 174, 10, 5],⟨areaIndex (2,5,7),true,(94797/500000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 166, 44, 177, 123],⟨areaIndex (0,3,4),true,(36623/125000)⟩⟩, .regular ⟨.polynomial 9,[0, 6, 190, 178, 162],⟨areaIndex (3,4,8),true,(180997/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[46, 7, 191, 178, 163],⟨areaIndex (3,5,8),true,(36713/200000)⟩⟩, .regular ⟨.polynomial 10,[164, 26, 192, 179, 8],⟨areaIndex (0,3,5),false,(703629/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,5),false,(703629/1000000)⟩, ⟨areaIndex (3,5,8),true,(36713/200000)⟩, ⟨areaIndex (3,4,8),true,(180997/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(36623/125000)⟩, ⟨areaIndex (2,5,7),true,(94797/500000)⟩, ⟨areaIndex (2,4,7),true,(84331/500000)⟩,
   ⟨areaIndex (1,2,7),true,(113857/1000000)⟩, ⟨areaIndex (1,2,8),true,(45197/200000)⟩, ⟨areaIndex (2,8,9),true,(294049/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(64321/200000)⟩, ⟨areaIndex (2,3,8),false,(486901/1000000)⟩, ⟨areaIndex (1,2,3),true,(370113/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 39,[199, 180, 48, 33, 160],⟨areaIndex (0,2,5),true,(22449/125000)⟩⟩, .regular ⟨.polynomial 12,[200, 171, 192, 186, 1],⟨areaIndex (1,4,5),true,(112113/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[1, 172, 193, 182, 128],⟨areaIndex (0,3,5),true,(56823/200000)⟩⟩, .regular ⟨.polynomial 40,[2, 173, 194, 183, 3],⟨areaIndex (2,4,5),true,(61779/500000)⟩⟩,
   .regular ⟨.polynomial 54,[42, 31, 197, 19, 13],⟨areaIndex (0,5,8),false,(210171/500000)⟩⟩, .regular ⟨.polynomial 13,[198, 13, 194, 14, 43],⟨areaIndex (3,8,9),true,(123077/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[15, 173, 179, 8, 28],⟨areaIndex (3,7,8),true,(5447/40000)⟩⟩, .regular ⟨.polynomial 15,[12, 200, 174, 21, 180, 10, 33],⟨areaIndex (2,4,8),true,(12173/62500)⟩⟩,
   .regular ⟨.polynomial 43,[22, 6, 189, 207, 11, 41, 168],⟨areaIndex (0,2,4),true,(66277/250000)⟩⟩, .regular ⟨.polynomial 16,[23, 191, 186, 30, 21, 15, 173],⟨areaIndex (1,3,7),true,(2677/15625)⟩⟩,
   .regular ⟨.polynomial 19,[24, 177, 13, 183, 1, 3, 168],⟨areaIndex (0,7,8),true,(154509/1000000)⟩⟩, .regular ⟨.polynomial 44,[22, 51, 196, 184, 44, 4, 138],⟨areaIndex (1,7,8),true,(178261/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(178261/1000000)⟩, ⟨areaIndex (0,7,8),true,(154509/1000000)⟩, ⟨areaIndex (1,3,7),true,(2677/15625)⟩,
   ⟨areaIndex (0,2,4),true,(66277/250000)⟩, ⟨areaIndex (2,4,8),true,(12173/62500)⟩, ⟨areaIndex (3,7,8),true,(5447/40000)⟩,
   ⟨areaIndex (3,8,9),true,(123077/1000000)⟩, ⟨areaIndex (0,5,8),false,(210171/500000)⟩, ⟨areaIndex (2,4,5),true,(61779/500000)⟩,
   ⟨areaIndex (0,3,5),true,(56823/200000)⟩, ⟨areaIndex (1,4,5),true,(112113/1000000)⟩, ⟨areaIndex (0,2,5),true,(22449/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 45,[182, 0, 10, 5, 197, 179, 173],⟨areaIndex (5,7,8),true,(114623/1000000)⟩⟩, .regular ⟨.polynomial 46,[193, 195, 198, 185, 46, 181, 176],⟨areaIndex (5,7,9),true,(25121/100000)⟩⟩,
   .regular ⟨.polynomial 56,[207, 9, 41],⟨areaIndex (0,3,5),false,(66539/100000)⟩⟩, .regular ⟨.polynomial 23,[208, 204, 9],⟨areaIndex (0,3,9),true,(309077/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[22, 6, 195],⟨areaIndex (1,2,3),true,(75637/200000)⟩⟩, .regular ⟨.polynomial 48,[26, 9, 19],⟨areaIndex (2,3,4),true,(69737/100000)⟩⟩,
   .regular ⟨.polynomial 57,[197, 191, 11],⟨areaIndex (2,3,8),true,(12887/40000)⟩⟩, .regular ⟨.polynomial 26,[20, 12, 6],⟨areaIndex (3,5,7),true,(434363/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[3],⟨areaIndex (1,2,5),true,(75637/200000)⟩⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (2,4,5),false,(30263/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[187, 3, 215, 38, 187],⟨areaIndex (0,2,8),false,(231001/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[188, 4, 216, 39, 26, 5],⟨areaIndex (3,4,8),true,(36309/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(36309/200000)⟩, ⟨areaIndex (0,2,8),false,(231001/500000)⟩, ⟨areaIndex (2,4,5),false,(30263/100000)⟩,
   ⟨areaIndex (1,2,5),true,(75637/200000)⟩, ⟨areaIndex (3,5,7),true,(434363/1000000)⟩, ⟨areaIndex (2,3,8),true,(12887/40000)⟩,
   ⟨areaIndex (2,3,4),true,(69737/100000)⟩, ⟨areaIndex (1,2,3),true,(75637/200000)⟩, ⟨areaIndex (0,3,9),true,(309077/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(66539/100000)⟩, ⟨areaIndex (5,7,9),true,(25121/100000)⟩, ⟨areaIndex (5,7,8),true,(114623/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[189, 5, 217, 40, 21, 204],⟨areaIndex (3,5,8),true,(184423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[190, 6, 218, 41, 9, 202],⟨areaIndex (3,8,9),true,(123379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[188, 198, 208, 32, 210, 7, 0],⟨areaIndex (3,7,8),true,(136953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[187, 2, 55, 211, 209, 195, 13],⟨areaIndex (7,8,9),true,(108271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[186, 4, 20, 9, 7, 213, 26],⟨areaIndex (1,5,8),true,(78367/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,4, true⟩,[187, 5, 21, 10, 187],⟨areaIndex (3,4,8),false,(345039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[188, 6, 22, 11, 157, 200],⟨areaIndex (3,5,8),false,(3283/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[158, 11, 35, 210, 196, 28],⟨areaIndex (0,3,7),false,(574743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[159, 12, 36, 211, 15, 11],⟨areaIndex (1,2,7),true,(117831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[160, 8, 48, 14, 235, 46, 232],⟨areaIndex (0,1,8),true,(15849/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[161, 9, 49, 15, 161],⟨areaIndex (2,3,8),false,(485197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[162, 10, 50, 16, 193, 31],⟨areaIndex (2,4,8),false,(1052/3125)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(1052/3125)⟩, ⟨areaIndex (2,3,8),false,(485197/1000000)⟩, ⟨areaIndex (0,1,8),true,(15849/100000)⟩,
   ⟨areaIndex (1,2,7),true,(117831/1000000)⟩, ⟨areaIndex (0,3,7),false,(574743/1000000)⟩, ⟨areaIndex (3,5,8),false,(3283/10000)⟩,
   ⟨areaIndex (3,4,8),false,(345039/1000000)⟩, ⟨areaIndex (1,5,8),true,(78367/250000)⟩, ⟨areaIndex (7,8,9),true,(108271/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(136953/1000000)⟩, ⟨areaIndex (3,8,9),true,(123379/1000000)⟩, ⟨areaIndex (3,5,8),true,(184423/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[1, 9, 209, 215, 238, 49, 2],⟨areaIndex (0,1,7),true,(30703/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[2, 10, 210, 216, 51, 53],⟨areaIndex (0,2,7),true,(99961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[3, 11, 211, 217, 218, 53],⟨areaIndex (2,5,7),true,(9513/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[4, 12, 212, 218, 197, 9],⟨areaIndex (3,4,7),false,(597677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[0, 207, 13, 16, 53, 240, 3],⟨areaIndex (0,1,8),true,(15919/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[1, 208, 14, 17, 55, 32, 3],⟨areaIndex (0,2,8),true,(60119/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[2, 209, 15, 18, 222, 38, 3],⟨areaIndex (2,5,8),true,(24211/100000)⟩⟩, .regular ⟨.polynomial 30,[32, 216],⟨areaIndex (0,2,3),true,(754359/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 237, 228],⟨areaIndex (0,1,3),true,(34519/100000)⟩⟩, .regular ⟨.polynomial 49,[238, 234, 19],⟨areaIndex (0,3,9),true,(309379/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 36, 225],⟨areaIndex (1,2,3),true,(382159/1000000)⟩⟩, .regular ⟨.polynomial 58,[28, 39, 23],⟨areaIndex (2,3,4),true,(87311/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(87311/125000)⟩, ⟨areaIndex (1,2,3),true,(382159/1000000)⟩, ⟨areaIndex (0,3,9),true,(309379/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(34519/100000)⟩, ⟨areaIndex (0,2,3),true,(754359/1000000)⟩, ⟨areaIndex (2,5,8),true,(24211/100000)⟩,
   ⟨areaIndex (0,2,8),true,(60119/200000)⟩, ⟨areaIndex (0,1,8),true,(15919/100000)⟩, ⟨areaIndex (3,4,7),false,(597677/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(9513/50000)⟩, ⟨areaIndex (0,2,7),true,(99961/500000)⟩, ⟨areaIndex (0,1,7),true,(30703/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 32,[175, 5, 23],⟨areaIndex (2,3,8),false,(480467/1000000)⟩⟩, .regular ⟨.polynomial 33,[228, 222, 22],⟨areaIndex (2,3,8),true,(322953/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[223, 222, 22],⟨areaIndex (2,8,9),true,(294271/1000000)⟩⟩, .regular ⟨.polynomial 34,[4, 8, 30, 1, 178],⟨areaIndex (1,2,8),true,(23667/100000)⟩⟩,
   .regular ⟨.polynomial 52,[5, 225, 0, 231, 3],⟨areaIndex (1,2,7),true,(119781/1000000)⟩⟩, .regular ⟨.polynomial 7,[5, 226, 232, 45, 4],⟨areaIndex (2,4,7),true,(1729/10000)⟩⟩,
   .regular ⟨.polynomial 8,[234, 227, 233, 11, 5],⟨areaIndex (2,5,7),true,(24131/125000)⟩⟩, .regular ⟨.polynomial 37,[11, 225, 52, 7, 182],⟨areaIndex (0,3,4),true,(74037/250000)⟩⟩,
   .regular ⟨.polynomial 9,[0, 6, 249, 8, 221],⟨areaIndex (3,4,8),true,(11443/62500)⟩⟩, .regular ⟨.polynomial 10,[54, 7, 250, 237, 222],⟨areaIndex (3,5,8),true,(7387/40000)⟩⟩,
   .regular ⟨.polynomial 39,[257, 238, 55, 37, 218],⟨areaIndex (0,2,5),true,(7377/40000)⟩⟩, .regular ⟨.polynomial 12,[258, 229, 250, 244, 44],⟨areaIndex (1,4,5),true,(29639/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(29639/250000)⟩, ⟨areaIndex (0,2,5),true,(7377/40000)⟩, ⟨areaIndex (3,5,8),true,(7387/40000)⟩,
   ⟨areaIndex (3,4,8),true,(11443/62500)⟩, ⟨areaIndex (0,3,4),true,(74037/250000)⟩, ⟨areaIndex (2,5,7),true,(24131/125000)⟩,
   ⟨areaIndex (2,4,7),true,(1729/10000)⟩, ⟨areaIndex (1,2,7),true,(119781/1000000)⟩, ⟨areaIndex (1,2,8),true,(23667/100000)⟩,
   ⟨areaIndex (2,8,9),true,(294271/1000000)⟩, ⟨areaIndex (2,3,8),true,(322953/1000000)⟩, ⟨areaIndex (2,3,8),false,(480467/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 40,[1, 230, 251, 240, 38],⟨areaIndex (0,3,5),true,(72191/250000)⟩⟩, .regular ⟨.polynomial 40,[2, 231, 252, 241, 46],⟨areaIndex (2,4,5),true,(65667/500000)⟩⟩,
   .regular ⟨.polynomial 54,[39, 31, 255, 19, 12],⟨areaIndex (0,5,8),false,(99983/250000)⟩⟩, .regular ⟨.polynomial 13,[256, 12, 252, 13, 40],⟨areaIndex (3,8,9),true,(24849/200000)⟩⟩,
   .regular ⟨.polynomial 55,[14, 231, 237, 7, 28],⟨areaIndex (3,7,8),true,(69899/500000)⟩⟩, .regular ⟨.polynomial 15,[11, 258, 232, 21, 238, 9, 33],⟨areaIndex (2,4,8),true,(197961/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[22, 6, 18, 265, 10, 45, 226],⟨areaIndex (0,2,4),true,(276497/1000000)⟩⟩, .regular ⟨.polynomial 16,[23, 249, 244, 30, 21, 14, 231],⟨areaIndex (1,3,7),true,(175057/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[8, 261, 259, 252, 267, 11, 37],⟨areaIndex (0,1,4),true,(111793/1000000)⟩⟩, .regular ⟨.polynomial 19,[25, 236, 13, 242, 2, 4, 227],⟨areaIndex (0,7,8),true,(158183/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[23, 57, 255, 243, 49, 5, 197],⟨areaIndex (1,7,8),true,(7361/40000)⟩⟩, .regular ⟨.polynomial 45,[241, 0, 11, 6, 256, 238, 232],⟨areaIndex (5,7,8),true,(116693/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(116693/1000000)⟩, ⟨areaIndex (1,7,8),true,(7361/40000)⟩, ⟨areaIndex (0,7,8),true,(158183/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(111793/1000000)⟩, ⟨areaIndex (1,3,7),true,(175057/1000000)⟩, ⟨areaIndex (0,2,4),true,(276497/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(197961/1000000)⟩, ⟨areaIndex (3,7,8),true,(69899/500000)⟩, ⟨areaIndex (3,8,9),true,(24849/200000)⟩,
   ⟨areaIndex (0,5,8),false,(99983/250000)⟩, ⟨areaIndex (2,4,5),true,(65667/500000)⟩, ⟨areaIndex (0,3,5),true,(72191/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 46,[252, 254, 257, 244, 51, 240, 235],⟨areaIndex (5,7,9),true,(253091/1000000)⟩⟩, .regular ⟨.polynomial 56,[266, 10, 42],⟨areaIndex (0,3,5),false,(19851/31250)⟩⟩,
   .regular ⟨.polynomial 23,[267, 263, 10],⟨areaIndex (0,3,9),true,(62049/200000)⟩⟩, .regular ⟨.polynomial 24,[22, 7, 254],⟨areaIndex (1,2,3),true,(193919/500000)⟩⟩,
   .regular ⟨.polynomial 48,[26, 10, 19],⟨areaIndex (2,3,4),true,(352001/500000)⟩⟩, .regular ⟨.polynomial 57,[256, 250, 12],⟨areaIndex (2,3,8),true,(162899/500000)⟩⟩,
   .regular ⟨.polynomial 26,[20, 13, 6],⟨areaIndex (3,5,7),true,(220583/500000)⟩⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (1,2,5),true,(193919/500000)⟩⟩,
   .regular ⟨.polynomial 29,[3],⟨areaIndex (2,4,5),false,(147999/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[246, 3, 274, 39, 246],⟨areaIndex (0,2,8),false,(458379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[247, 4, 275, 40, 26, 5],⟨areaIndex (3,4,8),true,(92317/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[248, 5, 276, 41, 22, 263],⟨areaIndex (3,5,8),true,(187323/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(187323/1000000)⟩, ⟨areaIndex (3,4,8),true,(92317/500000)⟩, ⟨areaIndex (0,2,8),false,(458379/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(147999/500000)⟩, ⟨areaIndex (1,2,5),true,(193919/500000)⟩, ⟨areaIndex (3,5,7),true,(220583/500000)⟩,
   ⟨areaIndex (2,3,8),true,(162899/500000)⟩, ⟨areaIndex (2,3,4),true,(352001/500000)⟩, ⟨areaIndex (1,2,3),true,(193919/500000)⟩,
   ⟨areaIndex (0,3,9),true,(62049/200000)⟩, ⟨areaIndex (0,3,5),false,(19851/31250)⟩, ⟨areaIndex (5,7,9),true,(253091/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[249, 6, 277, 42, 9, 261],⟨areaIndex (3,8,9),true,(12509/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[245, 1, 56, 269, 267, 253, 12],⟨areaIndex (7,8,9),true,(108453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,4, true⟩,[244, 3, 20, 8, 244],⟨areaIndex (3,4,8),false,(338223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[214, 8, 32, 266, 252, 26],⟨areaIndex (0,3,7),false,(285463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[215, 4, 45, 10, 290, 43, 287],⟨areaIndex (0,1,8),true,(80159/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[216, 5, 46, 11, 13, 9],⟨areaIndex (1,2,8),true,(6071/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[217, 6, 47, 12, 217],⟨areaIndex (2,3,8),false,(477567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[218, 7, 48, 13, 249, 29],⟨areaIndex (2,4,8),false,(163577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[1, 27, 265, 271, 294, 47, 3],⟨areaIndex (0,1,7),true,(7761/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[2, 28, 266, 272, 49, 51],⟨areaIndex (0,2,7),true,(102719/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,2, false⟩,[3, 29, 267, 273, 18, 4],⟨areaIndex (1,2,7),true,(1919/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[4, 30, 268, 274, 275, 52],⟨areaIndex (2,5,7),true,(194221/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(194221/1000000)⟩, ⟨areaIndex (1,2,7),true,(1919/15625)⟩, ⟨areaIndex (0,2,7),true,(102719/500000)⟩,
   ⟨areaIndex (0,1,7),true,(7761/50000)⟩, ⟨areaIndex (2,4,8),false,(163577/500000)⟩, ⟨areaIndex (2,3,8),false,(477567/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(6071/25000)⟩, ⟨areaIndex (0,1,8),true,(80159/500000)⟩, ⟨areaIndex (0,3,7),false,(285463/500000)⟩,
   ⟨areaIndex (3,4,8),false,(338223/1000000)⟩, ⟨areaIndex (7,8,9),true,(108453/1000000)⟩, ⟨areaIndex (3,8,9),true,(12509/100000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[5, 31, 269, 275, 254, 9],⟨areaIndex (3,4,7),false,(592127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[0, 264, 32, 14, 52, 28, 4],⟨areaIndex (0,1,8),true,(161991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[1, 265, 33, 15, 54, 31, 4],⟨areaIndex (0,2,8),true,(77107/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[2, 266, 34, 16, 279, 37, 3],⟨areaIndex (2,5,8),true,(124467/500000)⟩⟩,
   .regular ⟨.polynomial 30,[30, 273],⟨areaIndex (0,2,3),true,(758033/1000000)⟩⟩, .regular ⟨.polynomial 31,[3, 294, 285],⟨areaIndex (0,1,3),true,(347991/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[295, 291, 17],⟨areaIndex (0,3,9),true,(31109/100000)⟩⟩, .regular ⟨.polynomial 50,[8, 35, 282],⟨areaIndex (1,2,3),true,(390873/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[26, 38, 21],⟨areaIndex (2,3,4),true,(708393/1000000)⟩⟩, .regular ⟨.polynomial 32,[27, 5, 21],⟨areaIndex (2,3,5),true,(152411/200000)⟩⟩,
   .regular ⟨.polynomial 32,[233, 6, 22],⟨areaIndex (2,3,8),false,(470743/1000000)⟩⟩, .regular ⟨.polynomial 51,[280, 279, 21],⟨areaIndex (2,8,9),true,(294453/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(294453/1000000)⟩, ⟨areaIndex (2,3,8),false,(470743/1000000)⟩, ⟨areaIndex (2,3,5),true,(152411/200000)⟩,
   ⟨areaIndex (2,3,4),true,(708393/1000000)⟩, ⟨areaIndex (1,2,3),true,(390873/1000000)⟩, ⟨areaIndex (0,3,9),true,(31109/100000)⟩,
   ⟨areaIndex (0,1,3),true,(347991/1000000)⟩, ⟨areaIndex (0,2,3),true,(758033/1000000)⟩, ⟨areaIndex (2,5,8),true,(124467/500000)⟩,
   ⟨areaIndex (0,2,8),true,(77107/250000)⟩, ⟨areaIndex (0,1,8),true,(161991/1000000)⟩, ⟨areaIndex (3,4,7),false,(592127/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 34,[4, 8, 28, 30, 235],⟨areaIndex (1,2,8),true,(246591/1000000)⟩⟩, .regular ⟨.polynomial 52,[5, 282, 0, 288, 2],⟨areaIndex (1,2,7),true,(125937/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[5, 283, 289, 44, 3],⟨areaIndex (2,4,7),true,(179059/1000000)⟩⟩, .regular ⟨.polynomial 8,[5, 284, 290, 11, 4],⟨areaIndex (2,5,7),true,(199731/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 282, 51, 7, 239],⟨areaIndex (0,3,4),true,(151629/500000)⟩⟩, .regular ⟨.polynomial 9,[0, 35, 306, 8, 278],⟨areaIndex (3,4,8),true,(9387/50000)⟩⟩,
   .regular ⟨.polynomial 10,[53, 36, 307, 8, 279],⟨areaIndex (3,5,8),true,(94023/500000)⟩⟩, .regular ⟨.polynomial 60,[48, 285, 306, 10, 34],⟨areaIndex (0,3,4),true,(309443/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[315, 10, 55, 36, 276],⟨areaIndex (0,2,5),true,(189801/1000000)⟩⟩, .regular ⟨.polynomial 12,[316, 287, 308, 302, 43],⟨areaIndex (1,4,5),true,(24837/200000)⟩⟩,
   .regular ⟨.polynomial 40,[1, 288, 309, 12, 37],⟨areaIndex (0,3,5),true,(37383/125000)⟩⟩, .regular ⟨.polynomial 40,[2, 289, 310, 13, 45],⟨areaIndex (2,4,5),true,(69677/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(69677/500000)⟩, ⟨areaIndex (0,3,5),true,(37383/125000)⟩, ⟨areaIndex (1,4,5),true,(24837/200000)⟩,
   ⟨areaIndex (0,2,5),true,(189801/1000000)⟩, ⟨areaIndex (0,3,4),true,(309443/1000000)⟩, ⟨areaIndex (3,5,8),true,(94023/500000)⟩,
   ⟨areaIndex (3,4,8),true,(9387/50000)⟩, ⟨areaIndex (0,3,4),true,(151629/500000)⟩, ⟨areaIndex (2,5,7),true,(199731/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(179059/1000000)⟩, ⟨areaIndex (1,2,7),true,(125937/1000000)⟩, ⟨areaIndex (1,2,8),true,(246591/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 13,[313, 12, 309, 42, 38],⟨areaIndex (3,8,9),true,(62921/500000)⟩⟩, .regular ⟨.polynomial 55,[43, 288, 294, 7, 29],⟨areaIndex (3,7,8),true,(145983/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[11, 315, 289, 21, 295, 6, 34],⟨areaIndex (2,4,8),true,(50763/250000)⟩⟩, .regular ⟨.polynomial 43,[22, 5, 18, 322, 7, 43, 283],⟨areaIndex (0,2,4),true,(290653/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[23, 306, 301, 31, 21, 14, 288],⟨areaIndex (1,3,7),true,(178833/1000000)⟩⟩, .regular ⟨.polynomial 19,[24, 292, 9, 298, 1, 3, 283],⟨areaIndex (0,7,8),true,(32879/200000)⟩⟩,
   .regular ⟨.polynomial 44,[22, 54, 311, 299, 46, 4, 253],⟨areaIndex (1,7,8),true,(190151/1000000)⟩⟩, .regular ⟨.polynomial 45,[297, 0, 9, 5, 312, 294, 288],⟨areaIndex (5,7,8),true,(59539/500000)⟩⟩,
   .regular ⟨.polynomial 23,[321, 317, 7],⟨areaIndex (0,3,9),true,(155921/500000)⟩⟩, .regular ⟨.polynomial 24,[19, 4, 308],⟨areaIndex (1,2,3),true,(39777/100000)⟩⟩,
   .regular ⟨.polynomial 48,[52, 7, 16],⟨areaIndex (2,3,4),true,(71659/100000)⟩⟩, .regular ⟨.polynomial 61,[53, 31, 16],⟨areaIndex (2,3,5),true,(381389/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(381389/500000)⟩, ⟨areaIndex (2,3,4),true,(71659/100000)⟩, ⟨areaIndex (1,2,3),true,(39777/100000)⟩,
   ⟨areaIndex (0,3,9),true,(155921/500000)⟩, ⟨areaIndex (5,7,8),true,(59539/500000)⟩, ⟨areaIndex (1,7,8),true,(190151/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(32879/200000)⟩, ⟨areaIndex (1,3,7),true,(178833/1000000)⟩, ⟨areaIndex (0,2,4),true,(290653/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(50763/250000)⟩, ⟨areaIndex (3,7,8),true,(145983/1000000)⟩, ⟨areaIndex (3,8,9),true,(62921/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 57,[311, 305, 10],⟨areaIndex (2,3,8),true,(331983/1000000)⟩⟩, .regular ⟨.polynomial 26,[18, 11, 5],⟨areaIndex (3,5,7),true,(453107/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (1,2,5),true,(39777/100000)⟩⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (2,4,5),false,(28341/100000)⟩⟩,
   .regular ⟨.polynomial 29,[16],⟨areaIndex (2,3,4),false,(430323/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[302, 4, 330, 38, 21, 6],⟨areaIndex (3,4,8),true,(3017/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[303, 5, 331, 39, 19, 6],⟨areaIndex (3,5,8),true,(194057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[304, 6, 332, 40, 10, 316],⟨areaIndex (3,8,9),true,(63941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,4, true⟩,[3, 2, 17, 7, 3],⟨areaIndex (3,4,8),false,(325611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[4, 3, 18, 8, 268, 311],⟨areaIndex (3,5,8),false,(12291/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[269, 8, 30, 321, 307, 23],⟨areaIndex (0,3,7),false,(281703/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[270, 4, 43, 10, 345, 41, 342],⟨areaIndex (0,1,8),true,(20373/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(20373/125000)⟩, ⟨areaIndex (0,3,7),false,(281703/500000)⟩, ⟨areaIndex (3,5,8),false,(12291/40000)⟩,
   ⟨areaIndex (3,4,8),false,(325611/1000000)⟩, ⟨areaIndex (3,8,9),true,(63941/500000)⟩, ⟨areaIndex (3,5,8),true,(194057/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(3017/15625)⟩, ⟨areaIndex (2,3,4),false,(430323/500000)⟩, ⟨areaIndex (2,4,5),false,(28341/100000)⟩,
   ⟨areaIndex (1,2,5),true,(39777/100000)⟩, ⟨areaIndex (3,5,7),true,(453107/1000000)⟩, ⟨areaIndex (2,3,8),true,(331983/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[271, 5, 44, 11, 14, 9],⟨areaIndex (1,2,8),true,(63691/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[272, 6, 45, 12, 272],⟨areaIndex (2,3,8),false,(464009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[273, 7, 46, 13, 9, 26],⟨areaIndex (2,4,8),false,(77621/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[274, 8, 47, 14, 274],⟨areaIndex (2,5,8),false,(2381/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[2, 26, 321, 327, 350, 46, 4],⟨areaIndex (0,1,7),true,(158133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[3, 27, 322, 328, 48, 50],⟨areaIndex (0,2,7),true,(213747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,2, false⟩,[4, 28, 323, 329, 20, 5],⟨areaIndex (1,2,7),true,(26157/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[5, 29, 324, 330, 19, 51],⟨areaIndex (2,5,7),true,(101387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[6, 30, 325, 331, 15, 11],⟨areaIndex (3,4,7),false,(290457/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[0, 320, 31, 15, 52, 29, 3],⟨areaIndex (0,2,8),true,(320209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[1, 321, 32, 16, 22, 34, 2],⟨areaIndex (2,5,8),true,(260239/1000000)⟩⟩, .regular ⟨.polynomial 30,[29, 328],⟨areaIndex (0,2,3),true,(152849/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(152849/200000)⟩, ⟨areaIndex (2,5,8),true,(260239/1000000)⟩, ⟨areaIndex (0,2,8),true,(320209/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(290457/500000)⟩, ⟨areaIndex (2,5,7),true,(101387/500000)⟩, ⟨areaIndex (1,2,7),true,(26157/200000)⟩,
   ⟨areaIndex (0,2,7),true,(213747/1000000)⟩, ⟨areaIndex (0,1,7),true,(158133/1000000)⟩, ⟨areaIndex (2,5,8),false,(2381/6250)⟩,
   ⟨areaIndex (2,4,8),false,(77621/250000)⟩, ⟨areaIndex (2,3,8),false,(464009/1000000)⟩, ⟨areaIndex (1,2,8),true,(63691/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 49,[349, 345, 16],⟨areaIndex (0,3,9),true,(156941/500000)⟩⟩, .regular ⟨.polynomial 50,[6, 32, 336],⟨areaIndex (1,2,3),true,(201309/500000)⟩⟩,
   .regular ⟨.polynomial 58,[25, 35, 20],⟨areaIndex (2,3,4),true,(728123/1000000)⟩⟩, .regular ⟨.polynomial 32,[26, 4, 20],⟨areaIndex (2,3,5),true,(786279/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[287, 5, 21],⟨areaIndex (2,3,8),false,(14147/31250)⟩⟩, .regular ⟨.polynomial 34,[3, 6, 26, 28, 288],⟨areaIndex (1,2,8),true,(261113/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[4, 335, 0, 341, 1],⟨areaIndex (1,2,7),true,(136351/1000000)⟩⟩, .regular ⟨.polynomial 7,[4, 336, 342, 40, 2],⟨areaIndex (2,4,7),true,(191293/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 334, 45, 5, 291],⟨areaIndex (0,3,4),true,(63689/200000)⟩⟩, .regular ⟨.polynomial 9,[0, 32, 358, 6, 330],⟨areaIndex (3,4,8),true,(98859/500000)⟩⟩,
   .regular ⟨.polynomial 10,[47, 33, 359, 6, 331],⟨areaIndex (3,5,8),true,(49137/250000)⟩⟩, .regular ⟨.polynomial 10,[332, 25, 360, 7, 34],⟨areaIndex (0,3,5),false,(147907/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,5),false,(147907/250000)⟩, ⟨areaIndex (3,5,8),true,(49137/250000)⟩, ⟨areaIndex (3,4,8),true,(98859/500000)⟩,
   ⟨areaIndex (0,3,4),true,(63689/200000)⟩, ⟨areaIndex (2,4,7),true,(191293/1000000)⟩, ⟨areaIndex (1,2,7),true,(136351/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(261113/1000000)⟩, ⟨areaIndex (2,3,8),false,(14147/31250)⟩, ⟨areaIndex (2,3,5),true,(786279/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(728123/1000000)⟩, ⟨areaIndex (1,2,3),true,(201309/500000)⟩, ⟨areaIndex (0,3,9),true,(156941/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 60,[44, 338, 359, 9, 32],⟨areaIndex (0,3,4),true,(334307/1000000)⟩⟩, .regular ⟨.polynomial 39,[368, 9, 50, 34, 329],⟨areaIndex (0,2,5),true,(199369/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[369, 340, 361, 355, 2],⟨areaIndex (1,4,5),true,(133337/1000000)⟩⟩, .regular ⟨.polynomial 40,[1, 341, 362, 11, 35],⟨areaIndex (0,3,5),true,(80859/250000)⟩⟩,
   .regular ⟨.polynomial 40,[2, 342, 363, 12, 4],⟨areaIndex (2,4,5),true,(154937/1000000)⟩⟩, .regular ⟨.polynomial 55,[40, 340, 346, 7, 26],⟨areaIndex (3,7,8),true,(79331/500000)⟩⟩,
   .regular ⟨.polynomial 15,[10, 367, 341, 18, 347, 5, 31],⟨areaIndex (2,4,8),true,(212911/1000000)⟩⟩, .regular ⟨.polynomial 43,[19, 4, 16, 374, 6, 40, 335],⟨areaIndex (0,2,4),true,(314073/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[20, 358, 353, 27, 19, 13, 340],⟨areaIndex (1,3,7),true,(23159/125000)⟩⟩, .regular ⟨.polynomial 62,[347, 23, 368, 44, 5, 2, 29],⟨areaIndex (0,3,4),true,(13599/40000)⟩⟩,
   .regular ⟨.polynomial 20,[348, 351, 5, 4, 18, 345, 41],⟨areaIndex (5,7,8),true,(15447/125000)⟩⟩, .regular ⟨.polynomial 24,[16, 2, 358],⟨areaIndex (1,2,3),true,(414623/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(414623/1000000)⟩, ⟨areaIndex (5,7,8),true,(15447/125000)⟩, ⟨areaIndex (0,3,4),true,(13599/40000)⟩,
   ⟨areaIndex (1,3,7),true,(23159/125000)⟩, ⟨areaIndex (0,2,4),true,(314073/1000000)⟩, ⟨areaIndex (2,4,8),true,(212911/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(79331/500000)⟩, ⟨areaIndex (2,4,5),true,(154937/1000000)⟩, ⟨areaIndex (0,3,5),true,(80859/250000)⟩,
   ⟨areaIndex (1,4,5),true,(133337/1000000)⟩, ⟨areaIndex (0,2,5),true,(199369/1000000)⟩, ⟨areaIndex (0,3,4),true,(334307/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 48,[47, 5, 14],⟨areaIndex (2,3,4),true,(185653/250000)⟩⟩, .regular ⟨.polynomial 61,[48, 26, 14],⟨areaIndex (2,3,5),true,(78877/100000)⟩⟩,
   .regular ⟨.polynomial 57,[361, 355, 8],⟨areaIndex (2,3,8),true,(172331/500000)⟩⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (1,2,5),true,(414623/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[3],⟨areaIndex (2,4,5),false,(64347/250000)⟩⟩, .regular ⟨.polynomial 29,[12],⟨areaIndex (2,3,4),false,(845063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[351, 3, 379, 32, 351],⟨areaIndex (0,2,8),false,(87903/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[352, 4, 380, 33, 9, 6],⟨areaIndex (3,4,8),true,(53079/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[353, 5, 381, 34, 16, 6],⟨areaIndex (3,5,8),true,(26339/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[354, 6, 382, 35, 380, 16, 359],⟨areaIndex (4,5,8),true,(49783/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, false⟩,[4, 2, 15, 7, 34, 14],⟨areaIndex (0,2,8),true,(80161/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, false⟩,[5, 3, 16, 8, 356, 13],⟨areaIndex (0,3,8),false,(31951/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(31951/200000)⟩, ⟨areaIndex (0,2,8),true,(80161/250000)⟩, ⟨areaIndex (4,5,8),true,(49783/500000)⟩,
   ⟨areaIndex (3,5,8),true,(26339/125000)⟩, ⟨areaIndex (3,4,8),true,(53079/250000)⟩, ⟨areaIndex (0,2,8),false,(87903/200000)⟩,
   ⟨areaIndex (2,3,4),false,(845063/1000000)⟩, ⟨areaIndex (2,4,5),false,(64347/250000)⟩, ⟨areaIndex (1,2,5),true,(414623/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(172331/500000)⟩, ⟨areaIndex (2,3,5),true,(78877/100000)⟩, ⟨areaIndex (2,3,4),true,(185653/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[6, 4, 17, 9, 6],⟨areaIndex (2,3,8),false,(104959/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[7, 5, 18, 10, 11, 20],⟨areaIndex (2,5,8),true,(261919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,4, true⟩,[8, 6, 19, 11, 8],⟨areaIndex (3,4,8),false,(28749/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[322, 6, 1, 12, 15, 11],⟨areaIndex (1,2,8),true,(27729/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[323, 7, 2, 13, 10, 23],⟨areaIndex (2,4,8),false,(134369/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[324, 8, 3, 14, 324],⟨areaIndex (2,5,8),false,(175813/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[5, 24, 371, 377, 42, 7],⟨areaIndex (0,2,7),true,(240319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,3, false⟩,[6, 25, 372, 378, 364, 7],⟨areaIndex (0,3,7),false,(523949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,8, false⟩,[7, 26, 373, 379, 13, 393],⟨areaIndex (0,7,8),false,(56049/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,2, false⟩,[8, 27, 374, 380, 21, 5],⟨areaIndex (1,2,7),true,(153269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[9, 28, 375, 381, 21, 27],⟨areaIndex (2,4,7),true,(105831/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[10, 29, 376, 382, 21, 9],⟨areaIndex (2,5,7),true,(232743/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(232743/1000000)⟩, ⟨areaIndex (2,4,7),true,(105831/500000)⟩, ⟨areaIndex (1,2,7),true,(153269/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(56049/250000)⟩, ⟨areaIndex (0,3,7),false,(523949/1000000)⟩, ⟨areaIndex (0,2,7),true,(240319/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(175813/500000)⟩, ⟨areaIndex (2,4,8),false,(134369/500000)⟩, ⟨areaIndex (1,2,8),true,(27729/100000)⟩,
   ⟨areaIndex (3,4,8),false,(28749/100000)⟩, ⟨areaIndex (2,5,8),true,(261919/1000000)⟩, ⟨areaIndex (2,3,8),false,(104959/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[11, 30, 377, 383, 18, 9],⟨areaIndex (3,4,7),false,(267179/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,5,8, false⟩,[12, 31, 378, 384, 7, 16],⟨areaIndex (5,7,8),false,(14917/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[1, 373, 32, 18, 50, 30, 7],⟨areaIndex (0,2,8),true,(176701/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[2, 374, 33, 19, 26, 4],⟨areaIndex (2,4,8),true,(6667/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[3, 375, 34, 20, 26, 35, 4],⟨areaIndex (2,5,8),true,(74041/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,3,4, true⟩,[4, 376, 35, 21, 4],⟨areaIndex (3,4,8),false,(35337/125000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 403, 27],⟨areaIndex (0,2,3),true,(98883/125000)⟩⟩, .regular ⟨.polynomial 50,[9, 34, 390],⟨areaIndex (1,2,3),true,(431541/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[29, 4, 24],⟨areaIndex (2,3,4),true,(385161/500000)⟩⟩, .regular ⟨.polynomial 32,[30, 4, 24],⟨areaIndex (2,3,5),true,(425769/500000)⟩⟩,
   .regular ⟨.polynomial 32,[341, 5, 25],⟨areaIndex (2,3,8),false,(100031/250000)⟩⟩, .regular ⟨.polynomial 32,[342, 32, 6],⟨areaIndex (3,5,8),false,(133087/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(133087/500000)⟩, ⟨areaIndex (2,3,8),false,(100031/250000)⟩, ⟨areaIndex (2,3,5),true,(425769/500000)⟩,
   ⟨areaIndex (2,3,4),true,(385161/500000)⟩, ⟨areaIndex (1,2,3),true,(431541/1000000)⟩, ⟨areaIndex (0,2,3),true,(98883/125000)⟩,
   ⟨areaIndex (3,4,8),false,(35337/125000)⟩, ⟨areaIndex (2,5,8),true,(74041/250000)⟩, ⟨areaIndex (2,4,8),true,(6667/31250)⟩,
   ⟨areaIndex (0,2,8),true,(176701/500000)⟩, ⟨areaIndex (5,7,8),false,(14917/100000)⟩, ⟨areaIndex (3,4,7),false,(267179/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 33,[1, 395, 389],⟨areaIndex (3,7,8),false,(53531/250000)⟩⟩, .regular ⟨.polynomial 63,[28, 43, 38],⟨areaIndex (3,5,7),true,(9859/20000)⟩⟩,
   .regular ⟨.polynomial 64,[6, 45, 34, 5, 345],⟨areaIndex (1,2,4),true,(425859/1000000)⟩⟩, .regular ⟨.polynomial 7,[6, 392, 398, 11, 4],⟨areaIndex (2,4,7),true,(228631/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 390, 48, 7, 347],⟨areaIndex (0,3,4),true,(355809/1000000)⟩⟩, .regular ⟨.polynomial 9,[0, 38, 414, 8, 386],⟨areaIndex (3,4,8),true,(55369/250000)⟩⟩,
   .regular ⟨.polynomial 9,[387, 12, 415, 9, 39],⟨areaIndex (0,3,4),false,(7994/15625)⟩⟩, .regular ⟨.polynomial 10,[51, 40, 416, 9, 388],⟨areaIndex (3,5,8),true,(108683/500000)⟩⟩,
   .regular ⟨.polynomial 60,[48, 394, 415, 11, 1],⟨areaIndex (2,4,5),true,(98559/500000)⟩⟩, .regular ⟨.polynomial 65,[386, 40, 6, 395, 12],⟨areaIndex (1,4,5),false,(3077/12500)⟩⟩,
   .regular ⟨.polynomial 11,[13, 393, 6, 4, 21],⟨areaIndex (2,4,8),true,(57207/250000)⟩⟩, .regular ⟨.polynomial 66,[426, 2, 418, 43, 1],⟨areaIndex (0,2,5),true,(231117/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(231117/1000000)⟩, ⟨areaIndex (2,4,8),true,(57207/250000)⟩, ⟨areaIndex (1,4,5),false,(3077/12500)⟩,
   ⟨areaIndex (2,4,5),true,(98559/500000)⟩, ⟨areaIndex (3,5,8),true,(108683/500000)⟩, ⟨areaIndex (0,3,4),false,(7994/15625)⟩,
   ⟨areaIndex (3,4,8),true,(55369/250000)⟩, ⟨areaIndex (0,3,4),true,(355809/1000000)⟩, ⟨areaIndex (2,4,7),true,(228631/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(425859/1000000)⟩, ⟨areaIndex (3,5,7),true,(9859/20000)⟩, ⟨areaIndex (3,7,8),false,(53531/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 40,[0, 398, 419, 14, 43],⟨areaIndex (0,3,5),true,(391187/1000000)⟩⟩, .regular ⟨.polynomial 67,[1, 39, 420, 20, 44],⟨areaIndex (0,5,8),true,(98207/500000)⟩⟩,
   .regular ⟨.polynomial 68,[409, 51, 403, 12, 13],⟨areaIndex (2,5,7),true,(133887/500000)⟩⟩, .regular ⟨.polynomial 54,[424, 22, 1, 48, 15],⟨areaIndex (0,2,8),true,(357809/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[0, 42, 2, 5, 34],⟨areaIndex (0,4,8),true,(229137/1000000)⟩⟩, .regular ⟨.polynomial 70,[1, 400, 0, 406, 32],⟨areaIndex (2,4,8),true,(121737/500000)⟩⟩,
   .regular ⟨.polynomial 71,[51, 44, 0, 10, 36],⟨areaIndex (3,4,8),true,(248103/1000000)⟩⟩, .regular ⟨.polynomial 55,[52, 402, 408, 0, 38],⟨areaIndex (3,7,8),true,(205133/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[39, 19, 53, 403, 409],⟨areaIndex (3,4,8),false,(274083/1000000)⟩⟩, .regular ⟨.polynomial 72,[40, 31, 410, 47, 404],⟨areaIndex (2,5,8),false,(82871/250000)⟩⟩,
   .regular ⟨.polynomial 73,[14, 405, 2, 48, 1],⟨areaIndex (5,7,8),true,(148273/1000000)⟩⟩, .regular ⟨.polynomial 74,[1, 39, 0, 28, 412, 10, 432],⟨areaIndex (2,5,7),false,(26891/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(26891/125000)⟩, ⟨areaIndex (5,7,8),true,(148273/1000000)⟩, ⟨areaIndex (2,5,8),false,(82871/250000)⟩,
   ⟨areaIndex (3,4,8),false,(274083/1000000)⟩, ⟨areaIndex (3,7,8),true,(205133/1000000)⟩, ⟨areaIndex (3,4,8),true,(248103/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(121737/500000)⟩, ⟨areaIndex (0,4,8),true,(229137/1000000)⟩, ⟨areaIndex (0,2,8),true,(357809/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(133887/500000)⟩, ⟨areaIndex (0,5,8),true,(98207/500000)⟩, ⟨areaIndex (0,3,5),true,(391187/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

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
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  exact false_of_endpoints (l := 9) (u := 0)
    (index := areaIndex (2,5,7)) (low := (133887/500000))
    (high := (26891/125000)) hb33
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmmmppmpStage0
