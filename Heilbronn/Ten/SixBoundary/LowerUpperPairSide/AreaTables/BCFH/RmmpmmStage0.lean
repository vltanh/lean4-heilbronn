module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(837971/1000000)), ((21139/200000),(57397/100000)), ((53829/125000),(881577/1000000)), ((83193/200000),(907/1000)), ((53829/125000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21133/200000),(192827/250000)), ((119863/1000000),(667273/1000000)), ((21133/200000),(192827/250000)), ((35959/100000),(907/1000)), ((71/100),(1)), ((119863/1000000),(743661/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) true, Bracket.fact (0,7,9) false,
   Bracket.fact (1,4,7) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(898825378733/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(87759157513/100000000000)⟩,
   ⟨areaIndex (0,1,2),false,(325083307711/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(101174621267/1000000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (898825378733/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (87759157513/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (325083307711/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (101174621267/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def terms1 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,3,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation2 : Relation := .fan (0,1,3) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,1,3) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (0,3,9) 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,1,3,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨0,2,3,7,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,0,1,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨8,3,4,7,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 7 0 2 3 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 7 0 2 3 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 7 0 3 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 7 0 1 3 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 3 8 0 2 4 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 7 8 0 2 3 4

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 7 8 0 2 4 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 7 8 1 2 3 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,2,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,3,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,3,8,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,7,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (1,2,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (1,3,4,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,3,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def terms34 : SignedPoly := [((-1),[(0,1,7),(0,7,9)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (0,2,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,2,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,3,4) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨7,1,3,8,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨8,0,2,4,7⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 0 3 2 4 7 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 0 3 4 7 8 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 0 9 2 3 7 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 0 9 2 4 7 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,1,2,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,4,7,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (1,7,8,9)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (2,5,7,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def terms55 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation56 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (0,1,8,9)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (0,3,7,9)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨8,0,1,3,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨8,0,1,2,3⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 0 7 1 2 3 9

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨7,0,1,2,8⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (1,2,4,7)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (1,4,7,9)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (4,5,7,8)

def clause67 : Clause := [(relation67.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 22],⟨areaIndex (0,7,8),false,(138871/500000)⟩⟩, .regular ⟨.polynomial 1,[5, 11],⟨areaIndex (3,7,8),false,(187287/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[6, 14],⟨areaIndex (7,8,9),false,(187287/1000000)⟩⟩, .regular ⟨.polynomial 2,[11, 38, 28],⟨areaIndex (0,1,7),false,(63199/125000)⟩⟩,
   .regular ⟨.polynomial 3,[12, 38, 28],⟨areaIndex (0,1,8),false,(63199/125000)⟩⟩, .regular ⟨.polynomial 4,[9, 39, 32],⟨areaIndex (3,8,9),false,(415137/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[50, 39, 49, 43, 13],⟨areaIndex (0,1,9),true,(71807/500000)⟩⟩, .regular ⟨.polynomial 6,[50, 34, 0, 41, 11],⟨areaIndex (0,1,8),true,(52591/200000)⟩⟩,
   .regular ⟨.polynomial 7,[49, 36, 45, 43, 12],⟨areaIndex (0,2,7),true,(114959/1000000)⟩⟩, .regular ⟨.polynomial 8,[53, 29, 50, 35, 14],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 9,[51, 34, 44, 0, 18],⟨areaIndex (2,3,8),true,(231809/1000000)⟩⟩, .regular ⟨.polynomial 10,[54, 31, 44, 1, 18],⟨areaIndex (1,3,9),true,(38309/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(38309/250000)⟩, ⟨areaIndex (2,3,8),true,(231809/1000000)⟩, ⟨areaIndex (1,2,3),true,(52731/500000)⟩,
   ⟨areaIndex (0,2,7),true,(114959/1000000)⟩, ⟨areaIndex (0,1,8),true,(52591/200000)⟩, ⟨areaIndex (0,1,9),true,(71807/500000)⟩,
   ⟨areaIndex (3,8,9),false,(415137/1000000)⟩, ⟨areaIndex (0,1,8),false,(63199/125000)⟩, ⟨areaIndex (0,1,7),false,(63199/125000)⟩,
   ⟨areaIndex (7,8,9),false,(187287/1000000)⟩, ⟨areaIndex (3,7,8),false,(187287/1000000)⟩, ⟨areaIndex (0,7,8),false,(138871/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[46, 0, 45, 36, 20],⟨areaIndex (3,8,9),true,(29609/125000)⟩⟩, .regular ⟨.polynomial 12,[20, 7, 47, 33, 46],⟨areaIndex (2,3,8),false,(525197/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[49, 37, 45, 39, 10],⟨areaIndex (3,4,7),true,(1283/12500)⟩⟩, .regular ⟨.polynomial 14,[6, 27, 50, 31, 14],⟨areaIndex (2,3,7),true,(65957/500000)⟩⟩,
   .regular ⟨.polynomial 15,[41, 32, 38, 0, 14],⟨areaIndex (1,2,7),true,(27921/250000)⟩⟩, .regular ⟨.polynomial 16,[31, 27, 4, 28, 15],⟨areaIndex (4,8,9),true,(81901/500000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 38, 51, 44, 19],⟨areaIndex (0,2,9),true,(5533/50000)⟩⟩, .regular ⟨.polynomial 18,[0, 32, 49, 39, 23],⟨areaIndex (2,4,9),true,(9507/100000)⟩⟩,
   .regular ⟨.polynomial 19,[61, 42, 54, 3, 58, 45, 6],⟨areaIndex (0,1,7),true,(192071/1000000)⟩⟩, .regular ⟨.polynomial 20,[41, 0, 54, 4, 2, 46, 28],⟨areaIndex (1,7,9),true,(29389/250000)⟩⟩,
   .regular ⟨.polynomial 21,[56, 0, 49, 47, 55, 44, 16],⟨areaIndex (0,1,7),true,(244309/1000000)⟩⟩, .regular ⟨.polynomial 22,[66, 39, 47, 14, 57, 6, 18],⟨areaIndex (2,3,7),true,(211637/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(211637/1000000)⟩, ⟨areaIndex (0,1,7),true,(244309/1000000)⟩, ⟨areaIndex (1,7,9),true,(29389/250000)⟩,
   ⟨areaIndex (0,1,7),true,(192071/1000000)⟩, ⟨areaIndex (2,4,9),true,(9507/100000)⟩, ⟨areaIndex (0,2,9),true,(5533/50000)⟩,
   ⟨areaIndex (4,8,9),true,(81901/500000)⟩, ⟨areaIndex (1,2,7),true,(27921/250000)⟩, ⟨areaIndex (2,3,7),true,(65957/500000)⟩,
   ⟨areaIndex (3,4,7),true,(1283/12500)⟩, ⟨areaIndex (2,3,8),false,(525197/1000000)⟩, ⟨areaIndex (3,8,9),true,(29609/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[43, 58, 56, 13, 63, 38, 30],⟨areaIndex (3,5,8),true,(26869/250000)⟩⟩, .regular ⟨.polynomial 24,[66, 36, 46, 54, 61, 41, 31],⟨areaIndex (3,7,8),true,(96377/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 55, 56, 42, 7, 37, 32],⟨areaIndex (7,8,9),true,(18983/200000)⟩⟩, .regular ⟨.polynomial 26,[47, 49, 15, 43, 53, 1, 24],⟨areaIndex (1,2,3),true,(170129/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[19, 57, 44],⟨areaIndex (0,2,8),true,(300959/1000000)⟩⟩, .regular ⟨.polynomial 28,[63, 58, 3],⟨areaIndex (0,3,7),true,(282377/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[64, 34, 17],⟨areaIndex (0,8,9),false,(91453/200000)⟩⟩, .regular ⟨.polynomial 30,[60, 59, 4],⟨areaIndex (0,8,9),true,(56183/200000)⟩⟩,
   .regular ⟨.polynomial 30,[61, 1, 5],⟨areaIndex (0,7,9),false,(5387/20000)⟩⟩, .regular ⟨.polynomial 31,[16, 55, 49],⟨areaIndex (1,2,8),true,(74421/250000)⟩⟩,
   .regular ⟨.polynomial 32,[59, 57, 19],⟨areaIndex (1,3,4),true,(902/3125)⟩⟩, .regular ⟨.polynomial 33,[60, 57, 9],⟨areaIndex (1,3,8),true,(282377/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(282377/1000000)⟩, ⟨areaIndex (1,3,4),true,(902/3125)⟩, ⟨areaIndex (1,2,8),true,(74421/250000)⟩,
   ⟨areaIndex (0,7,9),false,(5387/20000)⟩, ⟨areaIndex (0,8,9),true,(56183/200000)⟩, ⟨areaIndex (0,8,9),false,(91453/200000)⟩,
   ⟨areaIndex (0,3,7),true,(282377/1000000)⟩, ⟨areaIndex (0,2,8),true,(300959/1000000)⟩, ⟨areaIndex (1,2,3),true,(170129/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(18983/200000)⟩, ⟨areaIndex (3,7,8),true,(96377/1000000)⟩, ⟨areaIndex (3,5,8),true,(26869/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.support 34 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [13, 3] ⟨areaIndex (0,1,9),true,(179983/1000000)⟩, .regular ⟨.polynomial 35,[52],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 36,[57],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[47, 3, 73, 31, 83, 46],⟨areaIndex (0,2,8),false,(504511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,9, true⟩,[48, 4, 74, 32, 3, 44],⟨areaIndex (0,8,9),false,(215689/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[49, 5, 75, 33, 50, 44],⟨areaIndex (1,2,8),false,(37897/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[50, 6, 76, 34, 83, 14],⟨areaIndex (2,3,8),true,(60333/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[51, 7, 77, 35, 76, 31],⟨areaIndex (3,8,9),true,(119771/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[51, 1, 78, 15, 76, 63, 59],⟨areaIndex (4,5,8),true,(9699/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[5, 61, 74, 36, 78, 65, 1],⟨areaIndex (3,7,9),true,(237177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[6, 62, 75, 37, 76, 26, 28],⟨areaIndex (4,7,9),true,(13821/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[51, 1, 75, 17, 88, 28],⟨areaIndex (0,2,7),true,(121693/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(121693/1000000)⟩, ⟨areaIndex (4,7,9),true,(13821/62500)⟩, ⟨areaIndex (3,7,9),true,(237177/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(9699/62500)⟩, ⟨areaIndex (3,8,9),true,(119771/500000)⟩, ⟨areaIndex (2,3,8),true,(60333/250000)⟩,
   ⟨areaIndex (1,2,8),false,(37897/62500)⟩, ⟨areaIndex (0,8,9),false,(215689/500000)⟩, ⟨areaIndex (0,2,8),false,(504511/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,1,9),true,(179983/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[52, 2, 76, 18, 52],⟨areaIndex (0,3,7),false,(1428/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,4, true⟩,[53, 5, 17, 83, 55, 70, 29],⟨areaIndex (2,4,8),false,(81861/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[54, 6, 18, 84, 54],⟨areaIndex (3,8,9),false,(206611/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[10, 24, 79, 80, 95, 17, 77],⟨areaIndex (1,2,7),true,(137127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[10, 68, 74, 0, 17, 73, 66],⟨areaIndex (3,4,7),true,(25381/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[15, 28, 70, 10, 97, 96, 95],⟨areaIndex (0,1,8),true,(17367/62500)⟩⟩,
   .regular ⟨.polynomial 37,[70, 28],⟨areaIndex (0,2,3),true,(696227/1000000)⟩⟩, .regular ⟨.polynomial 1,[29, 28],⟨areaIndex (0,3,9),true,(349071/500000)⟩⟩,
   .regular ⟨.polynomial 1,[60, 29],⟨areaIndex (3,7,8),false,(46343/250000)⟩⟩, .regular ⟨.polynomial 1,[61, 31],⟨areaIndex (7,8,9),false,(18391/100000)⟩⟩,
   .regular ⟨.polynomial 38,[69, 31],⟨areaIndex (0,4,9),true,(138953/200000)⟩⟩, .regular ⟨.polynomial 39,[11, 88, 75],⟨areaIndex (0,2,8),true,(307693/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(307693/1000000)⟩, ⟨areaIndex (0,4,9),true,(138953/200000)⟩, ⟨areaIndex (7,8,9),false,(18391/100000)⟩,
   ⟨areaIndex (3,7,8),false,(46343/250000)⟩, ⟨areaIndex (0,3,9),true,(349071/500000)⟩, ⟨areaIndex (0,2,3),true,(696227/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(17367/62500)⟩, ⟨areaIndex (3,4,7),true,(25381/200000)⟩, ⟨areaIndex (1,2,7),true,(137127/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(206611/500000)⟩, ⟨areaIndex (2,4,8),false,(81861/200000)⟩, ⟨areaIndex (0,3,7),false,(1428/3125)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[8, 82, 76],⟨areaIndex (1,2,8),true,(323127/1000000)⟩⟩, .regular ⟨.polynomial 41,[86, 84, 8],⟨areaIndex (1,3,4),true,(62581/200000)⟩⟩,
   .regular ⟨.polynomial 7,[7, 90, 43, 32, 66],⟨areaIndex (0,2,7),true,(121957/1000000)⟩⟩, .regular ⟨.polynomial 42,[99, 31, 97, 4, 67],⟨areaIndex (0,4,8),true,(118193/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[9, 28, 98, 36, 72],⟨areaIndex (2,3,8),true,(242049/1000000)⟩⟩, .regular ⟨.polynomial 10,[108, 85, 9, 37, 72],⟨areaIndex (1,3,9),true,(4079/20000)⟩⟩,
   .regular ⟨.polynomial 15,[91, 82, 88, 42, 9],⟨areaIndex (1,2,7),true,(76417/500000)⟩⟩, .regular ⟨.polynomial 43,[92, 40, 89, 21, 10],⟨areaIndex (1,7,9),true,(10413/62500)⟩⟩,
   .regular ⟨.polynomial 44,[44, 79, 84, 15, 11],⟨areaIndex (2,4,7),true,(42461/250000)⟩⟩, .regular ⟨.polynomial 45,[9, 80, 5, 85, 19],⟨areaIndex (0,7,8),true,(96767/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[87, 81, 86, 25, 20],⟨areaIndex (5,7,8),true,(24663/250000)⟩⟩, .regular ⟨.polynomial 17,[34, 91, 15, 97, 72],⟨areaIndex (0,2,9),true,(29003/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(29003/250000)⟩, ⟨areaIndex (5,7,8),true,(24663/250000)⟩, ⟨areaIndex (0,7,8),true,(96767/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(42461/250000)⟩, ⟨areaIndex (1,7,9),true,(10413/62500)⟩, ⟨areaIndex (1,2,7),true,(76417/500000)⟩,
   ⟨areaIndex (1,3,9),true,(4079/20000)⟩, ⟨areaIndex (2,3,8),true,(242049/1000000)⟩, ⟨areaIndex (0,4,8),true,(118193/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(121957/1000000)⟩, ⟨areaIndex (1,3,4),true,(62581/200000)⟩, ⟨areaIndex (1,2,8),true,(323127/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 18,[0, 85, 13, 92, 76],⟨areaIndex (2,4,9),true,(95793/1000000)⟩⟩, .regular ⟨.polynomial 47,[4, 107, 84, 18, 89, 109, 24],⟨areaIndex (2,4,8),true,(49213/250000)⟩⟩,
   .regular ⟨.polynomial 48,[85, 18, 47, 110, 27, 108, 25],⟨areaIndex (4,8,9),true,(41621/200000)⟩⟩, .regular ⟨.polynomial 49,[49, 3, 91, 19, 10, 103, 34],⟨areaIndex (2,3,7),true,(228613/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[87, 4, 92, 17, 2, 104, 35],⟨areaIndex (2,4,7),true,(13577/62500)⟩⟩, .regular ⟨.polynomial 21,[111, 9, 45, 102, 21, 99, 26],⟨areaIndex (0,1,7),true,(64461/250000)⟩⟩,
   .regular ⟨.polynomial 23,[97, 112, 110, 13, 117, 92, 84],⟨areaIndex (3,5,8),true,(108557/1000000)⟩⟩, .regular ⟨.polynomial 24,[24, 90, 100, 9, 115, 95, 85],⟨areaIndex (3,7,8),true,(48559/500000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 10, 21, 96, 8, 91, 86],⟨areaIndex (7,8,9),true,(19209/200000)⟩⟩, .regular ⟨.polynomial 26,[101, 103, 15, 97, 107, 1, 23],⟨areaIndex (1,2,3),true,(199273/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[28, 42, 21],⟨areaIndex (0,1,2),true,(12061/125000)⟩⟩, .regular ⟨.polynomial 28,[117, 13, 3],⟨areaIndex (0,3,7),true,(57377/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(57377/200000)⟩, ⟨areaIndex (0,1,2),true,(12061/125000)⟩, ⟨areaIndex (1,2,3),true,(199273/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(19209/200000)⟩, ⟨areaIndex (3,7,8),true,(48559/500000)⟩, ⟨areaIndex (3,5,8),true,(108557/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(64461/250000)⟩, ⟨areaIndex (2,4,7),true,(13577/62500)⟩, ⟨areaIndex (2,3,7),true,(228613/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(41621/200000)⟩, ⟨areaIndex (2,4,8),true,(49213/250000)⟩, ⟨areaIndex (2,4,9),true,(95793/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 52,[20, 14, 95],⟨areaIndex (0,4,7),true,(7699/25000)⟩⟩, .regular ⟨.polynomial 30,[15, 113, 4],⟨areaIndex (0,8,9),true,(71453/250000)⟩⟩,
   .regular ⟨.polynomial 30,[16, 45, 5],⟨areaIndex (0,7,9),false,(119283/500000)⟩⟩, .regular ⟨.polynomial 31,[20, 109, 103],⟨areaIndex (1,2,8),true,(169417/500000)⟩⟩,
   .regular ⟨.polynomial 33,[113, 110, 8],⟨areaIndex (1,3,8),true,(141559/500000)⟩⟩, .regular ⟨.polynomial 53,[111, 21, 8],⟨areaIndex (1,8,9),true,(355653/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[108, 106, 19],⟨areaIndex (2,5,8),true,(71163/250000)⟩⟩, .support 34 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [13, 4] ⟨areaIndex (0,1,9),true,(98857/500000)⟩,
   .regular ⟨.polynomial 55,[10],⟨areaIndex (1,2,5),true,(199273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[101, 4, 127, 39, 10, 100],⟨areaIndex (0,2,8),false,(251691/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,9, true⟩,[102, 5, 128, 40, 2, 98],⟨areaIndex (0,8,9),false,(214417/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[103, 6, 129, 41, 104, 98],⟨areaIndex (1,2,8),false,(121263/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(121263/200000)⟩, ⟨areaIndex (0,8,9),false,(214417/500000)⟩, ⟨areaIndex (0,2,8),false,(251691/500000)⟩,
   ⟨areaIndex (1,2,5),true,(199273/1000000)⟩, ⟨areaIndex (0,1,9),true,(98857/500000)⟩, ⟨areaIndex (2,5,8),true,(71163/250000)⟩,
   ⟨areaIndex (1,8,9),true,(355653/1000000)⟩, ⟨areaIndex (1,3,8),true,(141559/500000)⟩, ⟨areaIndex (1,2,8),true,(169417/500000)⟩,
   ⟨areaIndex (0,7,9),false,(119283/500000)⟩, ⟨areaIndex (0,8,9),true,(71453/250000)⟩, ⟨areaIndex (0,4,7),true,(7699/25000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[104, 7, 130, 42, 41, 14],⟨areaIndex (2,3,8),true,(9829/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[105, 8, 131, 43, 41, 31],⟨areaIndex (3,8,9),true,(246839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[104, 21, 13, 35, 42, 118, 111],⟨areaIndex (3,7,9),true,(121057/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[5, 115, 29, 36, 40, 26, 24],⟨areaIndex (4,7,9),true,(233663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[104, 1, 128, 16, 45, 28],⟨areaIndex (0,2,7),true,(124541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[105, 2, 129, 17, 105],⟨areaIndex (0,3,7),false,(452023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,4, true⟩,[106, 4, 16, 136, 108, 123, 29],⟨areaIndex (2,4,8),false,(201499/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[7, 119, 125, 36, 41, 124, 117],⟨areaIndex (3,4,7),true,(130629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[66, 25, 13, 7, 21, 147, 146],⟨areaIndex (0,1,8),true,(141017/500000)⟩⟩, .regular ⟨.polynomial 0,[35, 127],⟨areaIndex (0,1,3),true,(696617/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[122, 26],⟨areaIndex (0,2,3),true,(87121/125000)⟩⟩, .regular ⟨.polynomial 1,[27, 26],⟨areaIndex (0,3,9),true,(700013/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(700013/1000000)⟩, ⟨areaIndex (0,2,3),true,(87121/125000)⟩, ⟨areaIndex (0,1,3),true,(696617/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(141017/500000)⟩, ⟨areaIndex (3,4,7),true,(130629/1000000)⟩, ⟨areaIndex (2,4,8),false,(201499/500000)⟩,
   ⟨areaIndex (0,3,7),false,(452023/1000000)⟩, ⟨areaIndex (0,2,7),true,(124541/1000000)⟩, ⟨areaIndex (4,7,9),true,(233663/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(121057/500000)⟩, ⟨areaIndex (3,8,9),true,(246839/1000000)⟩, ⟨areaIndex (2,3,8),true,(9829/40000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 1,[112, 27],⟨areaIndex (3,7,8),false,(92121/500000)⟩⟩, .regular ⟨.polynomial 1,[113, 29],⟨areaIndex (7,8,9),false,(183169/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[121, 29],⟨areaIndex (0,4,9),true,(139179/200000)⟩⟩, .regular ⟨.polynomial 39,[10, 41, 127],⟨areaIndex (0,2,8),true,(78577/250000)⟩⟩,
   .regular ⟨.polynomial 41,[137, 135, 8],⟨areaIndex (1,3,4),true,(316629/1000000)⟩⟩, .regular ⟨.polynomial 7,[6, 141, 41, 29, 117],⟨areaIndex (0,2,7),true,(124629/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[150, 28, 148, 3, 118],⟨areaIndex (0,4,8),true,(29739/250000)⟩⟩, .regular ⟨.polynomial 9,[8, 26, 149, 33, 123],⟨areaIndex (2,3,8),true,(61491/250000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 136, 8, 34, 123],⟨areaIndex (1,3,9),true,(227273/1000000)⟩⟩, .regular ⟨.polynomial 56,[159, 136, 149, 24, 117],⟨areaIndex (0,2,5),true,(94233/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[143, 134, 140, 42, 9],⟨areaIndex (1,2,7),true,(8117/50000)⟩⟩, .regular ⟨.polynomial 43,[144, 38, 141, 20, 10],⟨areaIndex (1,7,9),true,(42673/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(42673/250000)⟩, ⟨areaIndex (1,2,7),true,(8117/50000)⟩, ⟨areaIndex (0,2,5),true,(94233/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(227273/1000000)⟩, ⟨areaIndex (2,3,8),true,(61491/250000)⟩, ⟨areaIndex (0,4,8),true,(29739/250000)⟩,
   ⟨areaIndex (0,2,7),true,(124629/1000000)⟩, ⟨areaIndex (1,3,4),true,(316629/1000000)⟩, ⟨areaIndex (0,2,8),true,(78577/250000)⟩,
   ⟨areaIndex (0,4,9),true,(139179/200000)⟩, ⟨areaIndex (7,8,9),false,(183169/1000000)⟩, ⟨areaIndex (3,7,8),false,(92121/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 45,[8, 131, 5, 136, 17],⟨areaIndex (0,7,8),true,(6249/62500)⟩⟩, .regular ⟨.polynomial 46,[30, 132, 137, 76, 18],⟨areaIndex (5,7,8),true,(101501/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[30, 142, 14, 148, 123],⟨areaIndex (0,2,9),true,(118601/1000000)⟩⟩, .regular ⟨.polynomial 18,[0, 136, 12, 143, 127],⟨areaIndex (2,4,9),true,(12029/125000)⟩⟩,
   .regular ⟨.polynomial 47,[47, 158, 135, 17, 140, 160, 22],⟨areaIndex (2,4,8),true,(26113/125000)⟩⟩, .regular ⟨.polynomial 48,[136, 17, 44, 161, 25, 159, 23],⟨areaIndex (4,8,9),true,(213593/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[46, 3, 142, 18, 10, 154, 31],⟨areaIndex (2,3,7),true,(23201/100000)⟩⟩, .regular ⟨.polynomial 50,[138, 4, 143, 16, 2, 155, 32],⟨areaIndex (2,4,7),true,(221941/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[147, 162, 160, 12, 10, 142, 134],⟨areaIndex (3,5,8),true,(1091/10000)⟩⟩, .regular ⟨.polynomial 24,[22, 140, 150, 8, 165, 145, 135],⟨areaIndex (3,7,8),true,(97629/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 9, 19, 146, 7, 141, 136],⟨areaIndex (7,8,9),true,(96837/1000000)⟩⟩, .regular ⟨.polynomial 26,[151, 153, 14, 147, 157, 1, 21],⟨areaIndex (1,2,3),true,(10609/50000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(10609/50000)⟩, ⟨areaIndex (7,8,9),true,(96837/1000000)⟩, ⟨areaIndex (3,7,8),true,(97629/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(1091/10000)⟩, ⟨areaIndex (2,4,7),true,(221941/1000000)⟩, ⟨areaIndex (2,3,7),true,(23201/100000)⟩,
   ⟨areaIndex (4,8,9),true,(213593/1000000)⟩, ⟨areaIndex (2,4,8),true,(26113/125000)⟩, ⟨areaIndex (2,4,9),true,(12029/125000)⟩,
   ⟨areaIndex (0,2,9),true,(118601/1000000)⟩, ⟨areaIndex (5,7,8),true,(101501/1000000)⟩, ⟨areaIndex (0,7,8),true,(6249/62500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 51,[27, 38, 44],⟨areaIndex (0,1,2),true,(58743/500000)⟩⟩, .regular ⟨.polynomial 57,[28, 38, 43],⟨areaIndex (0,1,9),true,(208853/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[168, 13, 4],⟨areaIndex (0,3,7),true,(290613/1000000)⟩⟩, .regular ⟨.polynomial 58,[0, 139, 163],⟨areaIndex (3,7,9),false,(100881/250000)⟩⟩,
   .regular ⟨.polynomial 52,[21, 15, 147],⟨areaIndex (0,4,7),true,(15597/50000)⟩⟩, .regular ⟨.polynomial 30,[16, 165, 6],⟨areaIndex (0,8,9),true,(289821/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[19, 160, 154],⟨areaIndex (1,2,8),true,(17417/50000)⟩⟩, .regular ⟨.polynomial 33,[164, 161, 9],⟨areaIndex (1,3,8),true,(283629/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[162, 20, 9],⟨areaIndex (1,8,9),true,(360529/1000000)⟩⟩, .regular ⟨.polynomial 54,[159, 157, 19],⟨areaIndex (2,5,8),true,(287501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[150, 2, 176, 37, 9, 149],⟨areaIndex (0,2,8),false,(250317/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,9, true⟩,[151, 3, 177, 38, 9, 147],⟨areaIndex (0,8,9),false,(106799/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(106799/250000)⟩, ⟨areaIndex (0,2,8),false,(250317/500000)⟩, ⟨areaIndex (2,5,8),true,(287501/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(360529/1000000)⟩, ⟨areaIndex (1,3,8),true,(283629/1000000)⟩, ⟨areaIndex (1,2,8),true,(17417/50000)⟩,
   ⟨areaIndex (0,8,9),true,(289821/1000000)⟩, ⟨areaIndex (0,4,7),true,(15597/50000)⟩, ⟨areaIndex (3,7,9),false,(100881/250000)⟩,
   ⟨areaIndex (0,3,7),true,(290613/1000000)⟩, ⟨areaIndex (0,1,9),true,(208853/1000000)⟩, ⟨areaIndex (0,1,2),true,(58743/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[152, 4, 178, 39, 153, 147],⟨areaIndex (1,2,8),false,(60629/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[153, 5, 179, 40, 38, 13],⟨areaIndex (2,3,8),true,(123869/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[154, 6, 180, 41, 38, 29],⟨areaIndex (3,8,9),true,(250321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,7,9, true⟩,[155, 7, 181, 42, 175, 27, 11],⟨areaIndex (7,8,9),false,(91101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[154, 20, 11, 34, 40, 168, 161],⟨areaIndex (3,7,9),true,(122909/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[6, 165, 28, 35, 38, 25, 23],⟨areaIndex (4,7,9),true,(59211/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[154, 1, 178, 15, 43, 27],⟨areaIndex (0,2,7),true,(63067/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[155, 2, 179, 16, 155],⟨areaIndex (0,3,7),false,(448319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,4, true⟩,[156, 5, 14, 186, 158, 173, 28],⟨areaIndex (2,4,8),false,(397853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[8, 169, 175, 34, 40, 174, 167],⟨areaIndex (3,4,7),true,(65601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[116, 25, 12, 8, 21, 48, 196],⟨areaIndex (0,1,8),true,(287279/1000000)⟩⟩, .regular ⟨.polynomial 0,[34, 177],⟨areaIndex (0,1,3),true,(349917/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(349917/500000)⟩, ⟨areaIndex (0,1,8),true,(287279/1000000)⟩, ⟨areaIndex (3,4,7),true,(65601/500000)⟩,
   ⟨areaIndex (2,4,8),false,(397853/1000000)⟩, ⟨areaIndex (0,3,7),false,(448319/1000000)⟩, ⟨areaIndex (0,2,7),true,(63067/500000)⟩,
   ⟨areaIndex (4,7,9),true,(59211/250000)⟩, ⟨areaIndex (3,7,9),true,(122909/500000)⟩, ⟨areaIndex (7,8,9),false,(91101/500000)⟩,
   ⟨areaIndex (3,8,9),true,(250321/1000000)⟩, ⟨areaIndex (2,3,8),true,(123869/500000)⟩, ⟨areaIndex (1,2,8),false,(60629/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 37,[172, 26],⟨areaIndex (0,2,3),true,(697479/1000000)⟩⟩, .regular ⟨.polynomial 1,[27, 26],⟨areaIndex (0,3,9),true,(175329/250000)⟩⟩,
   .regular ⟨.polynomial 1,[162, 27],⟨areaIndex (3,7,8),false,(3669/20000)⟩⟩, .regular ⟨.polynomial 38,[170, 28],⟨areaIndex (0,4,9),true,(696687/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 39, 176],⟨areaIndex (0,2,8),true,(159559/500000)⟩⟩, .regular ⟨.polynomial 41,[186, 184, 7],⟨areaIndex (1,3,4),true,(158601/500000)⟩⟩,
   .regular ⟨.polynomial 7,[5, 190, 39, 27, 166],⟨areaIndex (0,2,7),true,(63097/500000)⟩⟩, .regular ⟨.polynomial 42,[199, 25, 197, 3, 167],⟨areaIndex (0,4,8),true,(23913/200000)⟩⟩,
   .regular ⟨.polynomial 9,[7, 24, 198, 32, 172],⟨areaIndex (2,3,8),true,(247903/1000000)⟩⟩, .regular ⟨.polynomial 10,[9, 185, 7, 33, 172],⟨areaIndex (1,3,9),true,(47593/200000)⟩⟩,
   .regular ⟨.polynomial 15,[191, 182, 188, 39, 7],⟨areaIndex (1,2,7),true,(164763/1000000)⟩⟩, .regular ⟨.polynomial 43,[192, 36, 189, 18, 8],⟨areaIndex (1,7,9),true,(43427/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(43427/250000)⟩, ⟨areaIndex (1,2,7),true,(164763/1000000)⟩, ⟨areaIndex (1,3,9),true,(47593/200000)⟩,
   ⟨areaIndex (2,3,8),true,(247903/1000000)⟩, ⟨areaIndex (0,4,8),true,(23913/200000)⟩, ⟨areaIndex (0,2,7),true,(63097/500000)⟩,
   ⟨areaIndex (1,3,4),true,(158601/500000)⟩, ⟨areaIndex (0,2,8),true,(159559/500000)⟩, ⟨areaIndex (0,4,9),true,(696687/1000000)⟩,
   ⟨areaIndex (3,7,8),false,(3669/20000)⟩, ⟨areaIndex (0,3,9),true,(175329/250000)⟩, ⟨areaIndex (0,2,3),true,(697479/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 45,[7, 179, 4, 184, 15],⟨areaIndex (0,7,8),true,(6409/62500)⟩⟩, .regular ⟨.polynomial 46,[27, 180, 185, 124, 16],⟨areaIndex (5,7,8),true,(103479/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[36, 190, 12, 196, 171],⟨areaIndex (0,2,9),true,(24049/200000)⟩⟩, .regular ⟨.polynomial 18,[0, 184, 11, 191, 175],⟨areaIndex (2,4,9),true,(2413/25000)⟩⟩,
   .regular ⟨.polynomial 47,[44, 206, 183, 15, 188, 208, 20],⟨areaIndex (2,4,8),true,(211713/1000000)⟩⟩, .regular ⟨.polynomial 48,[184, 15, 42, 209, 23, 207, 21],⟨areaIndex (4,8,9),true,(216467/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[44, 3, 190, 16, 9, 202, 30],⟨areaIndex (2,3,7),true,(234123/1000000)⟩⟩, .regular ⟨.polynomial 50,[186, 4, 191, 15, 2, 203, 31],⟨areaIndex (2,4,7),true,(111967/500000)⟩⟩,
   .regular ⟨.polynomial 24,[19, 187, 197, 7, 212, 192, 182],⟨areaIndex (3,7,8),true,(98027/1000000)⟩⟩, .regular ⟨.polynomial 25,[5, 8, 17, 193, 6, 188, 183],⟨areaIndex (7,8,9),true,(97407/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[198, 200, 12, 194, 204, 1, 30],⟨areaIndex (1,2,3),true,(218967/1000000)⟩⟩, .regular ⟨.polynomial 51,[24, 36, 40],⟨areaIndex (0,1,2),true,(26997/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(26997/200000)⟩, ⟨areaIndex (1,2,3),true,(218967/1000000)⟩, ⟨areaIndex (7,8,9),true,(97407/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(98027/1000000)⟩, ⟨areaIndex (2,4,7),true,(111967/500000)⟩, ⟨areaIndex (2,3,7),true,(234123/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(216467/1000000)⟩, ⟨areaIndex (2,4,8),true,(211713/1000000)⟩, ⟨areaIndex (2,4,9),true,(2413/25000)⟩,
   ⟨areaIndex (0,2,9),true,(24049/200000)⟩, ⟨areaIndex (5,7,8),true,(103479/1000000)⟩, ⟨areaIndex (0,7,8),true,(6409/62500)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 57,[25, 36, 39],⟨areaIndex (0,1,9),true,(55153/250000)⟩⟩, .regular ⟨.polynomial 28,[215, 12, 4],⟨areaIndex (0,3,7),true,(293571/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[0, 186, 210],⟨areaIndex (3,7,9),false,(200283/500000)⟩⟩, .regular ⟨.polynomial 52,[19, 14, 194],⟨areaIndex (0,4,7),true,(315109/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[15, 212, 6],⟨areaIndex (0,8,9),true,(292951/1000000)⟩⟩, .regular ⟨.polynomial 31,[18, 207, 201],⟨areaIndex (1,2,8),true,(350763/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[211, 208, 9],⟨areaIndex (1,3,8),true,(284027/1000000)⟩⟩, .regular ⟨.polynomial 53,[209, 19, 9],⟨areaIndex (1,8,9),true,(72823/200000)⟩⟩,
   .regular ⟨.polynomial 54,[206, 204, 18],⟨areaIndex (2,5,8),true,(289479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[197, 2, 223, 34, 9, 196],⟨areaIndex (0,2,8),false,(124593/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,9, true⟩,[198, 3, 224, 35, 9, 194],⟨areaIndex (0,8,9),false,(425593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[199, 4, 225, 36, 200, 194],⟨areaIndex (1,2,8),false,(60627/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(60627/100000)⟩, ⟨areaIndex (0,8,9),false,(425593/1000000)⟩, ⟨areaIndex (0,2,8),false,(124593/250000)⟩,
   ⟨areaIndex (2,5,8),true,(289479/1000000)⟩, ⟨areaIndex (1,8,9),true,(72823/200000)⟩, ⟨areaIndex (1,3,8),true,(284027/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(350763/1000000)⟩, ⟨areaIndex (0,8,9),true,(292951/1000000)⟩, ⟨areaIndex (0,4,7),true,(315109/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(200283/500000)⟩, ⟨areaIndex (0,3,7),true,(293571/1000000)⟩, ⟨areaIndex (0,1,9),true,(55153/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[200, 5, 226, 37, 34, 26],⟨areaIndex (3,8,9),true,(126097/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,7,9, true⟩,[201, 6, 227, 38, 221, 25, 10],⟨areaIndex (7,8,9),false,(17997/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[200, 18, 10, 31, 36, 214, 207],⟨areaIndex (3,7,9),true,(247521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[5, 211, 26, 32, 35, 23, 21],⟨areaIndex (4,7,9),true,(238887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[200, 1, 224, 14, 39, 25],⟨areaIndex (0,2,7),true,(127253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[201, 2, 225, 15, 201],⟨areaIndex (0,3,7),false,(55827/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,4, true⟩,[202, 5, 13, 232, 204, 219, 26],⟨areaIndex (2,4,8),false,(393843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[203, 6, 14, 233, 203],⟨areaIndex (3,8,9),false,(200593/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[8, 216, 222, 33, 38, 221, 214],⟨areaIndex (3,4,7),true,(131291/1000000)⟩⟩, .regular ⟨.polynomial 0,[32, 223],⟨areaIndex (0,1,3),true,(351197/500000)⟩⟩,
   .regular ⟨.polynomial 37,[218, 25],⟨areaIndex (0,2,3),true,(697877/1000000)⟩⟩, .regular ⟨.polynomial 1,[26, 25],⟨areaIndex (0,3,9),true,(175571/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(175571/250000)⟩, ⟨areaIndex (0,2,3),true,(697877/1000000)⟩, ⟨areaIndex (0,1,3),true,(351197/500000)⟩,
   ⟨areaIndex (3,4,7),true,(131291/1000000)⟩, ⟨areaIndex (3,8,9),false,(200593/500000)⟩, ⟨areaIndex (2,4,8),false,(393843/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(55827/125000)⟩, ⟨areaIndex (0,2,7),true,(127253/1000000)⟩, ⟨areaIndex (4,7,9),true,(238887/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(247521/1000000)⟩, ⟨areaIndex (7,8,9),false,(17997/100000)⟩, ⟨areaIndex (3,8,9),true,(126097/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 1,[208, 26],⟨areaIndex (3,7,8),false,(1143/6250)⟩⟩, .regular ⟨.polynomial 38,[216, 27],⟨areaIndex (0,4,9),true,(697257/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 37, 222],⟨areaIndex (0,2,8),true,(322797/1000000)⟩⟩, .regular ⟨.polynomial 41,[232, 230, 6],⟨areaIndex (1,3,4),true,(317291/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[5, 236, 37, 26, 212],⟨areaIndex (0,2,7),true,(1273/10000)⟩⟩, .regular ⟨.polynomial 42,[245, 24, 243, 3, 213],⟨areaIndex (0,4,8),true,(24007/200000)⟩⟩,
   .regular ⟨.polynomial 9,[7, 23, 244, 31, 218],⟨areaIndex (2,3,8),true,(249067/1000000)⟩⟩, .regular ⟨.polynomial 10,[9, 231, 7, 32, 218],⟨areaIndex (1,3,9),true,(121881/500000)⟩⟩,
   .regular ⟨.polynomial 15,[237, 228, 234, 37, 7],⟨areaIndex (1,2,7),true,(166351/1000000)⟩⟩, .regular ⟨.polynomial 43,[238, 35, 235, 18, 8],⟨areaIndex (1,7,9),true,(87703/500000)⟩⟩,
   .regular ⟨.polynomial 59,[248, 26, 29, 27, 14],⟨areaIndex (0,1,8),true,(145903/500000)⟩⟩, .regular ⟨.polynomial 45,[8, 226, 5, 231, 16],⟨areaIndex (0,7,8),true,(13071/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(13071/125000)⟩, ⟨areaIndex (0,1,8),true,(145903/500000)⟩, ⟨areaIndex (1,7,9),true,(87703/500000)⟩,
   ⟨areaIndex (1,2,7),true,(166351/1000000)⟩, ⟨areaIndex (1,3,9),true,(121881/500000)⟩, ⟨areaIndex (2,3,8),true,(249067/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(24007/200000)⟩, ⟨areaIndex (0,2,7),true,(1273/10000)⟩, ⟨areaIndex (1,3,4),true,(317291/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(322797/1000000)⟩, ⟨areaIndex (0,4,9),true,(697257/1000000)⟩, ⟨areaIndex (3,7,8),false,(1143/6250)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 46,[27, 227, 232, 171, 17],⟨areaIndex (5,7,8),true,(21/200)⟩⟩, .regular ⟨.polynomial 17,[36, 237, 13, 243, 218],⟨areaIndex (0,2,9),true,(60963/500000)⟩⟩,
   .regular ⟨.polynomial 18,[0, 231, 12, 238, 222],⟨areaIndex (2,4,9),true,(48393/500000)⟩⟩, .regular ⟨.polynomial 47,[43, 253, 230, 16, 235, 255, 21],⟨areaIndex (2,4,8),true,(106509/500000)⟩⟩,
   .regular ⟨.polynomial 48,[231, 16, 42, 256, 24, 254, 22],⟨areaIndex (4,8,9),true,(3407/15625)⟩⟩, .regular ⟨.polynomial 49,[44, 3, 237, 17, 10, 249, 30],⟨areaIndex (2,3,7),true,(235971/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[233, 4, 238, 16, 2, 250, 31],⟨areaIndex (2,4,7),true,(45111/200000)⟩⟩, .regular ⟨.polynomial 24,[20, 234, 244, 7, 259, 239, 229],⟨areaIndex (3,7,8),true,(4917/50000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 8, 18, 240, 6, 235, 230],⟨areaIndex (7,8,9),true,(48949/500000)⟩⟩, .regular ⟨.polynomial 26,[245, 247, 13, 241, 251, 1, 31],⟨areaIndex (1,2,3),true,(5621/25000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 36, 40],⟨areaIndex (0,1,2),true,(144197/1000000)⟩⟩, .regular ⟨.polynomial 57,[12, 36, 39],⟨areaIndex (0,1,9),true,(28791/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(28791/125000)⟩, ⟨areaIndex (0,1,2),true,(144197/1000000)⟩, ⟨areaIndex (1,2,3),true,(5621/25000)⟩,
   ⟨areaIndex (7,8,9),true,(48949/500000)⟩, ⟨areaIndex (3,7,8),true,(4917/50000)⟩, ⟨areaIndex (2,4,7),true,(45111/200000)⟩,
   ⟨areaIndex (2,3,7),true,(235971/1000000)⟩, ⟨areaIndex (4,8,9),true,(3407/15625)⟩, ⟨areaIndex (2,4,8),true,(106509/500000)⟩,
   ⟨areaIndex (2,4,9),true,(48393/500000)⟩, ⟨areaIndex (0,2,9),true,(60963/500000)⟩, ⟨areaIndex (5,7,8),true,(21/200)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 28,[262, 12, 4],⟨areaIndex (0,3,7),true,(73977/250000)⟩⟩, .regular ⟨.polynomial 58,[0, 233, 257],⟨areaIndex (3,7,9),false,(398229/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[20, 14, 241],⟨areaIndex (0,4,7),true,(317603/1000000)⟩⟩, .regular ⟨.polynomial 30,[15, 259, 6],⟨areaIndex (0,8,9),true,(147733/500000)⟩⟩,
   .regular ⟨.polynomial 31,[19, 254, 248],⟨areaIndex (1,2,8),true,(352351/1000000)⟩⟩, .regular ⟨.polynomial 33,[258, 255, 9],⟨areaIndex (1,3,8),true,(14217/50000)⟩⟩,
   .regular ⟨.polynomial 53,[256, 20, 9],⟨areaIndex (1,8,9),true,(11447/31250)⟩⟩, .regular ⟨.polynomial 54,[253, 251, 18],⟨areaIndex (2,5,8),true,(291/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[244, 2, 270, 21, 244],⟨areaIndex (0,1,8),false,(125063/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[245, 3, 271, 22, 10, 244],⟨areaIndex (0,2,8),false,(19883/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,9, true⟩,[246, 4, 272, 23, 10, 242],⟨areaIndex (0,8,9),false,(212141/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[247, 5, 273, 24, 248, 242],⟨areaIndex (1,2,8),false,(303127/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(303127/500000)⟩, ⟨areaIndex (0,8,9),false,(212141/500000)⟩, ⟨areaIndex (0,2,8),false,(19883/40000)⟩,
   ⟨areaIndex (0,1,8),false,(125063/250000)⟩, ⟨areaIndex (2,5,8),true,(291/1000)⟩, ⟨areaIndex (1,8,9),true,(11447/31250)⟩,
   ⟨areaIndex (1,3,8),true,(14217/50000)⟩, ⟨areaIndex (1,2,8),true,(352351/1000000)⟩, ⟨areaIndex (0,8,9),true,(147733/500000)⟩,
   ⟨areaIndex (0,4,7),true,(317603/1000000)⟩, ⟨areaIndex (3,7,9),false,(398229/1000000)⟩, ⟨areaIndex (0,3,7),true,(73977/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[248, 6, 274, 25, 36, 28],⟨areaIndex (3,8,9),true,(63343/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,7,9, true⟩,[249, 7, 275, 26, 269, 27, 11],⟨areaIndex (7,8,9),false,(89141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[248, 19, 11, 33, 38, 262, 255],⟨areaIndex (3,7,9),true,(248887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[5, 259, 27, 34, 37, 24, 22],⟨areaIndex (4,7,9),true,(48037/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[248, 1, 272, 15, 41, 26],⟨areaIndex (0,2,7),true,(128289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[249, 2, 273, 16, 249],⟨areaIndex (0,3,7),false,(1781/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,4, true⟩,[250, 5, 14, 280, 252, 267, 27],⟨areaIndex (2,4,8),false,(48827/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[251, 6, 15, 281, 251],⟨areaIndex (3,8,9),false,(398671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[8, 264, 270, 35, 40, 269, 262],⟨areaIndex (3,4,7),true,(65653/500000)⟩⟩, .regular ⟨.polynomial 0,[33, 271],⟨areaIndex (0,1,3),true,(352209/500000)⟩⟩,
   .regular ⟨.polynomial 37,[266, 26],⟨areaIndex (0,2,3),true,(69819/100000)⟩⟩, .regular ⟨.polynomial 1,[27, 26],⟨areaIndex (0,3,9),true,(43943/62500)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(43943/62500)⟩, ⟨areaIndex (0,2,3),true,(69819/100000)⟩, ⟨areaIndex (0,1,3),true,(352209/500000)⟩,
   ⟨areaIndex (3,4,7),true,(65653/500000)⟩, ⟨areaIndex (3,8,9),false,(398671/1000000)⟩, ⟨areaIndex (2,4,8),false,(48827/125000)⟩,
   ⟨areaIndex (0,3,7),false,(1781/4000)⟩, ⟨areaIndex (0,2,7),true,(128289/1000000)⟩, ⟨areaIndex (4,7,9),true,(48037/200000)⟩,
   ⟨areaIndex (3,7,9),true,(248887/1000000)⟩, ⟨areaIndex (7,8,9),false,(89141/500000)⟩, ⟨areaIndex (3,8,9),true,(63343/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 1,[256, 27],⟨areaIndex (3,7,8),false,(182389/1000000)⟩⟩, .regular ⟨.polynomial 38,[264, 28],⟨areaIndex (0,4,9),true,(174437/250000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 38, 270],⟨areaIndex (0,2,8),true,(325857/1000000)⟩⟩, .regular ⟨.polynomial 41,[280, 278, 6],⟨areaIndex (1,3,4),true,(158653/500000)⟩⟩,
   .regular ⟨.polynomial 7,[5, 284, 38, 27, 260],⟨areaIndex (0,2,7),true,(64163/500000)⟩⟩, .regular ⟨.polynomial 42,[293, 25, 291, 3, 261],⟨areaIndex (0,4,8),true,(3763/31250)⟩⟩,
   .regular ⟨.polynomial 10,[8, 278, 6, 32, 265],⟨areaIndex (1,3,9),true,(248761/1000000)⟩⟩, .regular ⟨.polynomial 15,[284, 275, 281, 37, 6],⟨areaIndex (1,2,7),true,(83871/500000)⟩⟩,
   .regular ⟨.polynomial 43,[285, 35, 282, 17, 7],⟨areaIndex (1,7,9),true,(7073/40000)⟩⟩, .regular ⟨.polynomial 60,[6, 27, 295, 28, 24],⟨areaIndex (2,3,8),true,(250719/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[296, 27, 30, 28, 14],⟨areaIndex (0,1,8),true,(296181/1000000)⟩⟩, .regular ⟨.polynomial 45,[8, 274, 5, 279, 16],⟨areaIndex (0,7,8),true,(106251/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(106251/1000000)⟩, ⟨areaIndex (0,1,8),true,(296181/1000000)⟩, ⟨areaIndex (2,3,8),true,(250719/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(7073/40000)⟩, ⟨areaIndex (1,2,7),true,(83871/500000)⟩, ⟨areaIndex (1,3,9),true,(248761/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(3763/31250)⟩, ⟨areaIndex (0,2,7),true,(64163/500000)⟩, ⟨areaIndex (1,3,4),true,(158653/500000)⟩,
   ⟨areaIndex (0,2,8),true,(325857/1000000)⟩, ⟨areaIndex (0,4,9),true,(174437/250000)⟩, ⟨areaIndex (3,7,8),false,(182389/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 46,[28, 275, 280, 219, 17],⟨areaIndex (5,7,8),true,(106229/1000000)⟩⟩, .regular ⟨.polynomial 17,[37, 285, 13, 291, 266],⟨areaIndex (0,2,9),true,(30829/250000)⟩⟩,
   .regular ⟨.polynomial 18,[0, 279, 12, 286, 270],⟨areaIndex (2,4,9),true,(6063/62500)⟩⟩, .regular ⟨.polynomial 47,[44, 301, 278, 16, 283, 303, 21],⟨areaIndex (2,4,8),true,(53519/250000)⟩⟩,
   .regular ⟨.polynomial 48,[279, 16, 43, 304, 24, 302, 22],⟨areaIndex (4,8,9),true,(54817/250000)⟩⟩, .regular ⟨.polynomial 49,[45, 3, 285, 17, 7, 297, 30],⟨areaIndex (2,3,7),true,(4753/20000)⟩⟩,
   .regular ⟨.polynomial 50,[281, 4, 286, 16, 2, 298, 31],⟨areaIndex (2,4,7),true,(14181/62500)⟩⟩, .regular ⟨.polynomial 24,[20, 282, 292, 7, 307, 287, 277],⟨areaIndex (3,7,8),true,(98599/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 8, 18, 288, 6, 283, 278],⟨areaIndex (7,8,9),true,(24577/250000)⟩⟩, .regular ⟨.polynomial 26,[293, 295, 14, 289, 299, 1, 31],⟨areaIndex (1,2,3),true,(229711/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 36, 41],⟨areaIndex (0,1,2),true,(151457/1000000)⟩⟩, .regular ⟨.polynomial 57,[12, 36, 40],⟨areaIndex (0,1,9),true,(238203/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(238203/1000000)⟩, ⟨areaIndex (0,1,2),true,(151457/1000000)⟩, ⟨areaIndex (1,2,3),true,(229711/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(24577/250000)⟩, ⟨areaIndex (3,7,8),true,(98599/1000000)⟩, ⟨areaIndex (2,4,7),true,(14181/62500)⟩,
   ⟨areaIndex (2,3,7),true,(4753/20000)⟩, ⟨areaIndex (4,8,9),true,(54817/250000)⟩, ⟨areaIndex (2,4,8),true,(53519/250000)⟩,
   ⟨areaIndex (2,4,9),true,(6063/62500)⟩, ⟨areaIndex (0,2,9),true,(30829/250000)⟩, ⟨areaIndex (5,7,8),true,(106229/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 28,[310, 12, 4],⟨areaIndex (0,3,7),true,(5957/20000)⟩⟩, .regular ⟨.polynomial 58,[0, 281, 305],⟨areaIndex (3,7,9),false,(396287/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[20, 14, 289],⟨areaIndex (0,4,7),true,(319667/1000000)⟩⟩, .regular ⟨.polynomial 30,[15, 307, 6],⟨areaIndex (0,8,9),true,(297559/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[20, 302, 296],⟨areaIndex (1,2,8),true,(176871/500000)⟩⟩, .regular ⟨.polynomial 33,[306, 303, 9],⟨areaIndex (1,3,8),true,(284599/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[304, 21, 9],⟨areaIndex (1,8,9),true,(368133/1000000)⟩⟩, .regular ⟨.polynomial 54,[301, 299, 18],⟨areaIndex (2,5,8),true,(292229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[292, 2, 318, 21, 292],⟨areaIndex (0,1,8),false,(499993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[293, 3, 319, 22, 10, 292],⟨areaIndex (0,2,8),false,(12401/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,9, true⟩,[294, 4, 320, 23, 10, 290],⟨areaIndex (0,8,9),false,(84643/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[295, 5, 321, 24, 296, 290],⟨areaIndex (1,2,8),false,(606241/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(606241/1000000)⟩, ⟨areaIndex (0,8,9),false,(84643/200000)⟩, ⟨areaIndex (0,2,8),false,(12401/25000)⟩,
   ⟨areaIndex (0,1,8),false,(499993/1000000)⟩, ⟨areaIndex (2,5,8),true,(292229/1000000)⟩, ⟨areaIndex (1,8,9),true,(368133/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(284599/1000000)⟩, ⟨areaIndex (1,2,8),true,(176871/500000)⟩, ⟨areaIndex (0,8,9),true,(297559/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(319667/1000000)⟩, ⟨areaIndex (3,7,9),false,(396287/1000000)⟩, ⟨areaIndex (0,3,7),true,(5957/20000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[296, 6, 322, 25, 36, 29],⟨areaIndex (3,8,9),true,(254369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,7,9, true⟩,[297, 7, 323, 26, 317, 28, 11],⟨areaIndex (7,8,9),false,(2211/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[296, 19, 11, 33, 38, 310, 303],⟨areaIndex (3,7,9),true,(250021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[5, 307, 27, 34, 37, 24, 22],⟨areaIndex (4,7,9),true,(120633/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[296, 1, 320, 15, 41, 26],⟨areaIndex (0,2,7),true,(129153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[297, 2, 321, 16, 297],⟨areaIndex (0,3,7),false,(111029/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,4, true⟩,[298, 5, 14, 328, 300, 315, 27],⟨areaIndex (2,4,8),false,(387931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[299, 6, 15, 329, 299],⟨areaIndex (3,8,9),false,(198289/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[8, 312, 318, 36, 40, 317, 310],⟨areaIndex (3,4,7),true,(131309/1000000)⟩⟩, .regular ⟨.polynomial 0,[33, 319],⟨areaIndex (0,1,3),true,(706101/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[314, 26],⟨areaIndex (0,2,3),true,(698449/1000000)⟩⟩, .regular ⟨.polynomial 1,[27, 26],⟨areaIndex (0,3,9),true,(703757/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(703757/1000000)⟩, ⟨areaIndex (0,2,3),true,(698449/1000000)⟩, ⟨areaIndex (0,1,3),true,(706101/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(131309/1000000)⟩, ⟨areaIndex (3,8,9),false,(198289/500000)⟩, ⟨areaIndex (2,4,8),false,(387931/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(111029/250000)⟩, ⟨areaIndex (0,2,7),true,(129153/1000000)⟩, ⟨areaIndex (4,7,9),true,(120633/500000)⟩,
   ⟨areaIndex (3,7,9),true,(250021/1000000)⟩, ⟨areaIndex (7,8,9),false,(2211/12500)⟩, ⟨areaIndex (3,8,9),true,(254369/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 1,[304, 27],⟨areaIndex (3,7,8),false,(181979/1000000)⟩⟩, .regular ⟨.polynomial 38,[312, 28],⟨areaIndex (0,4,9),true,(349079/500000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 38, 318],⟨areaIndex (0,2,8),true,(82101/250000)⟩⟩, .regular ⟨.polynomial 41,[328, 326, 6],⟨areaIndex (1,3,4),true,(317309/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[5, 332, 38, 27, 308],⟨areaIndex (0,2,7),true,(129183/1000000)⟩⟩, .regular ⟨.polynomial 42,[341, 25, 339, 3, 309],⟨areaIndex (0,4,8),true,(120733/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 326, 6, 32, 313],⟨areaIndex (1,3,9),true,(63229/250000)⟩⟩, .regular ⟨.polynomial 15,[332, 323, 329, 37, 6],⟨areaIndex (1,2,7),true,(84489/500000)⟩⟩,
   .regular ⟨.polynomial 43,[333, 35, 330, 17, 7],⟨areaIndex (1,7,9),true,(44503/250000)⟩⟩, .regular ⟨.polynomial 60,[6, 27, 343, 28, 24],⟨areaIndex (2,3,8),true,(126363/500000)⟩⟩,
   .regular ⟨.polynomial 59,[344, 27, 30, 28, 14],⟨areaIndex (0,1,8),true,(74967/250000)⟩⟩, .regular ⟨.polynomial 45,[8, 322, 5, 327, 16],⟨areaIndex (0,7,8),true,(107673/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(107673/1000000)⟩, ⟨areaIndex (0,1,8),true,(74967/250000)⟩, ⟨areaIndex (2,3,8),true,(126363/500000)⟩,
   ⟨areaIndex (1,7,9),true,(44503/250000)⟩, ⟨areaIndex (1,2,7),true,(84489/500000)⟩, ⟨areaIndex (1,3,9),true,(63229/250000)⟩,
   ⟨areaIndex (0,4,8),true,(120733/1000000)⟩, ⟨areaIndex (0,2,7),true,(129183/1000000)⟩, ⟨areaIndex (1,3,4),true,(317309/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(82101/250000)⟩, ⟨areaIndex (0,4,9),true,(349079/500000)⟩, ⟨areaIndex (3,7,8),false,(181979/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 61,[346, 43, 32, 326, 16],⟨areaIndex (0,4,8),true,(121199/1000000)⟩⟩, .regular ⟨.polynomial 46,[29, 324, 329, 268, 18],⟨areaIndex (5,7,8),true,(107259/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[38, 334, 14, 340, 315],⟨areaIndex (0,2,9),true,(24889/200000)⟩⟩, .regular ⟨.polynomial 18,[0, 328, 13, 335, 319],⟨areaIndex (2,4,9),true,(9719/100000)⟩⟩,
   .regular ⟨.polynomial 47,[45, 350, 327, 17, 332, 352, 22],⟨areaIndex (2,4,8),true,(107479/500000)⟩⟩, .regular ⟨.polynomial 48,[328, 17, 44, 353, 25, 351, 23],⟨areaIndex (4,8,9),true,(220287/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[46, 3, 334, 18, 8, 346, 31],⟨areaIndex (2,3,7),true,(29897/125000)⟩⟩, .regular ⟨.polynomial 50,[330, 4, 335, 17, 2, 347, 32],⟨areaIndex (2,4,7),true,(57/250)⟩⟩,
   .regular ⟨.polynomial 24,[21, 331, 341, 8, 356, 336, 326],⟨areaIndex (3,7,8),true,(49409/500000)⟩⟩, .regular ⟨.polynomial 25,[5, 9, 19, 337, 6, 332, 327],⟨areaIndex (7,8,9),true,(98649/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[342, 344, 15, 338, 348, 1, 32],⟨areaIndex (1,2,3),true,(29229/125000)⟩⟩, .regular ⟨.polynomial 51,[12, 37, 42],⟨areaIndex (0,1,2),true,(15757/100000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(15757/100000)⟩, ⟨areaIndex (1,2,3),true,(29229/125000)⟩, ⟨areaIndex (7,8,9),true,(98649/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(49409/500000)⟩, ⟨areaIndex (2,4,7),true,(57/250)⟩, ⟨areaIndex (2,3,7),true,(29897/125000)⟩,
   ⟨areaIndex (4,8,9),true,(220287/1000000)⟩, ⟨areaIndex (2,4,8),true,(107479/500000)⟩, ⟨areaIndex (2,4,9),true,(9719/100000)⟩,
   ⟨areaIndex (0,2,9),true,(24889/200000)⟩, ⟨areaIndex (5,7,8),true,(107259/1000000)⟩, ⟨areaIndex (0,4,8),true,(121199/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 57,[13, 37, 41],⟨areaIndex (0,1,9),true,(122393/500000)⟩⟩, .regular ⟨.polynomial 28,[359, 13, 4],⟨areaIndex (0,3,7),true,(299491/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[0, 330, 354],⟨areaIndex (3,7,9),false,(197323/500000)⟩⟩, .regular ⟨.polynomial 52,[14, 15, 338],⟨areaIndex (0,4,7),true,(20117/62500)⟩⟩,
   .regular ⟨.polynomial 30,[16, 356, 6],⟨areaIndex (0,8,9),true,(149661/500000)⟩⟩, .regular ⟨.polynomial 31,[21, 351, 345],⟨areaIndex (1,2,8),true,(177489/500000)⟩⟩,
   .regular ⟨.polynomial 33,[355, 352, 9],⟨areaIndex (1,3,8),true,(142409/500000)⟩⟩, .regular ⟨.polynomial 53,[353, 22, 9],⟨areaIndex (1,8,9),true,(369661/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[350, 348, 18],⟨areaIndex (2,5,8),true,(293259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[341, 2, 367, 22, 341],⟨areaIndex (0,1,8),false,(249887/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[342, 3, 368, 23, 10, 341],⟨areaIndex (0,2,8),false,(7737/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,9, true⟩,[343, 4, 369, 24, 10, 339],⟨areaIndex (0,8,9),false,(422321/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(422321/1000000)⟩, ⟨areaIndex (0,2,8),false,(7737/15625)⟩, ⟨areaIndex (0,1,8),false,(249887/500000)⟩,
   ⟨areaIndex (2,5,8),true,(293259/1000000)⟩, ⟨areaIndex (1,8,9),true,(369661/1000000)⟩, ⟨areaIndex (1,3,8),true,(142409/500000)⟩,
   ⟨areaIndex (1,2,8),true,(177489/500000)⟩, ⟨areaIndex (0,8,9),true,(149661/500000)⟩, ⟨areaIndex (0,4,7),true,(20117/62500)⟩,
   ⟨areaIndex (3,7,9),false,(197323/500000)⟩, ⟨areaIndex (0,3,7),true,(299491/1000000)⟩, ⟨areaIndex (0,1,9),true,(122393/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[344, 5, 370, 25, 345, 339],⟨areaIndex (1,2,8),false,(60623/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[345, 6, 371, 26, 37, 30],⟨areaIndex (3,8,9),true,(127601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,7,9, true⟩,[346, 7, 372, 27, 366, 29, 11],⟨areaIndex (7,8,9),false,(87849/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[345, 19, 11, 34, 39, 359, 352],⟨areaIndex (3,7,9),true,(125479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[5, 356, 28, 35, 38, 24, 22],⟨areaIndex (4,7,9),true,(9687/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[345, 1, 369, 15, 42, 26],⟨areaIndex (0,2,7),true,(12987/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[346, 2, 370, 16, 346],⟨areaIndex (0,3,7),false,(443179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,4, true⟩,[347, 5, 14, 377, 349, 364, 27],⟨areaIndex (2,4,8),false,(38567/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[348, 6, 15, 378, 348],⟨areaIndex (3,8,9),false,(78963/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[8, 361, 367, 37, 41, 366, 359],⟨areaIndex (3,4,7),true,(13131/100000)⟩⟩,
   .regular ⟨.polynomial 0,[34, 368],⟨areaIndex (0,1,3),true,(707523/1000000)⟩⟩, .regular ⟨.polynomial 37,[363, 26],⟨areaIndex (0,2,3),true,(174667/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(174667/250000)⟩, ⟨areaIndex (0,1,3),true,(707523/1000000)⟩, ⟨areaIndex (3,4,7),true,(13131/100000)⟩,
   ⟨areaIndex (3,8,9),false,(78963/200000)⟩, ⟨areaIndex (2,4,8),false,(38567/100000)⟩, ⟨areaIndex (0,3,7),false,(443179/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(12987/100000)⟩, ⟨areaIndex (4,7,9),true,(9687/40000)⟩, ⟨areaIndex (3,7,9),true,(125479/500000)⟩,
   ⟨areaIndex (7,8,9),false,(87849/500000)⟩, ⟨areaIndex (3,8,9),true,(127601/500000)⟩, ⟨areaIndex (1,2,8),false,(60623/100000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 1,[27, 26],⟨areaIndex (0,3,9),true,(704317/1000000)⟩⟩, .regular ⟨.polynomial 1,[353, 27],⟨areaIndex (3,7,8),false,(90819/500000)⟩⟩,
   .regular ⟨.polynomial 38,[361, 28],⟨areaIndex (0,4,9),true,(698499/1000000)⟩⟩, .regular ⟨.polynomial 39,[9, 39, 367],⟨areaIndex (0,2,8),true,(330543/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[377, 375, 6],⟨areaIndex (1,3,4),true,(31731/100000)⟩⟩, .regular ⟨.polynomial 7,[5, 381, 38, 27, 357],⟨areaIndex (0,2,7),true,(16237/125000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 374, 5, 31, 361],⟨areaIndex (1,3,9),true,(64109/250000)⟩⟩, .regular ⟨.polynomial 15,[380, 371, 377, 36, 5],⟨areaIndex (1,2,7),true,(42519/250000)⟩⟩,
   .regular ⟨.polynomial 43,[381, 34, 378, 16, 6],⟨areaIndex (1,7,9),true,(179001/1000000)⟩⟩, .regular ⟨.polynomial 60,[5, 26, 391, 27, 23],⟨areaIndex (2,3,8),true,(25443/100000)⟩⟩,
   .regular ⟨.polynomial 59,[392, 26, 29, 27, 13],⟨areaIndex (0,1,8),true,(75751/250000)⟩⟩, .regular ⟨.polynomial 45,[7, 370, 46, 375, 15],⟨areaIndex (0,7,8),true,(27233/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(27233/250000)⟩, ⟨areaIndex (0,1,8),true,(75751/250000)⟩, ⟨areaIndex (2,3,8),true,(25443/100000)⟩,
   ⟨areaIndex (1,7,9),true,(179001/1000000)⟩, ⟨areaIndex (1,2,7),true,(42519/250000)⟩, ⟨areaIndex (1,3,9),true,(64109/250000)⟩,
   ⟨areaIndex (0,2,7),true,(16237/125000)⟩, ⟨areaIndex (1,3,4),true,(31731/100000)⟩, ⟨areaIndex (0,2,8),true,(330543/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(698499/1000000)⟩, ⟨areaIndex (3,7,8),false,(90819/500000)⟩, ⟨areaIndex (0,3,9),true,(704317/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 61,[394, 42, 31, 374, 15],⟨areaIndex (0,4,8),true,(24479/200000)⟩⟩, .regular ⟨.polynomial 46,[28, 372, 377, 316, 17],⟨areaIndex (5,7,8),true,(108137/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[37, 382, 13, 388, 363],⟨areaIndex (0,2,9),true,(125389/1000000)⟩⟩, .regular ⟨.polynomial 18,[0, 376, 12, 383, 367],⟨areaIndex (2,4,9),true,(48671/500000)⟩⟩,
   .regular ⟨.polynomial 47,[44, 398, 375, 16, 380, 400, 21],⟨areaIndex (2,4,8),true,(21569/100000)⟩⟩, .regular ⟨.polynomial 48,[376, 16, 43, 401, 24, 399, 22],⟨areaIndex (4,8,9),true,(221139/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[45, 3, 382, 17, 8, 394, 30],⟨areaIndex (2,3,7),true,(120233/500000)⟩⟩, .regular ⟨.polynomial 50,[378, 4, 383, 16, 2, 395, 31],⟨areaIndex (2,4,7),true,(228927/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[402, 11, 39, 393, 19, 390, 23],⟨areaIndex (0,1,7),true,(139287/500000)⟩⟩, .regular ⟨.polynomial 24,[21, 380, 390, 9, 405, 385, 375],⟨areaIndex (3,7,8),true,(9901/100000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 10, 19, 386, 7, 381, 376],⟨areaIndex (7,8,9),true,(49471/500000)⟩⟩, .regular ⟨.polynomial 26,[391, 393, 16, 387, 397, 1, 32],⟨areaIndex (1,2,3),true,(23737/100000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(23737/100000)⟩, ⟨areaIndex (7,8,9),true,(49471/500000)⟩, ⟨areaIndex (3,7,8),true,(9901/100000)⟩,
   ⟨areaIndex (0,1,7),true,(139287/500000)⟩, ⟨areaIndex (2,4,7),true,(228927/1000000)⟩, ⟨areaIndex (2,3,7),true,(120233/500000)⟩,
   ⟨areaIndex (4,8,9),true,(221139/1000000)⟩, ⟨areaIndex (2,4,8),true,(21569/100000)⟩, ⟨areaIndex (2,4,9),true,(48671/500000)⟩,
   ⟨areaIndex (0,2,9),true,(125389/1000000)⟩, ⟨areaIndex (5,7,8),true,(108137/1000000)⟩, ⟨areaIndex (0,4,8),true,(24479/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 51,[13, 37, 42],⟨areaIndex (0,1,2),true,(81407/500000)⟩⟩, .regular ⟨.polynomial 57,[14, 37, 41],⟨areaIndex (0,1,9),true,(31293/125000)⟩⟩,
   .regular ⟨.polynomial 28,[408, 14, 4],⟨areaIndex (0,3,7),true,(150471/500000)⟩⟩, .regular ⟨.polynomial 58,[0, 379, 403],⟨areaIndex (3,7,9),false,(78639/200000)⟩⟩,
   .regular ⟨.polynomial 52,[15, 16, 387],⟨areaIndex (0,4,7),true,(324327/1000000)⟩⟩, .regular ⟨.polynomial 30,[17, 405, 6],⟨areaIndex (0,8,9),true,(150437/500000)⟩⟩,
   .regular ⟨.polynomial 31,[22, 400, 394],⟨areaIndex (1,2,8),true,(89019/250000)⟩⟩, .regular ⟨.polynomial 33,[404, 401, 9],⟨areaIndex (1,3,8),true,(28501/100000)⟩⟩,
   .regular ⟨.polynomial 53,[402, 23, 9],⟨areaIndex (1,8,9),true,(370943/1000000)⟩⟩, .regular ⟨.polynomial 54,[399, 397, 19],⟨areaIndex (2,5,8),true,(294137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[390, 407, 7, 13, 19, 408, 402],⟨areaIndex (2,7,9),true,(6027/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[391, 3, 417, 24, 391],⟨areaIndex (0,1,8),false,(249791/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(249791/500000)⟩, ⟨areaIndex (2,7,9),true,(6027/62500)⟩, ⟨areaIndex (2,5,8),true,(294137/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(370943/1000000)⟩, ⟨areaIndex (1,3,8),true,(28501/100000)⟩, ⟨areaIndex (1,2,8),true,(89019/250000)⟩,
   ⟨areaIndex (0,8,9),true,(150437/500000)⟩, ⟨areaIndex (0,4,7),true,(324327/1000000)⟩, ⟨areaIndex (3,7,9),false,(78639/200000)⟩,
   ⟨areaIndex (0,3,7),true,(150471/500000)⟩, ⟨areaIndex (0,1,9),true,(31293/125000)⟩, ⟨areaIndex (0,1,2),true,(81407/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[392, 4, 418, 25, 11, 391],⟨areaIndex (0,2,8),false,(30901/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,9, true⟩,[393, 5, 419, 26, 11, 389],⟨areaIndex (0,8,9),false,(10539/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[394, 6, 420, 27, 395, 389],⟨areaIndex (1,2,8),false,(606221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[395, 7, 421, 28, 38, 32],⟨areaIndex (3,8,9),true,(255911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,7,9, true⟩,[396, 8, 422, 29, 416, 31, 12],⟨areaIndex (7,8,9),false,(8733/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[395, 21, 12, 35, 40, 409, 402],⟨areaIndex (3,7,9),true,(125873/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,0,2, true⟩,[5, 406, 30, 36, 5],⟨areaIndex (0,2,7),false,(73121/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[6, 407, 31, 37, 40, 27, 25],⟨areaIndex (4,7,9),true,(3796/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[396, 2, 420, 17, 44, 29],⟨areaIndex (0,2,7),true,(65243/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[397, 3, 421, 18, 397],⟨areaIndex (0,3,7),false,(442391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,4, true⟩,[398, 6, 16, 428, 400, 415, 30],⟨areaIndex (2,4,8),false,(1199/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[399, 7, 17, 429, 399],⟨areaIndex (3,8,9),false,(393263/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(393263/1000000)⟩, ⟨areaIndex (2,4,8),false,(1199/3125)⟩, ⟨areaIndex (0,3,7),false,(442391/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(65243/500000)⟩, ⟨areaIndex (4,7,9),true,(3796/15625)⟩, ⟨areaIndex (0,2,7),false,(73121/250000)⟩,
   ⟨areaIndex (3,7,9),true,(125873/500000)⟩, ⟨areaIndex (7,8,9),false,(8733/50000)⟩, ⟨areaIndex (3,8,9),true,(255911/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(606221/1000000)⟩, ⟨areaIndex (0,8,9),false,(10539/25000)⟩, ⟨areaIndex (0,2,8),false,(30901/62500)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[9, 412, 418, 40, 43, 417, 410],⟨areaIndex (3,4,7),true,(131311/1000000)⟩⟩, .regular ⟨.polynomial 37,[413, 27],⟨areaIndex (0,2,3),true,(34943/50000)⟩⟩,
   .regular ⟨.polynomial 1,[28, 27],⟨areaIndex (0,3,9),true,(352401/500000)⟩⟩, .regular ⟨.polynomial 1,[403, 28],⟨areaIndex (3,7,8),false,(36269/200000)⟩⟩,
   .regular ⟨.polynomial 38,[411, 29],⟨areaIndex (0,4,9),true,(87349/125000)⟩⟩, .regular ⟨.polynomial 39,[8, 41, 417],⟨areaIndex (0,2,8),true,(166209/500000)⟩⟩,
   .regular ⟨.polynomial 41,[427, 425, 5],⟨areaIndex (1,3,4),true,(317311/1000000)⟩⟩, .regular ⟨.polynomial 62,[28, 20, 431, 36, 27],⟨areaIndex (0,2,7),true,(65341/500000)⟩⟩,
   .regular ⟨.polynomial 15,[429, 420, 426, 37, 4],⟨areaIndex (1,2,7),true,(42753/250000)⟩⟩, .regular ⟨.polynomial 43,[430, 34, 427, 15, 5],⟨areaIndex (1,7,9),true,(44961/250000)⟩⟩,
   .regular ⟨.polynomial 60,[4, 26, 440, 27, 22],⟨areaIndex (2,3,8),true,(255929/1000000)⟩⟩, .regular ⟨.polynomial 59,[441, 26, 29, 27, 11],⟨areaIndex (0,1,8),true,(152887/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(152887/500000)⟩, ⟨areaIndex (2,3,8),true,(255929/1000000)⟩, ⟨areaIndex (1,7,9),true,(44961/250000)⟩,
   ⟨areaIndex (1,2,7),true,(42753/250000)⟩, ⟨areaIndex (0,2,7),true,(65341/500000)⟩, ⟨areaIndex (1,3,4),true,(317311/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(166209/500000)⟩, ⟨areaIndex (0,4,9),true,(87349/125000)⟩, ⟨areaIndex (3,7,8),false,(36269/200000)⟩,
   ⟨areaIndex (0,3,9),true,(352401/500000)⟩, ⟨areaIndex (0,2,3),true,(34943/50000)⟩, ⟨areaIndex (3,4,7),true,(131311/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 45,[6, 419, 47, 424, 13],⟨areaIndex (0,7,8),true,(110241/1000000)⟩⟩, .regular ⟨.polynomial 61,[443, 43, 31, 423, 13],⟨areaIndex (0,4,8),true,(123447/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[28, 421, 426, 365, 15],⟨areaIndex (5,7,8),true,(10891/100000)⟩⟩, .regular ⟨.polynomial 17,[37, 431, 12, 437, 412],⟨areaIndex (0,2,9),true,(126187/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[0, 425, 11, 432, 416],⟨areaIndex (2,4,9),true,(97471/1000000)⟩⟩, .regular ⟨.polynomial 47,[45, 447, 424, 15, 429, 449, 19],⟨areaIndex (2,4,8),true,(216309/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[425, 15, 43, 450, 22, 448, 20],⟨areaIndex (4,8,9),true,(27733/125000)⟩⟩, .regular ⟨.polynomial 63,[43, 443, 435, 46, 441, 40, 24],⟨areaIndex (1,3,9),true,(129871/500000)⟩⟩,
   .regular ⟨.polynomial 49,[46, 4, 432, 17, 9, 444, 30],⟨areaIndex (2,3,7),true,(241583/1000000)⟩⟩, .regular ⟨.polynomial 50,[428, 5, 433, 16, 3, 445, 31],⟨areaIndex (2,4,7),true,(229717/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[452, 12, 40, 443, 19, 440, 22],⟨areaIndex (0,1,7),true,(56071/200000)⟩⟩, .regular ⟨.polynomial 24,[21, 430, 440, 10, 455, 435, 425],⟨areaIndex (3,7,8),true,(49603/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(49603/500000)⟩, ⟨areaIndex (0,1,7),true,(56071/200000)⟩, ⟨areaIndex (2,4,7),true,(229717/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(241583/1000000)⟩, ⟨areaIndex (1,3,9),true,(129871/500000)⟩, ⟨areaIndex (4,8,9),true,(27733/125000)⟩,
   ⟨areaIndex (2,4,8),true,(216309/1000000)⟩, ⟨areaIndex (2,4,9),true,(97471/1000000)⟩, ⟨areaIndex (0,2,9),true,(126187/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(10891/100000)⟩, ⟨areaIndex (0,4,8),true,(123447/1000000)⟩, ⟨areaIndex (0,7,8),true,(110241/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 25,[7, 11, 19, 436, 8, 431, 426],⟨areaIndex (7,8,9),true,(49609/500000)⟩⟩, .regular ⟨.polynomial 26,[441, 443, 5, 437, 447, 1, 32],⟨areaIndex (1,2,3),true,(48129/200000)⟩⟩,
   .regular ⟨.polynomial 51,[14, 37, 43],⟨areaIndex (0,1,2),true,(83717/500000)⟩⟩, .regular ⟨.polynomial 57,[15, 37, 42],⟨areaIndex (0,1,9),true,(255157/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[458, 15, 4],⟨areaIndex (0,3,7),true,(302447/1000000)⟩⟩, .regular ⟨.polynomial 58,[0, 429, 453],⟨areaIndex (3,7,9),false,(39169/100000)⟩⟩,
   .regular ⟨.polynomial 52,[16, 17, 437],⟨areaIndex (0,4,7),true,(10209/31250)⟩⟩, .regular ⟨.polynomial 30,[18, 455, 6],⟨areaIndex (0,8,9),true,(302459/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[23, 450, 444],⟨areaIndex (1,2,8),true,(89253/250000)⟩⟩, .regular ⟨.polynomial 33,[454, 451, 9],⟨areaIndex (1,3,8),true,(142603/500000)⟩⟩,
   .regular ⟨.polynomial 53,[452, 24, 9],⟨areaIndex (1,8,9),true,(186031/500000)⟩⟩, .regular ⟨.polynomial 54,[449, 447, 20],⟨areaIndex (2,5,8),true,(29491/100000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(29491/100000)⟩, ⟨areaIndex (1,8,9),true,(186031/500000)⟩, ⟨areaIndex (1,3,8),true,(142603/500000)⟩,
   ⟨areaIndex (1,2,8),true,(89253/250000)⟩, ⟨areaIndex (0,8,9),true,(302459/1000000)⟩, ⟨areaIndex (0,4,7),true,(10209/31250)⟩,
   ⟨areaIndex (3,7,9),false,(39169/100000)⟩, ⟨areaIndex (0,3,7),true,(302447/1000000)⟩, ⟨areaIndex (0,1,9),true,(255157/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(83717/500000)⟩, ⟨areaIndex (1,2,3),true,(48129/200000)⟩, ⟨areaIndex (7,8,9),true,(49609/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[440, 457, 7, 13, 20, 458, 452],⟨areaIndex (2,7,9),true,(24129/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[441, 3, 467, 25, 10, 440],⟨areaIndex (0,2,8),false,(246863/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,7, true⟩,[442, 4, 468, 26, 15, 40],⟨areaIndex (0,7,8),false,(222029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,9, true⟩,[443, 5, 469, 27, 11, 439],⟨areaIndex (0,8,9),false,(210437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[444, 6, 470, 28, 445, 439],⟨areaIndex (1,2,8),false,(606211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[445, 7, 471, 29, 38, 21],⟨areaIndex (3,8,9),true,(4009/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[444, 20, 11, 34, 39, 458, 451],⟨areaIndex (3,7,9),true,(12621/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,0,2, true⟩,[5, 455, 30, 35, 5],⟨areaIndex (0,2,7),false,(58097/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[6, 456, 31, 36, 39, 27, 25],⟨areaIndex (4,7,9),true,(121831/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[445, 2, 469, 16, 43, 29],⟨areaIndex (0,2,7),true,(26211/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[446, 3, 470, 17, 446],⟨areaIndex (0,3,7),false,(441717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,4, true⟩,[447, 5, 15, 477, 449, 464, 30],⟨areaIndex (2,4,8),false,(381651/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(381651/1000000)⟩, ⟨areaIndex (0,3,7),false,(441717/1000000)⟩, ⟨areaIndex (0,2,7),true,(26211/200000)⟩,
   ⟨areaIndex (4,7,9),true,(121831/500000)⟩, ⟨areaIndex (0,2,7),false,(58097/200000)⟩, ⟨areaIndex (3,7,9),true,(12621/50000)⟩,
   ⟨areaIndex (3,8,9),true,(4009/15625)⟩, ⟨areaIndex (1,2,8),false,(606211/1000000)⟩, ⟨areaIndex (0,8,9),false,(210437/500000)⟩,
   ⟨areaIndex (0,7,8),false,(222029/1000000)⟩, ⟨areaIndex (0,2,8),false,(246863/500000)⟩, ⟨areaIndex (2,7,9),true,(24129/250000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[448, 6, 16, 478, 448],⟨areaIndex (3,8,9),false,(195839/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[8, 461, 467, 40, 42, 466, 459],⟨areaIndex (3,4,7),true,(8207/62500)⟩⟩,
   .regular ⟨.polynomial 0,[37, 468],⟨areaIndex (0,1,3),true,(710091/1000000)⟩⟩, .regular ⟨.polynomial 37,[463, 27],⟨areaIndex (0,2,3),true,(43691/62500)⟩⟩,
   .regular ⟨.polynomial 1,[28, 27],⟨areaIndex (0,3,9),true,(352637/500000)⟩⟩, .regular ⟨.polynomial 1,[453, 28],⟨areaIndex (3,7,8),false,(181069/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[461, 29],⟨areaIndex (0,4,9),true,(174767/250000)⟩⟩, .regular ⟨.polynomial 39,[9, 42, 467],⟨areaIndex (0,2,8),true,(41787/125000)⟩⟩,
   .regular ⟨.polynomial 41,[477, 475, 6],⟨areaIndex (1,3,4),true,(4958/15625)⟩⟩, .regular ⟨.polynomial 7,[5, 481, 41, 28, 457],⟨areaIndex (0,2,7),true,(65539/500000)⟩⟩,
   .regular ⟨.polynomial 64,[35, 470, 0, 476, 19],⟨areaIndex (1,2,7),true,(86167/500000)⟩⟩, .regular ⟨.polynomial 62,[30, 22, 483, 38, 29],⟨areaIndex (0,2,7),true,(26377/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(26377/200000)⟩, ⟨areaIndex (1,2,7),true,(86167/500000)⟩, ⟨areaIndex (0,2,7),true,(65539/500000)⟩,
   ⟨areaIndex (1,3,4),true,(4958/15625)⟩, ⟨areaIndex (0,2,8),true,(41787/125000)⟩, ⟨areaIndex (0,4,9),true,(174767/250000)⟩,
   ⟨areaIndex (3,7,8),false,(181069/1000000)⟩, ⟨areaIndex (0,3,9),true,(352637/500000)⟩, ⟨areaIndex (0,2,3),true,(43691/62500)⟩,
   ⟨areaIndex (0,1,3),true,(710091/1000000)⟩, ⟨areaIndex (3,4,7),true,(8207/62500)⟩, ⟨areaIndex (3,8,9),false,(195839/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 43,[481, 35, 478, 17, 6],⟨areaIndex (1,7,9),true,(180607/1000000)⟩⟩, .regular ⟨.polynomial 59,[491, 26, 29, 27, 12],⟨areaIndex (0,1,8),true,(154291/500000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 469, 48, 474, 14],⟨areaIndex (0,7,8),true,(111541/1000000)⟩⟩, .regular ⟨.polynomial 61,[493, 44, 31, 473, 14],⟨areaIndex (0,4,8),true,(24899/200000)⟩⟩,
   .regular ⟨.polynomial 46,[28, 471, 476, 415, 16],⟨areaIndex (5,7,8),true,(54839/500000)⟩⟩, .regular ⟨.polynomial 17,[37, 481, 12, 487, 462],⟨areaIndex (0,2,9),true,(25377/200000)⟩⟩,
   .regular ⟨.polynomial 18,[0, 475, 11, 482, 466],⟨areaIndex (2,4,9),true,(48793/500000)⟩⟩, .regular ⟨.polynomial 47,[45, 497, 474, 15, 479, 499, 20],⟨areaIndex (2,4,8),true,(216847/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[42, 492, 484, 45, 490, 39, 24],⟨areaIndex (1,3,9),true,(26363/100000)⟩⟩, .regular ⟨.polynomial 50,[476, 3, 481, 14, 1, 493, 29],⟨areaIndex (2,4,7),true,(115213/500000)⟩⟩,
   .regular ⟨.polynomial 21,[500, 9, 38, 491, 17, 488, 21],⟨areaIndex (0,1,7),true,(282159/1000000)⟩⟩, .regular ⟨.polynomial 24,[19, 478, 488, 8, 503, 483, 473],⟨areaIndex (3,7,8),true,(99401/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(99401/1000000)⟩, ⟨areaIndex (0,1,7),true,(282159/1000000)⟩, ⟨areaIndex (2,4,7),true,(115213/500000)⟩,
   ⟨areaIndex (1,3,9),true,(26363/100000)⟩, ⟨areaIndex (2,4,8),true,(216847/1000000)⟩, ⟨areaIndex (2,4,9),true,(48793/500000)⟩,
   ⟨areaIndex (0,2,9),true,(25377/200000)⟩, ⟨areaIndex (5,7,8),true,(54839/500000)⟩, ⟨areaIndex (0,4,8),true,(24899/200000)⟩,
   ⟨areaIndex (0,7,8),true,(111541/1000000)⟩, ⟨areaIndex (0,1,8),true,(154291/500000)⟩, ⟨areaIndex (1,7,9),true,(180607/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 25,[5, 9, 17, 484, 6, 479, 474],⟨areaIndex (7,8,9),true,(99479/1000000)⟩⟩, .regular ⟨.polynomial 51,[11, 35, 40],⟨areaIndex (0,1,2),true,(42967/250000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 11, 486],⟨areaIndex (0,2,8),true,(168213/500000)⟩⟩, .regular ⟨.polynomial 52,[11, 12, 482],⟨areaIndex (0,4,7),true,(82259/250000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 500, 3],⟨areaIndex (0,8,9),true,(15201/50000)⟩⟩, .regular ⟨.polynomial 65,[18, 496, 7],⟨areaIndex (1,2,4),true,(6197/12500)⟩⟩,
   .regular ⟨.polynomial 31,[19, 496, 490],⟨areaIndex (1,2,8),true,(179167/500000)⟩⟩, .regular ⟨.polynomial 33,[500, 497, 7],⟨areaIndex (1,3,8),true,(285401/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[499, 19, 35],⟨areaIndex (1,4,9),true,(517269/1000000)⟩⟩, .regular ⟨.polynomial 54,[495, 493, 16],⟨areaIndex (2,5,8),true,(147839/500000)⟩⟩,
   .regular ⟨.polynomial 67,[433, 489, 17],⟨areaIndex (4,5,7),true,(178931/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[487, 3, 513, 21, 30, 14],⟨areaIndex (3,8,9),true,(257299/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(257299/1000000)⟩, ⟨areaIndex (4,5,7),true,(178931/500000)⟩, ⟨areaIndex (2,5,8),true,(147839/500000)⟩,
   ⟨areaIndex (1,4,9),true,(517269/1000000)⟩, ⟨areaIndex (1,3,8),true,(285401/1000000)⟩, ⟨areaIndex (1,2,8),true,(179167/500000)⟩,
   ⟨areaIndex (1,2,4),true,(6197/12500)⟩, ⟨areaIndex (0,8,9),true,(15201/50000)⟩, ⟨areaIndex (0,4,7),true,(82259/250000)⟩,
   ⟨areaIndex (0,2,8),true,(168213/500000)⟩, ⟨areaIndex (0,1,2),true,(42967/250000)⟩, ⟨areaIndex (7,8,9),true,(99479/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[486, 14, 8, 24, 31, 500, 493],⟨areaIndex (3,7,9),true,(50607/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[485, 1, 8, 515, 488, 501],⟨areaIndex (2,3,8),false,(108621/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(108621/250000)⟩, ⟨areaIndex (3,7,9),true,(50607/200000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(42967/250000)⟩, ⟨areaIndex (0,1,3),true,(710091/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(282159/1000000)⟩, ⟨areaIndex (0,1,8),true,(154291/500000)⟩, ⟨areaIndex (0,2,3),true,(43691/62500)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,8),true,(168213/500000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(352637/500000)⟩, ⟨areaIndex (0,4,7),true,(82259/250000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(15201/50000)⟩, ⟨areaIndex (1,2,4),true,(6197/12500)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,7),true,(86167/500000)⟩, ⟨areaIndex (1,2,8),true,(179167/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(4958/15625)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(517269/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,8),false,(108621/250000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(115213/500000)⟩, ⟨areaIndex (2,4,8),true,(216847/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(147839/500000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(50607/200000)⟩,
   ⟨areaIndex (3,8,9),true,(257299/1000000)⟩, ⟨areaIndex (4,5,7),true,(178931/500000)⟩, ⟨areaIndex (4,5,8),true,(9699/62500)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hsub : exported.all (state40.contains) = true := by decide +kernel
  intro e he
  exact hb41 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmpmmStage0
