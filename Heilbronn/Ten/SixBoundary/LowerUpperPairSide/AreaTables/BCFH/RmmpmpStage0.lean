module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmpmpStage0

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
   Bracket.fact (1,4,7) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(898825378733/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(831735745397/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(87759157513/100000000000)⟩, ⟨areaIndex (0,1,2),false,(325083307711/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(147030451/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(101174621267/1000000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(347/500)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (831735745397/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (147030451/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (101174621267/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,4)]), ((-1),[(0,7,8)]), ((-1),[(1,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

def relation2 : Relation := .fan (0,1,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,2,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (0,3,9) 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,1,3,7,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨0,1,3,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨0,2,3,7,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨1,0,3,4,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨3,0,1,8,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨4,0,1,2,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨7,0,1,3,8⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 4 0 2 3 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 1 4 0 3 5 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 1 4 0 3 8 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 1 7 0 2 3 4

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 1 7 0 2 4 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 1 7 0 2 4 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 1 7 0 3 8 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 2 7 0 1 4 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 3 9 0 2 4 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 7 8 0 2 3 4

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 7 8 0 2 4 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 7 8 1 2 3 9

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 7 8 1 3 4 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,1,4,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,2,7,8)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (0,3,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (0,3,7,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,3,8,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,4,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (0,7,8,9)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (1,2,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (1,3,7,8)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (1,7,8,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def terms46 : SignedPoly := [((-1),[(0,1,7),(0,7,9)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,9)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms47 : SignedPoly := [((1),[(3,7,9),(1,3,7)]), ((-1023/1000),[(3,7,9)]), ((-1023/1000),[(1,3,9)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms48 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation49 : Relation := .fan (0,2,3) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (0,2,8) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (1,2,8) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (2,3,5) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (4,5,7) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨7,0,1,2,8⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨8,0,1,2,4⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨8,1,2,4,5⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨8,1,4,5,7⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 0 7 1 2 3 9

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 1 7 2 3 4 8

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 2 7 0 1 5 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 2 8 0 4 7 9

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 7 8 0 1 4 5

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 7 8 2 3 4 5

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (0,1,2,7)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (0,1,7,9)

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (0,2,3,8)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (1,2,4,8)

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (1,4,7,8)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (1,4,7,9)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (2,5,7,8)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .fan (1,3,8) 7

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨8,0,1,2,3⟩

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨8,0,1,2,5⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨8,0,1,2,7⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨8,0,1,3,5⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨8,0,1,4,5⟩

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨8,1,2,3,5⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨8,1,2,3,7⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .plucker ⟨8,1,2,5,7⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86]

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
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 24],⟨areaIndex (0,7,8),false,(115943/500000)⟩⟩, .regular ⟨.polynomial 1,[5, 12],⟨areaIndex (3,7,8),false,(187287/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[6, 16],⟨areaIndex (7,8,9),false,(187287/1000000)⟩⟩, .regular ⟨.polynomial 2,[11, 38, 28],⟨areaIndex (0,1,8),false,(57467/125000)⟩⟩,
   .regular ⟨.polynomial 3,[10, 48, 39],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 4,[9, 44, 35],⟨areaIndex (3,8,9),false,(415137/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[56, 40, 54, 49, 12],⟨areaIndex (0,1,9),true,(146423/1000000)⟩⟩, .regular ⟨.polynomial 6,[56, 38, 0, 47, 11],⟨areaIndex (0,1,7),true,(26779/200000)⟩⟩,
   .regular ⟨.polynomial 7,[57, 38, 1, 47, 12],⟨areaIndex (0,1,8),true,(263287/1000000)⟩⟩, .regular ⟨.polynomial 8,[55, 40, 52, 49, 13],⟨areaIndex (0,2,7),true,(114959/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[52, 40, 49, 44, 14],⟨areaIndex (0,4,8),true,(117857/1000000)⟩⟩, .regular ⟨.polynomial 10,[60, 37, 3, 39, 19],⟨areaIndex (1,3,7),true,(25317/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(25317/250000)⟩, ⟨areaIndex (0,4,8),true,(117857/1000000)⟩, ⟨areaIndex (0,2,7),true,(114959/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(263287/1000000)⟩, ⟨areaIndex (0,1,7),true,(26779/200000)⟩, ⟨areaIndex (0,1,9),true,(146423/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(415137/1000000)⟩, ⟨areaIndex (2,4,8),false,(509577/1000000)⟩, ⟨areaIndex (0,1,8),false,(57467/125000)⟩,
   ⟨areaIndex (7,8,9),false,(187287/1000000)⟩, ⟨areaIndex (3,7,8),false,(187287/1000000)⟩, ⟨areaIndex (0,7,8),false,(115943/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[62, 34, 58, 41, 17],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 12,[63, 34, 58, 42, 18],⟨areaIndex (1,2,4),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 13,[63, 36, 52, 1, 21],⟨areaIndex (1,3,9),true,(38309/250000)⟩⟩, .regular ⟨.polynomial 14,[24, 9, 54, 0, 53],⟨areaIndex (1,3,8),false,(63053/125000)⟩⟩,
   .regular ⟨.polynomial 15,[64, 37, 50, 2, 22],⟨areaIndex (1,4,9),true,(78117/500000)⟩⟩, .regular ⟨.polynomial 16,[6, 0, 51, 42, 25],⟨areaIndex (4,8,9),true,(50987/200000)⟩⟩,
   .regular ⟨.polynomial 17,[58, 42, 50, 6, 16],⟨areaIndex (0,1,7),true,(188827/1000000)⟩⟩, .regular ⟨.polynomial 18,[9, 33, 59, 37, 18],⟨areaIndex (2,3,7),true,(79/500)⟩⟩,
   .regular ⟨.polynomial 19,[8, 38, 44, 0, 18],⟨areaIndex (1,2,7),true,(128743/1000000)⟩⟩, .regular ⟨.polynomial 20,[60, 3, 51, 37, 15],⟨areaIndex (0,4,8),true,(119613/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[15, 44, 60, 51, 24],⟨areaIndex (0,2,9),true,(111031/1000000)⟩⟩, .regular ⟨.polynomial 22,[0, 38, 57, 45, 27],⟨areaIndex (2,4,9),true,(47557/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(47557/500000)⟩, ⟨areaIndex (0,2,9),true,(111031/1000000)⟩, ⟨areaIndex (0,4,8),true,(119613/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(128743/1000000)⟩, ⟨areaIndex (2,3,7),true,(79/500)⟩, ⟨areaIndex (0,1,7),true,(188827/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(50987/200000)⟩, ⟨areaIndex (1,4,9),true,(78117/500000)⟩, ⟨areaIndex (1,3,8),false,(63053/125000)⟩,
   ⟨areaIndex (1,3,9),true,(38309/250000)⟩, ⟨areaIndex (1,2,4),true,(52731/500000)⟩, ⟨areaIndex (1,2,3),true,(52731/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[46, 72, 62, 10, 1, 52, 31],⟨areaIndex (1,4,9),true,(85699/500000)⟩⟩, .regular ⟨.polynomial 24,[66, 50, 58, 53, 64, 52, 33],⟨areaIndex (3,5,8),true,(25047/200000)⟩⟩,
   .regular ⟨.polynomial 25,[65, 1, 56, 54, 64, 51, 34],⟨areaIndex (3,8,9),true,(150641/500000)⟩⟩, .regular ⟨.polynomial 26,[73, 53, 50, 8, 69, 6, 33],⟨areaIndex (1,3,7),true,(14169/125000)⟩⟩,
   .regular ⟨.polynomial 27,[73, 52, 6, 7, 72, 54, 23],⟨areaIndex (0,1,7),true,(51949/250000)⟩⟩, .regular ⟨.polynomial 28,[5, 0, 63, 8, 6, 55, 35],⟨areaIndex (1,7,9),true,(67741/500000)⟩⟩,
   .regular ⟨.polynomial 29,[69, 0, 60, 2, 68, 54, 24],⟨areaIndex (0,1,7),true,(131001/500000)⟩⟩, .regular ⟨.polynomial 30,[79, 49, 56, 21, 9, 10, 27],⟨areaIndex (2,4,7),true,(4873/20000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 70, 68, 54, 22, 47, 38],⟨areaIndex (3,7,9),true,(233367/1000000)⟩⟩, .regular ⟨.polynomial 32,[79, 46, 56, 65, 75, 51, 39],⟨areaIndex (3,7,8),true,(96377/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 66, 68, 52, 11, 47, 40],⟨areaIndex (7,8,9),true,(47479/500000)⟩⟩, .regular ⟨.polynomial 34,[57, 59, 20, 53, 64, 1, 32],⟨areaIndex (1,2,3),true,(170129/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(170129/1000000)⟩, ⟨areaIndex (7,8,9),true,(47479/500000)⟩, ⟨areaIndex (3,7,8),true,(96377/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(233367/1000000)⟩, ⟨areaIndex (2,4,7),true,(4873/20000)⟩, ⟨areaIndex (0,1,7),true,(131001/500000)⟩,
   ⟨areaIndex (1,7,9),true,(67741/500000)⟩, ⟨areaIndex (0,1,7),true,(51949/250000)⟩, ⟨areaIndex (1,3,7),true,(14169/125000)⟩,
   ⟨areaIndex (3,8,9),true,(150641/500000)⟩, ⟨areaIndex (3,5,8),true,(25047/200000)⟩, ⟨areaIndex (1,4,9),true,(85699/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[64, 1, 51, 60, 21, 49, 34],⟨areaIndex (1,4,9),true,(196819/1000000)⟩⟩, .regular ⟨.polynomial 36,[45, 15, 62],⟨areaIndex (0,1,8),false,(433123/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[28, 70, 56],⟨areaIndex (0,2,8),true,(300959/1000000)⟩⟩, .regular ⟨.polynomial 38,[78, 71, 5],⟨areaIndex (0,3,7),true,(282377/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[0, 44, 71],⟨areaIndex (3,7,9),false,(5147/12500)⟩⟩, .regular ⟨.polynomial 40,[80, 45, 14],⟨areaIndex (0,8,9),false,(78571/200000)⟩⟩,
   .regular ⟨.polynomial 41,[20, 74, 55],⟨areaIndex (0,4,7),true,(305613/1000000)⟩⟩, .regular ⟨.polynomial 42,[75, 74, 8],⟨areaIndex (0,8,9),true,(140479/500000)⟩⟩,
   .regular ⟨.polynomial 42,[76, 2, 9],⟨areaIndex (0,7,9),false,(204897/1000000)⟩⟩, .regular ⟨.polynomial 43,[24, 69, 63],⟨areaIndex (1,2,8),true,(314743/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[30, 70, 12],⟨areaIndex (1,3,7),false,(315047/1000000)⟩⟩, .regular ⟨.polynomial 44,[19, 71, 13],⟨areaIndex (1,3,8),true,(302729/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(302729/1000000)⟩, ⟨areaIndex (1,3,7),false,(315047/1000000)⟩, ⟨areaIndex (1,2,8),true,(314743/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(204897/1000000)⟩, ⟨areaIndex (0,8,9),true,(140479/500000)⟩, ⟨areaIndex (0,4,7),true,(305613/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(78571/200000)⟩, ⟨areaIndex (3,7,9),false,(5147/12500)⟩, ⟨areaIndex (0,3,7),true,(282377/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(300959/1000000)⟩, ⟨areaIndex (0,1,8),false,(433123/1000000)⟩, ⟨areaIndex (1,4,9),true,(196819/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 45,[72, 18, 13],⟨areaIndex (1,8,9),true,(4043/12500)⟩⟩, .support 46 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [18, 4] ⟨areaIndex (0,1,9),true,(8381/40000)⟩,
   .support 47 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [17, 3] ⟨areaIndex (1,3,9),true,(80749/500000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[60, 3, 90, 42, 61, 54],⟨areaIndex (1,2,8),false,(75667/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[61, 4, 91, 43, 89, 79, 69],⟨areaIndex (4,5,8),true,(156689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[61, 78, 31, 44, 103, 59],⟨areaIndex (0,2,8),false,(445703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[62, 79, 32, 45, 101, 55],⟨areaIndex (1,5,8),false,(213941/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[63, 80, 33, 46, 101, 19, 78],⟨areaIndex (2,3,8),true,(79733/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,9, false⟩,[64, 81, 34, 47, 33, 85, 32],⟨areaIndex (2,8,9),true,(99717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[65, 82, 35, 48, 95, 6, 72],⟨areaIndex (3,8,9),true,(76113/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,0,2, true⟩,[4, 76, 90, 48, 4],⟨areaIndex (0,2,7),false,(259703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[5, 77, 91, 49, 97, 81, 1],⟨areaIndex (3,7,9),true,(272943/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(272943/1000000)⟩, ⟨areaIndex (0,2,7),false,(259703/1000000)⟩, ⟨areaIndex (3,8,9),true,(76113/250000)⟩,
   ⟨areaIndex (2,8,9),true,(99717/1000000)⟩, ⟨areaIndex (2,3,8),true,(79733/250000)⟩, ⟨areaIndex (1,5,8),false,(213941/500000)⟩,
   ⟨areaIndex (0,2,8),false,(445703/1000000)⟩, ⟨areaIndex (4,5,8),true,(156689/1000000)⟩, ⟨areaIndex (1,2,8),false,(75667/125000)⟩,
   ⟨areaIndex (1,3,9),true,(80749/500000)⟩, ⟨areaIndex (0,1,9),true,(8381/40000)⟩, ⟨areaIndex (1,8,9),true,(4043/12500)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[64, 0, 91, 20, 106, 37],⟨areaIndex (0,2,7),true,(121827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,2,4, true⟩,[65, 1, 92, 21, 67, 84, 37],⟨areaIndex (2,4,7),false,(8261/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[66, 4, 18, 101, 66],⟨areaIndex (0,8,9),false,(77937/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,3, true⟩,[67, 5, 19, 102, 72, 12],⟨areaIndex (1,3,8),false,(441579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,4, true⟩,[68, 6, 20, 103, 72, 92, 27],⟨areaIndex (1,4,8),false,(72171/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,4, true⟩,[69, 7, 21, 104, 71, 88, 41],⟨areaIndex (2,4,8),false,(81849/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[70, 8, 22, 105, 70],⟨areaIndex (3,8,9),false,(413179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,7,9, true⟩,[71, 9, 23, 106, 98, 26],⟨areaIndex (7,8,9),false,(83939/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,9, true⟩,[5, 33, 99, 100, 5],⟨areaIndex (0,7,9),false,(201727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[6, 34, 100, 101, 119, 23, 98],⟨areaIndex (1,2,7),true,(145919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,0,8, false⟩,[5, 83, 94, 96, 32, 48],⟨areaIndex (0,7,8),false,(179047/1000000)⟩⟩, .regular ⟨.polynomial 1,[37, 36],⟨areaIndex (0,3,9),true,(139637/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(139637/200000)⟩, ⟨areaIndex (0,7,8),false,(179047/1000000)⟩, ⟨areaIndex (1,2,7),true,(145919/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(201727/1000000)⟩, ⟨areaIndex (7,8,9),false,(83939/500000)⟩, ⟨areaIndex (3,8,9),false,(413179/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(81849/200000)⟩, ⟨areaIndex (1,4,8),false,(72171/200000)⟩, ⟨areaIndex (1,3,8),false,(441579/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(77937/200000)⟩, ⟨areaIndex (2,4,7),false,(8261/20000)⟩, ⟨areaIndex (0,2,7),true,(121827/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[85, 37],⟨areaIndex (0,4,9),true,(86851/125000)⟩⟩, .regular ⟨.polynomial 49,[34, 112, 17],⟨areaIndex (0,2,3),true,(712891/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 106, 92],⟨areaIndex (0,2,8),true,(307827/1000000)⟩⟩, .regular ⟨.polynomial 51,[5, 99, 93],⟨areaIndex (1,2,8),true,(331919/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[20, 95, 50],⟨areaIndex (2,3,5),true,(723167/1000000)⟩⟩, .regular ⟨.polynomial 53,[24, 90, 89],⟨areaIndex (4,5,7),true,(342689/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 109, 55, 38, 82],⟨areaIndex (0,2,7),true,(124059/1000000)⟩⟩, .regular ⟨.polynomial 54,[48, 97, 0, 103, 8],⟨areaIndex (1,2,7),true,(100263/500000)⟩⟩,
   .regular ⟨.polynomial 55,[100, 93, 98, 2, 18],⟨areaIndex (5,7,8),true,(98097/1000000)⟩⟩, .regular ⟨.polynomial 56,[6, 106, 59, 5, 15],⟨areaIndex (0,1,8),true,(306871/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[0, 98, 121, 107, 18],⟨areaIndex (0,4,8),true,(123389/1000000)⟩⟩, .regular ⟨.polynomial 58,[0, 34, 39, 108, 45],⟨areaIndex (4,8,9),true,(273123/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(273123/1000000)⟩, ⟨areaIndex (0,4,8),true,(123389/1000000)⟩, ⟨areaIndex (0,1,8),true,(306871/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(98097/1000000)⟩, ⟨areaIndex (1,2,7),true,(100263/500000)⟩, ⟨areaIndex (0,2,7),true,(124059/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(342689/1000000)⟩, ⟨areaIndex (2,3,5),true,(723167/1000000)⟩, ⟨areaIndex (1,2,8),true,(331919/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(307827/1000000)⟩, ⟨areaIndex (0,2,3),true,(712891/1000000)⟩, ⟨areaIndex (0,4,9),true,(86851/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 20,[123, 0, 40, 100, 17],⟨areaIndex (0,4,8),true,(62357/500000)⟩⟩, .regular ⟨.polynomial 59,[9, 32, 110, 104, 30],⟨areaIndex (2,4,8),true,(303469/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[111, 5, 110, 33, 31],⟨areaIndex (4,7,8),true,(4901/50000)⟩⟩, .regular ⟨.polynomial 61,[106, 0, 105, 34, 21],⟨areaIndex (5,7,8),true,(102431/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[38, 110, 16, 117, 90],⟨areaIndex (0,2,9),true,(1499/12500)⟩⟩, .regular ⟨.polynomial 22,[0, 104, 16, 111, 93],⟨areaIndex (2,4,9),true,(96259/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[54, 121, 112, 59, 119, 50, 31],⟨areaIndex (1,3,9),true,(127933/500000)⟩⟩, .regular ⟨.polynomial 26,[17, 117, 114, 60, 133, 11, 97],⟨areaIndex (1,3,7),true,(133413/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[137, 116, 7, 12, 17, 118, 26],⟨areaIndex (0,1,7),true,(288771/1000000)⟩⟩, .regular ⟨.polynomial 28,[3, 0, 20, 13, 4, 119, 99],⟨areaIndex (1,7,9),true,(12639/62500)⟩⟩,
   .regular ⟨.polynomial 29,[133, 0, 50, 2, 22, 118, 27],⟨areaIndex (0,1,7),true,(293387/1000000)⟩⟩, .regular ⟨.polynomial 63,[118, 119, 111, 15, 39, 121, 29],⟨areaIndex (1,3,7),true,(144957/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(144957/1000000)⟩, ⟨areaIndex (0,1,7),true,(293387/1000000)⟩, ⟨areaIndex (1,7,9),true,(12639/62500)⟩,
   ⟨areaIndex (0,1,7),true,(288771/1000000)⟩, ⟨areaIndex (1,3,7),true,(133413/1000000)⟩, ⟨areaIndex (1,3,9),true,(127933/500000)⟩,
   ⟨areaIndex (2,4,9),true,(96259/1000000)⟩, ⟨areaIndex (0,2,9),true,(1499/12500)⟩, ⟨areaIndex (5,7,8),true,(102431/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(4901/50000)⟩, ⟨areaIndex (2,4,8),true,(303469/1000000)⟩, ⟨areaIndex (0,4,8),true,(62357/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 64,[143, 114, 129, 16, 14, 116, 41],⟨areaIndex (0,2,7),true,(2039/15625)⟩⟩, .regular ⟨.polynomial 65,[54, 40, 128, 11, 24, 115, 43],⟨areaIndex (4,7,9),true,(138337/500000)⟩⟩,
   .regular ⟨.polynomial 66,[146, 10, 135, 122, 145, 11, 99],⟨areaIndex (0,7,8),true,(100787/1000000)⟩⟩, .regular ⟨.polynomial 32,[25, 12, 122, 0, 141, 117, 105],⟨areaIndex (3,7,8),true,(25869/250000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 1, 27, 118, 11, 13, 106],⟨areaIndex (7,8,9),true,(19527/200000)⟩⟩, .regular ⟨.polynomial 34,[123, 125, 10, 119, 130, 1, 33],⟨areaIndex (1,2,3),true,(50117/200000)⟩⟩,
   .regular ⟨.polynomial 67,[125, 14, 119, 120, 25, 15, 102],⟨areaIndex (3,7,8),true,(103977/1000000)⟩⟩, .regular ⟨.polynomial 68,[8, 44, 23],⟨areaIndex (0,1,2),true,(23421/100000)⟩⟩,
   .regular ⟨.polynomial 69,[9, 35, 10],⟨areaIndex (0,1,9),true,(73471/250000)⟩⟩, .regular ⟨.polynomial 70,[30, 144, 49],⟨areaIndex (0,2,3),true,(719759/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 7, 124],⟨areaIndex (0,2,8),true,(324283/1000000)⟩⟩, .regular ⟨.polynomial 42,[8, 138, 6],⟨areaIndex (0,8,9),true,(145711/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(145711/500000)⟩, ⟨areaIndex (0,2,8),true,(324283/1000000)⟩, ⟨areaIndex (0,2,3),true,(719759/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(73471/250000)⟩, ⟨areaIndex (0,1,2),true,(23421/100000)⟩, ⟨areaIndex (3,7,8),true,(103977/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(50117/200000)⟩, ⟨areaIndex (7,8,9),true,(19527/200000)⟩, ⟨areaIndex (3,7,8),true,(25869/250000)⟩,
   ⟨areaIndex (0,7,8),true,(100787/1000000)⟩, ⟨areaIndex (4,7,9),true,(138337/500000)⟩, ⟨areaIndex (0,2,7),true,(2039/15625)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 71,[56, 133, 42],⟨areaIndex (1,2,4),false,(735581/1000000)⟩⟩, .regular ⟨.polynomial 43,[29, 133, 127],⟨areaIndex (1,2,8),true,(193263/500000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 134, 7],⟨areaIndex (1,3,8),true,(170967/500000)⟩⟩, .regular ⟨.polynomial 72,[46, 135, 24],⟨areaIndex (1,4,7),false,(33967/200000)⟩⟩,
   .regular ⟨.polynomial 72,[138, 136, 25],⟨areaIndex (1,4,8),true,(14201/50000)⟩⟩, .regular ⟨.polynomial 73,[1, 19, 15],⟨areaIndex (1,4,9),true,(309063/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[134, 132, 26],⟨areaIndex (2,5,8),true,(288431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,9, true⟩,[124, 4, 154, 33, 10, 119],⟨areaIndex (0,8,9),false,(365889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[124, 3, 31, 34, 124],⟨areaIndex (0,1,8),false,(211501/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[125, 4, 32, 35, 13, 123],⟨areaIndex (0,2,8),false,(25827/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[126, 5, 33, 36, 128, 9],⟨areaIndex (1,2,8),false,(298059/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[127, 6, 34, 37, 166, 120],⟨areaIndex (1,5,8),false,(416593/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(416593/1000000)⟩, ⟨areaIndex (1,2,8),false,(298059/500000)⟩, ⟨areaIndex (0,2,8),false,(25827/62500)⟩,
   ⟨areaIndex (0,1,8),false,(211501/500000)⟩, ⟨areaIndex (0,8,9),false,(365889/1000000)⟩, ⟨areaIndex (2,5,8),true,(288431/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(309063/1000000)⟩, ⟨areaIndex (1,4,8),true,(14201/50000)⟩, ⟨areaIndex (1,4,7),false,(33967/200000)⟩,
   ⟨areaIndex (1,3,8),true,(170967/500000)⟩, ⟨areaIndex (1,2,8),true,(193263/500000)⟩, ⟨areaIndex (1,2,4),false,(735581/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[128, 7, 35, 38, 14, 18, 143],⟨areaIndex (2,3,8),true,(343583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[129, 8, 36, 39, 49, 30, 136],⟨areaIndex (3,8,9),true,(162039/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,3, true⟩,[126, 0, 14, 161, 131, 31],⟨areaIndex (1,3,8),false,(418763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,4, true⟩,[127, 1, 15, 162, 131, 151, 9],⟨areaIndex (1,4,8),false,(167291/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,4, true⟩,[128, 2, 16, 163, 130, 147, 34],⟨areaIndex (2,4,8),false,(49477/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 24, 156, 26, 21, 15, 154],⟨areaIndex (1,2,7),true,(25661/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,8, false⟩,[7, 144, 150, 0, 15, 5],⟨areaIndex (3,7,8),true,(106947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,0,8, false⟩,[3, 40, 151, 153, 10, 42],⟨areaIndex (0,7,8),false,(153183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,3,8, true⟩,[4, 41, 152, 154, 5, 144],⟨areaIndex (3,7,8),false,(40029/250000)⟩⟩, .regular ⟨.polynomial 51,[3, 153, 147],⟨areaIndex (1,2,8),true,(48911/125000)⟩⟩,
   .regular ⟨.polynomial 75,[34, 154, 3],⟨areaIndex (1,3,8),true,(43113/125000)⟩⟩, .regular ⟨.polynomial 76,[24, 0, 170, 1, 14],⟨areaIndex (2,3,8),true,(175219/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(175219/500000)⟩, ⟨areaIndex (1,3,8),true,(43113/125000)⟩, ⟨areaIndex (1,2,8),true,(48911/125000)⟩,
   ⟨areaIndex (3,7,8),false,(40029/250000)⟩, ⟨areaIndex (0,7,8),false,(153183/1000000)⟩, ⟨areaIndex (3,7,8),true,(106947/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(25661/125000)⟩, ⟨areaIndex (2,4,8),false,(49477/125000)⟩, ⟨areaIndex (1,4,8),false,(167291/500000)⟩,
   ⟨areaIndex (1,3,8),false,(418763/1000000)⟩, ⟨areaIndex (3,8,9),true,(162039/500000)⟩, ⟨areaIndex (2,3,8),true,(343583/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 56,[25, 19, 47, 2, 7],⟨areaIndex (0,1,8),true,(177989/500000)⟩⟩, .regular ⟨.polynomial 77,[0, 18, 166, 3, 13],⟨areaIndex (0,2,8),true,(166907/500000)⟩⟩,
   .regular ⟨.polynomial 77,[1, 19, 167, 4, 16],⟨areaIndex (1,5,8),true,(336529/1000000)⟩⟩, .regular ⟨.polynomial 78,[2, 153, 1, 159, 7],⟨areaIndex (1,2,8),true,(13087/31250)⟩⟩,
   .regular ⟨.polynomial 57,[3, 152, 175, 23, 13],⟨areaIndex (0,4,8),true,(35533/250000)⟩⟩, .regular ⟨.polynomial 79,[176, 2, 170, 6, 20],⟨areaIndex (3,5,8),true,(149817/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[1, 3, 171, 25, 21],⟨areaIndex (4,5,8),true,(1097/6250)⟩⟩, .regular ⟨.polynomial 81,[3, 155, 26, 7, 14],⟨areaIndex (1,3,8),true,(69971/200000)⟩⟩,
   .regular ⟨.polynomial 82,[4, 2, 0, 25, 20],⟨areaIndex (2,3,8),true,(392829/1000000)⟩⟩, .regular ⟨.polynomial 83,[1, 159, 165, 0, 12],⟨areaIndex (1,2,8),true,(107843/250000)⟩⟩,
   .regular ⟨.polynomial 59,[0, 3, 29, 27, 17],⟨areaIndex (1,5,8),true,(99563/250000)⟩⟩, .regular ⟨.polynomial 59,[23, 18, 30, 28, 4],⟨areaIndex (1,2,8),false,(472733/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(472733/1000000)⟩, ⟨areaIndex (1,5,8),true,(99563/250000)⟩, ⟨areaIndex (1,2,8),true,(107843/250000)⟩,
   ⟨areaIndex (2,3,8),true,(392829/1000000)⟩, ⟨areaIndex (1,3,8),true,(69971/200000)⟩, ⟨areaIndex (4,5,8),true,(1097/6250)⟩,
   ⟨areaIndex (3,5,8),true,(149817/1000000)⟩, ⟨areaIndex (0,4,8),true,(35533/250000)⟩, ⟨areaIndex (1,2,8),true,(13087/31250)⟩,
   ⟨areaIndex (1,5,8),true,(336529/1000000)⟩, ⟨areaIndex (0,2,8),true,(166907/500000)⟩, ⟨areaIndex (0,1,8),true,(177989/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 59,[24, 19, 31, 29, 2],⟨areaIndex (4,5,8),false,(3847/20000)⟩⟩, .regular ⟨.polynomial 84,[2, 163, 169, 30, 1],⟨areaIndex (5,7,8),true,(13509/100000)⟩⟩,
   .regular ⟨.polynomial 85,[33, 8, 3, 162, 1],⟨areaIndex (1,3,8),true,(51721/125000)⟩⟩, .regular ⟨.polynomial 85,[24, 2, 34, 9, 163],⟨areaIndex (1,5,8),false,(204291/500000)⟩⟩,
   .regular ⟨.polynomial 86,[1, 2, 172, 10, 19],⟨areaIndex (1,5,8),true,(218057/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(218057/500000)⟩, ⟨areaIndex (1,5,8),false,(204291/500000)⟩, ⟨areaIndex (1,3,8),true,(51721/125000)⟩,
   ⟨areaIndex (5,7,8),true,(13509/100000)⟩, ⟨areaIndex (4,5,8),false,(3847/20000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (1,5,8)) (low := (218057/500000))
    (high := (204291/500000)) hb13
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmpmpStage0
