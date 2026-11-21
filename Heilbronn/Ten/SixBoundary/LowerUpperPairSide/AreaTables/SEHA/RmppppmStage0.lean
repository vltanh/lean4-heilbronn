module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmppppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(623161/1000000)), ((21139/200000),(589857/1000000)), ((556851/1000000),(881577/1000000)), ((461633/1000000),(907/1000)), ((556851/1000000),(881577/1000000)), ((248351/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((160711/500000),(788577/1000000)), ((237291/1000000),(75399/100000)), ((109313/1000000),(546991/1000000)), ((33449/100000),(418893/500000)), ((14359/20000),(1)), ((119863/1000000),(3431/6250))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true,
   Bracket.fact (1,4,7) false, Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true,
   Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(65158608549/100000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(948212857/1000000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(171509125563/250000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(873386934103/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(19291138173/25000000000)⟩, ⟨areaIndex (0,1,3),false,(790585421023/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(41223135939/125000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(126613065897/1000000000000)⟩,
   ⟨areaIndex (0,2,4),true,(556851/1000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (65158608549/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (948212857/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (171509125563/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (873386934103/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (19291138173/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (790585421023/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (41223135939/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (126613065897/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (556851/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 1 2 3 5 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 4 2 5 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 7 2 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 8 1 2 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 8 1 3 4 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 4 0 3 5 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 9 0 2 4 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,1,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,4,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,2,4,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,3,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (2,5,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def terms24 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,1,3) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,4,5) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,5,7) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (1,2,4) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,4,8) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (3,8,9) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨2,0,4,5,8⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 2 5 0 1 3 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 2 5 0 3 4 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 2 5 0 3 4 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 3 7 0 2 4 5

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (1,5,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (2,3,5,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,4,5,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,4,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (0,3,5) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (0,5,7,8)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (1,3,5,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (2,3,5) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   clause24_holds S hbox hs,
   clause25_holds S hbox hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 29, 28],⟨areaIndex (4,5,7),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 28, 19],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[57, 49, 55, 53, 14],⟨areaIndex (0,2,5),true,(50369/500000)⟩⟩, .regular ⟨.polynomial 3,[58, 33, 0, 45, 13],⟨areaIndex (1,2,5),true,(105093/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[55, 32, 1, 33, 5],⟨areaIndex (0,2,7),true,(93429/500000)⟩⟩, .regular ⟨.polynomial 5,[38, 33, 37, 34, 6],⟨areaIndex (2,3,7),true,(11069/100000)⟩⟩,
   .regular ⟨.polynomial 6,[55, 44, 54, 45, 19],⟨areaIndex (3,5,7),true,(57229/500000)⟩⟩, .regular ⟨.polynomial 7,[44, 36, 43, 37, 13],⟨areaIndex (4,5,7),true,(61357/500000)⟩⟩,
   .regular ⟨.polynomial 8,[40, 23, 35, 1, 8],⟨areaIndex (3,5,8),true,(11539/100000)⟩⟩, .regular ⟨.polynomial 9,[39, 24, 36, 1, 9],⟨areaIndex (4,5,8),true,(14571/125000)⟩⟩,
   .regular ⟨.polynomial 10,[46, 38, 45, 39, 9],⟨areaIndex (1,2,7),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 66, 39, 65, 5, 64, 13],⟨areaIndex (0,1,7),true,(52087/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(52087/500000)⟩, ⟨areaIndex (1,2,7),true,(101837/1000000)⟩, ⟨areaIndex (4,5,8),true,(14571/125000)⟩,
   ⟨areaIndex (3,5,8),true,(11539/100000)⟩, ⟨areaIndex (4,5,7),true,(61357/500000)⟩, ⟨areaIndex (3,5,7),true,(57229/500000)⟩,
   ⟨areaIndex (2,3,7),true,(11069/100000)⟩, ⟨areaIndex (0,2,7),true,(93429/500000)⟩, ⟨areaIndex (1,2,5),true,(105093/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(50369/500000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (4,5,7),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[40, 57, 27, 63, 39, 58, 20],⟨areaIndex (2,7,8),true,(111331/1000000)⟩⟩, .regular ⟨.polynomial 13,[46, 57, 38, 8, 43, 61, 15],⟨areaIndex (0,4,7),true,(60619/500000)⟩⟩,
   .regular ⟨.polynomial 14,[56, 57, 44, 66, 10, 59, 17],⟨areaIndex (0,2,8),true,(113731/1000000)⟩⟩, .regular ⟨.polynomial 15,[55, 58, 40, 67, 54, 60, 18],⟨areaIndex (0,3,8),true,(22491/200000)⟩⟩,
   .regular ⟨.polynomial 16,[65, 45, 60, 49, 64, 46, 26],⟨areaIndex (3,5,7),true,(70061/500000)⟩⟩, .regular ⟨.polynomial 17,[68, 31, 62, 43, 2, 34, 15],⟨areaIndex (0,7,9),true,(25523/250000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 66, 56],⟨areaIndex (0,1,3),true,(145087/500000)⟩⟩, .regular ⟨.polynomial 19,[67, 1, 39],⟨areaIndex (0,3,9),true,(72023/250000)⟩⟩,
   .regular ⟨.polynomial 20,[65, 63, 10],⟨areaIndex (0,4,5),true,(37821/125000)⟩⟩, .regular ⟨.polynomial 21,[10, 57, 50],⟨areaIndex (1,2,4),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 9, 43],⟨areaIndex (2,3,8),true,(315021/1000000)⟩⟩, .regular ⟨.polynomial 23,[50, 10, 38],⟨areaIndex (2,5,7),true,(297331/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(297331/1000000)⟩, ⟨areaIndex (2,3,8),true,(315021/1000000)⟩, ⟨areaIndex (1,2,4),true,(287837/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(37821/125000)⟩, ⟨areaIndex (0,3,9),true,(72023/250000)⟩, ⟨areaIndex (0,1,3),true,(145087/500000)⟩,
   ⟨areaIndex (0,7,9),true,(25523/250000)⟩, ⟨areaIndex (3,5,7),true,(70061/500000)⟩, ⟨areaIndex (0,3,8),true,(22491/200000)⟩,
   ⟨areaIndex (0,2,8),true,(113731/1000000)⟩, ⟨areaIndex (0,4,7),true,(60619/500000)⟩, ⟨areaIndex (2,7,8),true,(111331/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[54],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 25,[47],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (0,2,5),true,(37821/125000)⟩⟩, .regular ⟨.polynomial 27,[52],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[41, 66, 76, 16, 81, 32],⟨areaIndex (1,5,7),false,(29851/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[40, 23, 77, 24, 8, 59, 54],⟨areaIndex (4,5,7),true,(36711/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[40, 59, 16, 25, 10, 61, 52],⟨areaIndex (3,7,9),true,(5679/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[40, 0, 13, 79, 76, 54, 47],⟨areaIndex (4,7,8),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[40, 22, 75, 77, 87, 10, 28],⟨areaIndex (1,2,8),true,(58901/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[41, 23, 76, 78, 21, 69, 68],⟨areaIndex (1,7,8),true,(29243/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[42, 24, 77, 79, 82, 58, 17],⟨areaIndex (3,7,8),true,(12331/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[40, 59, 71, 73, 87, 19, 80],⟨areaIndex (0,7,8),true,(95637/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(95637/1000000)⟩, ⟨areaIndex (3,7,8),true,(12331/125000)⟩, ⟨areaIndex (1,7,8),true,(29243/250000)⟩,
   ⟨areaIndex (1,2,8),true,(58901/500000)⟩, ⟨areaIndex (4,7,8),true,(4599/40000)⟩, ⟨areaIndex (3,7,9),true,(5679/50000)⟩,
   ⟨areaIndex (4,5,7),true,(36711/200000)⟩, ⟨areaIndex (1,5,7),false,(29851/40000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(37821/125000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[7, 51, 2, 70, 76, 61, 60],⟨areaIndex (3,4,8),true,(116179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[9, 20, 13, 31, 92, 18, 90],⟨areaIndex (0,1,7),true,(157637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[10, 29, 65, 15, 93, 19, 91],⟨areaIndex (0,1,8),true,(113217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[11, 30, 66, 16, 72, 40],⟨areaIndex (2,4,8),false,(333443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[12, 31, 67, 17, 15, 62, 14],⟨areaIndex (4,8,9),false,(635681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[42, 11, 17, 70, 92, 14],⟨areaIndex (0,2,7),true,(13733/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[43, 12, 18, 71, 43],⟨areaIndex (2,5,7),false,(302511/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[3, 11, 30, 72, 74, 65, 62],⟨areaIndex (3,7,9),true,(59469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 59, 31, 71, 76, 27],⟨areaIndex (3,5,8),true,(25643/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[2, 60, 32, 72, 75, 15],⟨areaIndex (4,5,8),true,(134891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[5, 60, 63, 14, 24, 13, 87],⟨areaIndex (1,2,7),true,(125133/1000000)⟩⟩, .regular ⟨.polynomial 28,[12, 62],⟨areaIndex (1,3,5),true,(349249/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(349249/500000)⟩, ⟨areaIndex (1,2,7),true,(125133/1000000)⟩, ⟨areaIndex (4,5,8),true,(134891/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(25643/200000)⟩, ⟨areaIndex (3,7,9),true,(59469/500000)⟩, ⟨areaIndex (2,5,7),false,(302511/500000)⟩,
   ⟨areaIndex (0,2,7),true,(13733/62500)⟩, ⟨areaIndex (4,8,9),false,(635681/1000000)⟩, ⟨areaIndex (2,4,8),false,(333443/500000)⟩,
   ⟨areaIndex (0,1,8),true,(113217/1000000)⟩, ⟨areaIndex (0,1,7),true,(157637/1000000)⟩, ⟨areaIndex (3,4,8),true,(116179/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[13, 63],⟨areaIndex (2,3,5),true,(349249/500000)⟩⟩, .regular ⟨.polynomial 30,[17, 64],⟨areaIndex (2,4,5),true,(28593/40000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 98, 88],⟨areaIndex (0,1,3),true,(343637/1000000)⟩⟩, .regular ⟨.polynomial 32,[96, 94, 5],⟨areaIndex (0,4,5),true,(320891/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[95, 16, 67],⟨areaIndex (0,5,7),true,(281637/1000000)⟩⟩, .regular ⟨.polynomial 34,[6, 89, 82],⟨areaIndex (1,2,4),true,(311133/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[83, 41, 22],⟨areaIndex (2,4,8),true,(159653/500000)⟩⟩, .regular ⟨.polynomial 36,[20, 11, 69],⟨areaIndex (3,8,9),true,(155293/500000)⟩⟩,
   .regular ⟨.polynomial 3,[111, 6, 29, 2, 66],⟨areaIndex (1,2,5),true,(182193/1000000)⟩⟩, .regular ⟨.polynomial 37,[108, 84, 30, 2, 58],⟨areaIndex (0,2,8),true,(168333/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[91, 34, 9, 87, 59],⟨areaIndex (2,3,7),true,(113627/1000000)⟩⟩, .regular ⟨.polynomial 38,[2, 14, 11, 86, 31],⟨areaIndex (1,5,8),true,(3043/31250)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(3043/31250)⟩, ⟨areaIndex (2,3,7),true,(113627/1000000)⟩, ⟨areaIndex (0,2,8),true,(168333/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(182193/1000000)⟩, ⟨areaIndex (3,8,9),true,(155293/500000)⟩, ⟨areaIndex (2,4,8),true,(159653/500000)⟩,
   ⟨areaIndex (1,2,4),true,(311133/1000000)⟩, ⟨areaIndex (0,5,7),true,(281637/1000000)⟩, ⟨areaIndex (0,4,5),true,(320891/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(343637/1000000)⟩, ⟨areaIndex (2,4,5),true,(28593/40000)⟩, ⟨areaIndex (2,3,5),true,(349249/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 8,[11, 75, 87, 43, 17],⟨areaIndex (3,5,8),true,(128907/1000000)⟩⟩, .regular ⟨.polynomial 9,[11, 76, 88, 31, 18],⟨areaIndex (4,5,8),true,(138093/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[38, 107, 77, 113, 89, 48, 70],⟨areaIndex (2,7,8),true,(116913/1000000)⟩⟩, .regular ⟨.polynomial 39,[12, 39, 101, 36, 111, 6, 35],⟨areaIndex (0,1,7),true,(32471/200000)⟩⟩,
   .regular ⟨.polynomial 40,[114, 40, 88, 37, 112, 14, 36],⟨areaIndex (0,4,7),true,(5833/40000)⟩⟩, .regular ⟨.polynomial 41,[115, 92, 28, 38, 110, 16, 66],⟨areaIndex (0,3,8),true,(126917/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[16, 114, 14, 7, 39, 90, 76],⟨areaIndex (3,5,7),true,(148687/1000000)⟩⟩, .regular ⟨.polynomial 18,[3, 115, 105],⟨areaIndex (0,1,3),true,(69671/200000)⟩⟩,
   .regular ⟨.polynomial 20,[113, 111, 6],⟨areaIndex (0,4,5),true,(324093/1000000)⟩⟩, .regular ⟨.polynomial 43,[9, 35, 84],⟨areaIndex (1,5,7),true,(76837/250000)⟩⟩,
   .regular ⟨.polynomial 44,[42, 97, 9],⟨areaIndex (2,3,8),false,(685093/1000000)⟩⟩, .regular ⟨.polynomial 22,[12, 8, 36],⟨areaIndex (2,3,8),true,(82297/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(82297/250000)⟩, ⟨areaIndex (2,3,8),false,(685093/1000000)⟩, ⟨areaIndex (1,5,7),true,(76837/250000)⟩,
   ⟨areaIndex (0,4,5),true,(324093/1000000)⟩, ⟨areaIndex (0,1,3),true,(69671/200000)⟩, ⟨areaIndex (3,5,7),true,(148687/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(126917/1000000)⟩, ⟨areaIndex (0,4,7),true,(5833/40000)⟩, ⟨areaIndex (0,1,7),true,(32471/200000)⟩,
   ⟨areaIndex (2,7,8),true,(116913/1000000)⟩, ⟨areaIndex (4,5,8),true,(138093/1000000)⟩, ⟨areaIndex (3,5,8),true,(128907/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[73, 99, 10],⟨areaIndex (2,4,8),false,(162621/250000)⟩⟩, .regular ⟨.polynomial 46,[102, 10, 41],⟨areaIndex (2,4,8),true,(40611/125000)⟩⟩,
   .regular ⟨.polynomial 23,[101, 11, 89],⟨areaIndex (2,5,7),true,(302913/1000000)⟩⟩, .regular ⟨.polynomial 24,[25],⟨areaIndex (2,4,9),false,(11407/40000)⟩⟩,
   .regular ⟨.polynomial 26,[7],⟨areaIndex (0,2,5),true,(324093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[88, 18, 125, 35, 122, 3, 40],⟨areaIndex (4,7,8),true,(123523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[86, 16, 121, 123, 133, 24, 21],⟨areaIndex (1,2,8),true,(25967/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[87, 17, 122, 124, 15, 115, 9],⟨areaIndex (1,7,8),true,(26207/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[88, 18, 123, 125, 128, 104, 13],⟨areaIndex (3,7,8),true,(49837/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[87, 110, 117, 34, 42, 23, 126],⟨areaIndex (0,7,8),true,(26113/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[54, 15, 7, 23, 137, 14, 135],⟨areaIndex (0,1,7),true,(178281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[55, 22, 110, 11, 138, 15, 136],⟨areaIndex (0,1,8),true,(119183/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(119183/1000000)⟩, ⟨areaIndex (0,1,7),true,(178281/1000000)⟩, ⟨areaIndex (0,7,8),true,(26113/250000)⟩,
   ⟨areaIndex (3,7,8),true,(49837/500000)⟩, ⟨areaIndex (1,7,8),true,(26207/200000)⟩, ⟨areaIndex (1,2,8),true,(25967/200000)⟩,
   ⟨areaIndex (4,7,8),true,(123523/1000000)⟩, ⟨areaIndex (0,2,5),true,(324093/1000000)⟩, ⟨areaIndex (2,4,9),false,(11407/40000)⟩,
   ⟨areaIndex (2,5,7),true,(302913/1000000)⟩, ⟨areaIndex (2,4,8),true,(40611/125000)⟩, ⟨areaIndex (2,4,8),false,(162621/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[13, 3, 21, 25, 34, 109, 22],⟨areaIndex (4,5,7),true,(47737/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[86, 0, 10, 114, 136, 8],⟨areaIndex (0,2,7),true,(9021/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[87, 1, 11, 115, 87],⟨areaIndex (2,5,7),false,(597629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, false⟩,[88, 25, 114, 13, 11, 61],⟨areaIndex (4,8,9),false,(625471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[15, 10, 25, 117, 119, 110, 32],⟨areaIndex (3,7,9),true,(31027/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[2, 104, 26, 116, 12, 36],⟨areaIndex (0,5,8),true,(4713/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 105, 27, 117, 41, 23],⟨areaIndex (3,5,8),true,(65917/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[4, 106, 28, 118, 41, 6],⟨areaIndex (4,5,8),true,(140951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[4, 106, 109, 14, 38, 13, 133],⟨areaIndex (1,2,7),true,(13091/100000)⟩⟩, .regular ⟨.polynomial 28,[12, 108],⟨areaIndex (1,3,5),true,(174881/250000)⟩⟩,
   .regular ⟨.polynomial 29,[13, 109],⟨areaIndex (2,3,5),true,(174881/250000)⟩⟩, .regular ⟨.polynomial 30,[17, 110],⟨areaIndex (2,4,5),true,(723373/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(723373/1000000)⟩, ⟨areaIndex (2,3,5),true,(174881/250000)⟩, ⟨areaIndex (1,3,5),true,(174881/250000)⟩,
   ⟨areaIndex (1,2,7),true,(13091/100000)⟩, ⟨areaIndex (4,5,8),true,(140951/1000000)⟩, ⟨areaIndex (3,5,8),true,(65917/500000)⟩,
   ⟨areaIndex (0,5,8),true,(4713/50000)⟩, ⟨areaIndex (3,7,9),true,(31027/250000)⟩, ⟨areaIndex (4,8,9),false,(625471/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(597629/1000000)⟩, ⟨areaIndex (0,2,7),true,(9021/40000)⟩, ⟨areaIndex (4,5,7),true,(47737/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 31,[13, 144, 134],⟨areaIndex (0,1,3),true,(364281/1000000)⟩⟩, .regular ⟨.polynomial 47,[31, 7, 6],⟨areaIndex (0,3,5),true,(353011/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[143, 8, 6],⟨areaIndex (0,4,5),true,(328211/1000000)⟩⟩, .regular ⟨.polynomial 33,[9, 17, 114],⟨areaIndex (0,5,7),true,(4558/15625)⟩⟩,
   .regular ⟨.polynomial 34,[7, 136, 129],⟨areaIndex (1,2,4),true,(31691/100000)⟩⟩, .regular ⟨.polynomial 35,[130, 38, 23],⟨areaIndex (2,4,8),true,(83359/250000)⟩⟩,
   .regular ⟨.polynomial 36,[21, 13, 116],⟨areaIndex (3,8,9),true,(158391/500000)⟩⟩, .regular ⟨.polynomial 3,[158, 7, 26, 2, 113],⟨areaIndex (1,2,5),true,(38563/200000)⟩⟩,
   .regular ⟨.polynomial 37,[155, 131, 27, 2, 105],⟨areaIndex (0,2,8),true,(45331/250000)⟩⟩, .regular ⟨.polynomial 5,[138, 30, 10, 134, 106],⟨areaIndex (2,3,7),true,(22897/200000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 131, 8, 146, 110],⟨areaIndex (0,3,4),true,(66841/500000)⟩⟩, .regular ⟨.polynomial 49,[30, 122, 7, 134, 20],⟨areaIndex (0,5,8),true,(23957/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(23957/250000)⟩, ⟨areaIndex (0,3,4),true,(66841/500000)⟩, ⟨areaIndex (2,3,7),true,(22897/200000)⟩,
   ⟨areaIndex (0,2,8),true,(45331/250000)⟩, ⟨areaIndex (1,2,5),true,(38563/200000)⟩, ⟨areaIndex (3,8,9),true,(158391/500000)⟩,
   ⟨areaIndex (2,4,8),true,(83359/250000)⟩, ⟨areaIndex (1,2,4),true,(31691/100000)⟩, ⟨areaIndex (0,5,7),true,(4558/15625)⟩,
   ⟨areaIndex (0,4,5),true,(328211/1000000)⟩, ⟨areaIndex (0,3,5),true,(353011/1000000)⟩, ⟨areaIndex (0,1,3),true,(364281/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 38,[4, 17, 14, 135, 80],⟨areaIndex (1,5,8),true,(12469/125000)⟩⟩, .regular ⟨.polynomial 8,[14, 124, 136, 42, 22],⟨areaIndex (3,5,8),true,(65997/500000)⟩⟩,
   .regular ⟨.polynomial 9,[14, 125, 137, 25, 23],⟨areaIndex (4,5,8),true,(71141/500000)⟩⟩, .regular ⟨.polynomial 12,[36, 156, 126, 162, 138, 46, 119],⟨areaIndex (2,7,8),true,(120529/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 37, 136, 35, 160, 16, 84],⟨areaIndex (0,4,7),true,(9503/62500)⟩⟩, .regular ⟨.polynomial 41,[6, 140, 76, 36, 158, 18, 114],⟨areaIndex (0,3,8),true,(130607/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 162, 15, 8, 37, 138, 124],⟨areaIndex (3,5,7),true,(76561/500000)⟩⟩, .regular ⟨.polynomial 20,[160, 7, 4],⟨areaIndex (0,4,5),true,(33111/100000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 34, 131],⟨areaIndex (0,5,7),true,(1833/6250)⟩⟩, .regular ⟨.polynomial 51,[121, 155, 2],⟨areaIndex (1,5,7),false,(744049/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 38, 133],⟨areaIndex (1,5,7),true,(323787/1000000)⟩⟩, .regular ⟨.polynomial 44,[91, 146, 9],⟨areaIndex (2,3,8),false,(341003/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(341003/500000)⟩, ⟨areaIndex (1,5,7),true,(323787/1000000)⟩, ⟨areaIndex (1,5,7),false,(744049/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(1833/6250)⟩, ⟨areaIndex (0,4,5),true,(33111/100000)⟩, ⟨areaIndex (3,5,7),true,(76561/500000)⟩,
   ⟨areaIndex (0,3,8),true,(130607/1000000)⟩, ⟨areaIndex (0,4,7),true,(9503/62500)⟩, ⟨areaIndex (2,7,8),true,(120529/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(71141/500000)⟩, ⟨areaIndex (3,5,8),true,(65997/500000)⟩, ⟨areaIndex (1,5,8),true,(12469/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 22,[14, 8, 39],⟨areaIndex (2,3,8),true,(10459/31250)⟩⟩, .regular ⟨.polynomial 45,[122, 148, 10],⟨areaIndex (2,4,8),false,(129259/200000)⟩⟩,
   .regular ⟨.polynomial 46,[151, 10, 44],⟨areaIndex (2,4,8),true,(84263/250000)⟩⟩, .regular ⟨.polynomial 23,[150, 11, 138],⟨areaIndex (2,5,7),true,(306529/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[28],⟨areaIndex (2,4,9),false,(276627/1000000)⟩⟩, .regular ⟨.polynomial 26,[9],⟨areaIndex (0,2,5),true,(33111/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[137, 20, 174, 40, 171, 3, 89],⟨areaIndex (4,7,8),true,(31243/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[135, 16, 19, 172, 182, 26, 23],⟨areaIndex (1,2,8),true,(132617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[136, 17, 20, 173, 45, 164, 9],⟨areaIndex (1,7,8),true,(1363/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[137, 18, 21, 174, 177, 153, 14],⟨areaIndex (3,7,8),true,(50103/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[136, 159, 166, 37, 46, 25, 175],⟨areaIndex (0,7,8),true,(4269/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[13, 146, 2, 22, 171, 156, 155],⟨areaIndex (3,4,8),true,(14531/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(14531/125000)⟩, ⟨areaIndex (0,7,8),true,(4269/40000)⟩, ⟨areaIndex (3,7,8),true,(50103/500000)⟩,
   ⟨areaIndex (1,7,8),true,(1363/10000)⟩, ⟨areaIndex (1,2,8),true,(132617/1000000)⟩, ⟨areaIndex (4,7,8),true,(31243/250000)⟩,
   ⟨areaIndex (0,2,5),true,(33111/100000)⟩, ⟨areaIndex (2,4,9),false,(276627/1000000)⟩, ⟨areaIndex (2,5,7),true,(306529/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(84263/250000)⟩, ⟨areaIndex (2,4,8),false,(129259/200000)⟩, ⟨areaIndex (2,3,8),true,(10459/31250)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[104, 17, 8, 26, 187, 35, 185],⟨areaIndex (0,1,7),true,(184681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[105, 23, 160, 12, 188, 36, 186],⟨areaIndex (0,1,8),true,(7551/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[14, 4, 22, 28, 38, 159, 23],⟨areaIndex (4,5,7),true,(48473/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[136, 0, 11, 164, 186, 9],⟨areaIndex (0,2,7),true,(228549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[137, 1, 12, 165, 137],⟨areaIndex (2,5,7),false,(118937/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, false⟩,[138, 26, 164, 14, 12, 111],⟨areaIndex (4,8,9),false,(621707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[16, 11, 26, 167, 169, 160, 35],⟨areaIndex (3,7,9),true,(125201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[2, 154, 27, 166, 13, 22],⟨areaIndex (0,5,8),true,(19529/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 155, 28, 167, 45, 25],⟨areaIndex (3,5,8),true,(133341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[4, 156, 29, 168, 45, 6],⟨areaIndex (4,5,8),true,(71723/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[4, 156, 159, 15, 41, 14, 183],⟨areaIndex (1,2,7),true,(6621/50000)⟩⟩, .regular ⟨.polynomial 28,[13, 158],⟨areaIndex (1,3,5),true,(87507/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(87507/125000)⟩, ⟨areaIndex (1,2,7),true,(6621/50000)⟩, ⟨areaIndex (4,5,8),true,(71723/500000)⟩,
   ⟨areaIndex (3,5,8),true,(133341/1000000)⟩, ⟨areaIndex (0,5,8),true,(19529/200000)⟩, ⟨areaIndex (3,7,9),true,(125201/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(621707/1000000)⟩, ⟨areaIndex (2,5,7),false,(118937/200000)⟩, ⟨areaIndex (0,2,7),true,(228549/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(48473/250000)⟩, ⟨areaIndex (0,1,8),true,(7551/62500)⟩, ⟨areaIndex (0,1,7),true,(184681/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 29,[14, 159],⟨areaIndex (2,3,5),true,(87507/125000)⟩⟩, .regular ⟨.polynomial 30,[18, 160],⟨areaIndex (2,4,5),true,(362411/500000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 194, 184],⟨areaIndex (0,1,3),true,(370681/1000000)⟩⟩, .regular ⟨.polynomial 47,[33, 7, 6],⟨areaIndex (0,3,5),true,(361593/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[193, 8, 6],⟨areaIndex (0,4,5),true,(334091/1000000)⟩⟩, .regular ⟨.polynomial 33,[9, 18, 164],⟨areaIndex (0,5,7),true,(29737/100000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 186, 179],⟨areaIndex (1,2,4),true,(15921/50000)⟩⟩, .regular ⟨.polynomial 35,[180, 39, 24],⟨areaIndex (2,4,8),true,(338501/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[22, 13, 166],⟨areaIndex (3,8,9),true,(318407/1000000)⟩⟩, .regular ⟨.polynomial 3,[208, 7, 27, 2, 163],⟨areaIndex (1,2,5),true,(98029/500000)⟩⟩,
   .regular ⟨.polynomial 37,[205, 181, 28, 2, 155],⟨areaIndex (0,2,8),true,(4647/25000)⟩⟩, .regular ⟨.polynomial 5,[188, 31, 10, 184, 156],⟨areaIndex (2,3,7),true,(115027/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(115027/1000000)⟩, ⟨areaIndex (0,2,8),true,(4647/25000)⟩, ⟨areaIndex (1,2,5),true,(98029/500000)⟩,
   ⟨areaIndex (3,8,9),true,(318407/1000000)⟩, ⟨areaIndex (2,4,8),true,(338501/1000000)⟩, ⟨areaIndex (1,2,4),true,(15921/50000)⟩,
   ⟨areaIndex (0,5,7),true,(29737/100000)⟩, ⟨areaIndex (0,4,5),true,(334091/1000000)⟩, ⟨areaIndex (0,3,5),true,(361593/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(370681/1000000)⟩, ⟨areaIndex (2,4,5),true,(362411/500000)⟩, ⟨areaIndex (2,3,5),true,(87507/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 48,[9, 181, 8, 196, 160],⟨areaIndex (0,3,4),true,(136701/1000000)⟩⟩, .regular ⟨.polynomial 49,[31, 172, 7, 184, 20],⟨areaIndex (0,5,8),true,(19657/200000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 17, 14, 185, 130],⟨areaIndex (1,5,8),true,(100603/1000000)⟩⟩, .regular ⟨.polynomial 8,[14, 174, 186, 44, 22],⟨areaIndex (3,5,8),true,(8339/62500)⟩⟩,
   .regular ⟨.polynomial 9,[14, 175, 187, 25, 23],⟨areaIndex (4,5,8),true,(143673/1000000)⟩⟩, .regular ⟨.polynomial 12,[37, 206, 176, 212, 188, 48, 169],⟨areaIndex (2,7,8),true,(30427/250000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 38, 186, 36, 210, 16, 134],⟨areaIndex (0,4,7),true,(15447/100000)⟩⟩, .regular ⟨.polynomial 41,[6, 190, 31, 37, 208, 18, 164],⟨areaIndex (0,3,8),true,(131933/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 212, 15, 8, 38, 188, 174],⟨areaIndex (3,5,7),true,(19373/125000)⟩⟩, .regular ⟨.polynomial 20,[210, 7, 4],⟨areaIndex (0,4,5),true,(167479/500000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 35, 181],⟨areaIndex (0,5,7),true,(29801/100000)⟩⟩, .regular ⟨.polynomial 51,[171, 205, 2],⟨areaIndex (1,5,7),false,(742187/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(742187/1000000)⟩, ⟨areaIndex (0,5,7),true,(29801/100000)⟩, ⟨areaIndex (0,4,5),true,(167479/500000)⟩,
   ⟨areaIndex (3,5,7),true,(19373/125000)⟩, ⟨areaIndex (0,3,8),true,(131933/1000000)⟩, ⟨areaIndex (0,4,7),true,(15447/100000)⟩,
   ⟨areaIndex (2,7,8),true,(30427/250000)⟩, ⟨areaIndex (4,5,8),true,(143673/1000000)⟩, ⟨areaIndex (3,5,8),true,(8339/62500)⟩,
   ⟨areaIndex (1,5,8),true,(100603/1000000)⟩, ⟨areaIndex (0,5,8),true,(19657/200000)⟩, ⟨areaIndex (0,3,4),true,(136701/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 43,[9, 39, 183],⟨areaIndex (1,5,7),true,(329903/1000000)⟩⟩, .regular ⟨.polynomial 44,[141, 196, 9],⟨areaIndex (2,3,8),false,(10634/15625)⟩⟩,
   .regular ⟨.polynomial 22,[14, 8, 40],⟨areaIndex (2,3,8),true,(336941/1000000)⟩⟩, .regular ⟨.polynomial 45,[172, 198, 10],⟨areaIndex (2,4,8),false,(80613/125000)⟩⟩,
   .regular ⟨.polynomial 46,[201, 10, 45],⟨areaIndex (2,4,8),true,(2123/6250)⟩⟩, .regular ⟨.polynomial 23,[200, 11, 188],⟨areaIndex (2,5,7),true,(76927/250000)⟩⟩,
   .regular ⟨.polynomial 24,[28],⟨areaIndex (2,4,9),false,(137589/500000)⟩⟩, .regular ⟨.polynomial 26,[9],⟨areaIndex (0,2,5),true,(167479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[187, 20, 224, 40, 221, 3, 44],⟨areaIndex (4,7,8),true,(2507/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[185, 16, 19, 222, 232, 26, 23],⟨areaIndex (1,2,8),true,(66953/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[186, 17, 20, 223, 45, 214, 9],⟨areaIndex (1,7,8),true,(138371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[187, 18, 21, 224, 227, 203, 14],⟨areaIndex (3,7,8),true,(100429/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(100429/1000000)⟩, ⟨areaIndex (1,7,8),true,(138371/1000000)⟩, ⟨areaIndex (1,2,8),true,(66953/500000)⟩,
   ⟨areaIndex (4,7,8),true,(2507/20000)⟩, ⟨areaIndex (0,2,5),true,(167479/500000)⟩, ⟨areaIndex (2,4,9),false,(137589/500000)⟩,
   ⟨areaIndex (2,5,7),true,(76927/250000)⟩, ⟨areaIndex (2,4,8),true,(2123/6250)⟩, ⟨areaIndex (2,4,8),false,(80613/125000)⟩,
   ⟨areaIndex (2,3,8),true,(336941/1000000)⟩, ⟨areaIndex (2,3,8),false,(10634/15625)⟩, ⟨areaIndex (1,5,7),true,(329903/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[186, 209, 216, 37, 46, 25, 225],⟨areaIndex (0,7,8),true,(107467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[13, 196, 2, 22, 221, 206, 205],⟨areaIndex (3,4,8),true,(58153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[154, 17, 8, 26, 237, 35, 235],⟨areaIndex (0,1,7),true,(37441/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[155, 23, 210, 12, 238, 36, 236],⟨areaIndex (0,1,8),true,(1898/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[14, 4, 22, 28, 38, 209, 23],⟨areaIndex (4,5,7),true,(194799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[186, 0, 11, 214, 236, 9],⟨areaIndex (0,2,7),true,(2297/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[187, 1, 12, 215, 187],⟨areaIndex (2,5,7),false,(296889/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, false⟩,[188, 26, 214, 14, 12, 161],⟨areaIndex (4,8,9),false,(124133/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[16, 11, 26, 217, 219, 210, 35],⟨areaIndex (3,7,9),true,(25101/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[2, 204, 27, 216, 13, 22],⟨areaIndex (0,5,8),true,(49569/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 205, 28, 217, 45, 25],⟨areaIndex (3,5,8),true,(133919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[4, 206, 29, 218, 45, 6],⟨areaIndex (4,5,8),true,(72017/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(72017/500000)⟩, ⟨areaIndex (3,5,8),true,(133919/1000000)⟩, ⟨areaIndex (0,5,8),true,(49569/500000)⟩,
   ⟨areaIndex (3,7,9),true,(25101/200000)⟩, ⟨areaIndex (4,8,9),false,(124133/200000)⟩, ⟨areaIndex (2,5,7),false,(296889/500000)⟩,
   ⟨areaIndex (0,2,7),true,(2297/10000)⟩, ⟨areaIndex (4,5,7),true,(194799/1000000)⟩, ⟨areaIndex (0,1,8),true,(1898/15625)⟩,
   ⟨areaIndex (0,1,7),true,(37441/200000)⟩, ⟨areaIndex (3,4,8),true,(58153/500000)⟩, ⟨areaIndex (0,7,8),true,(107467/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[4, 206, 209, 15, 41, 14, 233],⟨areaIndex (1,2,7),true,(66453/500000)⟩⟩, .regular ⟨.polynomial 28,[13, 208],⟨areaIndex (1,3,5),true,(700279/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[14, 209],⟨areaIndex (2,3,5),true,(700279/1000000)⟩⟩, .regular ⟨.polynomial 30,[18, 210],⟨areaIndex (2,4,5),true,(1813/2500)⟩⟩,
   .regular ⟨.polynomial 31,[13, 244, 234],⟨areaIndex (0,1,3),true,(74641/200000)⟩⟩, .regular ⟨.polynomial 47,[33, 7, 6],⟨areaIndex (0,3,5),true,(36499/100000)⟩⟩,
   .regular ⟨.polynomial 32,[243, 8, 6],⟨areaIndex (0,4,5),true,(84043/250000)⟩⟩, .regular ⟨.polynomial 33,[9, 18, 214],⟨areaIndex (0,5,7),true,(59921/200000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 236, 229],⟨areaIndex (1,2,4),true,(159453/500000)⟩⟩, .regular ⟨.polynomial 35,[230, 39, 24],⟨areaIndex (2,4,8),true,(170029/500000)⟩⟩,
   .regular ⟨.polynomial 36,[22, 13, 216],⟨areaIndex (3,8,9),true,(159467/500000)⟩⟩, .regular ⟨.polynomial 3,[258, 7, 27, 2, 213],⟨areaIndex (1,2,5),true,(24709/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(24709/125000)⟩, ⟨areaIndex (3,8,9),true,(159467/500000)⟩, ⟨areaIndex (2,4,8),true,(170029/500000)⟩,
   ⟨areaIndex (1,2,4),true,(159453/500000)⟩, ⟨areaIndex (0,5,7),true,(59921/200000)⟩, ⟨areaIndex (0,4,5),true,(84043/250000)⟩,
   ⟨areaIndex (0,3,5),true,(36499/100000)⟩, ⟨areaIndex (0,1,3),true,(74641/200000)⟩, ⟨areaIndex (2,4,5),true,(1813/2500)⟩,
   ⟨areaIndex (2,3,5),true,(700279/1000000)⟩, ⟨areaIndex (1,3,5),true,(700279/1000000)⟩, ⟨areaIndex (1,2,7),true,(66453/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 37,[255, 231, 28, 2, 205],⟨areaIndex (0,2,8),true,(187949/1000000)⟩⟩, .regular ⟨.polynomial 5,[238, 31, 10, 234, 206],⟨areaIndex (2,3,7),true,(115209/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 231, 8, 246, 210],⟨areaIndex (0,3,4),true,(27579/200000)⟩⟩, .regular ⟨.polynomial 49,[31, 222, 7, 234, 20],⟨areaIndex (0,5,8),true,(99387/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 17, 14, 235, 180],⟨areaIndex (1,5,8),true,(10099/100000)⟩⟩, .regular ⟨.polynomial 8,[14, 224, 236, 44, 22],⟨areaIndex (3,5,8),true,(66977/500000)⟩⟩,
   .regular ⟨.polynomial 9,[14, 225, 237, 25, 23],⟨areaIndex (4,5,8),true,(72047/500000)⟩⟩, .regular ⟨.polynomial 12,[37, 256, 226, 262, 238, 48, 219],⟨areaIndex (2,7,8),true,(6107/50000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 38, 236, 36, 260, 16, 184],⟨areaIndex (0,4,7),true,(77743/500000)⟩⟩, .regular ⟨.polynomial 41,[6, 240, 31, 37, 258, 18, 214],⟨areaIndex (0,3,8),true,(33153/250000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 262, 15, 8, 38, 238, 224],⟨areaIndex (3,5,7),true,(155771/1000000)⟩⟩, .regular ⟨.polynomial 20,[260, 7, 4],⟨areaIndex (0,4,5),true,(336481/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(336481/1000000)⟩, ⟨areaIndex (3,5,7),true,(155771/1000000)⟩, ⟨areaIndex (0,3,8),true,(33153/250000)⟩,
   ⟨areaIndex (0,4,7),true,(77743/500000)⟩, ⟨areaIndex (2,7,8),true,(6107/50000)⟩, ⟨areaIndex (4,5,8),true,(72047/500000)⟩,
   ⟨areaIndex (3,5,8),true,(66977/500000)⟩, ⟨areaIndex (1,5,8),true,(10099/100000)⟩, ⟨areaIndex (0,5,8),true,(99387/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(27579/200000)⟩, ⟨areaIndex (2,3,7),true,(115209/1000000)⟩, ⟨areaIndex (0,2,8),true,(187949/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 50,[8, 35, 231],⟨areaIndex (0,5,7),true,(149927/500000)⟩⟩, .regular ⟨.polynomial 51,[221, 255, 2],⟨areaIndex (1,5,7),false,(3707/5000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 39, 233],⟨areaIndex (1,5,7),true,(332361/1000000)⟩⟩, .regular ⟨.polynomial 44,[191, 246, 9],⟨areaIndex (2,3,8),false,(340023/500000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 8, 40],⟨areaIndex (2,3,8),true,(168889/500000)⟩⟩, .regular ⟨.polynomial 45,[222, 248, 10],⟨areaIndex (2,4,8),false,(644483/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[251, 10, 45],⟨areaIndex (2,4,8),true,(34049/100000)⟩⟩, .regular ⟨.polynomial 23,[250, 11, 238],⟨areaIndex (2,5,7),true,(15407/50000)⟩⟩,
   .regular ⟨.polynomial 24,[28],⟨areaIndex (2,4,9),false,(687/2500)⟩⟩, .regular ⟨.polynomial 26,[9],⟨areaIndex (0,2,5),true,(336481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[237, 20, 274, 40, 271, 3, 44],⟨areaIndex (4,7,8),true,(62741/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[235, 16, 19, 272, 282, 26, 23],⟨areaIndex (1,2,8),true,(67241/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(67241/500000)⟩, ⟨areaIndex (4,7,8),true,(62741/500000)⟩, ⟨areaIndex (0,2,5),true,(336481/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(687/2500)⟩, ⟨areaIndex (2,5,7),true,(15407/50000)⟩, ⟨areaIndex (2,4,8),true,(34049/100000)⟩,
   ⟨areaIndex (2,4,8),false,(644483/1000000)⟩, ⟨areaIndex (2,3,8),true,(168889/500000)⟩, ⟨areaIndex (2,3,8),false,(340023/500000)⟩,
   ⟨areaIndex (1,5,7),true,(332361/1000000)⟩, ⟨areaIndex (1,5,7),false,(3707/5000)⟩, ⟨areaIndex (0,5,7),true,(149927/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[236, 17, 20, 273, 45, 264, 9],⟨areaIndex (1,7,8),true,(8699/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[237, 18, 21, 274, 277, 253, 14],⟨areaIndex (3,7,8),true,(100523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[236, 259, 266, 37, 46, 25, 275],⟨areaIndex (0,7,8),true,(107793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[13, 246, 2, 22, 271, 256, 255],⟨areaIndex (3,4,8),true,(116331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[204, 17, 8, 26, 287, 35, 285],⟨areaIndex (0,1,7),true,(37639/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[205, 23, 260, 12, 288, 36, 286],⟨areaIndex (0,1,8),true,(121731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[14, 4, 22, 28, 38, 259, 23],⟨areaIndex (4,5,7),true,(97553/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[236, 0, 11, 264, 286, 9],⟨areaIndex (0,2,7),true,(230133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[237, 1, 12, 265, 237],⟨areaIndex (2,5,7),false,(593471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, false⟩,[238, 26, 264, 14, 12, 211],⟨areaIndex (4,8,9),false,(620359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[16, 11, 26, 267, 269, 260, 35],⟨areaIndex (3,7,9),true,(62801/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[2, 254, 27, 266, 13, 22],⟨areaIndex (0,5,8),true,(99717/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(99717/1000000)⟩, ⟨areaIndex (3,7,9),true,(62801/500000)⟩, ⟨areaIndex (4,8,9),false,(620359/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(593471/1000000)⟩, ⟨areaIndex (0,2,7),true,(230133/1000000)⟩, ⟨areaIndex (4,5,7),true,(97553/500000)⟩,
   ⟨areaIndex (0,1,8),true,(121731/1000000)⟩, ⟨areaIndex (0,1,7),true,(37639/200000)⟩, ⟨areaIndex (3,4,8),true,(116331/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(107793/1000000)⟩, ⟨areaIndex (3,7,8),true,(100523/1000000)⟩, ⟨areaIndex (1,7,8),true,(8699/62500)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 255, 28, 267, 45, 25],⟨areaIndex (3,5,8),true,(134147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[4, 256, 29, 268, 45, 6],⟨areaIndex (4,5,8),true,(18027/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[4, 256, 259, 15, 41, 14, 283],⟨areaIndex (1,2,7),true,(33271/250000)⟩⟩, .regular ⟨.polynomial 28,[13, 258],⟨areaIndex (1,3,5),true,(700373/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[14, 259],⟨areaIndex (2,3,5),true,(700373/1000000)⟩⟩, .regular ⟨.polynomial 30,[18, 260],⟨areaIndex (2,4,5),true,(181333/250000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 294, 284],⟨areaIndex (0,1,3),true,(74839/200000)⟩⟩, .regular ⟨.polynomial 47,[33, 7, 6],⟨areaIndex (0,3,5),true,(91619/250000)⟩⟩,
   .regular ⟨.polynomial 32,[293, 8, 6],⟨areaIndex (0,4,5),true,(336933/1000000)⟩⟩, .regular ⟨.polynomial 33,[9, 18, 264],⟨areaIndex (0,5,7),true,(30051/100000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 286, 279],⟨areaIndex (1,2,4),true,(79771/250000)⟩⟩, .regular ⟨.polynomial 35,[280, 39, 24],⟨areaIndex (2,4,8),true,(170311/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(170311/500000)⟩, ⟨areaIndex (1,2,4),true,(79771/250000)⟩, ⟨areaIndex (0,5,7),true,(30051/100000)⟩,
   ⟨areaIndex (0,4,5),true,(336933/1000000)⟩, ⟨areaIndex (0,3,5),true,(91619/250000)⟩, ⟨areaIndex (0,1,3),true,(74839/200000)⟩,
   ⟨areaIndex (2,4,5),true,(181333/250000)⟩, ⟨areaIndex (2,3,5),true,(700373/1000000)⟩, ⟨areaIndex (1,3,5),true,(700373/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(33271/250000)⟩, ⟨areaIndex (4,5,8),true,(18027/125000)⟩, ⟨areaIndex (3,5,8),true,(134147/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 36,[22, 13, 266],⟨areaIndex (3,8,9),true,(2553/8000)⟩⟩, .regular ⟨.polynomial 3,[308, 7, 27, 2, 263],⟨areaIndex (1,2,5),true,(39661/200000)⟩⟩,
   .regular ⟨.polynomial 37,[305, 281, 28, 2, 255],⟨areaIndex (0,2,8),true,(11797/62500)⟩⟩, .regular ⟨.polynomial 5,[288, 31, 10, 284, 256],⟨areaIndex (2,3,7),true,(115277/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 281, 8, 296, 260],⟨areaIndex (0,3,4),true,(138407/1000000)⟩⟩, .regular ⟨.polynomial 49,[31, 272, 7, 284, 20],⟨areaIndex (0,5,8),true,(99819/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 17, 14, 285, 230],⟨areaIndex (1,5,8),true,(101143/1000000)⟩⟩, .regular ⟨.polynomial 8,[14, 274, 286, 44, 22],⟨areaIndex (3,5,8),true,(67081/500000)⟩⟩,
   .regular ⟨.polynomial 9,[14, 275, 287, 25, 23],⟨areaIndex (4,5,8),true,(144237/1000000)⟩⟩, .regular ⟨.polynomial 12,[37, 306, 276, 312, 288, 48, 269],⟨areaIndex (2,7,8),true,(122313/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 38, 286, 36, 310, 16, 234],⟨areaIndex (0,4,7),true,(31179/200000)⟩⟩, .regular ⟨.polynomial 41,[6, 290, 31, 37, 308, 18, 264],⟨areaIndex (0,3,8),true,(66443/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(66443/500000)⟩, ⟨areaIndex (0,4,7),true,(31179/200000)⟩, ⟨areaIndex (2,7,8),true,(122313/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(144237/1000000)⟩, ⟨areaIndex (3,5,8),true,(67081/500000)⟩, ⟨areaIndex (1,5,8),true,(101143/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(99819/1000000)⟩, ⟨areaIndex (0,3,4),true,(138407/1000000)⟩, ⟨areaIndex (2,3,7),true,(115277/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(11797/62500)⟩, ⟨areaIndex (1,2,5),true,(39661/200000)⟩, ⟨areaIndex (3,8,9),true,(2553/8000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 42,[18, 312, 15, 8, 38, 288, 274],⟨areaIndex (3,5,7),true,(156071/1000000)⟩⟩, .regular ⟨.polynomial 20,[310, 7, 4],⟨areaIndex (0,4,5),true,(10533/31250)⟩⟩,
   .regular ⟨.polynomial 50,[8, 35, 281],⟨areaIndex (0,5,7),true,(75153/250000)⟩⟩, .regular ⟨.polynomial 51,[271, 305, 2],⟨areaIndex (1,5,7),false,(7411/10000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 39, 283],⟨areaIndex (1,5,7),true,(333327/1000000)⟩⟩, .regular ⟨.polynomial 44,[241, 296, 9],⟨areaIndex (2,3,8),false,(339919/500000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 8, 40],⟨areaIndex (2,3,8),true,(338113/1000000)⟩⟩, .regular ⟨.polynomial 45,[272, 298, 10],⟨areaIndex (2,4,8),false,(32217/50000)⟩⟩,
   .regular ⟨.polynomial 46,[301, 10, 45],⟨areaIndex (2,4,8),true,(68159/200000)⟩⟩, .regular ⟨.polynomial 23,[300, 11, 288],⟨areaIndex (2,5,7),true,(308313/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[28],⟨areaIndex (2,4,9),false,(68667/250000)⟩⟩, .regular ⟨.polynomial 26,[9],⟨areaIndex (0,2,5),true,(10533/31250)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(10533/31250)⟩, ⟨areaIndex (2,4,9),false,(68667/250000)⟩, ⟨areaIndex (2,5,7),true,(308313/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(68159/200000)⟩, ⟨areaIndex (2,4,8),false,(32217/50000)⟩, ⟨areaIndex (2,3,8),true,(338113/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(339919/500000)⟩, ⟨areaIndex (1,5,7),true,(333327/1000000)⟩, ⟨areaIndex (1,5,7),false,(7411/10000)⟩,
   ⟨areaIndex (0,5,7),true,(75153/250000)⟩, ⟨areaIndex (0,4,5),true,(10533/31250)⟩, ⟨areaIndex (3,5,7),true,(156071/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[287, 20, 324, 40, 321, 3, 44],⟨areaIndex (4,7,8),true,(125533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[285, 16, 19, 322, 332, 26, 23],⟨areaIndex (1,2,8),true,(134707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[286, 17, 20, 323, 45, 314, 9],⟨areaIndex (1,7,8),true,(139501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[287, 18, 21, 324, 327, 303, 14],⟨areaIndex (3,7,8),true,(100559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[286, 309, 316, 37, 46, 25, 325],⟨areaIndex (0,7,8),true,(1349/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[13, 296, 2, 22, 321, 306, 305],⟨areaIndex (3,4,8),true,(5817/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[254, 17, 8, 26, 337, 35, 335],⟨areaIndex (0,1,7),true,(37717/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[255, 23, 310, 12, 338, 36, 336],⟨areaIndex (0,1,8),true,(15229/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[14, 4, 22, 28, 38, 309, 23],⟨areaIndex (4,5,7),true,(9761/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[286, 0, 11, 314, 336, 9],⟨areaIndex (0,2,7),true,(230303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[287, 1, 12, 315, 287],⟨areaIndex (2,5,7),false,(593357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, false⟩,[288, 26, 314, 14, 12, 261],⟨areaIndex (4,8,9),false,(310127/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(310127/500000)⟩, ⟨areaIndex (2,5,7),false,(593357/1000000)⟩, ⟨areaIndex (0,2,7),true,(230303/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(9761/50000)⟩, ⟨areaIndex (0,1,8),true,(15229/125000)⟩, ⟨areaIndex (0,1,7),true,(37717/200000)⟩,
   ⟨areaIndex (3,4,8),true,(5817/50000)⟩, ⟨areaIndex (0,7,8),true,(1349/12500)⟩, ⟨areaIndex (3,7,8),true,(100559/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(139501/1000000)⟩, ⟨areaIndex (1,2,8),true,(134707/1000000)⟩, ⟨areaIndex (4,7,8),true,(125533/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[16, 11, 26, 317, 319, 310, 35],⟨areaIndex (3,7,9),true,(125637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[2, 304, 27, 316, 13, 22],⟨areaIndex (0,5,8),true,(19989/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 305, 28, 317, 45, 25],⟨areaIndex (3,5,8),true,(26847/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[4, 306, 29, 318, 45, 6],⟨areaIndex (4,5,8),true,(144283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[4, 306, 309, 15, 41, 14, 333],⟨areaIndex (1,2,7),true,(4161/31250)⟩⟩, .regular ⟨.polynomial 28,[13, 308],⟨areaIndex (1,3,5),true,(700409/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[14, 309],⟨areaIndex (2,3,5),true,(700409/1000000)⟩⟩, .regular ⟨.polynomial 30,[18, 310],⟨areaIndex (2,4,5),true,(725383/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 344, 334],⟨areaIndex (0,1,3),true,(74917/200000)⟩⟩, .regular ⟨.polynomial 47,[33, 7, 6],⟨areaIndex (0,3,5),true,(183533/500000)⟩⟩,
   .regular ⟨.polynomial 32,[343, 8, 6],⟨areaIndex (0,4,5),true,(84307/250000)⟩⟩, .regular ⟨.polynomial 33,[9, 18, 314],⟨areaIndex (0,5,7),true,(60173/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(60173/200000)⟩, ⟨areaIndex (0,4,5),true,(84307/250000)⟩, ⟨areaIndex (0,3,5),true,(183533/500000)⟩,
   ⟨areaIndex (0,1,3),true,(74917/200000)⟩, ⟨areaIndex (2,4,5),true,(725383/1000000)⟩, ⟨areaIndex (2,3,5),true,(700409/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(700409/1000000)⟩, ⟨areaIndex (1,2,7),true,(4161/31250)⟩, ⟨areaIndex (4,5,8),true,(144283/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(26847/200000)⟩, ⟨areaIndex (0,5,8),true,(19989/200000)⟩, ⟨areaIndex (3,7,9),true,(125637/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 34,[7, 336, 329],⟨areaIndex (1,2,4),true,(19947/62500)⟩⟩, .regular ⟨.polynomial 35,[330, 39, 24],⟨areaIndex (2,4,8),true,(170423/500000)⟩⟩,
   .regular ⟨.polynomial 36,[22, 13, 316],⟨areaIndex (3,8,9),true,(79799/250000)⟩⟩, .regular ⟨.polynomial 3,[358, 7, 27, 2, 313],⟨areaIndex (1,2,5),true,(39709/200000)⟩⟩,
   .regular ⟨.polynomial 37,[355, 331, 28, 2, 305],⟨areaIndex (0,2,8),true,(9453/50000)⟩⟩, .regular ⟨.polynomial 5,[338, 31, 10, 334, 306],⟨areaIndex (2,3,7),true,(14413/125000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 331, 8, 346, 310],⟨areaIndex (0,3,4),true,(13861/100000)⟩⟩, .regular ⟨.polynomial 49,[31, 322, 7, 334, 20],⟨areaIndex (0,5,8),true,(6249/62500)⟩⟩,
   .regular ⟨.polynomial 38,[4, 17, 14, 335, 280],⟨areaIndex (1,5,8),true,(101201/1000000)⟩⟩, .regular ⟨.polynomial 8,[14, 324, 336, 44, 22],⟨areaIndex (3,5,8),true,(839/6250)⟩⟩,
   .regular ⟨.polynomial 9,[14, 325, 337, 25, 23],⟨areaIndex (4,5,8),true,(144291/1000000)⟩⟩, .regular ⟨.polynomial 12,[37, 356, 326, 362, 338, 48, 319],⟨areaIndex (2,7,8),true,(122383/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(122383/1000000)⟩, ⟨areaIndex (4,5,8),true,(144291/1000000)⟩, ⟨areaIndex (3,5,8),true,(839/6250)⟩,
   ⟨areaIndex (1,5,8),true,(101201/1000000)⟩, ⟨areaIndex (0,5,8),true,(6249/62500)⟩, ⟨areaIndex (0,3,4),true,(13861/100000)⟩,
   ⟨areaIndex (2,3,7),true,(14413/125000)⟩, ⟨areaIndex (0,2,8),true,(9453/50000)⟩, ⟨areaIndex (1,2,5),true,(39709/200000)⟩,
   ⟨areaIndex (3,8,9),true,(79799/250000)⟩, ⟨areaIndex (2,4,8),true,(170423/500000)⟩, ⟨areaIndex (1,2,4),true,(19947/62500)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 40,[5, 38, 336, 36, 360, 16, 284],⟨areaIndex (0,4,7),true,(31211/200000)⟩⟩, .regular ⟨.polynomial 41,[6, 340, 31, 37, 358, 18, 314],⟨areaIndex (0,3,8),true,(132991/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 362, 15, 8, 38, 338, 324],⟨areaIndex (3,5,7),true,(78093/500000)⟩⟩, .regular ⟨.polynomial 20,[360, 7, 4],⟨areaIndex (0,4,5),true,(13491/40000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 35, 331],⟨areaIndex (0,5,7),true,(37613/125000)⟩⟩, .regular ⟨.polynomial 51,[321, 355, 2],⟨areaIndex (1,5,7),false,(148197/200000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 39, 333],⟨areaIndex (1,5,7),true,(166851/500000)⟩⟩, .regular ⟨.polynomial 44,[291, 346, 9],⟨areaIndex (2,3,8),false,(8497/12500)⟩⟩,
   .regular ⟨.polynomial 22,[14, 8, 40],⟨areaIndex (2,3,8),true,(169123/500000)⟩⟩, .regular ⟨.polynomial 45,[322, 348, 10],⟨areaIndex (2,4,8),false,(322143/500000)⟩⟩,
   .regular ⟨.polynomial 46,[351, 10, 45],⟨areaIndex (2,4,8),true,(85229/250000)⟩⟩, .regular ⟨.polynomial 23,[350, 11, 338],⟨areaIndex (2,5,7),true,(308383/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(308383/1000000)⟩, ⟨areaIndex (2,4,8),true,(85229/250000)⟩, ⟨areaIndex (2,4,8),false,(322143/500000)⟩,
   ⟨areaIndex (2,3,8),true,(169123/500000)⟩, ⟨areaIndex (2,3,8),false,(8497/12500)⟩, ⟨areaIndex (1,5,7),true,(166851/500000)⟩,
   ⟨areaIndex (1,5,7),false,(148197/200000)⟩, ⟨areaIndex (0,5,7),true,(37613/125000)⟩, ⟨areaIndex (0,4,5),true,(13491/40000)⟩,
   ⟨areaIndex (3,5,7),true,(78093/500000)⟩, ⟨areaIndex (0,3,8),true,(132991/1000000)⟩, ⟨areaIndex (0,4,7),true,(31211/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 24,[28],⟨areaIndex (2,4,9),false,(274617/1000000)⟩⟩, .regular ⟨.polynomial 26,[9],⟨areaIndex (0,2,5),true,(13491/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[337, 20, 374, 40, 371, 3, 44],⟨areaIndex (4,7,8),true,(125553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[335, 16, 19, 372, 382, 26, 23],⟨areaIndex (1,2,8),true,(16849/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[336, 17, 20, 373, 45, 364, 9],⟨areaIndex (1,7,8),true,(1117/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[337, 18, 21, 374, 377, 353, 14],⟨areaIndex (3,7,8),true,(100573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[336, 359, 366, 37, 46, 25, 375],⟨areaIndex (0,7,8),true,(10797/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[13, 346, 2, 22, 371, 356, 355],⟨areaIndex (3,4,8),true,(14543/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[304, 17, 8, 26, 387, 35, 385],⟨areaIndex (0,1,7),true,(188739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[305, 23, 360, 12, 388, 36, 386],⟨areaIndex (0,1,8),true,(7617/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[14, 4, 22, 28, 38, 359, 23],⟨areaIndex (4,5,7),true,(195263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[336, 0, 11, 364, 386, 9],⟨areaIndex (0,2,7),true,(230371/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(230371/1000000)⟩, ⟨areaIndex (4,5,7),true,(195263/1000000)⟩, ⟨areaIndex (0,1,8),true,(7617/62500)⟩,
   ⟨areaIndex (0,1,7),true,(188739/1000000)⟩, ⟨areaIndex (3,4,8),true,(14543/125000)⟩, ⟨areaIndex (0,7,8),true,(10797/100000)⟩,
   ⟨areaIndex (3,7,8),true,(100573/1000000)⟩, ⟨areaIndex (1,7,8),true,(1117/8000)⟩, ⟨areaIndex (1,2,8),true,(16849/125000)⟩,
   ⟨areaIndex (4,7,8),true,(125553/1000000)⟩, ⟨areaIndex (0,2,5),true,(13491/40000)⟩, ⟨areaIndex (2,4,9),false,(274617/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[337, 1, 12, 365, 337],⟨areaIndex (2,5,7),false,(296657/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, false⟩,[338, 26, 364, 14, 12, 311],⟨areaIndex (4,8,9),false,(310107/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[16, 11, 26, 367, 369, 360, 35],⟨areaIndex (3,7,9),true,(2513/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[2, 354, 27, 366, 13, 22],⟨areaIndex (0,5,8),true,(1563/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 355, 28, 367, 45, 25],⟨areaIndex (3,5,8),true,(33567/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[4, 356, 29, 368, 45, 6],⟨areaIndex (4,5,8),true,(36077/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[4, 356, 359, 15, 41, 14, 383],⟨areaIndex (1,2,7),true,(133177/1000000)⟩⟩, .regular ⟨.polynomial 28,[13, 358],⟨areaIndex (1,3,5),true,(700423/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[14, 359],⟨areaIndex (2,3,5),true,(700423/1000000)⟩⟩, .regular ⟨.polynomial 30,[18, 360],⟨areaIndex (2,4,5),true,(725403/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 394, 384],⟨areaIndex (0,1,3),true,(374739/1000000)⟩⟩, .regular ⟨.polynomial 47,[33, 7, 6],⟨areaIndex (0,3,5),true,(367291/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(367291/1000000)⟩, ⟨areaIndex (0,1,3),true,(374739/1000000)⟩, ⟨areaIndex (2,4,5),true,(725403/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(700423/1000000)⟩, ⟨areaIndex (1,3,5),true,(700423/1000000)⟩, ⟨areaIndex (1,2,7),true,(133177/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(36077/250000)⟩, ⟨areaIndex (3,5,8),true,(33567/250000)⟩, ⟨areaIndex (0,5,8),true,(1563/15625)⟩,
   ⟨areaIndex (3,7,9),true,(2513/20000)⟩, ⟨areaIndex (4,8,9),false,(310107/500000)⟩, ⟨areaIndex (2,5,7),false,(296657/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 32,[393, 8, 6],⟨areaIndex (0,4,5),true,(16867/50000)⟩⟩, .regular ⟨.polynomial 33,[9, 18, 364],⟨areaIndex (0,5,7),true,(150501/500000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 386, 379],⟨areaIndex (1,2,4),true,(319177/1000000)⟩⟩, .regular ⟨.polynomial 35,[380, 39, 24],⟨areaIndex (2,4,8),true,(42617/125000)⟩⟩,
   .regular ⟨.polynomial 36,[22, 13, 366],⟨areaIndex (3,8,9),true,(319223/1000000)⟩⟩, .regular ⟨.polynomial 3,[408, 7, 27, 2, 363],⟨areaIndex (1,2,5),true,(39727/200000)⟩⟩,
   .regular ⟨.polynomial 37,[405, 381, 28, 2, 355],⟨areaIndex (0,2,8),true,(189179/1000000)⟩⟩, .regular ⟨.polynomial 5,[388, 31, 10, 384, 356],⟨areaIndex (2,3,7),true,(57657/500000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 381, 8, 396, 360],⟨areaIndex (0,3,4),true,(2167/15625)⟩⟩, .regular ⟨.polynomial 49,[31, 372, 7, 384, 20],⟨areaIndex (0,5,8),true,(100047/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 17, 14, 385, 330],⟨areaIndex (1,5,8),true,(101223/1000000)⟩⟩, .regular ⟨.polynomial 8,[14, 374, 386, 44, 22],⟨areaIndex (3,5,8),true,(13427/100000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(13427/100000)⟩, ⟨areaIndex (1,5,8),true,(101223/1000000)⟩, ⟨areaIndex (0,5,8),true,(100047/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(2167/15625)⟩, ⟨areaIndex (2,3,7),true,(57657/500000)⟩, ⟨areaIndex (0,2,8),true,(189179/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(39727/200000)⟩, ⟨areaIndex (3,8,9),true,(319223/1000000)⟩, ⟨areaIndex (2,4,8),true,(42617/125000)⟩,
   ⟨areaIndex (1,2,4),true,(319177/1000000)⟩, ⟨areaIndex (0,5,7),true,(150501/500000)⟩, ⟨areaIndex (0,4,5),true,(16867/50000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 9,[14, 375, 387, 25, 23],⟨areaIndex (4,5,8),true,(144311/1000000)⟩⟩, .regular ⟨.polynomial 12,[37, 406, 376, 412, 388, 48, 369],⟨areaIndex (2,7,8),true,(122411/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 38, 386, 36, 410, 16, 334],⟨areaIndex (0,4,7),true,(39029/250000)⟩⟩, .regular ⟨.polynomial 41,[6, 390, 31, 37, 408, 18, 364],⟨areaIndex (0,3,8),true,(133031/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 412, 15, 8, 38, 388, 374],⟨areaIndex (3,5,7),true,(15623/100000)⟩⟩, .regular ⟨.polynomial 20,[410, 7, 4],⟨areaIndex (0,4,5),true,(168679/500000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 35, 381],⟨areaIndex (0,5,7),true,(301017/1000000)⟩⟩, .regular ⟨.polynomial 51,[371, 405, 2],⟨areaIndex (1,5,7),false,(740941/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 39, 383],⟨areaIndex (1,5,7),true,(41731/125000)⟩⟩, .regular ⟨.polynomial 44,[341, 396, 9],⟨areaIndex (2,3,8),false,(67973/100000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 8, 40],⟨areaIndex (2,3,8),true,(169149/500000)⟩⟩, .regular ⟨.polynomial 45,[372, 398, 10],⟨areaIndex (2,4,8),false,(322133/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(322133/500000)⟩, ⟨areaIndex (2,3,8),true,(169149/500000)⟩, ⟨areaIndex (2,3,8),false,(67973/100000)⟩,
   ⟨areaIndex (1,5,7),true,(41731/125000)⟩, ⟨areaIndex (1,5,7),false,(740941/1000000)⟩, ⟨areaIndex (0,5,7),true,(301017/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(168679/500000)⟩, ⟨areaIndex (3,5,7),true,(15623/100000)⟩, ⟨areaIndex (0,3,8),true,(133031/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(39029/250000)⟩, ⟨areaIndex (2,7,8),true,(122411/1000000)⟩, ⟨areaIndex (4,5,8),true,(144311/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 46,[401, 10, 45],⟨areaIndex (2,4,8),true,(85241/250000)⟩⟩, .regular ⟨.polynomial 23,[400, 11, 388],⟨areaIndex (2,5,7),true,(308411/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[28],⟨areaIndex (2,4,9),false,(274597/1000000)⟩⟩, .regular ⟨.polynomial 26,[9],⟨areaIndex (0,2,5),true,(168679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[387, 20, 424, 40, 421, 3, 44],⟨areaIndex (4,7,8),true,(125561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[385, 16, 19, 422, 432, 26, 23],⟨areaIndex (1,2,8),true,(5393/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[386, 17, 20, 423, 45, 414, 9],⟨areaIndex (1,7,8),true,(69837/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[387, 18, 21, 424, 427, 403, 14],⟨areaIndex (3,7,8),true,(50289/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[386, 409, 416, 37, 46, 25, 425],⟨areaIndex (0,7,8),true,(107989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[13, 396, 2, 22, 421, 406, 405],⟨areaIndex (3,4,8),true,(23269/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[354, 17, 8, 26, 437, 35, 435],⟨areaIndex (0,1,7),true,(118/625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[355, 23, 410, 12, 438, 36, 436],⟨areaIndex (0,1,8),true,(3809/31250)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(3809/31250)⟩, ⟨areaIndex (0,1,7),true,(118/625)⟩, ⟨areaIndex (3,4,8),true,(23269/200000)⟩,
   ⟨areaIndex (0,7,8),true,(107989/1000000)⟩, ⟨areaIndex (3,7,8),true,(50289/500000)⟩, ⟨areaIndex (1,7,8),true,(69837/500000)⟩,
   ⟨areaIndex (1,2,8),true,(5393/40000)⟩, ⟨areaIndex (4,7,8),true,(125561/1000000)⟩, ⟨areaIndex (0,2,5),true,(168679/500000)⟩,
   ⟨areaIndex (2,4,9),false,(274597/1000000)⟩, ⟨areaIndex (2,5,7),true,(308411/1000000)⟩, ⟨areaIndex (2,4,8),true,(85241/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[14, 4, 22, 28, 38, 409, 23],⟨areaIndex (4,5,7),true,(195279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[386, 0, 11, 414, 436, 9],⟨areaIndex (0,2,7),true,(230397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[387, 1, 12, 415, 387],⟨areaIndex (2,5,7),false,(296649/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, false⟩,[388, 26, 414, 14, 12, 361],⟨areaIndex (4,8,9),false,(620199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[16, 11, 26, 417, 419, 410, 35],⟨areaIndex (3,7,9),true,(25131/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[2, 404, 27, 416, 13, 22],⟨areaIndex (0,5,8),true,(20013/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 405, 28, 417, 45, 25],⟨areaIndex (3,5,8),true,(134281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[4, 406, 29, 418, 45, 6],⟨areaIndex (4,5,8),true,(144317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[4, 406, 409, 15, 41, 14, 433],⟨areaIndex (1,2,7),true,(133187/1000000)⟩⟩, .regular ⟨.polynomial 28,[13, 408],⟨areaIndex (1,3,5),true,(175107/250000)⟩⟩,
   .regular ⟨.polynomial 29,[14, 409],⟨areaIndex (2,3,5),true,(175107/250000)⟩⟩, .regular ⟨.polynomial 30,[18, 410],⟨areaIndex (2,4,5),true,(725411/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(725411/1000000)⟩, ⟨areaIndex (2,3,5),true,(175107/250000)⟩, ⟨areaIndex (1,3,5),true,(175107/250000)⟩,
   ⟨areaIndex (1,2,7),true,(133187/1000000)⟩, ⟨areaIndex (4,5,8),true,(144317/1000000)⟩, ⟨areaIndex (3,5,8),true,(134281/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(20013/200000)⟩, ⟨areaIndex (3,7,9),true,(25131/200000)⟩, ⟨areaIndex (4,8,9),false,(620199/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(296649/500000)⟩, ⟨areaIndex (0,2,7),true,(230397/1000000)⟩, ⟨areaIndex (4,5,7),true,(195279/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 31,[13, 444, 434],⟨areaIndex (0,1,3),true,(937/2500)⟩⟩, .regular ⟨.polynomial 47,[33, 7, 6],⟨areaIndex (0,3,5),true,(367377/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[443, 8, 6],⟨areaIndex (0,4,5),true,(168691/500000)⟩⟩, .regular ⟨.polynomial 33,[9, 18, 414],⟨areaIndex (0,5,7),true,(150527/500000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 436, 429],⟨areaIndex (1,2,4),true,(319187/1000000)⟩⟩, .regular ⟨.polynomial 52,[373, 428, 10],⟨areaIndex (2,3,8),false,(679719/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[431, 40, 25],⟨areaIndex (2,4,8),true,(85243/250000)⟩⟩, .regular ⟨.polynomial 36,[23, 14, 417],⟨areaIndex (3,8,9),true,(319233/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[459, 8, 28, 3, 414],⟨areaIndex (1,2,5),true,(19867/100000)⟩⟩, .regular ⟨.polynomial 37,[456, 432, 29, 2, 406],⟨areaIndex (0,2,8),true,(7569/40000)⟩⟩,
   .regular ⟨.polynomial 53,[1, 437, 447, 11, 413],⟨areaIndex (2,5,9),true,(30121/250000)⟩⟩, .regular ⟨.polynomial 5,[440, 33, 12, 436, 408],⟨areaIndex (2,3,7),true,(115319/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(115319/1000000)⟩, ⟨areaIndex (2,5,9),true,(30121/250000)⟩, ⟨areaIndex (0,2,8),true,(7569/40000)⟩,
   ⟨areaIndex (1,2,5),true,(19867/100000)⟩, ⟨areaIndex (3,8,9),true,(319233/1000000)⟩, ⟨areaIndex (2,4,8),true,(85243/250000)⟩,
   ⟨areaIndex (2,3,8),false,(679719/1000000)⟩, ⟨areaIndex (1,2,4),true,(319187/1000000)⟩, ⟨areaIndex (0,5,7),true,(150527/500000)⟩,
   ⟨areaIndex (0,4,5),true,(168691/500000)⟩, ⟨areaIndex (0,3,5),true,(367377/1000000)⟩, ⟨areaIndex (0,1,3),true,(937/2500)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 48,[11, 433, 10, 448, 412],⟨areaIndex (0,3,4),true,(69359/500000)⟩⟩, .regular ⟨.polynomial 49,[33, 424, 9, 436, 22],⟨areaIndex (0,5,8),true,(100071/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 19, 16, 437, 382],⟨areaIndex (1,5,8),true,(101231/1000000)⟩⟩, .regular ⟨.polynomial 9,[15, 426, 438, 26, 24],⟨areaIndex (4,5,8),true,(72159/500000)⟩⟩,
   .regular ⟨.polynomial 12,[38, 457, 427, 463, 439, 49, 420],⟨areaIndex (2,7,8),true,(122421/1000000)⟩⟩, .regular ⟨.polynomial 40,[4, 39, 437, 37, 461, 17, 385],⟨areaIndex (0,4,7),true,(7807/50000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 462, 15, 6, 38, 438, 424],⟨areaIndex (3,5,7),true,(156247/1000000)⟩⟩, .regular ⟨.polynomial 20,[460, 5, 3],⟨areaIndex (0,4,5),true,(337389/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[6, 35, 431],⟨areaIndex (0,5,7),true,(15053/50000)⟩⟩, .regular ⟨.polynomial 43,[6, 38, 432],⟨areaIndex (1,5,7),true,(66781/200000)⟩⟩,
   .regular ⟨.polynomial 45,[419, 445, 6],⟨areaIndex (2,4,8),false,(644259/1000000)⟩⟩, .regular ⟨.polynomial 46,[448, 6, 42],⟨areaIndex (2,4,8),true,(170491/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(170491/500000)⟩, ⟨areaIndex (2,4,8),false,(644259/1000000)⟩, ⟨areaIndex (1,5,7),true,(66781/200000)⟩,
   ⟨areaIndex (0,5,7),true,(15053/50000)⟩, ⟨areaIndex (0,4,5),true,(337389/1000000)⟩, ⟨areaIndex (3,5,7),true,(156247/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(7807/50000)⟩, ⟨areaIndex (2,7,8),true,(122421/1000000)⟩, ⟨areaIndex (4,5,8),true,(72159/500000)⟩,
   ⟨areaIndex (1,5,8),true,(101231/1000000)⟩, ⟨areaIndex (0,5,8),true,(100071/1000000)⟩, ⟨areaIndex (0,3,4),true,(69359/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 23,[447, 7, 435],⟨areaIndex (2,5,7),true,(308421/1000000)⟩⟩, .regular ⟨.polynomial 24,[25],⟨areaIndex (2,4,9),false,(274589/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[6],⟨areaIndex (0,2,5),true,(337389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[434, 15, 471, 37, 468, 3, 41],⟨areaIndex (4,7,8),true,(125563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[432, 12, 14, 469, 479, 23, 19],⟨areaIndex (1,2,8),true,(134837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[433, 13, 15, 470, 42, 461, 7],⟨areaIndex (1,7,8),true,(139693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[434, 14, 16, 471, 474, 450, 11],⟨areaIndex (3,7,8),true,(5029/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[433, 456, 463, 34, 43, 21, 472],⟨areaIndex (0,7,8),true,(26999/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[432, 13, 10, 466, 469, 459, 21],⟨areaIndex (2,7,9),true,(95581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[27, 2, 16, 21, 33, 454, 17],⟨areaIndex (4,5,7),true,(97643/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[431, 0, 9, 459, 463, 35],⟨areaIndex (2,3,7),true,(2883/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[432, 1, 10, 460, 432],⟨areaIndex (2,5,7),false,(593291/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(593291/1000000)⟩, ⟨areaIndex (2,3,7),true,(2883/25000)⟩, ⟨areaIndex (4,5,7),true,(97643/500000)⟩,
   ⟨areaIndex (2,7,9),true,(95581/1000000)⟩, ⟨areaIndex (0,7,8),true,(26999/250000)⟩, ⟨areaIndex (3,7,8),true,(5029/50000)⟩,
   ⟨areaIndex (1,7,8),true,(139693/1000000)⟩, ⟨areaIndex (1,2,8),true,(134837/1000000)⟩, ⟨areaIndex (4,7,8),true,(125563/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(337389/1000000)⟩, ⟨areaIndex (2,4,9),false,(274589/1000000)⟩, ⟨areaIndex (2,5,7),true,(308421/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,2, false⟩,[433, 20, 459, 12, 483, 9],⟨areaIndex (0,2,8),true,(189241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, false⟩,[434, 21, 460, 13, 11, 407],⟨areaIndex (4,8,9),false,(310097/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[15, 10, 21, 463, 465, 456, 30],⟨areaIndex (3,7,9),true,(125657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[3, 450, 22, 462, 12, 18],⟨areaIndex (0,5,8),true,(50039/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 451, 23, 463, 41, 21],⟨areaIndex (3,5,8),true,(67143/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[5, 452, 24, 464, 41, 7],⟨areaIndex (4,5,8),true,(144321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[4, 452, 455, 14, 37, 13, 479],⟨areaIndex (1,2,7),true,(133191/1000000)⟩⟩, .regular ⟨.polynomial 28,[12, 454],⟨areaIndex (1,3,5),true,(70043/100000)⟩⟩,
   .regular ⟨.polynomial 29,[13, 455],⟨areaIndex (2,3,5),true,(70043/100000)⟩⟩, .regular ⟨.polynomial 30,[17, 456],⟨areaIndex (2,4,5),true,(725413/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[487, 6, 4],⟨areaIndex (0,4,5),true,(337399/1000000)⟩⟩, .regular ⟨.polynomial 33,[7, 15, 458],⟨areaIndex (0,5,7),true,(150537/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(150537/500000)⟩, ⟨areaIndex (0,4,5),true,(337399/1000000)⟩, ⟨areaIndex (2,4,5),true,(725413/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(70043/100000)⟩, ⟨areaIndex (1,3,5),true,(70043/100000)⟩, ⟨areaIndex (1,2,7),true,(133191/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(144321/1000000)⟩, ⟨areaIndex (3,5,8),true,(67143/500000)⟩, ⟨areaIndex (0,5,8),true,(50039/500000)⟩,
   ⟨areaIndex (3,7,9),true,(125657/1000000)⟩, ⟨areaIndex (4,8,9),false,(310097/500000)⟩, ⟨areaIndex (0,2,8),true,(189241/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 34,[5, 480, 473],⟨areaIndex (1,2,4),true,(319191/1000000)⟩⟩, .regular ⟨.polynomial 52,[417, 472, 8],⟨areaIndex (2,3,8),false,(339857/500000)⟩⟩,
   .regular ⟨.polynomial 1,[447, 473, 8],⟨areaIndex (2,4,8),false,(20133/31250)⟩⟩, .regular ⟨.polynomial 36,[20, 12, 461],⟨areaIndex (3,8,9),true,(319237/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[503, 6, 25, 3, 458],⟨areaIndex (1,2,5),true,(198683/1000000)⟩⟩, .regular ⟨.polynomial 49,[26, 464, 5, 476, 17],⟨areaIndex (0,5,8),true,(1251/12500)⟩⟩,
   .regular ⟨.polynomial 38,[1, 13, 10, 477, 422],⟨areaIndex (1,5,8),true,(20247/200000)⟩⟩, .regular ⟨.polynomial 9,[9, 466, 478, 21, 19],⟨areaIndex (4,5,8),true,(72161/500000)⟩⟩,
   .regular ⟨.polynomial 12,[31, 497, 467, 503, 479, 38, 460],⟨areaIndex (2,7,8),true,(4897/40000)⟩⟩, .regular ⟨.polynomial 42,[11, 501, 10, 22, 30, 477, 463],⟨areaIndex (3,5,7),true,(156253/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[505, 468, 499, 25, 21, 471, 7],⟨areaIndex (0,7,9),true,(121497/1000000)⟩⟩, .regular ⟨.polynomial 20,[500, 5, 3],⟨areaIndex (0,4,5),true,(168701/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(168701/500000)⟩, ⟨areaIndex (0,7,9),true,(121497/1000000)⟩, ⟨areaIndex (3,5,7),true,(156253/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(4897/40000)⟩, ⟨areaIndex (4,5,8),true,(72161/500000)⟩, ⟨areaIndex (1,5,8),true,(20247/200000)⟩,
   ⟨areaIndex (0,5,8),true,(1251/12500)⟩, ⟨areaIndex (1,2,5),true,(198683/1000000)⟩, ⟨areaIndex (3,8,9),true,(319237/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(20133/31250)⟩, ⟨areaIndex (2,3,8),false,(339857/500000)⟩, ⟨areaIndex (1,2,4),true,(319191/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 50,[6, 28, 471],⟨areaIndex (0,5,7),true,(75269/250000)⟩⟩, .regular ⟨.polynomial 43,[6, 31, 472],⟨areaIndex (1,5,7),true,(41741/125000)⟩⟩,
   .regular ⟨.polynomial 46,[487, 5, 34],⟨areaIndex (2,4,8),true,(85247/250000)⟩⟩, .regular ⟨.polynomial 23,[486, 6, 474],⟨areaIndex (2,5,7),true,(12337/40000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (0,2,5),true,(168701/500000)⟩⟩, .regular ⟨.polynomial 27,[20],⟨areaIndex (3,4,5),false,(29957/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[470, 10, 12, 507, 510, 486, 8],⟨areaIndex (3,7,8),true,(100581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[17, 0, 10, 32, 21, 488, 11],⟨areaIndex (4,5,7),true,(24411/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[465, 0, 4, 493, 465],⟨areaIndex (2,5,7),false,(593289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[0, 480, 12, 492, 4, 8],⟨areaIndex (0,5,8),true,(100083/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(100083/1000000)⟩, ⟨areaIndex (2,5,7),false,(593289/1000000)⟩, ⟨areaIndex (4,5,7),true,(24411/125000)⟩,
   ⟨areaIndex (3,7,8),true,(100581/1000000)⟩, ⟨areaIndex (3,4,5),false,(29957/100000)⟩, ⟨areaIndex (0,2,5),true,(168701/500000)⟩,
   ⟨areaIndex (2,5,7),true,(12337/40000)⟩, ⟨areaIndex (2,4,8),true,(85247/250000)⟩, ⟨areaIndex (1,5,7),true,(41741/125000)⟩,
   ⟨areaIndex (0,5,7),true,(75269/250000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(168701/500000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(75269/250000)⟩, ⟨areaIndex (0,5,8),true,(100083/1000000)⟩, ⟨areaIndex (0,7,9),true,(121497/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(319191/1000000)⟩, ⟨areaIndex (1,5,7),true,(41741/125000)⟩, ⟨areaIndex (2,3,5),true,(70043/100000)⟩,
   ⟨areaIndex (2,4,5),true,(725413/1000000)⟩, ⟨areaIndex (2,4,8),true,(85247/250000)⟩, ⟨areaIndex (3,4,5),false,(29957/100000)⟩,
   ⟨areaIndex (3,8,9),true,(319237/1000000)⟩, ⟨areaIndex (4,5,8),true,(72161/500000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hsub : exported.all (state38.contains) = true := by decide +kernel
  intro e he
  exact hb39 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppppmStage0
