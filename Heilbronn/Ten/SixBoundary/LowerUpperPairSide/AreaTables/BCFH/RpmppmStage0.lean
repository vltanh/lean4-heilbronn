module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rpmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmppmStage0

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
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true, Bracket.fact (3,5,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(119993903/125000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(151828516159/200000000000)⟩, ⟨areaIndex (1,2,8),false,(351862487/500000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,3),false,(87759157513/100000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(53829/125000)⟩, ⟨areaIndex (0,2,3),true,(15460874779/62500000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(144642923631/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (119993903/125000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (151828516159/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (351862487/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (87759157513/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (53829/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (15460874779/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (144642923631/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 4 0 3 5 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 7 2 3 5 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 7 0 1 3 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 7 0 3 5 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 5 0 2 4 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 4 8 0 1 3 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 8 2 3 4 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,2,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,3,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,3,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,3,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (3,5,7,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def terms26 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms27 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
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

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (0,2,8) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,3,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,2,4) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,2,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,3,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,4,5) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 0 3 1 2 7 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 0 3 1 5 7 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 0 7 2 3 5 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 1 4 2 3 7 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 1 4 2 5 7 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 3 5 0 1 4 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 3 5 2 4 7 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (0,3,4,8)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (1,2,7,8)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (2,5,7,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (4,5,7,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def terms52 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation53 : Relation := .fan (4,5,7) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 0 3 1 4 5 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (0,2,3,5)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 4 7 0 1 3 5

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨7,0,1,4,5⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 4 7 0 1 2 5

def clause60 : Clause := [(relation60.index facts true).getD []]

def terms61 : SignedPoly := [((1),[(0,1,8),(0,1,7)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,7,8)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 8) (c := 4) (d := 7) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms62 : SignedPoly := [((1),[(0,1,7),(0,1,8)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(1,7,8)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 7) (c := 4) (d := 8) (e := 0) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation63 : Relation := .fan (1,3,8) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨8,1,2,3,5⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (1,3,5,8)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (1,3,7,8)

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .fan (1,3,5) 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (0,3,4,7)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (0,1,3,8)

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (1,2,4,7)

def clause71 : Clause := [(relation71.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   clause52_holds S hs,
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   clause61_holds S hs,
   clause62_holds S hs,
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 40, 16],⟨areaIndex (0,5,7),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[10, 40, 16],⟨areaIndex (0,5,8),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 23, 17],⟨areaIndex (2,3,8),false,(36747/62500)⟩⟩, .regular ⟨.polynomial 3,[53, 44, 50, 47, 14],⟨areaIndex (0,2,5),true,(99759/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[54, 27, 0, 38, 14],⟨areaIndex (1,2,5),true,(104783/1000000)⟩⟩, .regular ⟨.polynomial 5,[54, 21, 45, 35, 14],⟨areaIndex (1,3,7),true,(3789/31250)⟩⟩,
   .regular ⟨.polynomial 6,[50, 22, 46, 31, 15],⟨areaIndex (2,3,7),true,(37937/250000)⟩⟩, .regular ⟨.polynomial 7,[51, 22, 46, 32, 16],⟨areaIndex (2,3,8),true,(123067/500000)⟩⟩,
   .regular ⟨.polynomial 8,[55, 33, 49, 3, 10],⟨areaIndex (0,2,5),true,(2166/15625)⟩⟩, .regular ⟨.polynomial 9,[0, 24, 50, 30, 10],⟨areaIndex (0,5,8),true,(215133/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[33, 25, 31, 29, 11],⟨areaIndex (4,5,8),true,(11783/125000)⟩⟩, .regular ⟨.polynomial 11,[51, 25, 49, 27, 10],⟨areaIndex (3,4,7),true,(51063/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(51063/500000)⟩, ⟨areaIndex (4,5,8),true,(11783/125000)⟩, ⟨areaIndex (0,5,8),true,(215133/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(2166/15625)⟩, ⟨areaIndex (2,3,8),true,(123067/500000)⟩, ⟨areaIndex (2,3,7),true,(37937/250000)⟩,
   ⟨areaIndex (1,3,7),true,(3789/31250)⟩, ⟨areaIndex (1,2,5),true,(104783/1000000)⟩, ⟨areaIndex (0,2,5),true,(99759/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(36747/62500)⟩, ⟨areaIndex (0,5,8),false,(508137/1000000)⟩, ⟨areaIndex (0,5,7),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[53, 40, 28, 60, 52, 41, 15],⟨areaIndex (0,5,7),true,(86179/500000)⟩⟩, .regular ⟨.polynomial 13,[38, 40, 28, 46, 34, 7, 10],⟨areaIndex (1,5,7),true,(9101/50000)⟩⟩,
   .regular ⟨.polynomial 14,[63, 36, 55, 47, 61, 7, 16],⟨areaIndex (0,2,7),true,(1463/15625)⟩⟩, .regular ⟨.polynomial 15,[56, 35, 30, 0, 54, 37, 13],⟨areaIndex (2,3,7),true,(12201/62500)⟩⟩,
   .regular ⟨.polynomial 16,[59, 31, 53, 41, 58, 35, 25],⟨areaIndex (2,4,8),true,(29663/200000)⟩⟩, .regular ⟨.polynomial 17,[66, 6, 47, 54, 64, 35, 26],⟨areaIndex (1,4,8),true,(24837/250000)⟩⟩,
   .regular ⟨.polynomial 18,[44, 30, 37, 38, 43, 31, 18],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩, .regular ⟨.polynomial 19,[4, 55, 39],⟨areaIndex (0,2,8),true,(17477/62500)⟩⟩,
   .regular ⟨.polynomial 20,[29, 10, 35],⟨areaIndex (0,3,8),false,(143001/250000)⟩⟩, .regular ⟨.polynomial 21,[61, 57, 2],⟨areaIndex (0,3,8),true,(56303/200000)⟩⟩,
   .regular ⟨.polynomial 22,[59, 12, 11],⟨areaIndex (0,4,5),true,(402397/1000000)⟩⟩, .regular ⟨.polynomial 23,[17, 51, 11],⟨areaIndex (1,3,4),true,(158187/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(158187/500000)⟩, ⟨areaIndex (0,4,5),true,(402397/1000000)⟩, ⟨areaIndex (0,3,8),true,(56303/200000)⟩,
   ⟨areaIndex (0,3,8),false,(143001/250000)⟩, ⟨areaIndex (0,2,8),true,(17477/62500)⟩, ⟨areaIndex (3,7,8),true,(19103/200000)⟩,
   ⟨areaIndex (1,4,8),true,(24837/250000)⟩, ⟨areaIndex (2,4,8),true,(29663/200000)⟩, ⟨areaIndex (2,3,7),true,(12201/62500)⟩,
   ⟨areaIndex (0,2,7),true,(1463/15625)⟩, ⟨areaIndex (1,5,7),true,(9101/50000)⟩, ⟨areaIndex (0,5,7),true,(86179/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[25, 16, 39],⟨areaIndex (2,5,8),false,(310409/500000)⟩⟩, .regular ⟨.polynomial 25,[40, 6, 37],⟨areaIndex (3,5,7),true,(56303/200000)⟩⟩,
   .support 26 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [58, 1] ⟨areaIndex (1,2,5),true,(54843/500000)⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (0,2,5),true,(402397/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[47],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 28,[54],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 29,[53],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[40, 5, 18, 71, 80, 61],⟨areaIndex (1,3,7),true,(1521/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[41, 47, 22, 10, 41],⟨areaIndex (0,5,8),false,(252811/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[42, 48, 23, 11, 77, 58],⟨areaIndex (2,3,8),true,(248117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[43, 49, 24, 12, 6, 5],⟨areaIndex (2,5,8),false,(95707/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[14, 16, 71, 75, 85, 70, 67],⟨areaIndex (1,2,7),true,(123241/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(123241/1000000)⟩, ⟨areaIndex (2,5,8),false,(95707/200000)⟩, ⟨areaIndex (2,3,8),true,(248117/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(252811/500000)⟩, ⟨areaIndex (1,3,7),true,(1521/12500)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(402397/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(54843/500000)⟩, ⟨areaIndex (3,5,7),true,(56303/200000)⟩, ⟨areaIndex (2,5,8),false,(310409/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[44, 25, 26, 73, 82, 64, 22],⟨areaIndex (1,7,8),true,(103669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[41, 57, 0, 1, 13, 63, 55],⟨areaIndex (3,4,7),true,(15783/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[41, 0, 66, 6, 85, 79, 15],⟨areaIndex (0,5,7),true,(108109/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[42, 1, 67, 7, 84, 17, 76],⟨areaIndex (0,7,8),true,(58047/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 14, 62, 24, 90, 89, 87],⟨areaIndex (0,1,7),true,(98963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[12, 56, 62, 7, 91, 90, 88],⟨areaIndex (0,1,8),true,(11089/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[13, 57, 63, 8, 86, 51],⟨areaIndex (0,3,8),false,(49379/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[14, 58, 64, 9, 50, 48],⟨areaIndex (1,2,8),false,(671139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[15, 59, 65, 10, 79, 46],⟨areaIndex (1,3,8),false,(574523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[16, 60, 66, 11, 18, 75],⟨areaIndex (1,5,8),true,(112363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[17, 61, 67, 12, 17],⟨areaIndex (2,3,8),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[18, 62, 68, 13, 70, 66],⟨areaIndex (4,5,8),true,(99767/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(99767/1000000)⟩, ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (1,5,8),true,(112363/500000)⟩,
   ⟨areaIndex (1,3,8),false,(574523/1000000)⟩, ⟨areaIndex (1,2,8),false,(671139/1000000)⟩, ⟨areaIndex (0,3,8),false,(49379/100000)⟩,
   ⟨areaIndex (0,1,8),true,(11089/100000)⟩, ⟨areaIndex (0,1,7),true,(98963/1000000)⟩, ⟨areaIndex (0,7,8),true,(58047/500000)⟩,
   ⟨areaIndex (0,5,7),true,(108109/500000)⟩, ⟨areaIndex (3,4,7),true,(15783/125000)⟩, ⟨areaIndex (1,7,8),true,(103669/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[48, 0, 69, 31, 17, 18],⟨areaIndex (3,4,8),false,(104579/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[14, 61, 69, 71, 21, 29],⟨areaIndex (0,2,7),true,(132547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[15, 62, 70, 72, 73, 33],⟨areaIndex (2,4,7),true,(81849/500000)⟩⟩, .regular ⟨.polynomial 30,[11, 63],⟨areaIndex (0,3,5),true,(89493/125000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 64],⟨areaIndex (1,3,5),true,(703519/1000000)⟩⟩, .regular ⟨.polynomial 32,[73, 34],⟨areaIndex (2,3,5),true,(139073/200000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 14, 74],⟨areaIndex (0,2,8),true,(341641/1000000)⟩⟩, .regular ⟨.polynomial 0,[64, 95, 16],⟨areaIndex (3,5,7),false,(570919/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[96, 16, 37],⟨areaIndex (0,3,8),true,(304609/1000000)⟩⟩, .regular ⟨.polynomial 35,[21, 85, 6],⟨areaIndex (1,2,4),true,(379939/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[22, 21, 78],⟨areaIndex (1,2,8),true,(31991/100000)⟩⟩, .regular ⟨.polynomial 37,[27, 87, 21],⟨areaIndex (1,3,4),true,(21309/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(21309/62500)⟩, ⟨areaIndex (1,2,8),true,(31991/100000)⟩, ⟨areaIndex (1,2,4),true,(379939/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(304609/1000000)⟩, ⟨areaIndex (3,5,7),false,(570919/1000000)⟩, ⟨areaIndex (0,2,8),true,(341641/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(139073/200000)⟩, ⟨areaIndex (1,3,5),true,(703519/1000000)⟩, ⟨areaIndex (0,3,5),true,(89493/125000)⟩,
   ⟨areaIndex (2,4,7),true,(81849/500000)⟩, ⟨areaIndex (0,2,7),true,(132547/1000000)⟩, ⟨areaIndex (3,4,8),false,(104579/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[42, 14, 12],⟨areaIndex (1,4,5),true,(423841/1000000)⟩⟩, .regular ⟨.polynomial 4,[111, 84, 33, 3, 71],⟨areaIndex (1,2,5),true,(49327/200000)⟩⟩,
   .regular ⟨.polynomial 39,[34, 82, 7, 84, 27],⟨areaIndex (0,2,7),true,(72299/500000)⟩⟩, .regular ⟨.polynomial 5,[112, 37, 103, 10, 72],⟨areaIndex (1,3,7),true,(61343/500000)⟩⟩,
   .regular ⟨.polynomial 7,[108, 79, 7, 10, 73],⟨areaIndex (2,3,8),true,(266799/1000000)⟩⟩, .regular ⟨.polynomial 9,[37, 80, 13, 86, 36],⟨areaIndex (0,5,8),true,(261489/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 81, 13, 87, 37],⟨areaIndex (1,5,8),true,(7553/31250)⟩⟩, .regular ⟨.polynomial 41,[87, 116, 30, 111, 8, 107, 24],⟨areaIndex (1,2,7),true,(28131/200000)⟩⟩,
   .regular ⟨.polynomial 42,[80, 117, 31, 16, 1, 108, 25],⟨areaIndex (1,5,7),true,(224299/1000000)⟩⟩, .regular ⟨.polynomial 43,[15, 29, 84, 6, 90, 109, 22],⟨areaIndex (0,5,7),true,(224527/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[54, 52, 90, 10, 5, 98, 76],⟨areaIndex (3,7,8),true,(48921/500000)⟩⟩, .regular ⟨.polynomial 45,[93, 53, 91, 10, 92, 99, 77],⟨areaIndex (5,7,8),true,(96153/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(96153/1000000)⟩, ⟨areaIndex (3,7,8),true,(48921/500000)⟩, ⟨areaIndex (0,5,7),true,(224527/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(224299/1000000)⟩, ⟨areaIndex (1,2,7),true,(28131/200000)⟩, ⟨areaIndex (1,5,8),true,(7553/31250)⟩,
   ⟨areaIndex (0,5,8),true,(261489/1000000)⟩, ⟨areaIndex (2,3,8),true,(266799/1000000)⟩, ⟨areaIndex (1,3,7),true,(61343/500000)⟩,
   ⟨areaIndex (0,2,7),true,(72299/500000)⟩, ⟨areaIndex (1,2,5),true,(49327/200000)⟩, ⟨areaIndex (1,4,5),true,(423841/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 15,[20, 92, 87, 9, 15, 94, 39],⟨areaIndex (2,3,7),true,(53577/250000)⟩⟩, .regular ⟨.polynomial 46,[121, 88, 110, 20, 31, 92, 82],⟨areaIndex (1,4,8),true,(50669/500000)⟩⟩,
   .regular ⟨.polynomial 47,[23, 89, 87, 20, 94, 93, 18],⟨areaIndex (2,4,8),true,(77543/500000)⟩⟩, .regular ⟨.polynomial 19,[12, 35, 95],⟨areaIndex (0,2,8),true,(88423/250000)⟩⟩,
   .regular ⟨.polynomial 48,[33, 113, 27],⟨areaIndex (0,3,4),false,(152487/250000)⟩⟩, .regular ⟨.polynomial 21,[117, 37, 6],⟨areaIndex (0,3,8),true,(38367/125000)⟩⟩,
   .regular ⟨.polynomial 22,[115, 12, 30],⟨areaIndex (0,4,5),true,(28391/62500)⟩⟩, .regular ⟨.polynomial 49,[11, 42, 99],⟨areaIndex (1,2,8),true,(84331/250000)⟩⟩,
   .regular ⟨.polynomial 23,[16, 108, 42],⟨areaIndex (1,3,4),true,(6839/20000)⟩⟩, .regular ⟨.polynomial 50,[103, 101, 9],⟨areaIndex (2,5,8),true,(282153/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[97, 11, 10],⟨areaIndex (3,5,7),true,(57399/200000)⟩⟩, .regular ⟨.polynomial 51,[35, 96, 11],⟨areaIndex (4,5,7),true,(7223/25000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(7223/25000)⟩, ⟨areaIndex (3,5,7),true,(57399/200000)⟩, ⟨areaIndex (2,5,8),true,(282153/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(6839/20000)⟩, ⟨areaIndex (1,2,8),true,(84331/250000)⟩, ⟨areaIndex (0,4,5),true,(28391/62500)⟩,
   ⟨areaIndex (0,3,8),true,(38367/125000)⟩, ⟨areaIndex (0,3,4),false,(152487/250000)⟩, ⟨areaIndex (0,2,8),true,(88423/250000)⟩,
   ⟨areaIndex (2,4,8),true,(77543/500000)⟩, ⟨areaIndex (1,4,8),true,(50669/500000)⟩, ⟨areaIndex (2,3,7),true,(53577/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.support 52 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [4, 39] ⟨areaIndex (1,2,3),true,(3697/25000)⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (0,2,5),true,(28391/62500)⟩⟩,
   .regular ⟨.polynomial 28,[32],⟨areaIndex (3,4,5),false,(60927/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[96, 4, 17, 127, 136, 34],⟨areaIndex (1,3,7),true,(123627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[97, 103, 22, 10, 97],⟨areaIndex (0,5,8),false,(480201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[98, 104, 23, 11, 133, 35],⟨areaIndex (2,3,8),true,(134319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[99, 105, 24, 12, 4, 61],⟨areaIndex (2,5,8),false,(446859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[48, 20, 51, 131, 141, 6, 11],⟨areaIndex (1,2,7),true,(75959/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[100, 44, 26, 129, 51, 120, 23],⟨areaIndex (1,7,8),true,(1711/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[99, 42, 121, 1, 51, 17, 130],⟨areaIndex (0,7,8),true,(128021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[50, 114, 1, 2, 13, 120, 112],⟨areaIndex (3,4,7),true,(26329/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[50, 24, 2, 7, 142, 43, 29],⟨areaIndex (0,5,7),true,(61997/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(61997/250000)⟩, ⟨areaIndex (3,4,7),true,(26329/200000)⟩, ⟨areaIndex (0,7,8),true,(128021/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(1711/15625)⟩, ⟨areaIndex (1,2,7),true,(75959/500000)⟩, ⟨areaIndex (2,5,8),false,(446859/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(134319/500000)⟩, ⟨areaIndex (0,5,8),false,(480201/1000000)⟩, ⟨areaIndex (1,3,7),true,(123627/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(60927/200000)⟩, ⟨areaIndex (0,2,5),true,(28391/62500)⟩, ⟨areaIndex (1,2,3),true,(3697/25000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[67, 111, 14, 6, 146, 145, 143],⟨areaIndex (0,1,8),true,(27773/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[68, 112, 15, 7, 141, 106],⟨areaIndex (0,3,8),false,(490731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[69, 113, 16, 8, 105, 103],⟨areaIndex (1,2,8),false,(134171/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[70, 114, 17, 9, 14, 101],⟨areaIndex (1,3,8),false,(282727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[71, 115, 18, 10, 38, 47],⟨areaIndex (1,5,8),true,(122071/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[72, 116, 19, 11, 124, 120],⟨areaIndex (4,5,8),true,(10009/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[102, 18, 124, 51, 71, 15],⟨areaIndex (3,4,7),false,(136733/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[103, 1, 21, 28, 72, 16],⟨areaIndex (3,4,8),false,(12989/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[13, 32, 124, 126, 18, 28],⟨areaIndex (0,2,7),true,(168149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[14, 33, 125, 127, 128, 30],⟨areaIndex (2,4,7),true,(176711/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 34],⟨areaIndex (0,3,5),true,(45689/62500)⟩⟩, .regular ⟨.polynomial 31,[14, 35],⟨areaIndex (1,3,5),true,(712507/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(712507/1000000)⟩, ⟨areaIndex (0,3,5),true,(45689/62500)⟩, ⟨areaIndex (2,4,7),true,(176711/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(168149/1000000)⟩, ⟨areaIndex (3,4,8),false,(12989/62500)⟩, ⟨areaIndex (3,4,7),false,(136733/500000)⟩,
   ⟨areaIndex (4,5,8),true,(10009/100000)⟩, ⟨areaIndex (1,5,8),true,(122071/500000)⟩, ⟨areaIndex (1,3,8),false,(282727/500000)⟩,
   ⟨areaIndex (1,2,8),false,(134171/200000)⟩, ⟨areaIndex (0,3,8),false,(490731/1000000)⟩, ⟨areaIndex (0,1,8),true,(27773/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 32,[128, 37],⟨areaIndex (2,3,5),true,(174423/250000)⟩⟩, .regular ⟨.polynomial 33,[4, 15, 129],⟨areaIndex (0,2,8),true,(38917/100000)⟩⟩,
   .regular ⟨.polynomial 0,[119, 150, 14],⟨areaIndex (3,5,7),false,(539149/1000000)⟩⟩, .regular ⟨.polynomial 34,[151, 17, 40],⟨areaIndex (0,3,8),true,(318863/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[20, 140, 6],⟨areaIndex (1,2,4),true,(421629/1000000)⟩⟩, .regular ⟨.polynomial 37,[25, 141, 18],⟨areaIndex (1,3,4),true,(21767/62500)⟩⟩,
   .regular ⟨.polynomial 38,[40, 13, 12],⟨areaIndex (1,4,5),true,(44557/100000)⟩⟩, .regular ⟨.polynomial 53,[13, 128, 43],⟨areaIndex (4,5,7),true,(289243/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[166, 139, 30, 3, 126],⟨areaIndex (1,2,5),true,(290467/1000000)⟩⟩, .regular ⟨.polynomial 39,[31, 137, 7, 139, 26],⟨areaIndex (0,2,7),true,(175533/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[167, 35, 158, 10, 127],⟨areaIndex (1,3,7),true,(124577/1000000)⟩⟩, .regular ⟨.polynomial 7,[163, 134, 7, 10, 128],⟨areaIndex (2,3,8),true,(34863/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(34863/125000)⟩, ⟨areaIndex (1,3,7),true,(124577/1000000)⟩, ⟨areaIndex (0,2,7),true,(175533/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(290467/1000000)⟩, ⟨areaIndex (4,5,7),true,(289243/1000000)⟩, ⟨areaIndex (1,4,5),true,(44557/100000)⟩,
   ⟨areaIndex (1,3,4),true,(21767/62500)⟩, ⟨areaIndex (1,2,4),true,(421629/1000000)⟩, ⟨areaIndex (0,3,8),true,(318863/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(539149/1000000)⟩, ⟨areaIndex (0,2,8),true,(38917/100000)⟩, ⟨areaIndex (2,3,5),true,(174423/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 9,[34, 135, 13, 38, 91],⟨areaIndex (0,5,8),true,(273987/1000000)⟩⟩, .regular ⟨.polynomial 54,[2, 15, 149, 48, 18],⟨areaIndex (1,2,7),true,(76691/500000)⟩⟩,
   .regular ⟨.polynomial 55,[7, 162, 6, 171, 150, 15, 45],⟨areaIndex (1,5,7),true,(125539/500000)⟩⟩, .regular ⟨.polynomial 44,[50, 49, 143, 9, 3, 151, 129],⟨areaIndex (3,7,8),true,(51583/500000)⟩⟩,
   .regular ⟨.polynomial 45,[146, 50, 144, 9, 42, 152, 130],⟨areaIndex (5,7,8),true,(49687/500000)⟩⟩, .regular ⟨.polynomial 15,[18, 145, 140, 7, 13, 147, 36],⟨areaIndex (2,3,7),true,(9493/40000)⟩⟩,
   .regular ⟨.polynomial 46,[174, 141, 163, 18, 29, 145, 135],⟨areaIndex (1,4,8),true,(102309/1000000)⟩⟩, .regular ⟨.polynomial 47,[21, 142, 140, 18, 147, 146, 16],⟨areaIndex (2,4,8),true,(166871/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[42, 137, 19],⟨areaIndex (0,2,3),true,(271811/1000000)⟩⟩, .regular ⟨.polynomial 19,[11, 35, 149],⟨areaIndex (0,2,8),true,(198277/500000)⟩⟩,
   .regular ⟨.polynomial 48,[32, 167, 26],⟨areaIndex (0,3,4),false,(121111/200000)⟩⟩, .regular ⟨.polynomial 21,[171, 37, 7],⟨areaIndex (0,3,8),true,(324187/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(324187/1000000)⟩, ⟨areaIndex (0,3,4),false,(121111/200000)⟩, ⟨areaIndex (0,2,8),true,(198277/500000)⟩,
   ⟨areaIndex (0,2,3),true,(271811/1000000)⟩, ⟨areaIndex (2,4,8),true,(166871/1000000)⟩, ⟨areaIndex (1,4,8),true,(102309/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(9493/40000)⟩, ⟨areaIndex (5,7,8),true,(49687/500000)⟩, ⟨areaIndex (3,7,8),true,(51583/500000)⟩,
   ⟨areaIndex (1,5,7),true,(125539/500000)⟩, ⟨areaIndex (1,2,7),true,(76691/500000)⟩, ⟨areaIndex (0,5,8),true,(273987/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 22,[169, 11, 30],⟨areaIndex (0,4,5),true,(467077/1000000)⟩⟩, .regular ⟨.polynomial 49,[11, 40, 153],⟨areaIndex (1,2,8),true,(177943/500000)⟩⟩,
   .regular ⟨.polynomial 23,[15, 162, 39],⟨areaIndex (1,3,4),true,(174611/500000)⟩⟩, .regular ⟨.polynomial 50,[157, 155, 10],⟨areaIndex (2,5,8),true,(142687/500000)⟩⟩,
   .regular ⟨.polynomial 25,[151, 12, 11],⟨areaIndex (3,5,7),true,(14777/50000)⟩⟩, .regular ⟨.polynomial 51,[35, 150, 12],⟨areaIndex (4,5,7),true,(18279/62500)⟩⟩,
   .support 52 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [4, 38] ⟨areaIndex (1,2,3),true,(159173/1000000)⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (0,2,5),true,(467077/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[31],⟨areaIndex (3,4,5),false,(75577/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[150, 4, 45, 181, 190, 33],⟨areaIndex (1,3,7),true,(31511/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[151, 157, 21, 10, 151],⟨areaIndex (0,5,8),false,(9259/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[152, 158, 22, 11, 14, 34],⟨areaIndex (2,3,8),true,(142853/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(142853/500000)⟩, ⟨areaIndex (0,5,8),false,(9259/20000)⟩, ⟨areaIndex (1,3,7),true,(31511/250000)⟩,
   ⟨areaIndex (3,4,5),false,(75577/250000)⟩, ⟨areaIndex (0,2,5),true,(467077/1000000)⟩, ⟨areaIndex (1,2,3),true,(159173/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(18279/62500)⟩, ⟨areaIndex (3,5,7),true,(14777/50000)⟩, ⟨areaIndex (2,5,8),true,(142687/500000)⟩,
   ⟨areaIndex (1,3,4),true,(174611/500000)⟩, ⟨areaIndex (1,2,8),true,(177943/500000)⟩, ⟨areaIndex (0,4,5),true,(467077/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[153, 159, 23, 12, 4, 115],⟨areaIndex (2,5,8),false,(427727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[47, 21, 51, 185, 195, 6, 11],⟨areaIndex (1,2,7),true,(160083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[154, 44, 25, 183, 105, 174, 23],⟨areaIndex (1,7,8),true,(28179/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[153, 41, 175, 1, 50, 17, 184],⟨areaIndex (0,7,8),true,(26701/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[49, 168, 1, 2, 13, 174, 166],⟨areaIndex (3,4,7),true,(132791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[49, 25, 2, 7, 196, 42, 28],⟨areaIndex (0,5,7),true,(10421/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[121, 165, 14, 6, 200, 199, 197],⟨areaIndex (0,1,8),true,(111299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[122, 166, 15, 7, 22, 160],⟨areaIndex (0,3,8),false,(4851/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[123, 167, 16, 8, 159, 157],⟨areaIndex (1,2,8),false,(167641/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[124, 168, 17, 9, 14, 155],⟨areaIndex (1,3,8),false,(28039/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[125, 169, 18, 10, 37, 46],⟨areaIndex (1,5,8),true,(126981/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[126, 170, 19, 11, 126],⟨areaIndex (2,3,8),false,(264313/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(264313/500000)⟩, ⟨areaIndex (1,5,8),true,(126981/500000)⟩, ⟨areaIndex (1,3,8),false,(28039/50000)⟩,
   ⟨areaIndex (1,2,8),false,(167641/250000)⟩, ⟨areaIndex (0,3,8),false,(4851/10000)⟩, ⟨areaIndex (0,1,8),true,(111299/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(10421/40000)⟩, ⟨areaIndex (3,4,7),true,(132791/1000000)⟩, ⟨areaIndex (0,7,8),true,(26701/200000)⟩,
   ⟨areaIndex (1,7,8),true,(28179/250000)⟩, ⟨areaIndex (1,2,7),true,(160083/1000000)⟩, ⟨areaIndex (2,5,8),false,(427727/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[127, 171, 20, 12, 179, 175],⟨areaIndex (4,5,8),true,(5021/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[157, 19, 179, 51, 126, 16],⟨areaIndex (3,4,7),false,(13649/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[158, 1, 22, 30, 127, 17],⟨areaIndex (3,4,8),false,(206247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[14, 34, 179, 181, 19, 29],⟨areaIndex (0,2,7),true,(187777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[15, 35, 180, 182, 183, 32],⟨areaIndex (2,4,7),true,(187177/1000000)⟩⟩, .regular ⟨.polynomial 30,[13, 36],⟨areaIndex (0,3,5),true,(739729/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 37],⟨areaIndex (1,3,5),true,(35947/50000)⟩⟩, .regular ⟨.polynomial 32,[183, 39],⟨areaIndex (2,3,5),true,(87877/125000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 16, 184],⟨areaIndex (0,2,8),true,(207141/500000)⟩⟩, .regular ⟨.polynomial 0,[174, 205, 15],⟨areaIndex (3,5,7),false,(131653/250000)⟩⟩,
   .regular ⟨.polynomial 34,[206, 18, 42],⟨areaIndex (0,3,8),true,(329671/1000000)⟩⟩, .regular ⟨.polynomial 35,[21, 195, 6],⟨areaIndex (1,2,4),true,(22013/50000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(22013/50000)⟩, ⟨areaIndex (0,3,8),true,(329671/1000000)⟩, ⟨areaIndex (3,5,7),false,(131653/250000)⟩,
   ⟨areaIndex (0,2,8),true,(207141/500000)⟩, ⟨areaIndex (2,3,5),true,(87877/125000)⟩, ⟨areaIndex (1,3,5),true,(35947/50000)⟩,
   ⟨areaIndex (0,3,5),true,(739729/1000000)⟩, ⟨areaIndex (2,4,7),true,(187177/1000000)⟩, ⟨areaIndex (0,2,7),true,(187777/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(206247/1000000)⟩, ⟨areaIndex (3,4,7),false,(13649/50000)⟩, ⟨areaIndex (4,5,8),true,(5021/50000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 37,[26, 196, 19],⟨areaIndex (1,3,4),true,(70367/200000)⟩⟩, .regular ⟨.polynomial 38,[42, 14, 12],⟨areaIndex (1,4,5),true,(456691/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[13, 183, 45],⟨areaIndex (4,5,7),true,(146397/500000)⟩⟩, .regular ⟨.polynomial 4,[221, 194, 31, 3, 181],⟨areaIndex (1,2,5),true,(30647/100000)⟩⟩,
   .regular ⟨.polynomial 39,[32, 192, 7, 194, 27],⟨areaIndex (0,2,7),true,(11977/62500)⟩⟩, .regular ⟨.polynomial 5,[222, 36, 213, 10, 182],⟨areaIndex (1,3,7),true,(31681/250000)⟩⟩,
   .regular ⟨.polynomial 7,[45, 189, 7, 10, 183],⟨areaIndex (2,3,8),true,(18253/62500)⟩⟩, .regular ⟨.polynomial 9,[35, 190, 13, 39, 146],⟨areaIndex (0,5,8),true,(70159/250000)⟩⟩,
   .regular ⟨.polynomial 54,[2, 15, 204, 50, 18],⟨areaIndex (1,2,7),true,(33549/200000)⟩⟩, .regular ⟨.polynomial 55,[7, 217, 6, 226, 205, 15, 46],⟨areaIndex (1,5,7),true,(256831/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 30, 193, 5, 42, 218, 22],⟨areaIndex (0,5,7),true,(52293/200000)⟩⟩, .regular ⟨.polynomial 44,[53, 52, 199, 10, 4, 207, 185],⟨areaIndex (3,7,8),true,(13559/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(13559/125000)⟩, ⟨areaIndex (0,5,7),true,(52293/200000)⟩, ⟨areaIndex (1,5,7),true,(256831/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(33549/200000)⟩, ⟨areaIndex (0,5,8),true,(70159/250000)⟩, ⟨areaIndex (2,3,8),true,(18253/62500)⟩,
   ⟨areaIndex (1,3,7),true,(31681/250000)⟩, ⟨areaIndex (0,2,7),true,(11977/62500)⟩, ⟨areaIndex (1,2,5),true,(30647/100000)⟩,
   ⟨areaIndex (4,5,7),true,(146397/500000)⟩, ⟨areaIndex (1,4,5),true,(456691/1000000)⟩, ⟨areaIndex (1,3,4),true,(70367/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 45,[202, 53, 200, 10, 44, 208, 186],⟨areaIndex (5,7,8),true,(101209/1000000)⟩⟩, .regular ⟨.polynomial 15,[19, 201, 196, 8, 14, 203, 38],⟨areaIndex (2,3,7),true,(253323/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[21, 197, 195, 18, 202, 201, 16],⟨areaIndex (2,4,8),true,(2713/15625)⟩⟩, .regular ⟨.polynomial 57,[232, 12, 21, 211, 230, 34, 185],⟨areaIndex (0,4,7),true,(126647/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[233, 27, 21, 221, 231, 202, 193],⟨areaIndex (1,4,8),true,(322/3125)⟩⟩, .regular ⟨.polynomial 56,[45, 194, 21],⟨areaIndex (0,2,3),true,(72489/250000)⟩⟩,
   .regular ⟨.polynomial 19,[13, 38, 206],⟨areaIndex (0,2,8),true,(418137/1000000)⟩⟩, .regular ⟨.polynomial 48,[35, 224, 28],⟨areaIndex (0,3,4),false,(598347/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[228, 40, 8],⟨areaIndex (0,3,8),true,(334977/1000000)⟩⟩, .regular ⟨.polynomial 22,[226, 13, 32],⟨areaIndex (0,4,5),true,(59257/125000)⟩⟩,
   .regular ⟨.polynomial 49,[13, 43, 210],⟨areaIndex (1,2,8),true,(373461/1000000)⟩⟩, .regular ⟨.polynomial 23,[17, 219, 42],⟨areaIndex (1,3,4),true,(70503/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(70503/200000)⟩, ⟨areaIndex (1,2,8),true,(373461/1000000)⟩, ⟨areaIndex (0,4,5),true,(59257/125000)⟩,
   ⟨areaIndex (0,3,8),true,(334977/1000000)⟩, ⟨areaIndex (0,3,4),false,(598347/1000000)⟩, ⟨areaIndex (0,2,8),true,(418137/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(72489/250000)⟩, ⟨areaIndex (1,4,8),true,(322/3125)⟩, ⟨areaIndex (0,4,7),true,(126647/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(2713/15625)⟩, ⟨areaIndex (2,3,7),true,(253323/1000000)⟩, ⟨areaIndex (5,7,8),true,(101209/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 50,[214, 212, 11],⟨areaIndex (2,5,8),true,(287209/1000000)⟩⟩, .regular ⟨.polynomial 25,[208, 13, 12],⟨areaIndex (3,5,7),true,(302681/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[37, 207, 13],⟨areaIndex (4,5,7),true,(294629/1000000)⟩⟩, .support 52 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [4, 41] ⟨areaIndex (1,2,3),true,(8437/50000)⟩,
   .regular ⟨.polynomial 27,[6],⟨areaIndex (0,2,5),true,(59257/125000)⟩⟩, .regular ⟨.polynomial 28,[33],⟨areaIndex (3,4,5),false,(37123/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[207, 4, 19, 238, 10, 8],⟨areaIndex (0,4,7),false,(279259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,5, false⟩,[208, 5, 20, 239, 208],⟨areaIndex (0,5,7),false,(60557/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[209, 6, 21, 240, 249, 37],⟨areaIndex (1,3,7),true,(127951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,5, false⟩,[210, 7, 22, 241, 248, 203],⟨areaIndex (1,5,7),false,(6413/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[211, 217, 26, 13, 211],⟨areaIndex (0,5,8),false,(1413/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[212, 218, 27, 14, 17, 39],⟨areaIndex (2,3,8),true,(298203/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(298203/1000000)⟩, ⟨areaIndex (0,5,8),false,(1413/3125)⟩, ⟨areaIndex (1,5,7),false,(6413/12500)⟩,
   ⟨areaIndex (1,3,7),true,(127951/1000000)⟩, ⟨areaIndex (0,5,7),false,(60557/125000)⟩, ⟨areaIndex (0,4,7),false,(279259/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(37123/125000)⟩, ⟨areaIndex (0,2,5),true,(59257/125000)⟩, ⟨areaIndex (1,2,3),true,(8437/50000)⟩,
   ⟨areaIndex (4,5,7),true,(294629/1000000)⟩, ⟨areaIndex (3,5,7),true,(302681/1000000)⟩, ⟨areaIndex (2,5,8),true,(287209/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[213, 219, 28, 15, 7, 175],⟨areaIndex (2,5,8),false,(41587/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,5, true⟩,[214, 220, 29, 16, 214],⟨areaIndex (3,5,8),false,(66131/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, true⟩,[54, 26, 58, 246, 215, 0],⟨areaIndex (3,5,7),false,(519893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[215, 50, 31, 244, 166, 235, 29],⟨areaIndex (1,7,8),true,(1772/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[214, 47, 236, 31, 57, 21, 245],⟨areaIndex (0,7,8),true,(68193/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[56, 229, 1, 32, 17, 235, 227],⟨areaIndex (3,4,7),true,(133291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[56, 30, 2, 9, 257, 48, 34],⟨areaIndex (0,5,7),true,(266601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[182, 226, 18, 7, 261, 260, 258],⟨areaIndex (0,1,8),true,(13927/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[183, 227, 19, 8, 26, 221],⟨areaIndex (0,3,8),false,(240729/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,7, true⟩,[184, 228, 20, 9, 40, 253, 13],⟨areaIndex (0,7,8),false,(232277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[185, 229, 21, 10, 18, 216],⟨areaIndex (1,3,8),false,(111559/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[186, 230, 22, 11, 43, 52],⟨areaIndex (1,5,8),true,(129541/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(129541/500000)⟩, ⟨areaIndex (1,3,8),false,(111559/200000)⟩, ⟨areaIndex (0,7,8),false,(232277/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(240729/500000)⟩, ⟨areaIndex (0,1,8),true,(13927/125000)⟩, ⟨areaIndex (0,5,7),true,(266601/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(133291/1000000)⟩, ⟨areaIndex (0,7,8),true,(68193/500000)⟩, ⟨areaIndex (1,7,8),true,(1772/15625)⟩,
   ⟨areaIndex (3,5,7),false,(519893/1000000)⟩, ⟨areaIndex (3,5,8),false,(66131/250000)⟩, ⟨areaIndex (2,5,8),false,(41587/100000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[187, 231, 23, 12, 187],⟨areaIndex (2,3,8),false,(526791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[188, 232, 24, 13, 240, 236],⟨areaIndex (4,5,8),true,(100609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[218, 23, 240, 57, 187, 20],⟨areaIndex (3,4,7),false,(54361/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[219, 1, 26, 36, 188, 21],⟨areaIndex (3,4,8),false,(204533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[15, 39, 240, 242, 23, 33],⟨areaIndex (0,2,7),true,(99759/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[16, 40, 241, 243, 244, 38],⟨areaIndex (2,4,7),true,(97013/500000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 41],⟨areaIndex (0,3,5),true,(148889/200000)⟩⟩, .regular ⟨.polynomial 31,[15, 42],⟨areaIndex (1,3,5),true,(721467/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[244, 44],⟨areaIndex (2,3,5),true,(354161/500000)⟩⟩, .regular ⟨.polynomial 33,[4, 16, 245],⟨areaIndex (0,2,8),true,(53613/125000)⟩⟩,
   .regular ⟨.polynomial 34,[266, 17, 46],⟨areaIndex (0,3,8),true,(168929/500000)⟩⟩, .regular ⟨.polynomial 37,[26, 255, 17],⟨areaIndex (1,3,4),true,(177121/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(177121/500000)⟩, ⟨areaIndex (0,3,8),true,(168929/500000)⟩, ⟨areaIndex (0,2,8),true,(53613/125000)⟩,
   ⟨areaIndex (2,3,5),true,(354161/500000)⟩, ⟨areaIndex (1,3,5),true,(721467/1000000)⟩, ⟨areaIndex (0,3,5),true,(148889/200000)⟩,
   ⟨areaIndex (2,4,7),true,(97013/500000)⟩, ⟨areaIndex (0,2,7),true,(99759/500000)⟩, ⟨areaIndex (3,4,8),false,(204533/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(54361/200000)⟩, ⟨areaIndex (4,5,8),true,(100609/1000000)⟩, ⟨areaIndex (2,3,8),false,(526791/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 38,[43, 12, 10],⟨areaIndex (1,4,5),true,(462731/1000000)⟩⟩, .regular ⟨.polynomial 53,[11, 242, 48],⟨areaIndex (4,5,7),true,(147409/500000)⟩⟩,
   .regular ⟨.polynomial 39,[33, 250, 4, 252, 25],⟨areaIndex (0,2,7),true,(100963/500000)⟩⟩, .regular ⟨.polynomial 5,[280, 37, 271, 7, 240],⟨areaIndex (1,3,7),true,(64109/500000)⟩⟩,
   .regular ⟨.polynomial 9,[35, 247, 9, 39, 203],⟨areaIndex (0,5,8),true,(142171/500000)⟩⟩, .regular ⟨.polynomial 58,[34, 31, 22, 261, 3],⟨areaIndex (0,1,7),false,(200933/500000)⟩⟩,
   .regular ⟨.polynomial 11,[274, 4, 50, 40, 34],⟨areaIndex (3,4,7),true,(67861/500000)⟩⟩, .regular ⟨.polynomial 54,[3, 13, 263, 53, 16],⟨areaIndex (1,2,7),true,(178203/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[10, 251, 9, 43, 33],⟨areaIndex (2,3,8),true,(302821/1000000)⟩⟩, .regular ⟨.polynomial 55,[8, 277, 7, 286, 265, 14, 49],⟨areaIndex (1,5,7),true,(65527/250000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 29, 253, 7, 45, 278, 21],⟨areaIndex (0,5,7),true,(33717/125000)⟩⟩, .regular ⟨.polynomial 44,[57, 54, 259, 11, 2, 267, 245],⟨areaIndex (3,7,8),true,(281/2500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(281/2500)⟩, ⟨areaIndex (0,5,7),true,(33717/125000)⟩, ⟨areaIndex (1,5,7),true,(65527/250000)⟩,
   ⟨areaIndex (2,3,8),true,(302821/1000000)⟩, ⟨areaIndex (1,2,7),true,(178203/1000000)⟩, ⟨areaIndex (3,4,7),true,(67861/500000)⟩,
   ⟨areaIndex (0,1,7),false,(200933/500000)⟩, ⟨areaIndex (0,5,8),true,(142171/500000)⟩, ⟨areaIndex (1,3,7),true,(64109/500000)⟩,
   ⟨areaIndex (0,2,7),true,(100963/500000)⟩, ⟨areaIndex (4,5,7),true,(147409/500000)⟩, ⟨areaIndex (1,4,5),true,(462731/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 45,[262, 55, 260, 11, 47, 268, 246],⟨areaIndex (5,7,8),true,(102241/1000000)⟩⟩, .regular ⟨.polynomial 15,[18, 261, 256, 10, 14, 263, 38],⟨areaIndex (2,3,7),true,(264139/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[20, 257, 255, 17, 262, 261, 35],⟨areaIndex (2,4,8),true,(3561/20000)⟩⟩, .regular ⟨.polynomial 60,[293, 13, 46, 271, 290, 21, 44],⟨areaIndex (1,2,5),true,(80167/250000)⟩⟩,
   .regular ⟨.polynomial 57,[293, 14, 21, 272, 291, 9, 246],⟨areaIndex (0,4,7),true,(5107/40000)⟩⟩, .regular ⟨.polynomial 17,[294, 27, 21, 282, 292, 263, 254],⟨areaIndex (1,4,8),true,(5167/50000)⟩⟩,
   .regular ⟨.polynomial 56,[49, 255, 21],⟨areaIndex (0,2,3),true,(302241/1000000)⟩⟩, .regular ⟨.polynomial 19,[16, 38, 267],⟨areaIndex (0,2,8),true,(26957/62500)⟩⟩,
   .regular ⟨.polynomial 48,[35, 285, 28],⟨areaIndex (0,3,4),false,(592991/1000000)⟩⟩, .regular ⟨.polynomial 21,[289, 40, 9],⟨areaIndex (0,3,8),true,(170893/500000)⟩⟩,
   .regular ⟨.polynomial 22,[287, 17, 32],⟨areaIndex (0,4,5),true,(477951/1000000)⟩⟩, .regular ⟨.polynomial 49,[15, 43, 271],⟨areaIndex (1,2,8),true,(384611/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(384611/1000000)⟩, ⟨areaIndex (0,4,5),true,(477951/1000000)⟩, ⟨areaIndex (0,3,8),true,(170893/500000)⟩,
   ⟨areaIndex (0,3,4),false,(592991/1000000)⟩, ⟨areaIndex (0,2,8),true,(26957/62500)⟩, ⟨areaIndex (0,2,3),true,(302241/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(5167/50000)⟩, ⟨areaIndex (0,4,7),true,(5107/40000)⟩, ⟨areaIndex (1,2,5),true,(80167/250000)⟩,
   ⟨areaIndex (2,4,8),true,(3561/20000)⟩, ⟨areaIndex (2,3,7),true,(264139/1000000)⟩, ⟨areaIndex (5,7,8),true,(102241/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 50,[274, 272, 11],⟨areaIndex (2,5,8),true,(288241/1000000)⟩⟩, .regular ⟨.polynomial 25,[268, 13, 12],⟨areaIndex (3,5,7),true,(307641/1000000)⟩⟩,
   .support 61 ⟨areaIndex (0,1,8), areaIndex (0,1,7), areaIndex (0,7,8), (1023/1000)⟩ [40, 20] ⟨areaIndex (0,1,8),false,(191279/500000)⟩, .support 52 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [3, 40] ⟨areaIndex (1,2,3),true,(1749/10000)⟩,
   .regular ⟨.polynomial 27,[5],⟨areaIndex (0,2,5),true,(477951/1000000)⟩⟩, .regular ⟨.polynomial 28,[32],⟨areaIndex (3,4,5),false,(145839/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[267, 4, 19, 298, 9, 7],⟨areaIndex (0,4,7),false,(272557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,5, false⟩,[268, 5, 20, 299, 268],⟨areaIndex (0,5,7),false,(59937/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[269, 6, 21, 300, 309, 36],⟨areaIndex (1,3,7),true,(12907/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,5, false⟩,[270, 7, 22, 301, 308, 263],⟨areaIndex (1,5,7),false,(101387/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[271, 277, 29, 12, 271],⟨areaIndex (0,5,8),false,(445351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[272, 278, 30, 13, 16, 38],⟨areaIndex (2,3,8),true,(307001/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(307001/1000000)⟩, ⟨areaIndex (0,5,8),false,(445351/1000000)⟩, ⟨areaIndex (1,5,7),false,(101387/200000)⟩,
   ⟨areaIndex (1,3,7),true,(12907/100000)⟩, ⟨areaIndex (0,5,7),false,(59937/125000)⟩, ⟨areaIndex (0,4,7),false,(272557/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(145839/500000)⟩, ⟨areaIndex (0,2,5),true,(477951/1000000)⟩, ⟨areaIndex (1,2,3),true,(1749/10000)⟩,
   ⟨areaIndex (0,1,8),false,(191279/500000)⟩, ⟨areaIndex (3,5,7),true,(307641/1000000)⟩, ⟨areaIndex (2,5,8),true,(288241/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[273, 279, 31, 14, 7, 235],⟨areaIndex (2,5,8),false,(408441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,5, true⟩,[274, 280, 32, 15, 274],⟨areaIndex (3,5,8),false,(254009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, true⟩,[53, 26, 57, 306, 275, 0],⟨areaIndex (3,5,7),false,(50987/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[275, 49, 34, 304, 226, 295, 29],⟨areaIndex (1,7,8),true,(57021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[274, 46, 296, 32, 56, 20, 305],⟨areaIndex (0,7,8),true,(34539/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[240, 15, 291, 27, 238, 11],⟨areaIndex (3,4,7),false,(135227/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[241, 285, 17, 6, 320, 319, 317],⟨areaIndex (0,1,8),true,(55741/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[242, 286, 18, 7, 24, 280],⟨areaIndex (0,3,8),false,(479197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,7, true⟩,[243, 287, 19, 8, 41, 312, 12],⟨areaIndex (0,7,8),false,(227689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[244, 288, 20, 9, 17, 275],⟨areaIndex (1,3,8),false,(556037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[245, 289, 21, 10, 30, 50],⟨areaIndex (1,5,8),true,(262159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,7, true⟩,[246, 290, 22, 11, 39, 14, 13],⟨areaIndex (1,7,8),false,(58641/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,7,8),false,(58641/250000)⟩, ⟨areaIndex (1,5,8),true,(262159/1000000)⟩, ⟨areaIndex (1,3,8),false,(556037/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(227689/1000000)⟩, ⟨areaIndex (0,3,8),false,(479197/1000000)⟩, ⟨areaIndex (0,1,8),true,(55741/500000)⟩,
   ⟨areaIndex (3,4,7),false,(135227/500000)⟩, ⟨areaIndex (0,7,8),true,(34539/250000)⟩, ⟨areaIndex (1,7,8),true,(57021/500000)⟩,
   ⟨areaIndex (3,5,7),false,(50987/100000)⟩, ⟨areaIndex (3,5,8),false,(254009/1000000)⟩, ⟨areaIndex (2,5,8),false,(408441/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[247, 291, 23, 12, 247],⟨areaIndex (2,3,8),false,(525759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[248, 292, 24, 13, 300, 296],⟨areaIndex (4,5,8),true,(50357/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[278, 0, 25, 35, 247, 20],⟨areaIndex (3,4,8),false,(101529/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[14, 38, 299, 301, 22, 31],⟨areaIndex (0,2,7),true,(103517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[15, 39, 300, 302, 303, 37],⟨areaIndex (2,4,7),true,(198561/1000000)⟩⟩, .regular ⟨.polynomial 30,[12, 40],⟨areaIndex (0,3,5),true,(747247/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[14, 41],⟨areaIndex (1,3,5),true,(723133/1000000)⟩⟩, .regular ⟨.polynomial 32,[303, 43],⟨areaIndex (2,3,5),true,(2849/4000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 15, 304],⟨areaIndex (0,2,8),true,(43819/100000)⟩⟩, .regular ⟨.polynomial 34,[325, 16, 45],⟨areaIndex (0,3,8),true,(85889/250000)⟩⟩,
   .regular ⟨.polynomial 37,[25, 314, 51],⟨areaIndex (1,3,4),true,(11181/31250)⟩⟩, .regular ⟨.polynomial 38,[41, 12, 9],⟨areaIndex (1,4,5),true,(466213/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(466213/1000000)⟩, ⟨areaIndex (1,3,4),true,(11181/31250)⟩, ⟨areaIndex (0,3,8),true,(85889/250000)⟩,
   ⟨areaIndex (0,2,8),true,(43819/100000)⟩, ⟨areaIndex (2,3,5),true,(2849/4000)⟩, ⟨areaIndex (1,3,5),true,(723133/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(747247/1000000)⟩, ⟨areaIndex (2,4,7),true,(198561/1000000)⟩, ⟨areaIndex (0,2,7),true,(103517/500000)⟩,
   ⟨areaIndex (3,4,8),false,(101529/500000)⟩, ⟨areaIndex (4,5,8),true,(50357/500000)⟩, ⟨areaIndex (2,3,8),false,(525759/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 53,[10, 301, 47],⟨areaIndex (4,5,7),true,(59191/200000)⟩⟩, .regular ⟨.polynomial 39,[32, 309, 4, 311, 24],⟨areaIndex (0,2,7),true,(1043/5000)⟩⟩,
   .regular ⟨.polynomial 5,[339, 36, 330, 7, 299],⟨areaIndex (1,3,7),true,(64623/500000)⟩⟩, .regular ⟨.polynomial 9,[34, 306, 9, 38, 262],⟨areaIndex (0,5,8),true,(286479/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[332, 3, 47, 38, 32],⟨areaIndex (3,4,7),true,(34829/250000)⟩⟩, .regular ⟨.polynomial 54,[2, 12, 321, 51, 23],⟨areaIndex (1,2,7),true,(185717/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[9, 309, 8, 41, 31],⟨areaIndex (2,3,8),true,(313861/1000000)⟩⟩, .regular ⟨.polynomial 55,[7, 335, 6, 344, 323, 13, 46],⟨areaIndex (1,5,7),true,(265751/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 27, 311, 6, 43, 336, 19],⟨areaIndex (0,5,7),true,(55009/200000)⟩⟩, .regular ⟨.polynomial 44,[55, 51, 317, 10, 2, 325, 303],⟨areaIndex (3,7,8),true,(115687/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[320, 52, 318, 10, 45, 326, 304],⟨areaIndex (5,7,8),true,(51409/500000)⟩⟩, .regular ⟨.polynomial 15,[17, 319, 314, 9, 13, 321, 36],⟨areaIndex (2,3,7),true,(135673/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(135673/500000)⟩, ⟨areaIndex (5,7,8),true,(51409/500000)⟩, ⟨areaIndex (3,7,8),true,(115687/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(55009/200000)⟩, ⟨areaIndex (1,5,7),true,(265751/1000000)⟩, ⟨areaIndex (2,3,8),true,(313861/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(185717/1000000)⟩, ⟨areaIndex (3,4,7),true,(34829/250000)⟩, ⟨areaIndex (0,5,8),true,(286479/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(64623/500000)⟩, ⟨areaIndex (0,2,7),true,(1043/5000)⟩, ⟨areaIndex (4,5,7),true,(59191/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 47,[19, 315, 313, 16, 320, 319, 33],⟨areaIndex (2,4,8),true,(91547/500000)⟩⟩, .regular ⟨.polynomial 60,[351, 12, 44, 329, 348, 20, 42],⟨areaIndex (1,2,5),true,(165909/500000)⟩⟩,
   .regular ⟨.polynomial 57,[351, 13, 20, 330, 349, 9, 304],⟨areaIndex (0,4,7),true,(128449/1000000)⟩⟩, .regular ⟨.polynomial 17,[352, 25, 20, 340, 350, 321, 312],⟨areaIndex (1,4,8),true,(51767/500000)⟩⟩,
   .regular ⟨.polynomial 56,[47, 313, 20],⟨areaIndex (0,2,3),true,(19379/62500)⟩⟩, .regular ⟨.polynomial 19,[15, 36, 325],⟨areaIndex (0,2,8),true,(109939/250000)⟩⟩,
   .regular ⟨.polynomial 48,[34, 343, 27],⟨areaIndex (0,3,4),false,(117851/200000)⟩⟩, .regular ⟨.polynomial 21,[347, 38, 9],⟨areaIndex (0,3,8),true,(346843/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[345, 16, 30],⟨areaIndex (0,4,5),true,(480193/1000000)⟩⟩, .regular ⟨.polynomial 49,[15, 41, 329],⟨areaIndex (1,2,8),true,(392759/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[332, 330, 11],⟨areaIndex (2,5,8),true,(144409/500000)⟩⟩, .regular ⟨.polynomial 25,[326, 13, 12],⟨areaIndex (3,5,7),true,(62301/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(62301/200000)⟩, ⟨areaIndex (2,5,8),true,(144409/500000)⟩, ⟨areaIndex (1,2,8),true,(392759/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(480193/1000000)⟩, ⟨areaIndex (0,3,8),true,(346843/1000000)⟩, ⟨areaIndex (0,3,4),false,(117851/200000)⟩,
   ⟨areaIndex (0,2,8),true,(109939/250000)⟩, ⟨areaIndex (0,2,3),true,(19379/62500)⟩, ⟨areaIndex (1,4,8),true,(51767/500000)⟩,
   ⟨areaIndex (0,4,7),true,(128449/1000000)⟩, ⟨areaIndex (1,2,5),true,(165909/500000)⟩, ⟨areaIndex (2,4,8),true,(91547/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.support 62 ⟨areaIndex (0,1,7), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [36, 57] ⟨areaIndex (0,1,7),false,(187339/500000)⟩, .support 61 ⟨areaIndex (0,1,8), areaIndex (0,1,7), areaIndex (0,7,8), (1023/1000)⟩ [40, 0] ⟨areaIndex (0,1,8),false,(14371/40000)⟩,
   .support 52 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [4, 40] ⟨areaIndex (1,2,3),true,(2241/12500)⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (0,2,5),true,(480193/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[32],⟨areaIndex (3,4,5),false,(1151/4000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,5, false⟩,[326, 5, 20, 357, 326],⟨areaIndex (0,5,7),false,(29727/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[327, 6, 21, 358, 367, 35],⟨areaIndex (1,3,7),true,(129909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,5, false⟩,[328, 7, 22, 359, 366, 321],⟨areaIndex (1,5,7),false,(25109/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[329, 335, 28, 12, 329],⟨areaIndex (0,5,8),false,(220147/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[330, 336, 29, 13, 5, 292],⟨areaIndex (2,5,8),false,(402993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,5, true⟩,[331, 337, 30, 14, 331],⟨areaIndex (3,5,8),false,(49363/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, true⟩,[51, 25, 54, 363, 332, 0],⟨areaIndex (3,5,7),false,(125869/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(125869/250000)⟩, ⟨areaIndex (3,5,8),false,(49363/200000)⟩, ⟨areaIndex (2,5,8),false,(402993/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(220147/500000)⟩, ⟨areaIndex (1,5,7),false,(25109/50000)⟩, ⟨areaIndex (1,3,7),true,(129909/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(29727/62500)⟩, ⟨areaIndex (3,4,5),false,(1151/4000)⟩, ⟨areaIndex (0,2,5),true,(480193/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(2241/12500)⟩, ⟨areaIndex (0,1,8),false,(14371/40000)⟩, ⟨areaIndex (0,1,7),false,(187339/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[332, 46, 32, 361, 283, 352, 28],⟨areaIndex (1,7,8),true,(114479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[331, 44, 353, 31, 54, 19, 362],⟨areaIndex (0,7,8),true,(139293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[297, 14, 348, 26, 295, 9],⟨areaIndex (3,4,7),false,(53833/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[298, 342, 16, 32, 377, 376, 374],⟨areaIndex (0,1,8),true,(111519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[299, 343, 17, 33, 23, 337],⟨areaIndex (0,3,8),false,(95567/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,7, true⟩,[300, 344, 18, 34, 39, 369, 11],⟨areaIndex (0,7,8),false,(224403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[301, 345, 19, 35, 15, 332],⟨areaIndex (1,3,8),false,(277479/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[302, 346, 20, 36, 29, 48],⟨areaIndex (1,5,8),true,(66073/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,7, true⟩,[303, 347, 21, 37, 38, 13, 12],⟨areaIndex (1,7,8),false,(230369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[304, 348, 22, 38, 304],⟨areaIndex (2,3,8),false,(262591/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[305, 349, 23, 39, 357, 353],⟨areaIndex (4,5,8),true,(50387/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[335, 0, 24, 34, 304, 18],⟨areaIndex (3,4,8),false,(5049/25000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(5049/25000)⟩, ⟨areaIndex (4,5,8),true,(50387/500000)⟩, ⟨areaIndex (2,3,8),false,(262591/500000)⟩,
   ⟨areaIndex (1,7,8),false,(230369/1000000)⟩, ⟨areaIndex (1,5,8),true,(66073/250000)⟩, ⟨areaIndex (1,3,8),false,(277479/500000)⟩,
   ⟨areaIndex (0,7,8),false,(224403/1000000)⟩, ⟨areaIndex (0,3,8),false,(95567/200000)⟩, ⟨areaIndex (0,1,8),true,(111519/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(53833/200000)⟩, ⟨areaIndex (0,7,8),true,(139293/1000000)⟩, ⟨areaIndex (1,7,8),true,(114479/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[14, 37, 356, 358, 20, 30],⟨areaIndex (0,2,7),true,(212299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[15, 38, 357, 359, 360, 36],⟨areaIndex (2,4,7),true,(202409/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 39],⟨areaIndex (0,3,5),true,(748961/1000000)⟩⟩, .regular ⟨.polynomial 31,[14, 40],⟨areaIndex (1,3,5),true,(724147/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[360, 42],⟨areaIndex (2,3,5),true,(715537/1000000)⟩⟩, .regular ⟨.polynomial 33,[4, 15, 361],⟨areaIndex (0,2,8),true,(27787/62500)⟩⟩,
   .regular ⟨.polynomial 34,[382, 16, 44],⟨areaIndex (0,3,8),true,(17399/50000)⟩⟩, .regular ⟨.polynomial 36,[49, 18, 363],⟨areaIndex (1,2,8),true,(98299/250000)⟩⟩,
   .regular ⟨.polynomial 37,[25, 372, 51],⟨areaIndex (1,3,4),true,(14489/40000)⟩⟩, .regular ⟨.polynomial 63,[26, 20, 47],⟨areaIndex (1,3,8),true,(14403/40000)⟩⟩,
   .regular ⟨.polynomial 38,[42, 14, 11],⟨areaIndex (1,4,5),true,(2343/5000)⟩⟩, .regular ⟨.polynomial 53,[12, 360, 48],⟨areaIndex (4,5,7),true,(18537/62500)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(18537/62500)⟩, ⟨areaIndex (1,4,5),true,(2343/5000)⟩, ⟨areaIndex (1,3,8),true,(14403/40000)⟩,
   ⟨areaIndex (1,3,4),true,(14489/40000)⟩, ⟨areaIndex (1,2,8),true,(98299/250000)⟩, ⟨areaIndex (0,3,8),true,(17399/50000)⟩,
   ⟨areaIndex (0,2,8),true,(27787/62500)⟩, ⟨areaIndex (2,3,5),true,(715537/1000000)⟩, ⟨areaIndex (1,3,5),true,(724147/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(748961/1000000)⟩, ⟨areaIndex (2,4,7),true,(202409/1000000)⟩, ⟨areaIndex (0,2,7),true,(212299/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 39,[32, 368, 6, 370, 26],⟨areaIndex (0,2,7),true,(42683/200000)⟩⟩, .regular ⟨.polynomial 5,[398, 37, 389, 9, 358],⟨areaIndex (1,3,7),true,(4063/31250)⟩⟩,
   .regular ⟨.polynomial 9,[34, 365, 11, 39, 321],⟨areaIndex (0,5,8),true,(28773/100000)⟩⟩, .regular ⟨.polynomial 11,[391, 3, 48, 39, 33],⟨areaIndex (3,4,7),true,(142117/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[2, 14, 380, 52, 25],⟨areaIndex (1,2,7),true,(47881/250000)⟩⟩, .regular ⟨.polynomial 59,[11, 368, 10, 42, 32],⟨areaIndex (2,3,8),true,(32217/100000)⟩⟩,
   .regular ⟨.polynomial 64,[10, 369, 8, 43, 20],⟨areaIndex (1,5,8),true,(133823/500000)⟩⟩, .regular ⟨.polynomial 55,[8, 395, 7, 404, 383, 16, 48],⟨areaIndex (1,5,7),true,(134123/500000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 30, 371, 7, 45, 396, 22],⟨areaIndex (0,5,7),true,(69679/250000)⟩⟩, .regular ⟨.polynomial 44,[57, 53, 377, 12, 3, 385, 363],⟨areaIndex (3,7,8),true,(59121/500000)⟩⟩,
   .regular ⟨.polynomial 45,[380, 54, 378, 11, 47, 386, 364],⟨areaIndex (5,7,8),true,(25799/250000)⟩⟩, .regular ⟨.polynomial 15,[20, 379, 374, 10, 16, 381, 38],⟨areaIndex (2,3,7),true,(34597/125000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(34597/125000)⟩, ⟨areaIndex (5,7,8),true,(25799/250000)⟩, ⟨areaIndex (3,7,8),true,(59121/500000)⟩,
   ⟨areaIndex (0,5,7),true,(69679/250000)⟩, ⟨areaIndex (1,5,7),true,(134123/500000)⟩, ⟨areaIndex (1,5,8),true,(133823/500000)⟩,
   ⟨areaIndex (2,3,8),true,(32217/100000)⟩, ⟨areaIndex (1,2,7),true,(47881/250000)⟩, ⟨areaIndex (3,4,7),true,(142117/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(28773/100000)⟩, ⟨areaIndex (1,3,7),true,(4063/31250)⟩, ⟨areaIndex (0,2,7),true,(42683/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 47,[22, 375, 373, 19, 380, 379, 36],⟨areaIndex (2,4,8),true,(186737/1000000)⟩⟩, .regular ⟨.polynomial 57,[410, 13, 22, 389, 408, 9, 363],⟨areaIndex (0,4,7),true,(12897/100000)⟩⟩,
   .regular ⟨.polynomial 17,[411, 27, 22, 399, 409, 380, 371],⟨areaIndex (1,4,8),true,(103651/1000000)⟩⟩, .regular ⟨.polynomial 56,[47, 372, 22],⟨areaIndex (0,2,3),true,(315593/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[15, 38, 384],⟨areaIndex (0,2,8),true,(111427/250000)⟩⟩, .regular ⟨.polynomial 48,[36, 402, 29],⟨areaIndex (0,3,4),false,(117359/200000)⟩⟩,
   .regular ⟨.polynomial 21,[406, 40, 8],⟨areaIndex (0,3,8),true,(70107/200000)⟩⟩, .regular ⟨.polynomial 22,[404, 16, 32],⟨areaIndex (0,4,5),true,(15047/31250)⟩⟩,
   .regular ⟨.polynomial 49,[15, 43, 388],⟨areaIndex (1,2,8),true,(399003/1000000)⟩⟩, .regular ⟨.polynomial 50,[391, 389, 10],⟨areaIndex (2,5,8),true,(72299/250000)⟩⟩,
   .regular ⟨.polynomial 25,[385, 12, 11],⟨areaIndex (3,5,7),true,(157219/500000)⟩⟩, .support 62 ⟨areaIndex (0,1,7), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [38, 57] ⟨areaIndex (0,1,7),false,(88767/250000)⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,1,7),false,(88767/250000)⟩, ⟨areaIndex (3,5,7),true,(157219/500000)⟩, ⟨areaIndex (2,5,8),true,(72299/250000)⟩,
   ⟨areaIndex (1,2,8),true,(399003/1000000)⟩, ⟨areaIndex (0,4,5),true,(15047/31250)⟩, ⟨areaIndex (0,3,8),true,(70107/200000)⟩,
   ⟨areaIndex (0,3,4),false,(117359/200000)⟩, ⟨areaIndex (0,2,8),true,(111427/250000)⟩, ⟨areaIndex (0,2,3),true,(315593/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(103651/1000000)⟩, ⟨areaIndex (0,4,7),true,(12897/100000)⟩, ⟨areaIndex (2,4,8),true,(186737/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.support 61 ⟨areaIndex (0,1,8), areaIndex (0,1,7), areaIndex (0,7,8), (1023/1000)⟩ [42, 0] ⟨areaIndex (0,1,8),false,(68739/200000)⟩, .support 52 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [4, 42] ⟨areaIndex (1,2,3),true,(182551/1000000)⟩,
   .regular ⟨.polynomial 27,[6],⟨areaIndex (0,2,5),true,(15047/31250)⟩⟩, .regular ⟨.polynomial 28,[34],⟨areaIndex (3,4,5),false,(284463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,5, false⟩,[385, 5, 19, 416, 385],⟨areaIndex (0,5,7),false,(472699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[386, 6, 20, 417, 426, 37],⟨areaIndex (1,3,7),true,(3263/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,5, false⟩,[387, 7, 21, 418, 425, 380],⟨areaIndex (1,5,7),false,(49857/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[388, 394, 28, 12, 388],⟨areaIndex (0,5,8),false,(218301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[389, 395, 29, 13, 5, 351],⟨areaIndex (2,5,8),false,(7981/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,5, true⟩,[390, 396, 30, 14, 390],⟨areaIndex (3,5,8),false,(15117/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, true⟩,[53, 24, 56, 422, 391, 0],⟨areaIndex (3,5,7),false,(249673/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[391, 48, 32, 420, 342, 411, 27],⟨areaIndex (1,7,8),true,(114779/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(114779/1000000)⟩, ⟨areaIndex (3,5,7),false,(249673/500000)⟩, ⟨areaIndex (3,5,8),false,(15117/62500)⟩,
   ⟨areaIndex (2,5,8),false,(7981/20000)⟩, ⟨areaIndex (0,5,8),false,(218301/500000)⟩, ⟨areaIndex (1,5,7),false,(49857/100000)⟩,
   ⟨areaIndex (1,3,7),true,(3263/25000)⟩, ⟨areaIndex (0,5,7),false,(472699/1000000)⟩, ⟨areaIndex (3,4,5),false,(284463/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(15047/31250)⟩, ⟨areaIndex (1,2,3),true,(182551/1000000)⟩, ⟨areaIndex (0,1,8),false,(68739/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[390, 46, 412, 31, 56, 19, 421],⟨areaIndex (0,7,8),true,(35027/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[356, 14, 407, 25, 354, 9],⟨areaIndex (3,4,7),false,(67013/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[357, 401, 16, 32, 436, 435, 433],⟨areaIndex (0,1,8),true,(13943/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[358, 402, 17, 33, 23, 396],⟨areaIndex (0,3,8),false,(238451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,7, true⟩,[359, 403, 18, 34, 39, 428, 11],⟨areaIndex (0,7,8),false,(27747/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[360, 404, 19, 35, 15, 391],⟨areaIndex (1,3,8),false,(55421/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,7, true⟩,[361, 405, 20, 36, 37, 12, 11],⟨areaIndex (1,7,8),false,(113613/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[362, 406, 21, 37, 362],⟨areaIndex (2,3,8),false,(131201/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[363, 407, 22, 38, 361, 16],⟨areaIndex (3,4,8),false,(200783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[364, 408, 23, 39, 416, 412],⟨areaIndex (4,5,8),true,(25203/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[13, 35, 414, 416, 19, 29],⟨areaIndex (0,2,7),true,(21609/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[14, 36, 415, 417, 418, 34],⟨areaIndex (2,4,7),true,(102629/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(102629/500000)⟩, ⟨areaIndex (0,2,7),true,(21609/100000)⟩, ⟨areaIndex (4,5,8),true,(25203/250000)⟩,
   ⟨areaIndex (3,4,8),false,(200783/1000000)⟩, ⟨areaIndex (2,3,8),false,(131201/250000)⟩, ⟨areaIndex (1,7,8),false,(113613/500000)⟩,
   ⟨areaIndex (1,3,8),false,(55421/100000)⟩, ⟨areaIndex (0,7,8),false,(27747/125000)⟩, ⟨areaIndex (0,3,8),false,(238451/500000)⟩,
   ⟨areaIndex (0,1,8),true,(13943/125000)⟩, ⟨areaIndex (3,4,7),false,(67013/250000)⟩, ⟨areaIndex (0,7,8),true,(35027/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 30,[11, 37],⟨areaIndex (0,3,5),true,(375077/500000)⟩⟩, .regular ⟨.polynomial 31,[13, 38],⟨areaIndex (1,3,5),true,(28993/40000)⟩⟩,
   .regular ⟨.polynomial 32,[418, 40],⟨areaIndex (2,3,5),true,(179523/250000)⟩⟩, .regular ⟨.polynomial 33,[4, 14, 419],⟨areaIndex (0,2,8),true,(224599/500000)⟩⟩,
   .regular ⟨.polynomial 34,[440, 15, 42],⟨areaIndex (0,3,8),true,(7027/20000)⟩⟩, .regular ⟨.polynomial 36,[48, 17, 421],⟨areaIndex (1,2,8),true,(399303/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[24, 430, 50],⟨areaIndex (1,3,4),true,(365637/1000000)⟩⟩, .regular ⟨.polynomial 63,[25, 19, 45],⟨areaIndex (1,3,8),true,(363541/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[41, 49, 10],⟨areaIndex (1,4,5),true,(472109/1000000)⟩⟩, .regular ⟨.polynomial 53,[11, 418, 46],⟨areaIndex (4,5,7),true,(18563/62500)⟩⟩,
   .regular ⟨.polynomial 39,[31, 426, 6, 428, 25],⟨areaIndex (0,2,7),true,(216903/1000000)⟩⟩, .regular ⟨.polynomial 5,[456, 36, 447, 9, 416],⟨areaIndex (1,3,7),true,(4081/31250)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(4081/31250)⟩, ⟨areaIndex (0,2,7),true,(216903/1000000)⟩, ⟨areaIndex (4,5,7),true,(18563/62500)⟩,
   ⟨areaIndex (1,4,5),true,(472109/1000000)⟩, ⟨areaIndex (1,3,8),true,(363541/1000000)⟩, ⟨areaIndex (1,3,4),true,(365637/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(399303/1000000)⟩, ⟨areaIndex (0,3,8),true,(7027/20000)⟩, ⟨areaIndex (0,2,8),true,(224599/500000)⟩,
   ⟨areaIndex (2,3,5),true,(179523/250000)⟩, ⟨areaIndex (1,3,5),true,(28993/40000)⟩, ⟨areaIndex (0,3,5),true,(375077/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 9,[33, 423, 11, 38, 379],⟨areaIndex (0,5,8),true,(288557/1000000)⟩⟩, .regular ⟨.polynomial 11,[449, 3, 47, 38, 32],⟨areaIndex (3,4,7),true,(4507/31250)⟩⟩,
   .regular ⟨.polynomial 54,[2, 14, 438, 50, 24],⟨areaIndex (1,2,7),true,(98013/500000)⟩⟩, .regular ⟨.polynomial 59,[11, 426, 10, 41, 31],⟨areaIndex (2,3,8),true,(328409/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[10, 427, 8, 42, 20],⟨areaIndex (1,5,8),true,(271091/1000000)⟩⟩, .regular ⟨.polynomial 55,[8, 453, 7, 462, 441, 16, 47],⟨areaIndex (1,5,7),true,(270223/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 29, 429, 7, 44, 454, 22],⟨areaIndex (0,5,7),true,(56279/200000)⟩⟩, .regular ⟨.polynomial 44,[55, 52, 435, 12, 3, 443, 421],⟨areaIndex (3,7,8),true,(24033/200000)⟩⟩,
   .regular ⟨.polynomial 45,[438, 53, 436, 11, 46, 444, 422],⟨areaIndex (5,7,8),true,(25919/250000)⟩⟩, .regular ⟨.polynomial 15,[20, 437, 432, 10, 16, 439, 37],⟨areaIndex (2,3,7),true,(4388/15625)⟩⟩,
   .regular ⟨.polynomial 47,[22, 433, 431, 19, 438, 437, 35],⟨areaIndex (2,4,8),true,(23661/125000)⟩⟩, .regular ⟨.polynomial 57,[468, 13, 22, 447, 466, 9, 421],⟨areaIndex (0,4,7),true,(2021/15625)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(2021/15625)⟩, ⟨areaIndex (2,4,8),true,(23661/125000)⟩, ⟨areaIndex (2,3,7),true,(4388/15625)⟩,
   ⟨areaIndex (5,7,8),true,(25919/250000)⟩, ⟨areaIndex (3,7,8),true,(24033/200000)⟩, ⟨areaIndex (0,5,7),true,(56279/200000)⟩,
   ⟨areaIndex (1,5,7),true,(270223/1000000)⟩, ⟨areaIndex (1,5,8),true,(271091/1000000)⟩, ⟨areaIndex (2,3,8),true,(328409/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(98013/500000)⟩, ⟨areaIndex (3,4,7),true,(4507/31250)⟩, ⟨areaIndex (0,5,8),true,(288557/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 17,[469, 26, 22, 457, 467, 438, 429],⟨areaIndex (1,4,8),true,(103729/1000000)⟩⟩, .regular ⟨.polynomial 56,[46, 430, 22],⟨areaIndex (0,2,3),true,(319459/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[15, 37, 442],⟨areaIndex (0,2,8),true,(450011/1000000)⟩⟩, .regular ⟨.polynomial 48,[35, 460, 30],⟨areaIndex (0,3,4),false,(116937/200000)⟩⟩,
   .regular ⟨.polynomial 21,[464, 39, 8],⟨areaIndex (0,3,8),true,(353273/1000000)⟩⟩, .regular ⟨.polynomial 22,[462, 16, 31],⟨areaIndex (0,4,5),true,(482369/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[15, 42, 446],⟨areaIndex (1,2,8),true,(80761/200000)⟩⟩, .regular ⟨.polynomial 65,[23, 14, 442],⟨areaIndex (1,3,5),true,(45477/62500)⟩⟩,
   .regular ⟨.polynomial 66,[20, 44, 12],⟨areaIndex (1,3,8),true,(11423/31250)⟩⟩, .regular ⟨.polynomial 50,[451, 449, 12],⟨areaIndex (2,5,8),true,(72419/250000)⟩⟩,
   .regular ⟨.polynomial 25,[445, 14, 13],⟨areaIndex (3,5,7),true,(316841/1000000)⟩⟩, .support 62 ⟨areaIndex (0,1,7), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [40, 58] ⟨areaIndex (0,1,7),false,(21387/62500)⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,1,7),false,(21387/62500)⟩, ⟨areaIndex (3,5,7),true,(316841/1000000)⟩, ⟨areaIndex (2,5,8),true,(72419/250000)⟩,
   ⟨areaIndex (1,3,8),true,(11423/31250)⟩, ⟨areaIndex (1,3,5),true,(45477/62500)⟩, ⟨areaIndex (1,2,8),true,(80761/200000)⟩,
   ⟨areaIndex (0,4,5),true,(482369/1000000)⟩, ⟨areaIndex (0,3,8),true,(353273/1000000)⟩, ⟨areaIndex (0,3,4),false,(116937/200000)⟩,
   ⟨areaIndex (0,2,8),true,(450011/1000000)⟩, ⟨areaIndex (0,2,3),true,(319459/1000000)⟩, ⟨areaIndex (1,4,8),true,(103729/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.support 61 ⟨areaIndex (0,1,8), areaIndex (0,1,7), areaIndex (0,7,8), (1023/1000)⟩ [43, 0] ⟨areaIndex (0,1,8),false,(333547/1000000)⟩, .support 52 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [6, 43] ⟨areaIndex (1,2,3),true,(185043/1000000)⟩,
   .regular ⟨.polynomial 27,[8],⟨areaIndex (0,2,5),true,(482369/1000000)⟩⟩, .regular ⟨.polynomial 28,[36],⟨areaIndex (3,4,5),false,(70477/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,5, false⟩,[445, 5, 21, 476, 445],⟨areaIndex (0,5,7),false,(58787/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[446, 6, 22, 477, 486, 9],⟨areaIndex (1,3,7),true,(131301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,5, false⟩,[447, 7, 23, 478, 485, 440],⟨areaIndex (1,5,7),false,(495613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[448, 454, 30, 14, 448],⟨areaIndex (0,5,8),false,(54233/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[449, 455, 31, 15, 5, 411],⟨areaIndex (2,5,8),false,(396137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,5, true⟩,[450, 456, 32, 16, 450],⟨areaIndex (3,5,8),false,(238307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, true⟩,[54, 26, 57, 482, 451, 0],⟨areaIndex (3,5,7),false,(248201/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[451, 49, 34, 480, 402, 471, 29],⟨areaIndex (1,7,8),true,(14377/125000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(14377/125000)⟩, ⟨areaIndex (3,5,7),false,(248201/500000)⟩, ⟨areaIndex (3,5,8),false,(238307/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(396137/1000000)⟩, ⟨areaIndex (0,5,8),false,(54233/125000)⟩, ⟨areaIndex (1,5,7),false,(495613/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(131301/1000000)⟩, ⟨areaIndex (0,5,7),false,(58787/125000)⟩, ⟨areaIndex (3,4,5),false,(70477/250000)⟩,
   ⟨areaIndex (0,2,5),true,(482369/1000000)⟩, ⟨areaIndex (1,2,3),true,(185043/1000000)⟩, ⟨areaIndex (0,1,8),false,(333547/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[450, 48, 472, 33, 57, 21, 481],⟨areaIndex (0,7,8),true,(70349/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[416, 14, 467, 27, 414, 9],⟨areaIndex (3,4,7),false,(53433/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[417, 461, 16, 34, 496, 495, 493],⟨areaIndex (0,1,8),true,(55787/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[418, 462, 17, 35, 25, 456],⟨areaIndex (0,3,8),false,(476039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,7, true⟩,[419, 463, 18, 36, 41, 488, 11],⟨areaIndex (0,7,8),false,(21993/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[420, 464, 19, 37, 15, 451],⟨areaIndex (1,3,8),false,(553431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,7, true⟩,[421, 465, 20, 38, 39, 12, 11],⟨areaIndex (1,7,8),false,(224473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[422, 466, 21, 39, 422],⟨areaIndex (2,3,8),false,(131081/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[423, 467, 22, 40, 421, 16],⟨areaIndex (3,4,8),false,(199547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[424, 468, 23, 41, 476, 472],⟨areaIndex (4,5,8),true,(50431/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[13, 37, 474, 476, 19, 31],⟨areaIndex (0,2,7),true,(54723/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[14, 38, 475, 477, 478, 36],⟨areaIndex (2,4,7),true,(207367/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(207367/1000000)⟩, ⟨areaIndex (0,2,7),true,(54723/250000)⟩, ⟨areaIndex (4,5,8),true,(50431/500000)⟩,
   ⟨areaIndex (3,4,8),false,(199547/1000000)⟩, ⟨areaIndex (2,3,8),false,(131081/250000)⟩, ⟨areaIndex (1,7,8),false,(224473/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(553431/1000000)⟩, ⟨areaIndex (0,7,8),false,(21993/100000)⟩, ⟨areaIndex (0,3,8),false,(476039/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(55787/500000)⟩, ⟨areaIndex (3,4,7),false,(53433/200000)⟩, ⟨areaIndex (0,7,8),true,(70349/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 30,[11, 39],⟨areaIndex (0,3,5),true,(93903/125000)⟩⟩, .regular ⟨.polynomial 32,[477, 41],⟨areaIndex (2,3,5),true,(144003/200000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 13, 478],⟨areaIndex (0,2,8),true,(45259/100000)⟩⟩, .regular ⟨.polynomial 34,[499, 14, 43],⟨areaIndex (0,3,8),true,(353863/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[49, 16, 480],⟨areaIndex (1,2,8),true,(202021/500000)⟩⟩, .regular ⟨.polynomial 37,[23, 489, 51],⟨areaIndex (1,3,4),true,(14741/40000)⟩⟩,
   .regular ⟨.polynomial 67,[33, 49, 477],⟨areaIndex (1,3,5),true,(729627/1000000)⟩⟩, .regular ⟨.polynomial 63,[25, 19, 47],⟨areaIndex (1,3,8),true,(183241/500000)⟩⟩,
   .regular ⟨.polynomial 38,[43, 51, 10],⟨areaIndex (1,4,5),true,(237841/500000)⟩⟩, .regular ⟨.polynomial 53,[11, 478, 48],⟨areaIndex (4,5,7),true,(148769/500000)⟩⟩,
   .regular ⟨.polynomial 39,[31, 486, 7, 488, 25],⟨areaIndex (0,2,7),true,(219497/1000000)⟩⟩, .regular ⟨.polynomial 5,[516, 36, 507, 4, 476],⟨areaIndex (1,3,7),true,(16439/125000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(16439/125000)⟩, ⟨areaIndex (0,2,7),true,(219497/1000000)⟩, ⟨areaIndex (4,5,7),true,(148769/500000)⟩,
   ⟨areaIndex (1,4,5),true,(237841/500000)⟩, ⟨areaIndex (1,3,8),true,(183241/500000)⟩, ⟨areaIndex (1,3,5),true,(729627/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(14741/40000)⟩, ⟨areaIndex (1,2,8),true,(202021/500000)⟩, ⟨areaIndex (0,3,8),true,(353863/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(45259/100000)⟩, ⟨areaIndex (2,3,5),true,(144003/200000)⟩, ⟨areaIndex (0,3,5),true,(93903/125000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 9,[33, 483, 11, 38, 439],⟨areaIndex (0,5,8),true,(36173/125000)⟩⟩, .regular ⟨.polynomial 11,[509, 3, 49, 38, 32],⟨areaIndex (3,4,7),true,(145977/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[2, 14, 498, 52, 24],⟨areaIndex (1,2,7),true,(199833/1000000)⟩⟩, .regular ⟨.polynomial 59,[12, 486, 11, 41, 31],⟨areaIndex (2,3,8),true,(83319/250000)⟩⟩,
   .regular ⟨.polynomial 64,[11, 487, 8, 42, 20],⟨areaIndex (1,5,8),true,(274137/1000000)⟩⟩, .regular ⟨.polynomial 55,[8, 513, 7, 522, 501, 16, 49],⟨areaIndex (1,5,7),true,(136037/500000)⟩⟩,
   .regular ⟨.polynomial 43,[16, 29, 489, 7, 44, 514, 22],⟨areaIndex (0,5,7),true,(141761/500000)⟩⟩, .regular ⟨.polynomial 44,[57, 54, 495, 13, 3, 503, 481],⟨areaIndex (3,7,8),true,(24333/200000)⟩⟩,
   .regular ⟨.polynomial 45,[498, 55, 496, 11, 46, 504, 482],⟨areaIndex (5,7,8),true,(104171/1000000)⟩⟩, .regular ⟨.polynomial 15,[20, 497, 492, 10, 17, 499, 37],⟨areaIndex (2,3,7),true,(35491/125000)⟩⟩,
   .regular ⟨.polynomial 47,[22, 493, 491, 20, 498, 497, 35],⟨areaIndex (2,4,8),true,(95583/500000)⟩⟩, .regular ⟨.polynomial 57,[528, 13, 22, 507, 526, 9, 481],⟨areaIndex (0,4,7),true,(12969/100000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(12969/100000)⟩, ⟨areaIndex (2,4,8),true,(95583/500000)⟩, ⟨areaIndex (2,3,7),true,(35491/125000)⟩,
   ⟨areaIndex (5,7,8),true,(104171/1000000)⟩, ⟨areaIndex (3,7,8),true,(24333/200000)⟩, ⟨areaIndex (0,5,7),true,(141761/500000)⟩,
   ⟨areaIndex (1,5,7),true,(136037/500000)⟩, ⟨areaIndex (1,5,8),true,(274137/1000000)⟩, ⟨areaIndex (2,3,8),true,(83319/250000)⟩,
   ⟨areaIndex (1,2,7),true,(199833/1000000)⟩, ⟨areaIndex (3,4,7),true,(145977/1000000)⟩, ⟨areaIndex (0,5,8),true,(36173/125000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 17,[529, 26, 17, 517, 527, 498, 489],⟨areaIndex (1,4,8),true,(20849/200000)⟩⟩, .regular ⟨.polynomial 56,[46, 490, 23],⟨areaIndex (0,2,3),true,(322247/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[15, 37, 502],⟨areaIndex (0,2,8),true,(90639/200000)⟩⟩, .regular ⟨.polynomial 68,[523, 3, 13],⟨areaIndex (0,3,4),true,(368667/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[36, 521, 31],⟨areaIndex (0,3,4),false,(291293/500000)⟩⟩, .regular ⟨.polynomial 21,[525, 40, 9],⟨areaIndex (0,3,8),true,(355363/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[523, 17, 32],⟨areaIndex (0,4,5),true,(241623/500000)⟩⟩, .regular ⟨.polynomial 49,[16, 43, 507],⟨areaIndex (1,2,8),true,(407849/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[24, 15, 503],⟨areaIndex (1,3,5),true,(733619/1000000)⟩⟩, .regular ⟨.polynomial 66,[21, 45, 13],⟨areaIndex (1,3,8),true,(368193/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[512, 510, 13],⟨areaIndex (2,5,8),true,(290171/1000000)⟩⟩, .regular ⟨.polynomial 25,[506, 15, 14],⟨areaIndex (3,5,7),true,(79709/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(79709/250000)⟩, ⟨areaIndex (2,5,8),true,(290171/1000000)⟩, ⟨areaIndex (1,3,8),true,(368193/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(733619/1000000)⟩, ⟨areaIndex (1,2,8),true,(407849/1000000)⟩, ⟨areaIndex (0,4,5),true,(241623/500000)⟩,
   ⟨areaIndex (0,3,8),true,(355363/1000000)⟩, ⟨areaIndex (0,3,4),false,(291293/500000)⟩, ⟨areaIndex (0,3,4),true,(368667/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(90639/200000)⟩, ⟨areaIndex (0,2,3),true,(322247/1000000)⟩, ⟨areaIndex (1,4,8),true,(20849/200000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.support 62 ⟨areaIndex (0,1,7), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [41, 59] ⟨areaIndex (0,1,7),false,(33307/100000)⟩, .support 61 ⟨areaIndex (0,1,8), areaIndex (0,1,7), areaIndex (0,7,8), (1023/1000)⟩ [44, 0] ⟨areaIndex (0,1,8),false,(40763/125000)⟩,
   .support 52 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [6, 44] ⟨areaIndex (1,2,3),true,(187207/1000000)⟩, .regular ⟨.polynomial 27,[8],⟨areaIndex (0,2,5),true,(241623/500000)⟩⟩,
   .regular ⟨.polynomial 28,[38],⟨areaIndex (3,4,5),false,(55997/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,5, false⟩,[506, 5, 22, 537, 506],⟨areaIndex (0,5,7),false,(468301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[507, 6, 23, 538, 547, 9],⟨areaIndex (1,3,7),true,(33069/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[508, 514, 30, 13, 508],⟨areaIndex (0,5,8),false,(215887/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[509, 515, 31, 14, 4, 471],⟨areaIndex (2,5,8),false,(39389/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[509, 47, 32, 538, 460, 529, 27],⟨areaIndex (1,7,8),true,(57619/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[508, 46, 530, 31, 55, 19, 539],⟨areaIndex (0,7,8),true,(70569/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[474, 11, 525, 25, 472, 6],⟨areaIndex (3,4,7),false,(266481/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(266481/1000000)⟩, ⟨areaIndex (0,7,8),true,(70569/500000)⟩, ⟨areaIndex (1,7,8),true,(57619/500000)⟩,
   ⟨areaIndex (2,5,8),false,(39389/100000)⟩, ⟨areaIndex (0,5,8),false,(215887/500000)⟩, ⟨areaIndex (1,3,7),true,(33069/250000)⟩,
   ⟨areaIndex (0,5,7),false,(468301/1000000)⟩, ⟨areaIndex (3,4,5),false,(55997/200000)⟩, ⟨areaIndex (0,2,5),true,(241623/500000)⟩,
   ⟨areaIndex (1,2,3),true,(187207/1000000)⟩, ⟨areaIndex (0,1,8),false,(40763/125000)⟩, ⟨areaIndex (0,1,7),false,(33307/100000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[475, 519, 13, 32, 9, 506],⟨areaIndex (1,3,8),false,(138167/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[476, 520, 14, 33, 476],⟨areaIndex (2,3,8),false,(523829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[477, 521, 15, 34, 529, 525],⟨areaIndex (4,5,8),true,(6307/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[6, 30, 527, 529, 11, 24],⟨areaIndex (0,2,7),true,(221099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 31, 528, 530, 531, 29],⟨areaIndex (2,4,7),true,(208993/1000000)⟩⟩, .regular ⟨.polynomial 30,[6, 32],⟨areaIndex (0,3,5),true,(752159/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[530, 34],⟨areaIndex (2,3,5),true,(144303/200000)⟩⟩, .regular ⟨.polynomial 33,[3, 8, 531],⟨areaIndex (0,2,8),true,(455237/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[552, 9, 36],⟨areaIndex (0,3,8),true,(355803/1000000)⟩⟩, .regular ⟨.polynomial 37,[14, 541, 43],⟨areaIndex (1,3,4),true,(371253/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[24, 41, 529],⟨areaIndex (1,3,5),true,(73533/100000)⟩⟩, .regular ⟨.polynomial 38,[34, 42, 8],⟨areaIndex (1,4,5),true,(239647/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(239647/500000)⟩, ⟨areaIndex (1,3,5),true,(73533/100000)⟩, ⟨areaIndex (1,3,4),true,(371253/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(355803/1000000)⟩, ⟨areaIndex (0,2,8),true,(455237/1000000)⟩, ⟨areaIndex (2,3,5),true,(144303/200000)⟩,
   ⟨areaIndex (0,3,5),true,(752159/1000000)⟩, ⟨areaIndex (2,4,7),true,(208993/1000000)⟩, ⟨areaIndex (0,2,7),true,(221099/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(6307/62500)⟩, ⟨areaIndex (2,3,8),false,(523829/1000000)⟩, ⟨areaIndex (1,3,8),false,(138167/250000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 53,[9, 529, 39],⟨areaIndex (4,5,7),true,(298083/1000000)⟩⟩, .regular ⟨.polynomial 39,[21, 537, 5, 539, 16],⟨areaIndex (0,2,7),true,(221581/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[567, 26, 558, 3, 527],⟨areaIndex (1,3,7),true,(132457/1000000)⟩⟩, .regular ⟨.polynomial 69,[37, 536, 35, 543, 488],⟨areaIndex (0,3,9),true,(209983/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[24, 535, 10, 29, 491],⟨areaIndex (0,5,8),true,(290183/1000000)⟩⟩, .regular ⟨.polynomial 11,[561, 4, 41, 29, 23],⟨areaIndex (3,4,7),true,(147493/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[3, 13, 550, 44, 18],⟨areaIndex (1,2,7),true,(20297/100000)⟩⟩, .regular ⟨.polynomial 59,[11, 538, 10, 32, 23],⟨areaIndex (2,3,8),true,(21073/62500)⟩⟩,
   .regular ⟨.polynomial 55,[8, 564, 7, 573, 552, 14, 39],⟨areaIndex (1,5,7),true,(136961/500000)⟩⟩, .regular ⟨.polynomial 43,[14, 22, 540, 7, 34, 565, 19],⟨areaIndex (0,5,7),true,(285257/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[48, 45, 546, 12, 2, 554, 532],⟨areaIndex (3,7,8),true,(123061/1000000)⟩⟩, .regular ⟨.polynomial 45,[549, 46, 547, 11, 36, 555, 533],⟨areaIndex (5,7,8),true,(52363/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(52363/500000)⟩, ⟨areaIndex (3,7,8),true,(123061/1000000)⟩, ⟨areaIndex (0,5,7),true,(285257/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(136961/500000)⟩, ⟨areaIndex (2,3,8),true,(21073/62500)⟩, ⟨areaIndex (1,2,7),true,(20297/100000)⟩,
   ⟨areaIndex (3,4,7),true,(147493/1000000)⟩, ⟨areaIndex (0,5,8),true,(290183/1000000)⟩, ⟨areaIndex (0,3,9),true,(209983/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(132457/1000000)⟩, ⟨areaIndex (0,2,7),true,(221581/1000000)⟩, ⟨areaIndex (4,5,7),true,(298083/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 15,[18, 548, 543, 10, 15, 550, 28],⟨areaIndex (2,3,7),true,(28637/100000)⟩⟩, .regular ⟨.polynomial 57,[578, 12, 19, 557, 576, 7, 531],⟨areaIndex (0,4,7),true,(130003/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[36, 17, 25],⟨areaIndex (0,1,3),false,(522969/1000000)⟩⟩, .regular ⟨.polynomial 19,[13, 28, 551],⟨areaIndex (0,2,8),true,(455719/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[572, 2, 10],⟨areaIndex (0,3,4),true,(5789/15625)⟩⟩, .regular ⟨.polynomial 21,[573, 30, 6],⟨areaIndex (0,3,8),true,(357199/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[571, 13, 27],⟨areaIndex (0,4,5),true,(96819/200000)⟩⟩, .regular ⟨.polynomial 71,[12, 563, 26],⟨areaIndex (1,2,4),true,(504963/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[13, 34, 556],⟨areaIndex (1,2,8),true,(51401/125000)⟩⟩, .regular ⟨.polynomial 50,[559, 557, 9],⟨areaIndex (2,5,8),true,(145363/500000)⟩⟩,
   .regular ⟨.polynomial 25,[553, 11, 10],⟨areaIndex (3,5,7),true,(320787/1000000)⟩⟩, .regular ⟨.polynomial 51,[32, 552, 11],⟨areaIndex (4,5,7),true,(149319/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(149319/500000)⟩, ⟨areaIndex (3,5,7),true,(320787/1000000)⟩, ⟨areaIndex (2,5,8),true,(145363/500000)⟩,
   ⟨areaIndex (1,2,8),true,(51401/125000)⟩, ⟨areaIndex (1,2,4),true,(504963/1000000)⟩, ⟨areaIndex (0,4,5),true,(96819/200000)⟩,
   ⟨areaIndex (0,3,8),true,(357199/1000000)⟩, ⟨areaIndex (0,3,4),true,(5789/15625)⟩, ⟨areaIndex (0,2,8),true,(455719/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(522969/1000000)⟩, ⟨areaIndex (0,4,7),true,(130003/1000000)⟩, ⟨areaIndex (2,3,7),true,(28637/100000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 27,[5],⟨areaIndex (0,2,5),true,(96819/200000)⟩⟩, .regular ⟨.polynomial 28,[30],⟨areaIndex (3,4,5),false,(55697/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,5, false⟩,[551, 3, 16, 582, 551],⟨areaIndex (0,5,7),false,(9327/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[552, 558, 22, 9, 552],⟨areaIndex (0,5,8),false,(214969/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[553, 559, 23, 10, 3, 515],⟨areaIndex (2,5,8),false,(391909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[553, 38, 24, 582, 504, 573, 20],⟨areaIndex (1,7,8),true,(5773/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[517, 561, 8, 22, 5, 36],⟨areaIndex (0,5,8),true,(29073/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[518, 562, 9, 23, 570, 566],⟨areaIndex (4,5,8),true,(100969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[3, 20, 568, 570, 7, 16],⟨areaIndex (0,2,7),true,(223017/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(223017/1000000)⟩, ⟨areaIndex (4,5,8),true,(100969/1000000)⟩, ⟨areaIndex (0,5,8),true,(29073/100000)⟩,
   ⟨areaIndex (1,7,8),true,(5773/50000)⟩, ⟨areaIndex (2,5,8),false,(391909/1000000)⟩, ⟨areaIndex (0,5,8),false,(214969/500000)⟩,
   ⟨areaIndex (0,5,7),false,(9327/20000)⟩, ⟨areaIndex (3,4,5),false,(55697/200000)⟩, ⟨areaIndex (0,2,5),true,(96819/200000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),false,(522969/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(96819/200000)⟩, ⟨areaIndex (0,2,7),true,(223017/1000000)⟩, ⟨areaIndex (0,2,8),true,(455719/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(5789/15625)⟩, ⟨areaIndex (0,3,5),true,(752159/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(357199/1000000)⟩, ⟨areaIndex (0,3,9),true,(209983/1000000)⟩, ⟨areaIndex (0,4,5),true,(96819/200000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(285257/1000000)⟩, ⟨areaIndex (0,5,7),false,(9327/20000)⟩,
   ⟨areaIndex (0,5,8),true,(29073/100000)⟩, ⟨areaIndex (0,5,8),false,(214969/500000)⟩, ⟨areaIndex (1,2,4),true,(504963/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(20297/100000)⟩, ⟨areaIndex (1,2,8),true,(51401/125000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(5773/50000)⟩,
   ⟨areaIndex (2,3,5),true,(144303/200000)⟩, ⟨areaIndex (2,3,7),true,(28637/100000)⟩, ⟨areaIndex (2,3,8),true,(21073/62500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(145363/500000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(55697/200000)⟩, ⟨areaIndex (3,5,7),true,(320787/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(149319/500000)⟩, ⟨areaIndex (4,5,8),true,(100969/1000000)⟩]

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
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hsub : exported.all (state45.contains) = true := by decide +kernel
  intro e he
  exact hb46 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmppmStage0
