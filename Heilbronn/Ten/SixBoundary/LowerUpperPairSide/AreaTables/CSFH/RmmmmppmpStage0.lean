module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmmmmppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmppmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((464271/1000000),(881577/1000000)), ((607571/1000000),(907/1000)), ((21139/200000),(413619/500000)), ((607571/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((206271/500000),(855381/1000000)), ((4809/40000),(292319/500000)), ((39739/200000),(337849/500000)), ((304799/1000000),(384607/500000)), ((71/100),(1)), ((119863/1000000),(600651/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,4,8) false, Bracket.fact (1,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(956822797/1000000000)⟩, ⟨areaIndex (2,3,4),false,(107619679/125000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,9),false,(233017149591/500000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,7),false,(752814205607/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(690786868521/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(875063764443/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(607571/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(584292161/5000000000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (956822797/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (107619679/125000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (233017149591/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,7) false false
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (752814205607/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (690786868521/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (875063764443/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8906457837/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (607571/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (584292161/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,2,9) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,2,3,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,3,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,0,2,3,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 3 2 5 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 7 0 2 3 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 9 2 3 4 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 9 2 3 7 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 5 7 0 2 3 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,2,3,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,2,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,8,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,2,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,3,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (2,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,1,3) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,2,4) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,3,9) 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (1,2,4) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,3,4) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,3,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,4,5) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (4,5,7) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (1,2,3) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 0 8 2 3 4 5

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 7 8 1 2 3 5

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 7 9 1 2 3 5

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (1,4,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (2,8,9) 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨7,1,2,4,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (1,2,7,9)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (2,4,7,9)

def clause50 : Clause := [(relation50.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 53, 29],⟨areaIndex (0,3,7),false,(352323/500000)⟩⟩, .regular ⟨.polynomial 1,[12, 49, 29],⟨areaIndex (0,2,8),false,(259323/500000)⟩⟩,
   .regular ⟨.polynomial 1,[13, 54, 50],⟨areaIndex (2,3,8),false,(352323/500000)⟩⟩, .regular ⟨.polynomial 2,[7, 36, 24],⟨areaIndex (1,2,7),false,(56007/200000)⟩⟩,
   .regular ⟨.polynomial 3,[4, 33, 27],⟨areaIndex (3,5,7),false,(770823/1000000)⟩⟩, .regular ⟨.polynomial 4,[60, 47, 56, 53, 13],⟨areaIndex (0,2,8),true,(114959/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[66, 42, 65, 46, 12],⟨areaIndex (0,1,9),true,(997/8000)⟩⟩, .regular ⟨.polynomial 6,[62, 29, 1, 36, 4],⟨areaIndex (0,2,7),true,(106767/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[38, 33, 37, 34, 9],⟨areaIndex (2,5,7),true,(52551/500000)⟩⟩, .regular ⟨.polynomial 8,[57, 29, 51, 37, 7],⟨areaIndex (3,8,9),true,(12507/125000)⟩⟩,
   .regular ⟨.polynomial 9,[3, 37, 57, 50, 19],⟨areaIndex (1,3,9),true,(64731/500000)⟩⟩, .regular ⟨.polynomial 10,[2, 59, 23, 66, 33, 60, 10],⟨areaIndex (2,5,8),true,(5887/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(5887/50000)⟩, ⟨areaIndex (1,3,9),true,(64731/500000)⟩, ⟨areaIndex (3,8,9),true,(12507/125000)⟩,
   ⟨areaIndex (2,5,7),true,(52551/500000)⟩, ⟨areaIndex (0,2,7),true,(106767/1000000)⟩, ⟨areaIndex (0,1,9),true,(997/8000)⟩,
   ⟨areaIndex (0,2,8),true,(114959/1000000)⟩, ⟨areaIndex (3,5,7),false,(770823/1000000)⟩, ⟨areaIndex (1,2,7),false,(56007/200000)⟩,
   ⟨areaIndex (2,3,8),false,(352323/500000)⟩, ⟨areaIndex (0,2,8),false,(259323/500000)⟩, ⟨areaIndex (0,3,7),false,(352323/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[67, 45, 39, 69, 59, 53, 21],⟨areaIndex (1,3,7),true,(71757/500000)⟩⟩, .regular ⟨.polynomial 12,[44, 46, 38, 2, 42, 47, 17],⟨areaIndex (3,4,7),true,(137187/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[43, 46, 36, 3, 42, 47, 18],⟨areaIndex (3,7,8),true,(100069/1000000)⟩⟩, .regular ⟨.polynomial 14,[70, 27, 43, 59, 63, 6, 10],⟨areaIndex (0,2,8),true,(130073/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[27, 8, 45],⟨areaIndex (0,3,7),false,(690879/1000000)⟩⟩, .regular ⟨.polynomial 16,[1, 62, 41],⟨areaIndex (0,2,4),true,(316073/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[66, 60, 8],⟨areaIndex (0,3,9),true,(35757/125000)⟩⟩, .regular ⟨.polynomial 18,[60, 6, 48],⟨areaIndex (1,2,3),true,(164757/500000)⟩⟩,
   .regular ⟨.polynomial 19,[49, 45, 6],⟨areaIndex (2,3,4),true,(323187/1000000)⟩⟩, .regular ⟨.polynomial 20,[50, 43, 6],⟨areaIndex (2,3,8),true,(286069/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[46, 10, 36],⟨areaIndex (2,4,5),true,(15187/50000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (1,2,5),true,(164757/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(164757/500000)⟩, ⟨areaIndex (2,4,5),true,(15187/50000)⟩, ⟨areaIndex (2,3,8),true,(286069/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(323187/1000000)⟩, ⟨areaIndex (1,2,3),true,(164757/500000)⟩, ⟨areaIndex (0,3,9),true,(35757/125000)⟩,
   ⟨areaIndex (0,2,4),true,(316073/1000000)⟩, ⟨areaIndex (0,3,7),false,(690879/1000000)⟩, ⟨areaIndex (0,2,8),true,(130073/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(100069/1000000)⟩, ⟨areaIndex (3,4,7),true,(137187/1000000)⟩, ⟨areaIndex (1,3,7),true,(71757/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[43],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 23,[55],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 24,[5],⟨areaIndex (2,4,5),false,(676813/1000000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,3,4),false,(34813/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[39, 6, 76, 12, 77, 58],⟨areaIndex (3,5,8),true,(102337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[39, 53, 74, 13, 10, 56, 46],⟨areaIndex (3,8,9),true,(113517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[13, 15, 73, 78, 76, 49, 45],⟨areaIndex (4,5,8),true,(118037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[39, 1, 73, 79, 91, 11, 71],⟨areaIndex (1,2,8),true,(142919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[39, 45, 75, 77, 13, 49, 48],⟨areaIndex (3,8,9),true,(116849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[38, 57, 68, 1, 39, 5],⟨areaIndex (2,3,8),false,(612533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[38, 55, 67, 75, 90, 18, 76],⟨areaIndex (0,7,8),true,(50199/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[39, 56, 68, 76, 74, 14, 52],⟨areaIndex (3,4,7),true,(44013/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(44013/250000)⟩, ⟨areaIndex (0,7,8),true,(50199/500000)⟩, ⟨areaIndex (2,3,8),false,(612533/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(116849/1000000)⟩, ⟨areaIndex (1,2,8),true,(142919/1000000)⟩, ⟨areaIndex (4,5,8),true,(118037/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(113517/1000000)⟩, ⟨areaIndex (3,5,8),true,(102337/1000000)⟩, ⟨areaIndex (2,3,4),false,(34813/50000)⟩,
   ⟨areaIndex (2,4,5),false,(676813/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[40, 57, 69, 77, 73, 14, 3],⟨areaIndex (3,7,8),true,(136287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[9, 1, 62, 66, 92, 19],⟨areaIndex (0,2,7),true,(33729/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[10, 2, 63, 67, 49, 88],⟨areaIndex (0,3,7),false,(637109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[11, 3, 64, 68, 69, 16],⟨areaIndex (2,5,7),true,(33317/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 4, 65, 69, 15, 59],⟨areaIndex (3,5,7),false,(652281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[16, 12, 29, 19, 101, 100, 99],⟨areaIndex (0,1,8),true,(23429/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[8, 5, 64, 71, 102, 101, 0],⟨areaIndex (0,1,7),true,(62453/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 55, 6, 14, 102, 101, 0],⟨areaIndex (0,1,8),true,(4981/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 56, 7, 15, 99, 98, 6],⟨areaIndex (0,2,8),true,(11579/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[4, 57, 8, 16, 25, 21, 86],⟨areaIndex (1,2,8),true,(88069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 58, 9, 17, 76, 6],⟨areaIndex (2,5,8),true,(7491/62500)⟩⟩, .regular ⟨.polynomial 25,[12, 69],⟨areaIndex (0,2,3),true,(87531/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(87531/125000)⟩, ⟨areaIndex (2,5,8),true,(7491/62500)⟩, ⟨areaIndex (1,2,8),true,(88069/500000)⟩,
   ⟨areaIndex (0,2,8),true,(11579/62500)⟩, ⟨areaIndex (0,1,8),true,(4981/40000)⟩, ⟨areaIndex (0,1,7),true,(62453/500000)⟩,
   ⟨areaIndex (0,1,8),true,(23429/200000)⟩, ⟨areaIndex (3,5,7),false,(652281/1000000)⟩, ⟨areaIndex (2,5,7),true,(33317/250000)⟩,
   ⟨areaIndex (0,3,7),false,(637109/1000000)⟩, ⟨areaIndex (0,2,7),true,(33729/250000)⟩, ⟨areaIndex (3,7,8),true,(136287/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[4, 96, 85],⟨areaIndex (0,1,3),true,(12421/40000)⟩⟩, .regular ⟨.polynomial 27,[4, 94, 73],⟨areaIndex (0,2,4),true,(5801/15625)⟩⟩,
   .regular ⟨.polynomial 28,[98, 92, 17],⟨areaIndex (0,3,9),true,(302849/1000000)⟩⟩, .regular ⟨.polynomial 29,[5, 86, 75],⟨areaIndex (1,2,4),true,(181069/500000)⟩⟩,
   .regular ⟨.polynomial 30,[81, 77, 16],⟨areaIndex (2,3,4),true,(90513/250000)⟩⟩, .regular ⟨.polynomial 31,[82, 75, 16],⟨areaIndex (2,3,8),true,(322287/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[78, 7, 23],⟨areaIndex (2,4,5),true,(330893/1000000)⟩⟩, .regular ⟨.polynomial 33,[24, 68, 67],⟨areaIndex (4,5,7),true,(304037/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[86, 81, 85, 1, 28],⟨areaIndex (2,5,7),true,(27379/200000)⟩⟩, .regular ⟨.polynomial 34,[105, 84, 6, 3, 68],⟨areaIndex (3,8,9),true,(119299/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[116, 88, 107, 34, 60],⟨areaIndex (0,2,5),true,(96131/1000000)⟩⟩, .regular ⟨.polynomial 36,[0, 78, 105, 89, 32],⟨areaIndex (0,3,5),true,(10857/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(10857/100000)⟩, ⟨areaIndex (0,2,5),true,(96131/1000000)⟩, ⟨areaIndex (3,8,9),true,(119299/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(27379/200000)⟩, ⟨areaIndex (4,5,7),true,(304037/1000000)⟩, ⟨areaIndex (2,4,5),true,(330893/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(322287/1000000)⟩, ⟨areaIndex (2,3,4),true,(90513/250000)⟩, ⟨areaIndex (1,2,4),true,(181069/500000)⟩,
   ⟨areaIndex (0,3,9),true,(302849/1000000)⟩, ⟨areaIndex (0,2,4),true,(5801/15625)⟩, ⟨areaIndex (0,1,3),true,(12421/40000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 10,[3, 108, 72, 12, 82, 0, 21],⟨areaIndex (2,5,8),true,(138047/1000000)⟩⟩, .regular ⟨.polynomial 11,[13, 94, 88, 18, 10, 102, 70],⟨areaIndex (1,3,7),true,(75931/500000)⟩⟩,
   .regular ⟨.polynomial 17,[110, 104, 4],⟨areaIndex (0,3,9),true,(305299/1000000)⟩⟩, .regular ⟨.polynomial 18,[104, 1, 92],⟨areaIndex (1,2,3),true,(168931/500000)⟩⟩,
   .regular ⟨.polynomial 21,[88, 3, 33],⟨areaIndex (2,4,5),true,(87271/250000)⟩⟩, .regular ⟨.polynomial 22,[1],⟨areaIndex (1,2,5),true,(168931/500000)⟩⟩,
   .regular ⟨.polynomial 24,[13],⟨areaIndex (2,4,5),false,(159487/250000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,4),false,(162729/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[79, 14, 116, 23, 8, 98],⟨areaIndex (3,5,8),true,(111753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[80, 15, 117, 24, 6, 96],⟨areaIndex (3,8,9),true,(24037/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[31, 33, 35, 118, 116, 89, 14],⟨areaIndex (4,5,8),true,(24761/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[76, 95, 106, 25, 77, 3],⟨areaIndex (2,3,8),false,(300517/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(300517/500000)⟩, ⟨areaIndex (4,5,8),true,(24761/200000)⟩, ⟨areaIndex (3,8,9),true,(24037/200000)⟩,
   ⟨areaIndex (3,5,8),true,(111753/1000000)⟩, ⟨areaIndex (2,3,4),false,(162729/250000)⟩, ⟨areaIndex (2,4,5),false,(159487/250000)⟩,
   ⟨areaIndex (1,2,5),true,(168931/500000)⟩, ⟨areaIndex (2,4,5),true,(87271/250000)⟩, ⟨areaIndex (1,2,3),true,(168931/500000)⟩,
   ⟨areaIndex (0,3,9),true,(305299/1000000)⟩, ⟨areaIndex (1,3,7),true,(75931/500000)⟩, ⟨areaIndex (2,5,8),true,(138047/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[76, 93, 105, 113, 28, 27, 114],⟨areaIndex (0,7,8),true,(58851/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[77, 94, 106, 114, 112, 20, 90],⟨areaIndex (3,4,7),true,(2872/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[78, 95, 107, 115, 111, 20, 4],⟨areaIndex (3,7,8),true,(7209/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[78, 93, 110, 112, 133, 15, 121],⟨areaIndex (0,5,8),true,(94619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[8, 2, 101, 105, 28, 26],⟨areaIndex (0,2,7),true,(38273/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[9, 3, 102, 106, 88, 127],⟨areaIndex (0,3,7),false,(619447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[10, 4, 103, 107, 14, 26],⟨areaIndex (1,2,7),true,(25003/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 5, 104, 108, 54, 98],⟨areaIndex (3,5,7),false,(634537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 6, 105, 109, 13, 54],⟨areaIndex (4,5,7),false,(249687/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[56, 12, 20, 27, 141, 32, 139],⟨areaIndex (0,1,8),true,(126107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[10, 7, 104, 111, 142, 33, 0],⟨areaIndex (0,1,7),true,(131781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 95, 8, 14, 34, 141, 0],⟨areaIndex (0,1,8),true,(131711/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(131711/1000000)⟩, ⟨areaIndex (0,1,7),true,(131781/1000000)⟩, ⟨areaIndex (0,1,8),true,(126107/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(249687/500000)⟩, ⟨areaIndex (3,5,7),false,(634537/1000000)⟩, ⟨areaIndex (1,2,7),true,(25003/250000)⟩,
   ⟨areaIndex (0,3,7),false,(619447/1000000)⟩, ⟨areaIndex (0,2,7),true,(38273/250000)⟩, ⟨areaIndex (0,5,8),true,(94619/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(7209/50000)⟩, ⟨areaIndex (3,4,7),true,(2872/15625)⟩, ⟨areaIndex (0,7,8),true,(58851/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[4, 96, 9, 15, 36, 25, 7],⟨areaIndex (0,2,8),true,(12169/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 97, 98, 14, 33, 19, 6],⟨areaIndex (1,2,8),true,(48281/250000)⟩⟩,
   .regular ⟨.polynomial 25,[13, 108],⟨areaIndex (0,2,3),true,(44847/62500)⟩⟩, .regular ⟨.polynomial 26,[3, 135, 124],⟨areaIndex (0,1,3),true,(317711/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[136, 130, 18],⟨areaIndex (0,3,9),true,(61237/200000)⟩⟩, .regular ⟨.polynomial 37,[10, 27, 118],⟨areaIndex (1,2,3),true,(172437/500000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 125, 114],⟨areaIndex (1,2,4),true,(94781/250000)⟩⟩, .regular ⟨.polynomial 30,[120, 116, 17],⟨areaIndex (2,3,4),true,(23113/62500)⟩⟩,
   .regular ⟨.polynomial 31,[121, 114, 17],⟨areaIndex (2,3,8),true,(16509/50000)⟩⟩, .regular ⟨.polynomial 32,[117, 32, 22],⟨areaIndex (2,4,5),true,(88713/250000)⟩⟩,
   .regular ⟨.polynomial 33,[23, 107, 106],⟨areaIndex (4,5,7),true,(61961/200000)⟩⟩, .regular ⟨.polynomial 38,[5, 120, 4, 124, 27],⟨areaIndex (1,2,7),true,(103441/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(103441/1000000)⟩, ⟨areaIndex (4,5,7),true,(61961/200000)⟩, ⟨areaIndex (2,4,5),true,(88713/250000)⟩,
   ⟨areaIndex (2,3,8),true,(16509/50000)⟩, ⟨areaIndex (2,3,4),true,(23113/62500)⟩, ⟨areaIndex (1,2,4),true,(94781/250000)⟩,
   ⟨areaIndex (1,2,3),true,(172437/500000)⟩, ⟨areaIndex (0,3,9),true,(61237/200000)⟩, ⟨areaIndex (0,1,3),true,(317711/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(44847/62500)⟩, ⟨areaIndex (1,2,8),true,(48281/250000)⟩, ⟨areaIndex (0,2,8),true,(12169/62500)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 7,[126, 121, 125, 2, 28],⟨areaIndex (2,5,7),true,(29971/200000)⟩⟩, .regular ⟨.polynomial 39,[10, 116, 37, 5, 72],⟨areaIndex (0,3,4),true,(117841/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[146, 125, 9, 5, 109],⟨areaIndex (3,8,9),true,(123219/1000000)⟩⟩, .regular ⟨.polynomial 40,[9, 118, 137, 7, 74],⟨areaIndex (1,3,4),true,(70771/250000)⟩⟩,
   .regular ⟨.polynomial 35,[158, 130, 40, 34, 102],⟨areaIndex (0,2,5),true,(25557/250000)⟩⟩, .regular ⟨.polynomial 36,[0, 120, 147, 131, 34],⟨areaIndex (0,3,5),true,(58037/500000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 150, 114, 15, 124, 0, 24],⟨areaIndex (2,5,8),true,(147653/1000000)⟩⟩, .regular ⟨.polynomial 41,[11, 27, 122, 18, 9, 151, 78],⟨areaIndex (0,4,8),true,(94927/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[17, 137, 131, 21, 15, 8, 113],⟨areaIndex (1,3,7),true,(80097/500000)⟩⟩, .regular ⟨.polynomial 16,[20, 1, 129],⟨areaIndex (0,2,4),true,(382631/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[154, 148, 7],⟨areaIndex (0,3,9),true,(309219/1000000)⟩⟩, .regular ⟨.polynomial 18,[11, 2, 136],⟨areaIndex (1,2,3),true,(71327/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(71327/200000)⟩, ⟨areaIndex (0,3,9),true,(309219/1000000)⟩, ⟨areaIndex (0,2,4),true,(382631/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(80097/500000)⟩, ⟨areaIndex (0,4,8),true,(94927/1000000)⟩, ⟨areaIndex (2,5,8),true,(147653/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(58037/500000)⟩, ⟨areaIndex (0,2,5),true,(25557/250000)⟩, ⟨areaIndex (1,3,4),true,(70771/250000)⟩,
   ⟨areaIndex (3,8,9),true,(123219/1000000)⟩, ⟨areaIndex (0,3,4),true,(117841/1000000)⟩, ⟨areaIndex (2,5,7),true,(29971/200000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 21,[132, 5, 37],⟨areaIndex (2,4,5),true,(182229/500000)⟩⟩, .regular ⟨.polynomial 22,[1],⟨areaIndex (1,2,5),true,(71327/200000)⟩⟩,
   .regular ⟨.polynomial 24,[18],⟨areaIndex (2,4,5),false,(39387/62500)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,4),false,(317771/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[123, 19, 160, 27, 10, 142],⟨areaIndex (3,5,8),true,(115497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[124, 20, 161, 28, 6, 140],⟨areaIndex (3,8,9),true,(15543/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[36, 39, 41, 162, 160, 133, 19],⟨areaIndex (4,5,8),true,(125549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[120, 139, 150, 29, 121, 3],⟨areaIndex (2,3,8),false,(74533/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[120, 137, 149, 20, 32, 31, 158],⟨areaIndex (0,7,8),true,(6051/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[121, 138, 150, 21, 17, 25, 134],⟨areaIndex (3,4,7),true,(186171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[122, 139, 151, 22, 155, 25, 4],⟨areaIndex (3,7,8),true,(147287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[122, 137, 154, 156, 177, 17, 165],⟨areaIndex (0,5,8),true,(95399/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(95399/1000000)⟩, ⟨areaIndex (3,7,8),true,(147287/1000000)⟩, ⟨areaIndex (3,4,7),true,(186171/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(6051/50000)⟩, ⟨areaIndex (2,3,8),false,(74533/125000)⟩, ⟨areaIndex (4,5,8),true,(125549/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(15543/125000)⟩, ⟨areaIndex (3,5,8),true,(115497/1000000)⟩, ⟨areaIndex (2,3,4),false,(317771/500000)⟩,
   ⟨areaIndex (2,4,5),false,(39387/62500)⟩, ⟨areaIndex (1,2,5),true,(71327/200000)⟩, ⟨areaIndex (2,4,5),true,(182229/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[8, 2, 145, 149, 33, 14],⟨areaIndex (0,2,7),true,(160991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[9, 3, 146, 150, 132, 23],⟨areaIndex (0,3,7),false,(612743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[10, 4, 147, 151, 14, 31],⟨areaIndex (1,2,7),true,(6729/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 5, 148, 152, 98, 142],⟨areaIndex (3,5,7),false,(313973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 6, 149, 153, 13, 98],⟨areaIndex (4,5,7),false,(61317/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[9, 6, 147, 154, 185, 37, 41],⟨areaIndex (0,1,7),true,(67043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 138, 7, 13, 38, 184, 0],⟨areaIndex (0,1,8),true,(133837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 139, 8, 14, 40, 26, 6],⟨areaIndex (0,2,8),true,(102083/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 140, 141, 13, 37, 18, 5],⟨areaIndex (1,2,8),true,(206331/1000000)⟩⟩, .regular ⟨.polynomial 25,[12, 151],⟨areaIndex (0,2,3),true,(72087/100000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 178, 167],⟨areaIndex (0,1,3),true,(319837/1000000)⟩⟩, .regular ⟨.polynomial 1,[142, 3, 179],⟨areaIndex (2,3,8),false,(14837/25000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(14837/25000)⟩, ⟨areaIndex (0,1,3),true,(319837/1000000)⟩, ⟨areaIndex (0,2,3),true,(72087/100000)⟩,
   ⟨areaIndex (1,2,8),true,(206331/1000000)⟩, ⟨areaIndex (0,2,8),true,(102083/500000)⟩, ⟨areaIndex (0,1,8),true,(133837/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(67043/500000)⟩, ⟨areaIndex (4,5,7),false,(61317/125000)⟩, ⟨areaIndex (3,5,7),false,(313973/500000)⟩,
   ⟨areaIndex (1,2,7),true,(6729/62500)⟩, ⟨areaIndex (0,3,7),false,(612743/1000000)⟩, ⟨areaIndex (0,2,7),true,(160991/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 28,[180, 174, 18],⟨areaIndex (0,3,9),true,(38793/125000)⟩⟩, .regular ⟨.polynomial 37,[10, 28, 162],⟨areaIndex (1,2,3),true,(180429/500000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 169, 158],⟨areaIndex (1,2,4),true,(392331/1000000)⟩⟩, .regular ⟨.polynomial 30,[164, 160, 17],⟨areaIndex (2,3,4),true,(372171/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[165, 158, 17],⟨areaIndex (2,3,8),true,(333287/1000000)⟩⟩, .regular ⟨.polynomial 32,[161, 34, 22],⟨areaIndex (2,4,5),true,(183101/500000)⟩⟩,
   .regular ⟨.polynomial 33,[23, 151, 150],⟨areaIndex (4,5,7),true,(311549/1000000)⟩⟩, .regular ⟨.polynomial 38,[5, 164, 4, 168, 27],⟨areaIndex (1,2,7),true,(22043/200000)⟩⟩,
   .regular ⟨.polynomial 7,[170, 165, 169, 2, 28],⟨areaIndex (2,5,7),true,(155141/1000000)⟩⟩, .regular ⟨.polynomial 39,[11, 160, 39, 5, 116],⟨areaIndex (0,3,4),true,(121543/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[190, 169, 9, 5, 153],⟨areaIndex (3,8,9),true,(31461/250000)⟩⟩, .regular ⟨.polynomial 40,[9, 162, 181, 7, 118],⟨areaIndex (1,3,4),true,(143153/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(143153/500000)⟩, ⟨areaIndex (3,8,9),true,(31461/250000)⟩, ⟨areaIndex (0,3,4),true,(121543/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(155141/1000000)⟩, ⟨areaIndex (1,2,7),true,(22043/200000)⟩, ⟨areaIndex (4,5,7),true,(311549/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(183101/500000)⟩, ⟨areaIndex (2,3,8),true,(333287/1000000)⟩, ⟨areaIndex (2,3,4),true,(372171/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(392331/1000000)⟩, ⟨areaIndex (1,2,3),true,(180429/500000)⟩, ⟨areaIndex (0,3,9),true,(38793/125000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 35,[202, 174, 42, 34, 146],⟨areaIndex (0,2,5),true,(106989/1000000)⟩⟩, .regular ⟨.polynomial 36,[0, 164, 191, 175, 34],⟨areaIndex (0,3,5),true,(23641/200000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 194, 158, 16, 168, 0, 24],⟨areaIndex (2,5,8),true,(75449/500000)⟩⟩, .regular ⟨.polynomial 41,[11, 27, 166, 19, 9, 195, 122],⟨areaIndex (0,4,8),true,(24407/250000)⟩⟩,
   .regular ⟨.polynomial 11,[18, 181, 175, 22, 15, 8, 157],⟨areaIndex (1,3,7),true,(164617/1000000)⟩⟩, .regular ⟨.polynomial 16,[21, 1, 173],⟨areaIndex (0,2,4),true,(197397/500000)⟩⟩,
   .regular ⟨.polynomial 17,[198, 192, 7],⟨areaIndex (0,3,9),true,(77961/250000)⟩⟩, .regular ⟨.polynomial 18,[11, 2, 180],⟨areaIndex (1,2,3),true,(45979/125000)⟩⟩,
   .regular ⟨.polynomial 21,[176, 5, 37],⟨areaIndex (2,4,5),true,(369447/1000000)⟩⟩, .regular ⟨.polynomial 22,[1],⟨areaIndex (1,2,5),true,(45979/125000)⟩⟩,
   .regular ⟨.polynomial 24,[18],⟨areaIndex (2,4,5),false,(627829/1000000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,4),false,(630553/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(630553/1000000)⟩, ⟨areaIndex (2,4,5),false,(627829/1000000)⟩, ⟨areaIndex (1,2,5),true,(45979/125000)⟩,
   ⟨areaIndex (2,4,5),true,(369447/1000000)⟩, ⟨areaIndex (1,2,3),true,(45979/125000)⟩, ⟨areaIndex (0,3,9),true,(77961/250000)⟩,
   ⟨areaIndex (0,2,4),true,(197397/500000)⟩, ⟨areaIndex (1,3,7),true,(164617/1000000)⟩, ⟨areaIndex (0,4,8),true,(24407/250000)⟩,
   ⟨areaIndex (2,5,8),true,(75449/500000)⟩, ⟨areaIndex (0,3,5),true,(23641/200000)⟩, ⟨areaIndex (0,2,5),true,(106989/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[167, 19, 204, 28, 10, 186],⟨areaIndex (3,5,8),true,(116699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[168, 20, 205, 29, 6, 184],⟨areaIndex (3,8,9),true,(25281/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[36, 39, 41, 206, 204, 177, 19],⟨areaIndex (4,5,8),true,(12617/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[163, 180, 192, 19, 32, 31, 201],⟨areaIndex (0,7,8),true,(123333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[164, 181, 193, 20, 16, 24, 177],⟨areaIndex (3,4,7),true,(37457/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[165, 182, 194, 21, 198, 24, 3],⟨areaIndex (3,7,8),true,(2977/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[165, 180, 197, 199, 220, 16, 208],⟨areaIndex (0,5,8),true,(95621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 2, 188, 192, 33, 13],⟨areaIndex (0,2,7),true,(41137/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[8, 3, 189, 193, 175, 22],⟨areaIndex (0,3,7),false,(304999/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[9, 4, 190, 194, 13, 30],⟨areaIndex (1,2,7),true,(28029/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 5, 191, 195, 141, 185],⟨areaIndex (3,5,7),false,(312869/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 6, 192, 196, 12, 141],⟨areaIndex (4,5,7),false,(97553/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(97553/200000)⟩, ⟨areaIndex (3,5,7),false,(312869/500000)⟩, ⟨areaIndex (1,2,7),true,(28029/250000)⟩,
   ⟨areaIndex (0,3,7),false,(304999/500000)⟩, ⟨areaIndex (0,2,7),true,(41137/250000)⟩, ⟨areaIndex (0,5,8),true,(95621/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(2977/20000)⟩, ⟨areaIndex (3,4,7),true,(37457/200000)⟩, ⟨areaIndex (0,7,8),true,(123333/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(12617/100000)⟩, ⟨areaIndex (3,8,9),true,(25281/200000)⟩, ⟨areaIndex (3,5,8),true,(116699/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[36, 6, 190, 197, 228, 37, 41],⟨areaIndex (0,1,7),true,(26989/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 181, 7, 12, 38, 227, 0],⟨areaIndex (0,1,8),true,(16817/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 182, 8, 13, 40, 25, 6],⟨areaIndex (0,2,8),true,(208961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 183, 184, 12, 36, 17, 5],⟨areaIndex (1,2,8),true,(214299/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 194],⟨areaIndex (0,2,3),true,(723183/1000000)⟩⟩, .regular ⟨.polynomial 26,[3, 221, 210],⟨areaIndex (0,1,3),true,(40067/125000)⟩⟩,
   .regular ⟨.polynomial 1,[185, 3, 222],⟨areaIndex (2,3,8),false,(117737/200000)⟩⟩, .regular ⟨.polynomial 28,[223, 217, 17],⟨areaIndex (0,3,9),true,(62481/200000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 27, 205],⟨areaIndex (1,2,3),true,(369733/1000000)⟩⟩, .regular ⟨.polynomial 29,[5, 212, 201],⟨areaIndex (1,2,4),true,(400299/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[207, 203, 17],⟨areaIndex (2,3,4),true,(74657/200000)⟩⟩, .regular ⟨.polynomial 31,[208, 201, 17],⟨areaIndex (2,3,8),true,(6697/20000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(6697/20000)⟩, ⟨areaIndex (2,3,4),true,(74657/200000)⟩, ⟨areaIndex (1,2,4),true,(400299/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(369733/1000000)⟩, ⟨areaIndex (0,3,9),true,(62481/200000)⟩, ⟨areaIndex (2,3,8),false,(117737/200000)⟩,
   ⟨areaIndex (0,1,3),true,(40067/125000)⟩, ⟨areaIndex (0,2,3),true,(723183/1000000)⟩, ⟨areaIndex (1,2,8),true,(214299/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(208961/1000000)⟩, ⟨areaIndex (0,1,8),true,(16817/125000)⟩, ⟨areaIndex (0,1,7),true,(26989/200000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 32,[204, 33, 21],⟨areaIndex (2,4,5),true,(92517/250000)⟩⟩, .regular ⟨.polynomial 33,[22, 194, 193],⟨areaIndex (4,5,7),true,(31217/100000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 207, 4, 211, 26],⟨areaIndex (1,2,7),true,(113571/1000000)⟩⟩, .regular ⟨.polynomial 7,[213, 208, 212, 2, 27],⟨areaIndex (2,5,7),true,(78469/500000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 203, 38, 5, 159],⟨areaIndex (0,3,4),true,(307/2500)⟩⟩, .regular ⟨.polynomial 34,[233, 212, 9, 5, 196],⟨areaIndex (3,8,9),true,(127163/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 205, 224, 7, 161],⟨areaIndex (1,3,4),true,(143981/500000)⟩⟩, .regular ⟨.polynomial 35,[245, 217, 41, 33, 189],⟨areaIndex (0,2,5),true,(109093/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 207, 234, 218, 33],⟨areaIndex (0,3,5),true,(118961/1000000)⟩⟩, .regular ⟨.polynomial 10,[5, 237, 201, 16, 211, 0, 24],⟨areaIndex (2,5,8),true,(152319/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 27, 209, 19, 9, 238, 165],⟨areaIndex (0,4,8),true,(3949/40000)⟩⟩, .regular ⟨.polynomial 11,[18, 224, 218, 22, 15, 8, 200],⟨areaIndex (1,3,7),true,(16689/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(16689/100000)⟩, ⟨areaIndex (0,4,8),true,(3949/40000)⟩, ⟨areaIndex (2,5,8),true,(152319/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(118961/1000000)⟩, ⟨areaIndex (0,2,5),true,(109093/1000000)⟩, ⟨areaIndex (1,3,4),true,(143981/500000)⟩,
   ⟨areaIndex (3,8,9),true,(127163/1000000)⟩, ⟨areaIndex (0,3,4),true,(307/2500)⟩, ⟨areaIndex (2,5,7),true,(78469/500000)⟩,
   ⟨areaIndex (1,2,7),true,(113571/1000000)⟩, ⟨areaIndex (4,5,7),true,(31217/100000)⟩, ⟨areaIndex (2,4,5),true,(92517/250000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 16,[21, 1, 216],⟨areaIndex (0,2,4),true,(200343/500000)⟩⟩, .regular ⟨.polynomial 17,[241, 235, 7],⟨areaIndex (0,3,9),true,(313163/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 2, 223],⟨areaIndex (1,2,3),true,(373461/1000000)⟩⟩, .regular ⟨.polynomial 21,[219, 5, 36],⟨areaIndex (2,4,5),true,(371489/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[1],⟨areaIndex (1,2,5),true,(373461/1000000)⟩⟩, .regular ⟨.polynomial 24,[18],⟨areaIndex (2,4,5),false,(125343/200000)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,4),false,(628511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[210, 19, 247, 28, 10, 229],⟨areaIndex (3,5,8),true,(117191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[211, 20, 248, 29, 6, 227],⟨areaIndex (3,8,9),true,(15931/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[36, 39, 41, 249, 247, 220, 19],⟨areaIndex (4,5,8),true,(63207/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[206, 223, 235, 19, 32, 31, 244],⟨areaIndex (0,7,8),true,(124429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[207, 224, 236, 20, 16, 24, 220],⟨areaIndex (3,4,7),true,(93919/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(93919/500000)⟩, ⟨areaIndex (0,7,8),true,(124429/1000000)⟩, ⟨areaIndex (4,5,8),true,(63207/500000)⟩,
   ⟨areaIndex (3,8,9),true,(15931/125000)⟩, ⟨areaIndex (3,5,8),true,(117191/1000000)⟩, ⟨areaIndex (2,3,4),false,(628511/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(125343/200000)⟩, ⟨areaIndex (1,2,5),true,(373461/1000000)⟩, ⟨areaIndex (2,4,5),true,(371489/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(373461/1000000)⟩, ⟨areaIndex (0,3,9),true,(313163/1000000)⟩, ⟨areaIndex (0,2,4),true,(200343/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[208, 225, 237, 21, 241, 24, 3],⟨areaIndex (3,7,8),true,(149657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[208, 223, 240, 242, 263, 16, 251],⟨areaIndex (0,5,8),true,(95699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 2, 231, 235, 33, 13],⟨areaIndex (0,2,7),true,(166297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[8, 3, 232, 236, 218, 22],⟨areaIndex (0,3,7),false,(6089/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[9, 4, 233, 237, 13, 30],⟨areaIndex (1,2,7),true,(28623/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 5, 234, 238, 184, 228],⟨areaIndex (3,5,7),false,(78103/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 6, 235, 239, 12, 184],⟨areaIndex (4,5,7),false,(19461/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[36, 6, 233, 240, 271, 37, 41],⟨areaIndex (0,1,7),true,(135507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 224, 7, 12, 38, 270, 0],⟨areaIndex (0,1,8),true,(134839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 225, 8, 13, 40, 25, 6],⟨areaIndex (0,2,8),true,(26403/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 226, 227, 12, 36, 17, 5],⟨areaIndex (1,2,8),true,(109313/500000)⟩⟩, .regular ⟨.polynomial 25,[12, 237],⟨areaIndex (0,2,3),true,(724279/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(724279/1000000)⟩, ⟨areaIndex (1,2,8),true,(109313/500000)⟩, ⟨areaIndex (0,2,8),true,(26403/125000)⟩,
   ⟨areaIndex (0,1,8),true,(134839/1000000)⟩, ⟨areaIndex (0,1,7),true,(135507/1000000)⟩, ⟨areaIndex (4,5,7),false,(19461/40000)⟩,
   ⟨areaIndex (3,5,7),false,(78103/125000)⟩, ⟨areaIndex (1,2,7),true,(28623/250000)⟩, ⟨areaIndex (0,3,7),false,(6089/10000)⟩,
   ⟨areaIndex (0,2,7),true,(166297/1000000)⟩, ⟨areaIndex (0,5,8),true,(95699/1000000)⟩, ⟨areaIndex (3,7,8),true,(149657/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 26,[3, 264, 253],⟨areaIndex (0,1,3),true,(320839/1000000)⟩⟩, .regular ⟨.polynomial 1,[228, 3, 265],⟨areaIndex (2,3,8),false,(293211/500000)⟩⟩,
   .regular ⟨.polynomial 28,[266, 260, 17],⟨areaIndex (0,3,9),true,(39181/125000)⟩⟩, .regular ⟨.polynomial 37,[10, 27, 248],⟨areaIndex (1,2,3),true,(187191/500000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 255, 244],⟨areaIndex (1,2,4),true,(202313/500000)⟩⟩, .regular ⟨.polynomial 30,[250, 246, 17],⟨areaIndex (2,3,4),true,(186919/500000)⟩⟩,
   .regular ⟨.polynomial 31,[251, 244, 17],⟨areaIndex (2,3,8),true,(335657/1000000)⟩⟩, .regular ⟨.polynomial 32,[247, 33, 21],⟨areaIndex (2,4,5),true,(371733/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[22, 237, 236],⟨areaIndex (4,5,7),true,(156207/500000)⟩⟩, .regular ⟨.polynomial 38,[5, 250, 4, 254, 26],⟨areaIndex (1,2,7),true,(28817/250000)⟩⟩,
   .regular ⟨.polynomial 7,[256, 251, 255, 2, 27],⟨areaIndex (2,5,7),true,(31539/200000)⟩⟩, .regular ⟨.polynomial 39,[11, 246, 38, 5, 202],⟨areaIndex (0,3,4),true,(3853/31250)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(3853/31250)⟩, ⟨areaIndex (2,5,7),true,(31539/200000)⟩, ⟨areaIndex (1,2,7),true,(28817/250000)⟩,
   ⟨areaIndex (4,5,7),true,(156207/500000)⟩, ⟨areaIndex (2,4,5),true,(371733/1000000)⟩, ⟨areaIndex (2,3,8),true,(335657/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(186919/500000)⟩, ⟨areaIndex (1,2,4),true,(202313/500000)⟩, ⟨areaIndex (1,2,3),true,(187191/500000)⟩,
   ⟨areaIndex (0,3,9),true,(39181/125000)⟩, ⟨areaIndex (2,3,8),false,(293211/500000)⟩, ⟨areaIndex (0,1,3),true,(320839/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 34,[276, 255, 9, 5, 239],⟨areaIndex (3,8,9),true,(127839/1000000)⟩⟩, .regular ⟨.polynomial 40,[9, 248, 267, 7, 204],⟨areaIndex (1,3,4),true,(288809/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[288, 260, 41, 33, 232],⟨areaIndex (0,2,5),true,(110051/1000000)⟩⟩, .regular ⟨.polynomial 36,[0, 250, 277, 261, 33],⟨areaIndex (0,3,5),true,(23863/200000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 280, 244, 16, 254, 0, 24],⟨areaIndex (2,5,8),true,(152931/1000000)⟩⟩, .regular ⟨.polynomial 41,[11, 27, 252, 19, 9, 281, 208],⟨areaIndex (0,4,8),true,(49609/500000)⟩⟩,
   .regular ⟨.polynomial 11,[18, 267, 261, 22, 15, 8, 243],⟨areaIndex (1,3,7),true,(33611/200000)⟩⟩, .regular ⟨.polynomial 16,[21, 1, 259],⟨areaIndex (0,2,4),true,(201721/500000)⟩⟩,
   .regular ⟨.polynomial 17,[284, 278, 7],⟨areaIndex (0,3,9),true,(313839/1000000)⟩⟩, .regular ⟨.polynomial 18,[11, 2, 266],⟨areaIndex (1,2,3),true,(376323/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[262, 5, 36],⟨areaIndex (2,4,5),true,(74469/200000)⟩⟩, .regular ⟨.polynomial 22,[1],⟨areaIndex (1,2,5),true,(376323/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(376323/1000000)⟩, ⟨areaIndex (2,4,5),true,(74469/200000)⟩, ⟨areaIndex (1,2,3),true,(376323/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(313839/1000000)⟩, ⟨areaIndex (0,2,4),true,(201721/500000)⟩, ⟨areaIndex (1,3,7),true,(33611/200000)⟩,
   ⟨areaIndex (0,4,8),true,(49609/500000)⟩, ⟨areaIndex (2,5,8),true,(152931/1000000)⟩, ⟨areaIndex (0,3,5),true,(23863/200000)⟩,
   ⟨areaIndex (0,2,5),true,(110051/1000000)⟩, ⟨areaIndex (1,3,4),true,(288809/1000000)⟩, ⟨areaIndex (3,8,9),true,(127839/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 24,[18],⟨areaIndex (2,4,5),false,(313081/500000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,4),false,(125531/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[253, 19, 290, 28, 10, 272],⟨areaIndex (3,5,8),true,(14679/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[254, 20, 291, 29, 6, 270],⟨areaIndex (3,8,9),true,(127987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[36, 39, 41, 292, 290, 263, 19],⟨areaIndex (4,5,8),true,(7907/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[249, 266, 278, 19, 32, 31, 287],⟨areaIndex (0,7,8),true,(124941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[250, 267, 279, 20, 16, 24, 263],⟨areaIndex (3,4,7),true,(188117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[251, 268, 280, 21, 284, 24, 3],⟨areaIndex (3,7,8),true,(150077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[251, 266, 283, 285, 306, 16, 294],⟨areaIndex (0,5,8),true,(11967/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 2, 274, 278, 33, 13],⟨areaIndex (0,2,7),true,(33419/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[8, 3, 275, 279, 261, 22],⟨areaIndex (0,3,7),false,(304221/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[9, 4, 276, 280, 13, 30],⟨areaIndex (1,2,7),true,(115713/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(115713/1000000)⟩, ⟨areaIndex (0,3,7),false,(304221/500000)⟩, ⟨areaIndex (0,2,7),true,(33419/200000)⟩,
   ⟨areaIndex (0,5,8),true,(11967/125000)⟩, ⟨areaIndex (3,7,8),true,(150077/1000000)⟩, ⟨areaIndex (3,4,7),true,(188117/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(124941/1000000)⟩, ⟨areaIndex (4,5,8),true,(7907/62500)⟩, ⟨areaIndex (3,8,9),true,(127987/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(14679/125000)⟩, ⟨areaIndex (2,3,4),false,(125531/200000)⟩, ⟨areaIndex (2,4,5),false,(313081/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 5, 277, 281, 227, 271],⟨areaIndex (3,5,7),false,(624439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 6, 278, 282, 12, 227],⟨areaIndex (4,5,7),false,(97189/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[36, 6, 276, 283, 314, 37, 41],⟨areaIndex (0,1,7),true,(135767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 267, 7, 12, 38, 313, 0],⟨areaIndex (0,1,8),true,(5399/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 268, 8, 13, 40, 25, 6],⟨areaIndex (0,2,8),true,(212257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 269, 270, 12, 36, 17, 5],⟨areaIndex (1,2,8),true,(2761/12500)⟩⟩,
   .regular ⟨.polynomial 25,[12, 280],⟨areaIndex (0,2,3),true,(724791/1000000)⟩⟩, .regular ⟨.polynomial 26,[3, 307, 296],⟨areaIndex (0,1,3),true,(12839/40000)⟩⟩,
   .regular ⟨.polynomial 1,[271, 3, 308],⟨areaIndex (2,3,8),false,(585389/1000000)⟩⟩, .regular ⟨.polynomial 28,[309, 303, 17],⟨areaIndex (0,3,9),true,(313987/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 27, 291],⟨areaIndex (1,2,3),true,(5887/15625)⟩⟩, .regular ⟨.polynomial 29,[5, 298, 287],⟨areaIndex (1,2,4),true,(2543/6250)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(2543/6250)⟩, ⟨areaIndex (1,2,3),true,(5887/15625)⟩, ⟨areaIndex (0,3,9),true,(313987/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(585389/1000000)⟩, ⟨areaIndex (0,1,3),true,(12839/40000)⟩, ⟨areaIndex (0,2,3),true,(724791/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(2761/12500)⟩, ⟨areaIndex (0,2,8),true,(212257/1000000)⟩, ⟨areaIndex (0,1,8),true,(5399/40000)⟩,
   ⟨areaIndex (0,1,7),true,(135767/1000000)⟩, ⟨areaIndex (4,5,7),false,(97189/200000)⟩, ⟨areaIndex (3,5,7),false,(624439/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 30,[293, 289, 17],⟨areaIndex (2,3,4),true,(374117/1000000)⟩⟩, .regular ⟨.polynomial 31,[294, 287, 17],⟨areaIndex (2,3,8),true,(336077/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[290, 33, 21],⟨areaIndex (2,4,5),true,(372443/1000000)⟩⟩, .regular ⟨.polynomial 33,[22, 280, 279],⟨areaIndex (4,5,7),true,(4883/15625)⟩⟩,
   .regular ⟨.polynomial 38,[5, 293, 4, 297, 26],⟨areaIndex (1,2,7),true,(116113/1000000)⟩⟩, .regular ⟨.polynomial 7,[299, 294, 298, 2, 27],⟨areaIndex (2,5,7),true,(31603/200000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 289, 38, 5, 245],⟨areaIndex (0,3,4),true,(123531/1000000)⟩⟩, .regular ⟨.polynomial 34,[319, 298, 9, 5, 282],⟨areaIndex (3,8,9),true,(128191/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 291, 310, 7, 247],⟨areaIndex (1,3,4),true,(289241/1000000)⟩⟩, .regular ⟨.polynomial 35,[331, 303, 41, 33, 275],⟨areaIndex (0,2,5),true,(110529/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 293, 320, 304, 33],⟨areaIndex (0,3,5),true,(119491/1000000)⟩⟩, .regular ⟨.polynomial 10,[5, 323, 287, 16, 297, 0, 24],⟨areaIndex (2,5,8),true,(383/2500)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(383/2500)⟩, ⟨areaIndex (0,3,5),true,(119491/1000000)⟩, ⟨areaIndex (0,2,5),true,(110529/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(289241/1000000)⟩, ⟨areaIndex (3,8,9),true,(128191/1000000)⟩, ⟨areaIndex (0,3,4),true,(123531/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(31603/200000)⟩, ⟨areaIndex (1,2,7),true,(116113/1000000)⟩, ⟨areaIndex (4,5,7),true,(4883/15625)⟩,
   ⟨areaIndex (2,4,5),true,(372443/1000000)⟩, ⟨areaIndex (2,3,8),true,(336077/1000000)⟩, ⟨areaIndex (2,3,4),true,(374117/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 41,[11, 27, 295, 19, 9, 324, 251],⟨areaIndex (0,4,8),true,(99441/1000000)⟩⟩, .regular ⟨.polynomial 11,[18, 310, 304, 22, 15, 8, 286],⟨areaIndex (1,3,7),true,(168633/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[21, 1, 302],⟨areaIndex (0,2,4),true,(202349/500000)⟩⟩, .regular ⟨.polynomial 17,[327, 321, 7],⟨areaIndex (0,3,9),true,(314191/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 2, 309],⟨areaIndex (1,2,3),true,(188873/500000)⟩⟩, .regular ⟨.polynomial 21,[305, 5, 36],⟨areaIndex (2,4,5),true,(46589/125000)⟩⟩,
   .regular ⟨.polynomial 22,[1],⟨areaIndex (1,2,5),true,(188873/500000)⟩⟩, .regular ⟨.polynomial 24,[18],⟨areaIndex (2,4,5),false,(625883/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,4),false,(78411/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[296, 19, 333, 28, 10, 315],⟨areaIndex (3,5,8),true,(23511/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[297, 20, 334, 29, 6, 313],⟨areaIndex (3,8,9),true,(32067/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[36, 39, 41, 335, 333, 306, 19],⟨areaIndex (4,5,8),true,(15819/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(15819/125000)⟩, ⟨areaIndex (3,8,9),true,(32067/250000)⟩, ⟨areaIndex (3,5,8),true,(23511/200000)⟩,
   ⟨areaIndex (2,3,4),false,(78411/125000)⟩, ⟨areaIndex (2,4,5),false,(625883/1000000)⟩, ⟨areaIndex (1,2,5),true,(188873/500000)⟩,
   ⟨areaIndex (2,4,5),true,(46589/125000)⟩, ⟨areaIndex (1,2,3),true,(188873/500000)⟩, ⟨areaIndex (0,3,9),true,(314191/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(202349/500000)⟩, ⟨areaIndex (1,3,7),true,(168633/1000000)⟩, ⟨areaIndex (0,4,8),true,(99441/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[292, 309, 321, 19, 32, 31, 330],⟨areaIndex (0,7,8),true,(62587/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[293, 310, 322, 20, 16, 24, 306],⟨areaIndex (3,4,7),true,(188259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[294, 311, 323, 21, 327, 24, 3],⟨areaIndex (3,7,8),true,(75147/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[294, 309, 326, 328, 349, 16, 337],⟨areaIndex (0,5,8),true,(47877/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 2, 317, 321, 33, 13],⟨areaIndex (0,2,7),true,(83727/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[8, 3, 318, 322, 304, 22],⟨areaIndex (0,3,7),false,(608243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[9, 4, 319, 323, 13, 30],⟨areaIndex (1,2,7),true,(58163/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 5, 320, 324, 270, 314],⟨areaIndex (3,5,7),false,(312137/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 6, 321, 325, 12, 270],⟨areaIndex (4,5,7),false,(485667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[36, 6, 319, 326, 357, 37, 41],⟨areaIndex (0,1,7),true,(67943/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 310, 7, 12, 38, 356, 0],⟨areaIndex (0,1,8),true,(135037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 311, 8, 13, 40, 25, 6],⟨areaIndex (0,2,8),true,(53189/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(53189/250000)⟩, ⟨areaIndex (0,1,8),true,(135037/1000000)⟩, ⟨areaIndex (0,1,7),true,(67943/500000)⟩,
   ⟨areaIndex (4,5,7),false,(485667/1000000)⟩, ⟨areaIndex (3,5,7),false,(312137/500000)⟩, ⟨areaIndex (1,2,7),true,(58163/500000)⟩,
   ⟨areaIndex (0,3,7),false,(608243/1000000)⟩, ⟨areaIndex (0,2,7),true,(83727/500000)⟩, ⟨areaIndex (0,5,8),true,(47877/500000)⟩,
   ⟨areaIndex (3,7,8),true,(75147/500000)⟩, ⟨areaIndex (3,4,7),true,(188259/1000000)⟩, ⟨areaIndex (0,7,8),true,(62587/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 312, 313, 12, 36, 17, 5],⟨areaIndex (1,2,8),true,(222023/1000000)⟩⟩, .regular ⟨.polynomial 25,[12, 323],⟨areaIndex (0,2,3),true,(22657/31250)⟩⟩,
   .regular ⟨.polynomial 26,[3, 350, 339],⟨areaIndex (0,1,3),true,(321037/1000000)⟩⟩, .regular ⟨.polynomial 1,[314, 3, 351],⟨areaIndex (2,3,8),false,(58489/100000)⟩⟩,
   .regular ⟨.polynomial 28,[352, 346, 17],⟨areaIndex (0,3,9),true,(78567/250000)⟩⟩, .regular ⟨.polynomial 37,[10, 27, 334],⟨areaIndex (1,2,3),true,(377959/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 341, 330],⟨areaIndex (1,2,4),true,(408023/1000000)⟩⟩, .regular ⟨.polynomial 30,[336, 332, 17],⟨areaIndex (2,3,4),true,(374259/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[337, 330, 17],⟨areaIndex (2,3,8),true,(168147/500000)⟩⟩, .regular ⟨.polynomial 32,[333, 33, 21],⟨areaIndex (2,4,5),true,(23297/62500)⟩⟩,
   .regular ⟨.polynomial 33,[22, 323, 322],⟨areaIndex (4,5,7),true,(39069/125000)⟩⟩, .regular ⟨.polynomial 38,[5, 336, 4, 340, 26],⟨areaIndex (1,2,7),true,(116527/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(116527/1000000)⟩, ⟨areaIndex (4,5,7),true,(39069/125000)⟩, ⟨areaIndex (2,4,5),true,(23297/62500)⟩,
   ⟨areaIndex (2,3,8),true,(168147/500000)⟩, ⟨areaIndex (2,3,4),true,(374259/1000000)⟩, ⟨areaIndex (1,2,4),true,(408023/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(377959/1000000)⟩, ⟨areaIndex (0,3,9),true,(78567/250000)⟩, ⟨areaIndex (2,3,8),false,(58489/100000)⟩,
   ⟨areaIndex (0,1,3),true,(321037/1000000)⟩, ⟨areaIndex (0,2,3),true,(22657/31250)⟩, ⟨areaIndex (1,2,8),true,(222023/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 7,[342, 337, 341, 2, 27],⟨areaIndex (2,5,7),true,(158153/1000000)⟩⟩, .regular ⟨.polynomial 39,[11, 332, 38, 5, 288],⟨areaIndex (0,3,4),true,(61823/500000)⟩⟩,
   .regular ⟨.polynomial 34,[362, 341, 9, 5, 325],⟨areaIndex (3,8,9),true,(128373/1000000)⟩⟩, .regular ⟨.polynomial 40,[9, 334, 353, 7, 290],⟨areaIndex (1,3,4),true,(144729/500000)⟩⟩,
   .regular ⟨.polynomial 35,[374, 346, 41, 33, 318],⟨areaIndex (0,2,5),true,(6923/62500)⟩⟩, .regular ⟨.polynomial 36,[0, 336, 363, 347, 33],⟨areaIndex (0,3,5),true,(5979/50000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 366, 330, 16, 340, 0, 24],⟨areaIndex (2,5,8),true,(3833/25000)⟩⟩, .regular ⟨.polynomial 41,[11, 27, 338, 19, 9, 367, 294],⟨areaIndex (0,4,8),true,(49773/500000)⟩⟩,
   .regular ⟨.polynomial 11,[18, 353, 347, 22, 15, 8, 329],⟨areaIndex (1,3,7),true,(42229/250000)⟩⟩, .regular ⟨.polynomial 16,[21, 1, 345],⟨areaIndex (0,2,4),true,(202651/500000)⟩⟩,
   .regular ⟨.polynomial 17,[370, 364, 7],⟨areaIndex (0,3,9),true,(314373/1000000)⟩⟩, .regular ⟨.polynomial 18,[11, 2, 352],⟨areaIndex (1,2,3),true,(378443/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(378443/1000000)⟩, ⟨areaIndex (0,3,9),true,(314373/1000000)⟩, ⟨areaIndex (0,2,4),true,(202651/500000)⟩,
   ⟨areaIndex (1,3,7),true,(42229/250000)⟩, ⟨areaIndex (0,4,8),true,(49773/500000)⟩, ⟨areaIndex (2,5,8),true,(3833/25000)⟩,
   ⟨areaIndex (0,3,5),true,(5979/50000)⟩, ⟨areaIndex (0,2,5),true,(6923/62500)⟩, ⟨areaIndex (1,3,4),true,(144729/500000)⟩,
   ⟨areaIndex (3,8,9),true,(128373/1000000)⟩, ⟨areaIndex (0,3,4),true,(61823/500000)⟩, ⟨areaIndex (2,5,7),true,(158153/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 21,[348, 5, 36],⟨areaIndex (2,4,5),true,(46609/125000)⟩⟩, .regular ⟨.polynomial 22,[1],⟨areaIndex (1,2,5),true,(378443/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[18],⟨areaIndex (2,4,5),false,(625741/1000000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,4),false,(78391/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[339, 19, 376, 28, 10, 358],⟨areaIndex (3,5,8),true,(58809/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[340, 20, 377, 29, 6, 356],⟨areaIndex (3,8,9),true,(128413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[36, 39, 41, 378, 376, 349, 19],⟨areaIndex (4,5,8),true,(126569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[335, 352, 364, 19, 32, 31, 373],⟨areaIndex (0,7,8),true,(62643/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[336, 353, 365, 20, 16, 24, 349],⟨areaIndex (3,4,7),true,(188331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[337, 354, 366, 21, 370, 24, 3],⟨areaIndex (3,7,8),true,(30081/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[337, 352, 369, 371, 392, 16, 380],⟨areaIndex (0,5,8),true,(23941/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 2, 360, 364, 33, 13],⟨areaIndex (0,2,7),true,(167621/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(167621/1000000)⟩, ⟨areaIndex (0,5,8),true,(23941/250000)⟩, ⟨areaIndex (3,7,8),true,(30081/200000)⟩,
   ⟨areaIndex (3,4,7),true,(188331/1000000)⟩, ⟨areaIndex (0,7,8),true,(62643/500000)⟩, ⟨areaIndex (4,5,8),true,(126569/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(128413/1000000)⟩, ⟨areaIndex (3,5,8),true,(58809/500000)⟩, ⟨areaIndex (2,3,4),false,(78391/125000)⟩,
   ⟨areaIndex (2,4,5),false,(625741/1000000)⟩, ⟨areaIndex (1,2,5),true,(378443/1000000)⟩, ⟨areaIndex (2,4,5),true,(46609/125000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[8, 3, 361, 365, 347, 22],⟨areaIndex (0,3,7),false,(608153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[9, 4, 362, 366, 13, 30],⟨areaIndex (1,2,7),true,(116629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 5, 363, 367, 313, 357],⟨areaIndex (3,5,7),false,(312101/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 6, 364, 368, 12, 313],⟨areaIndex (4,5,7),false,(485531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[36, 6, 362, 369, 400, 37, 41],⟨areaIndex (0,1,7),true,(67971/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 353, 7, 12, 38, 399, 0],⟨areaIndex (0,1,8),true,(67533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 354, 8, 13, 40, 25, 6],⟨areaIndex (0,2,8),true,(106499/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 355, 356, 12, 36, 17, 5],⟨areaIndex (1,2,8),true,(3478/15625)⟩⟩,
   .regular ⟨.polynomial 25,[12, 366],⟨areaIndex (0,2,3),true,(45321/62500)⟩⟩, .regular ⟨.polynomial 26,[3, 393, 382],⟨areaIndex (0,1,3),true,(160533/500000)⟩⟩,
   .regular ⟨.polynomial 1,[357, 3, 394],⟨areaIndex (2,3,8),false,(73081/125000)⟩⟩, .regular ⟨.polynomial 28,[395, 389, 17],⟨areaIndex (0,3,9),true,(314413/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(314413/1000000)⟩, ⟨areaIndex (2,3,8),false,(73081/125000)⟩, ⟨areaIndex (0,1,3),true,(160533/500000)⟩,
   ⟨areaIndex (0,2,3),true,(45321/62500)⟩, ⟨areaIndex (1,2,8),true,(3478/15625)⟩, ⟨areaIndex (0,2,8),true,(106499/500000)⟩,
   ⟨areaIndex (0,1,8),true,(67533/500000)⟩, ⟨areaIndex (0,1,7),true,(67971/500000)⟩, ⟨areaIndex (4,5,7),false,(485531/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(312101/500000)⟩, ⟨areaIndex (1,2,7),true,(116629/1000000)⟩, ⟨areaIndex (0,3,7),false,(608153/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 37,[10, 27, 377],⟨areaIndex (1,2,3),true,(75709/200000)⟩⟩, .regular ⟨.polynomial 29,[5, 384, 373],⟨areaIndex (1,2,4),true,(25537/62500)⟩⟩,
   .regular ⟨.polynomial 30,[379, 375, 17],⟨areaIndex (2,3,4),true,(374331/1000000)⟩⟩, .regular ⟨.polynomial 31,[380, 373, 17],⟨areaIndex (2,3,8),true,(67281/200000)⟩⟩,
   .regular ⟨.polynomial 32,[376, 33, 21],⟨areaIndex (2,4,5),true,(372889/1000000)⟩⟩, .regular ⟨.polynomial 33,[22, 366, 365],⟨areaIndex (4,5,7),true,(312569/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 379, 4, 383, 26],⟨areaIndex (1,2,7),true,(14591/125000)⟩⟩, .regular ⟨.polynomial 7,[385, 380, 384, 2, 27],⟨areaIndex (2,5,7),true,(79107/500000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 375, 38, 5, 331],⟨areaIndex (0,3,4),true,(15463/125000)⟩⟩, .regular ⟨.polynomial 42,[39, 5, 405, 387, 368],⟨areaIndex (3,5,8),true,(1838/15625)⟩⟩,
   .regular ⟨.polynomial 34,[406, 385, 10, 6, 369],⟨areaIndex (3,8,9),true,(128467/1000000)⟩⟩, .regular ⟨.polynomial 40,[10, 378, 397, 8, 334],⟨areaIndex (1,3,4),true,(289567/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(289567/1000000)⟩, ⟨areaIndex (3,8,9),true,(128467/1000000)⟩, ⟨areaIndex (3,5,8),true,(1838/15625)⟩,
   ⟨areaIndex (0,3,4),true,(15463/125000)⟩, ⟨areaIndex (2,5,7),true,(79107/500000)⟩, ⟨areaIndex (1,2,7),true,(14591/125000)⟩,
   ⟨areaIndex (4,5,7),true,(312569/1000000)⟩, ⟨areaIndex (2,4,5),true,(372889/1000000)⟩, ⟨areaIndex (2,3,8),true,(67281/200000)⟩,
   ⟨areaIndex (2,3,4),true,(374331/1000000)⟩, ⟨areaIndex (1,2,4),true,(25537/62500)⟩, ⟨areaIndex (1,2,3),true,(75709/200000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 35,[418, 390, 42, 34, 362],⟨areaIndex (0,2,5),true,(55443/500000)⟩⟩, .regular ⟨.polynomial 36,[0, 380, 407, 391, 34],⟨areaIndex (0,3,5),true,(957/8000)⟩⟩,
   .regular ⟨.polynomial 43,[36, 4, 400, 43, 337],⟨areaIndex (1,5,8),true,(30357/200000)⟩⟩, .regular ⟨.polynomial 10,[7, 411, 375, 18, 385, 1, 26],⟨areaIndex (2,5,8),true,(4793/31250)⟩⟩,
   .regular ⟨.polynomial 41,[13, 29, 383, 21, 11, 412, 339],⟨areaIndex (0,4,8),true,(99597/1000000)⟩⟩, .regular ⟨.polynomial 11,[20, 398, 392, 24, 17, 10, 374],⟨areaIndex (1,3,7),true,(33811/200000)⟩⟩,
   .regular ⟨.polynomial 44,[17, 378, 404, 388, 40, 32, 341],⟨areaIndex (1,7,8),true,(40967/250000)⟩⟩, .regular ⟨.polynomial 45,[397, 400, 405, 388, 41, 383, 373],⟨areaIndex (5,7,9),true,(225131/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[25, 3, 392],⟨areaIndex (0,2,4),true,(81119/200000)⟩⟩, .regular ⟨.polynomial 17,[417, 411, 10],⟨areaIndex (0,3,9),true,(314467/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[15, 4, 399],⟨areaIndex (1,2,3),true,(378783/1000000)⟩⟩, .regular ⟨.polynomial 46,[406, 4, 384],⟨areaIndex (1,4,7),true,(87467/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(87467/250000)⟩, ⟨areaIndex (1,2,3),true,(378783/1000000)⟩, ⟨areaIndex (0,3,9),true,(314467/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(81119/200000)⟩, ⟨areaIndex (5,7,9),true,(225131/1000000)⟩, ⟨areaIndex (1,7,8),true,(40967/250000)⟩,
   ⟨areaIndex (1,3,7),true,(33811/200000)⟩, ⟨areaIndex (0,4,8),true,(99597/1000000)⟩, ⟨areaIndex (2,5,8),true,(4793/31250)⟩,
   ⟨areaIndex (1,5,8),true,(30357/200000)⟩, ⟨areaIndex (0,3,5),true,(957/8000)⟩, ⟨areaIndex (0,2,5),true,(55443/500000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 21,[396, 8, 41],⟨areaIndex (2,4,5),true,(74589/200000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (1,2,5),true,(378783/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[23],⟨areaIndex (2,4,5),false,(625669/1000000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,4),false,(125411/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[387, 24, 424, 33, 14, 406],⟨areaIndex (3,5,8),true,(117649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[388, 25, 425, 34, 7, 404],⟨areaIndex (3,8,9),true,(128487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[41, 44, 46, 426, 424, 397, 24],⟨areaIndex (4,5,8),true,(7911/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[383, 400, 412, 24, 37, 36, 421],⟨areaIndex (0,7,8),true,(6267/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[384, 401, 413, 25, 20, 29, 397],⟨areaIndex (3,4,7),true,(188367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[385, 402, 414, 26, 418, 29, 3],⟨areaIndex (3,7,8),true,(150461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[384, 5, 19, 419, 415, 398, 14],⟨areaIndex (7,8,9),true,(10541/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 2, 408, 412, 38, 14],⟨areaIndex (0,2,7),true,(167701/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(167701/1000000)⟩, ⟨areaIndex (7,8,9),true,(10541/100000)⟩, ⟨areaIndex (3,7,8),true,(150461/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(188367/1000000)⟩, ⟨areaIndex (0,7,8),true,(6267/50000)⟩, ⟨areaIndex (4,5,8),true,(7911/62500)⟩,
   ⟨areaIndex (3,8,9),true,(128487/1000000)⟩, ⟨areaIndex (3,5,8),true,(117649/1000000)⟩, ⟨areaIndex (2,3,4),false,(125411/200000)⟩,
   ⟨areaIndex (2,4,5),false,(625669/1000000)⟩, ⟨areaIndex (1,2,5),true,(378783/1000000)⟩, ⟨areaIndex (2,4,5),true,(74589/200000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[8, 3, 409, 413, 395, 27],⟨areaIndex (0,3,7),false,(38007/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[9, 4, 410, 414, 14, 35],⟨areaIndex (1,2,7),true,(116777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 5, 411, 415, 361, 405],⟨areaIndex (3,5,7),false,(624169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 6, 412, 416, 12, 361],⟨areaIndex (4,5,7),false,(60683/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[41, 6, 410, 417, 448, 42, 46],⟨areaIndex (0,1,7),true,(135969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 401, 7, 12, 43, 447, 0],⟨areaIndex (0,1,8),true,(3377/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 402, 8, 13, 45, 29, 6],⟨areaIndex (0,2,8),true,(213117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 403, 404, 12, 41, 17, 5],⟨areaIndex (1,2,8),true,(27859/125000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 414],⟨areaIndex (0,2,3),true,(72519/100000)⟩⟩, .regular ⟨.polynomial 26,[3, 441, 430],⟨areaIndex (0,1,3),true,(8027/25000)⟩⟩,
   .regular ⟨.polynomial 28,[442, 436, 16],⟨areaIndex (0,3,9),true,(314487/1000000)⟩⟩, .regular ⟨.polynomial 37,[9, 29, 424],⟨areaIndex (1,2,3),true,(23677/62500)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(23677/62500)⟩, ⟨areaIndex (0,3,9),true,(314487/1000000)⟩, ⟨areaIndex (0,1,3),true,(8027/25000)⟩,
   ⟨areaIndex (0,2,3),true,(72519/100000)⟩, ⟨areaIndex (1,2,8),true,(27859/125000)⟩, ⟨areaIndex (0,2,8),true,(213117/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(3377/25000)⟩, ⟨areaIndex (0,1,7),true,(135969/1000000)⟩, ⟨areaIndex (4,5,7),false,(60683/125000)⟩,
   ⟨areaIndex (3,5,7),false,(624169/1000000)⟩, ⟨areaIndex (1,2,7),true,(116777/1000000)⟩, ⟨areaIndex (0,3,7),false,(38007/62500)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 29,[4, 431, 420],⟨areaIndex (1,2,4),true,(51109/125000)⟩⟩, .regular ⟨.polynomial 30,[426, 422, 16],⟨areaIndex (2,3,4),true,(374367/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[427, 420, 16],⟨areaIndex (2,3,8),true,(336461/1000000)⟩⟩, .regular ⟨.polynomial 32,[423, 35, 20],⟨areaIndex (2,4,5),true,(46619/125000)⟩⟩,
   .regular ⟨.polynomial 47,[422, 421, 17],⟨areaIndex (2,8,9),true,(29141/100000)⟩⟩, .regular ⟨.polynomial 33,[22, 414, 413],⟨areaIndex (4,5,7),true,(4884/15625)⟩⟩,
   .regular ⟨.polynomial 38,[6, 427, 5, 431, 26],⟨areaIndex (1,2,7),true,(58413/500000)⟩⟩, .regular ⟨.polynomial 7,[433, 428, 432, 3, 27],⟨areaIndex (2,5,7),true,(79121/500000)⟩⟩,
   .regular ⟨.polynomial 42,[42, 5, 452, 434, 415],⟨areaIndex (3,5,8),true,(117657/1000000)⟩⟩, .regular ⟨.polynomial 34,[453, 432, 10, 6, 416],⟨areaIndex (3,8,9),true,(25703/200000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 425, 444, 8, 381],⟨areaIndex (1,3,4),true,(14481/50000)⟩⟩, .regular ⟨.polynomial 35,[465, 437, 45, 33, 409],⟨areaIndex (0,2,5),true,(3467/31250)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(3467/31250)⟩, ⟨areaIndex (1,3,4),true,(14481/50000)⟩, ⟨areaIndex (3,8,9),true,(25703/200000)⟩,
   ⟨areaIndex (3,5,8),true,(117657/1000000)⟩, ⟨areaIndex (2,5,7),true,(79121/500000)⟩, ⟨areaIndex (1,2,7),true,(58413/500000)⟩,
   ⟨areaIndex (4,5,7),true,(4884/15625)⟩, ⟨areaIndex (2,8,9),true,(29141/100000)⟩, ⟨areaIndex (2,4,5),true,(46619/125000)⟩,
   ⟨areaIndex (2,3,8),true,(336461/1000000)⟩, ⟨areaIndex (2,3,4),true,(374367/1000000)⟩, ⟨areaIndex (1,2,4),true,(51109/125000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 36,[0, 427, 454, 438, 33],⟨areaIndex (0,3,5),true,(119647/1000000)⟩⟩, .regular ⟨.polynomial 43,[35, 4, 447, 45, 384],⟨areaIndex (1,5,8),true,(151877/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[38, 431, 443, 435, 406],⟨areaIndex (4,7,9),true,(147077/1000000)⟩⟩, .regular ⟨.polynomial 10,[7, 459, 423, 18, 433, 2, 26],⟨areaIndex (2,5,8),true,(153403/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[19, 445, 439, 23, 17, 9, 421],⟨areaIndex (1,3,7),true,(169123/1000000)⟩⟩, .regular ⟨.polynomial 45,[443, 446, 451, 434, 39, 429, 419],⟨areaIndex (5,7,9),true,(225177/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[462, 456, 8],⟨areaIndex (0,3,9),true,(62903/200000)⟩⟩, .regular ⟨.polynomial 18,[12, 2, 444],⟨areaIndex (1,2,3),true,(378949/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[13, 449, 437],⟨areaIndex (1,2,9),true,(151413/500000)⟩⟩, .regular ⟨.polynomial 21,[441, 5, 38],⟨areaIndex (2,4,5),true,(372979/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[443, 439, 7],⟨areaIndex (2,4,9),true,(333077/1000000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (1,2,5),true,(378949/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(378949/1000000)⟩, ⟨areaIndex (2,4,9),true,(333077/1000000)⟩, ⟨areaIndex (2,4,5),true,(372979/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(151413/500000)⟩, ⟨areaIndex (1,2,3),true,(378949/1000000)⟩, ⟨areaIndex (0,3,9),true,(62903/200000)⟩,
   ⟨areaIndex (5,7,9),true,(225177/1000000)⟩, ⟨areaIndex (1,3,7),true,(169123/1000000)⟩, ⟨areaIndex (2,5,8),true,(153403/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(147077/1000000)⟩, ⟨areaIndex (1,5,8),true,(151877/1000000)⟩, ⟨areaIndex (0,3,5),true,(119647/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 24,[22],⟨areaIndex (2,4,5),false,(625633/1000000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,4),false,(627021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[433, 23, 470, 31, 13, 452],⟨areaIndex (3,5,8),true,(23533/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[38, 41, 43, 471, 469, 442, 21],⟨areaIndex (4,5,8),true,(6329/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[428, 445, 457, 21, 30, 31, 9],⟨areaIndex (0,3,7),true,(397777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[429, 446, 458, 22, 18, 27, 442],⟨areaIndex (3,4,7),true,(37677/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[428, 3, 16, 463, 459, 442, 12],⟨areaIndex (7,8,9),true,(52707/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[5, 1, 452, 456, 11, 30],⟨areaIndex (1,2,7),true,(116849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 2, 453, 457, 403, 447],⟨areaIndex (3,5,7),false,(312077/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 3, 454, 458, 8, 403],⟨areaIndex (4,5,7),false,(485431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[0, 442, 443, 6, 33, 10, 2],⟨areaIndex (1,2,8),true,(223009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,5, true⟩,[1, 443, 444, 7, 450, 2],⟨areaIndex (3,5,8),false,(22949/62500)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(22949/62500)⟩, ⟨areaIndex (1,2,8),true,(223009/1000000)⟩, ⟨areaIndex (4,5,7),false,(485431/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(312077/500000)⟩, ⟨areaIndex (1,2,7),true,(116849/1000000)⟩, ⟨areaIndex (7,8,9),true,(52707/500000)⟩,
   ⟨areaIndex (3,4,7),true,(37677/200000)⟩, ⟨areaIndex (0,3,7),true,(397777/1000000)⟩, ⟨areaIndex (4,5,8),true,(6329/50000)⟩,
   ⟨areaIndex (3,5,8),true,(23533/200000)⟩, ⟨areaIndex (2,3,4),false,(627021/1000000)⟩, ⟨areaIndex (2,4,5),false,(625633/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(72519/100000)⟩,
   ⟨areaIndex (0,3,7),true,(397777/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(62903/200000)⟩,
   ⟨areaIndex (1,2,7),true,(116849/1000000)⟩, ⟨areaIndex (1,2,8),true,(223009/1000000)⟩, ⟨areaIndex (1,2,9),true,(151413/500000)⟩,
   ⟨areaIndex (1,3,7),true,(169123/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(374367/1000000)⟩, ⟨areaIndex (2,3,4),false,(627021/1000000)⟩, ⟨areaIndex (2,3,8),true,(336461/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(333077/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(29141/100000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),false,(22949/62500)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (7,8,9),true,(52707/500000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hsub : exported.all (state35.contains) = true := by decide +kernel
  intro e he
  exact hb36 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmppmpStage0
