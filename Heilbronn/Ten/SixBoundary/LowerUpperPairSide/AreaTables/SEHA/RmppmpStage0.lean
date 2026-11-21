module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(692393/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((42747/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((79249/250000),(907/1000)), ((119863/1000000),(865791/1000000)), ((21133/200000),(645551/1000000)), ((212863/1000000),(177089/200000)), ((71/100),(1)), ((119863/1000000),(595037/1000000))]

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
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true,
   Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(84136739043/200000000000)⟩,
   ⟨areaIndex (1,3,4),true,(454853/3125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(118414404761/1000000000000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (84136739043/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (454853/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (118414404761/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (2,4,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨7,0,2,4,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 8 1 2 4 5

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 8 2 3 4 5

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 2 4 5 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 4 1 3 5 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 5 0 3 4 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 5 1 3 4 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,2,4,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,2,3,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,2,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,3,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (2,4,5,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def terms23 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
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

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,2,4) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,5,7) 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (1,2,4) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (1,5,7) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (2,4,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (3,8,9) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 2 5 0 3 4 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,4,5,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,5,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (2,4,5,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,3,5) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 0 4 2 5 7 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 4 8 0 1 2 5

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,5,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (1,3,5,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (2,4,7,8)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (2,5,7,8)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (0,2,3) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (2,3,5) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 7 9 0 2 3 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (0,3,9) 7

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 2 5 0 3 8 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (1,2,3) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (2,4,5) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨2,1,4,5,8⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 2 4 0 7 8 9

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 7 9 1 2 3 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (1,3,9) 7

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨2,0,4,5,8⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 2 5 1 3 8 9

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 2 4 1 7 8 9

def clause66 : Clause := [(relation66.index facts true).getD []]

def terms67 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause67 : Clause := [(terms67.index facts).getD []]

theorem clause67_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause67).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms67 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms67,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation68 : Relation := .affine (0,3,7,9)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (1,3,4,7)

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (1,3,7,9)

def clause70 : Clause := [(relation70.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   clause23_holds S hbox hs,
   clause24_holds S hbox hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   clause67_holds S hs,
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 25, 14],⟨areaIndex (2,5,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 0,[1, 26, 24],⟨areaIndex (4,5,7),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[57, 28, 51, 40, 12],⟨areaIndex (1,2,5),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 2,[32, 26, 31, 28, 3],⟨areaIndex (2,3,7),true,(11069/100000)⟩⟩,
   .regular ⟨.polynomial 3,[39, 0, 38, 32, 9],⟨areaIndex (3,5,7),true,(160097/1000000)⟩⟩, .regular ⟨.polynomial 4,[57, 31, 50, 2, 7],⟨areaIndex (0,2,5),true,(3303/31250)⟩⟩,
   .regular ⟨.polynomial 5,[32, 1, 29, 25, 7],⟨areaIndex (4,5,7),true,(28393/200000)⟩⟩, .regular ⟨.polynomial 6,[35, 19, 29, 2, 6],⟨areaIndex (3,5,8),true,(57097/500000)⟩⟩,
   .regular ⟨.polynomial 7,[34, 20, 30, 1, 7],⟨areaIndex (4,5,8),true,(11177/100000)⟩⟩, .regular ⟨.polynomial 8,[53, 32, 51, 34, 7],⟨areaIndex (0,2,7),true,(101837/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[43, 33, 41, 35, 8],⟨areaIndex (1,2,7),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 10,[49, 52, 37, 61, 8, 54, 13],⟨areaIndex (0,2,8),true,(1773/15625)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(1773/15625)⟩, ⟨areaIndex (1,2,7),true,(101837/1000000)⟩, ⟨areaIndex (0,2,7),true,(101837/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(11177/100000)⟩, ⟨areaIndex (3,5,8),true,(57097/500000)⟩, ⟨areaIndex (4,5,7),true,(28393/200000)⟩,
   ⟨areaIndex (0,2,5),true,(3303/31250)⟩, ⟨areaIndex (3,5,7),true,(160097/1000000)⟩, ⟨areaIndex (2,3,7),true,(11069/100000)⟩,
   ⟨areaIndex (1,2,5),true,(25661/250000)⟩, ⟨areaIndex (4,5,7),false,(509577/1000000)⟩, ⟨areaIndex (2,5,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[41, 53, 31, 0, 40, 55, 12],⟨areaIndex (0,3,8),true,(3907/40000)⟩⟩, .regular ⟨.polynomial 12,[39, 47, 36, 49, 38, 48, 18],⟨areaIndex (4,5,7),true,(12993/62500)⟩⟩,
   .regular ⟨.polynomial 13,[49, 39, 45, 43, 48, 40, 18],⟨areaIndex (3,5,7),true,(176193/1000000)⟩⟩, .regular ⟨.polynomial 14,[63, 38, 33, 9, 62, 41, 16],⟨areaIndex (0,4,7),true,(55629/500000)⟩⟩,
   .regular ⟨.polynomial 15,[52, 39, 34, 13, 50, 42, 17],⟨areaIndex (1,4,7),true,(118807/1000000)⟩⟩, .regular ⟨.polynomial 16,[7, 64, 13],⟨areaIndex (0,2,3),true,(305527/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 2, 43],⟨areaIndex (0,2,4),true,(61219/200000)⟩⟩, .regular ⟨.polynomial 18,[62, 60, 10],⟨areaIndex (0,4,5),true,(29777/100000)⟩⟩,
   .regular ⟨.polynomial 19,[9, 54, 16],⟨areaIndex (1,2,3),true,(305527/1000000)⟩⟩, .regular ⟨.polynomial 20,[10, 4, 46],⟨areaIndex (1,2,4),true,(78411/250000)⟩⟩,
   .regular ⟨.polynomial 21,[18, 43, 38],⟨areaIndex (2,3,8),true,(29669/100000)⟩⟩, .regular ⟨.polynomial 22,[23, 48, 9],⟨areaIndex (2,5,7),false,(580689/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(580689/1000000)⟩, ⟨areaIndex (2,3,8),true,(29669/100000)⟩, ⟨areaIndex (1,2,4),true,(78411/250000)⟩,
   ⟨areaIndex (1,2,3),true,(305527/1000000)⟩, ⟨areaIndex (0,4,5),true,(29777/100000)⟩, ⟨areaIndex (0,2,4),true,(61219/200000)⟩,
   ⟨areaIndex (0,2,3),true,(305527/1000000)⟩, ⟨areaIndex (1,4,7),true,(118807/1000000)⟩, ⟨areaIndex (0,4,7),true,(55629/500000)⟩,
   ⟨areaIndex (3,5,7),true,(176193/1000000)⟩, ⟨areaIndex (4,5,7),true,(12993/62500)⟩, ⟨areaIndex (0,3,8),true,(3907/40000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[50],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 24,[42],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (1,2,5),true,(305527/1000000)⟩⟩, .regular ⟨.polynomial 26,[7],⟨areaIndex (0,2,5),true,(29777/100000)⟩⟩,
   .regular ⟨.polynomial 27,[47],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,5, false⟩,[39, 54, 13, 19, 38, 35],⟨areaIndex (0,5,7),false,(86757/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[40, 55, 14, 20, 76, 57, 47],⟨areaIndex (3,7,9),true,(112621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[38, 0, 70, 78, 86, 10, 68],⟨areaIndex (1,2,7),true,(11811/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[38, 23, 73, 75, 87, 10, 5],⟨areaIndex (1,2,8),true,(144919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[39, 24, 74, 76, 84, 16, 64],⟨areaIndex (1,7,8),true,(118387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[40, 25, 75, 77, 81, 52, 19],⟨areaIndex (3,7,8),true,(102971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[5, 47, 75, 76, 83, 54, 53],⟨areaIndex (3,4,8),true,(19281/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(19281/200000)⟩, ⟨areaIndex (3,7,8),true,(102971/1000000)⟩, ⟨areaIndex (1,7,8),true,(118387/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(144919/1000000)⟩, ⟨areaIndex (1,2,7),true,(11811/100000)⟩, ⟨areaIndex (3,7,9),true,(112621/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(86757/125000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(29777/100000)⟩,
   ⟨areaIndex (1,2,5),true,(305527/1000000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[41, 32, 70, 4, 89, 17, 84],⟨areaIndex (0,4,7),true,(67357/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[42, 33, 71, 5, 87, 25, 24],⟨areaIndex (0,7,8),true,(48269/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[43, 34, 72, 6, 70, 62, 2],⟨areaIndex (4,7,8),true,(14813/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,1,5, false⟩,[43, 64, 22, 7, 42, 41],⟨areaIndex (1,5,7),false,(189931/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[0, 52, 6, 70, 76, 59, 58],⟨areaIndex (3,4,8),true,(99433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 26, 64, 37, 96, 95, 93],⟨areaIndex (0,1,7),true,(11089/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[13, 27, 65, 38, 24, 14],⟨areaIndex (0,2,7),true,(65161/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[14, 35, 65, 20, 98, 97, 95],⟨areaIndex (0,1,8),true,(98963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[15, 36, 66, 21, 73, 44],⟨areaIndex (2,4,8),false,(41753/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[16, 37, 67, 22, 20, 62, 19],⟨areaIndex (4,8,9),false,(127263/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[1, 7, 67, 71, 73, 63, 61],⟨areaIndex (3,7,9),true,(118893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[23, 59, 68, 69, 20, 78],⟨areaIndex (1,5,8),true,(46807/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(46807/500000)⟩, ⟨areaIndex (3,7,9),true,(118893/1000000)⟩, ⟨areaIndex (4,8,9),false,(127263/200000)⟩,
   ⟨areaIndex (2,4,8),false,(41753/62500)⟩, ⟨areaIndex (0,1,8),true,(98963/1000000)⟩, ⟨areaIndex (0,2,7),true,(65161/500000)⟩,
   ⟨areaIndex (0,1,7),true,(11089/100000)⟩, ⟨areaIndex (3,4,8),true,(99433/1000000)⟩, ⟨areaIndex (1,5,7),false,(189931/250000)⟩,
   ⟨areaIndex (4,7,8),true,(14813/125000)⟩, ⟨areaIndex (0,7,8),true,(48269/500000)⟩, ⟨areaIndex (0,4,7),true,(67357/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[2, 59, 61, 9, 26, 15, 85],⟨areaIndex (1,2,7),true,(33209/250000)⟩⟩, .regular ⟨.polynomial 28,[14, 61],⟨areaIndex (2,3,5),true,(702821/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[11, 62],⟨areaIndex (2,4,5),true,(359177/500000)⟩⟩, .regular ⟨.polynomial 30,[8, 14, 76],⟨areaIndex (0,2,4),true,(89509/250000)⟩⟩,
   .regular ⟨.polynomial 31,[93, 14, 64],⟨areaIndex (0,5,7),true,(141269/500000)⟩⟩, .regular ⟨.polynomial 32,[4, 36, 78],⟨areaIndex (1,2,4),true,(344643/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 20, 66],⟨areaIndex (1,5,7),true,(305001/1000000)⟩⟩, .regular ⟨.polynomial 34,[80, 76, 16],⟨areaIndex (2,4,8),true,(38063/125000)⟩⟩,
   .regular ⟨.polynomial 35,[21, 9, 67],⟨areaIndex (3,8,9),true,(19679/62500)⟩⟩, .regular ⟨.polynomial 36,[5, 80, 29, 82, 57],⟨areaIndex (0,2,7),true,(144723/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 81, 31, 83, 58],⟨areaIndex (1,2,7),true,(70651/500000)⟩⟩, .regular ⟨.polynomial 2,[88, 82, 9, 84, 59],⟨areaIndex (2,3,7),true,(5581/50000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(5581/50000)⟩, ⟨areaIndex (1,2,7),true,(70651/500000)⟩, ⟨areaIndex (0,2,7),true,(144723/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(19679/62500)⟩, ⟨areaIndex (2,4,8),true,(38063/125000)⟩, ⟨areaIndex (1,5,7),true,(305001/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(344643/1000000)⟩, ⟨areaIndex (0,5,7),true,(141269/500000)⟩, ⟨areaIndex (0,2,4),true,(89509/250000)⟩,
   ⟨areaIndex (2,4,5),true,(359177/500000)⟩, ⟨areaIndex (2,3,5),true,(702821/1000000)⟩, ⟨areaIndex (1,2,7),true,(33209/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[33, 72, 5, 82, 36],⟨areaIndex (1,5,8),true,(48889/500000)⟩⟩, .regular ⟨.polynomial 7,[10, 73, 83, 47, 37],⟨areaIndex (4,5,8),true,(148341/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 103, 11, 18, 35, 105, 64],⟨areaIndex (0,2,8),true,(37307/250000)⟩⟩, .regular ⟨.polynomial 13,[98, 88, 8, 92, 97, 12, 67],⟨areaIndex (3,5,7),true,(183081/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[112, 87, 82, 36, 111, 13, 35],⟨areaIndex (0,4,7),true,(70307/500000)⟩⟩, .regular ⟨.polynomial 39,[113, 87, 24, 37, 108, 15, 65],⟨areaIndex (0,3,8),true,(120219/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[102, 89, 84, 39, 100, 15, 37],⟨areaIndex (1,4,7),true,(149757/1000000)⟩⟩, .regular ⟨.polynomial 17,[9, 2, 92],⟨areaIndex (0,2,4),true,(378337/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[111, 109, 6],⟨areaIndex (0,4,5),true,(334341/1000000)⟩⟩, .regular ⟨.polynomial 19,[10, 103, 9],⟨areaIndex (1,2,3),true,(172961/500000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 3, 95],⟨areaIndex (1,2,4),true,(384059/1000000)⟩⟩, .regular ⟨.polynomial 40,[103, 10, 9],⟨areaIndex (1,4,5),true,(339119/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(339119/1000000)⟩, ⟨areaIndex (1,2,4),true,(384059/1000000)⟩, ⟨areaIndex (1,2,3),true,(172961/500000)⟩,
   ⟨areaIndex (0,4,5),true,(334341/1000000)⟩, ⟨areaIndex (0,2,4),true,(378337/1000000)⟩, ⟨areaIndex (1,4,7),true,(149757/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(120219/1000000)⟩, ⟨areaIndex (0,4,7),true,(70307/500000)⟩, ⟨areaIndex (3,5,7),true,(183081/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(37307/250000)⟩, ⟨areaIndex (4,5,8),true,(148341/1000000)⟩, ⟨areaIndex (1,5,8),true,(48889/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 41,[11, 38, 84],⟨areaIndex (1,5,7),true,(61833/200000)⟩⟩, .regular ⟨.polynomial 42,[73, 95, 11],⟨areaIndex (2,4,8),false,(160059/250000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (1,2,5),true,(172961/500000)⟩⟩, .regular ⟨.polynomial 26,[6],⟨areaIndex (0,2,5),true,(334341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[82, 14, 117, 119, 130, 112, 111],⟨areaIndex (1,3,8),true,(179601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[83, 15, 118, 120, 35, 10, 4],⟨areaIndex (1,7,8),true,(139313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[84, 16, 119, 121, 125, 96, 14],⟨areaIndex (3,7,8),true,(103797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[84, 19, 113, 20, 132, 11, 127],⟨areaIndex (0,4,7),true,(7241/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[85, 20, 114, 21, 36, 17, 14],⟨areaIndex (0,7,8),true,(55013/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[86, 21, 115, 22, 9, 30, 100],⟨areaIndex (4,5,7),true,(43277/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[87, 22, 116, 23, 114, 26, 41],⟨areaIndex (4,7,8),true,(30663/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,1,5, false⟩,[87, 108, 16, 24, 86, 85],⟨areaIndex (1,5,7),false,(188877/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(188877/250000)⟩, ⟨areaIndex (4,7,8),true,(30663/250000)⟩, ⟨areaIndex (4,5,7),true,(43277/200000)⟩,
   ⟨areaIndex (0,7,8),true,(55013/500000)⟩, ⟨areaIndex (0,4,7),true,(7241/50000)⟩, ⟨areaIndex (3,7,8),true,(103797/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(139313/1000000)⟩, ⟨areaIndex (1,3,8),true,(179601/1000000)⟩, ⟨areaIndex (0,2,5),true,(334341/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(172961/500000)⟩, ⟨areaIndex (2,4,8),false,(160059/250000)⟩, ⟨areaIndex (1,5,7),true,(61833/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,2,5, false⟩,[88, 109, 17, 25, 9, 84],⟨areaIndex (2,5,7),false,(564287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[1, 97, 7, 24, 121, 104, 103],⟨areaIndex (3,4,8),true,(99469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[86, 4, 109, 111, 18, 10],⟨areaIndex (0,2,7),true,(77503/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[87, 5, 110, 112, 16, 12],⟨areaIndex (1,2,7),true,(79019/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[14, 5, 109, 113, 115, 105, 31],⟨areaIndex (3,7,9),true,(125227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[4, 101, 110, 111, 13, 36],⟨areaIndex (0,5,8),true,(101667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[5, 102, 111, 112, 15, 17],⟨areaIndex (1,5,8),true,(26991/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[6, 103, 112, 113, 41, 27],⟨areaIndex (3,5,8),true,(29201/200000)⟩⟩,
   .regular ⟨.polynomial 28,[13, 104],⟨areaIndex (2,3,5),true,(703647/1000000)⟩⟩, .regular ⟨.polynomial 29,[10, 105],⟨areaIndex (2,4,5),true,(361251/500000)⟩⟩,
   .regular ⟨.polynomial 30,[7, 14, 119],⟨areaIndex (0,2,4),true,(196413/500000)⟩⟩, .regular ⟨.polynomial 31,[5, 14, 107],⟨areaIndex (0,5,7),true,(304693/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(304693/1000000)⟩, ⟨areaIndex (0,2,4),true,(196413/500000)⟩, ⟨areaIndex (2,4,5),true,(361251/500000)⟩,
   ⟨areaIndex (2,3,5),true,(703647/1000000)⟩, ⟨areaIndex (3,5,8),true,(29201/200000)⟩, ⟨areaIndex (1,5,8),true,(26991/250000)⟩,
   ⟨areaIndex (0,5,8),true,(101667/1000000)⟩, ⟨areaIndex (3,7,9),true,(125227/1000000)⟩, ⟨areaIndex (1,2,7),true,(79019/500000)⟩,
   ⟨areaIndex (0,2,7),true,(77503/500000)⟩, ⟨areaIndex (3,4,8),true,(99469/1000000)⟩, ⟨areaIndex (2,5,7),false,(564287/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 32,[8, 29, 121],⟨areaIndex (1,2,4),true,(80159/200000)⟩⟩, .regular ⟨.polynomial 43,[20, 6, 5],⟨areaIndex (1,3,5),true,(43357/100000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 20, 110],⟨areaIndex (1,5,7),true,(340277/1000000)⟩⟩, .regular ⟨.polynomial 34,[124, 120, 16],⟨areaIndex (2,4,8),true,(77163/250000)⟩⟩,
   .regular ⟨.polynomial 35,[21, 11, 111],⟨areaIndex (3,8,9),true,(40253/125000)⟩⟩, .regular ⟨.polynomial 36,[6, 124, 25, 126, 101],⟨areaIndex (0,2,7),true,(159591/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 125, 27, 127, 102],⟨areaIndex (1,2,7),true,(32667/200000)⟩⟩, .regular ⟨.polynomial 2,[132, 126, 10, 128, 103],⟨areaIndex (2,3,7),true,(111707/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[28, 116, 8, 126, 19],⟨areaIndex (0,5,8),true,(105319/1000000)⟩⟩, .regular ⟨.polynomial 38,[30, 117, 6, 127, 20],⟨areaIndex (1,5,8),true,(28273/250000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 118, 128, 42, 21],⟨areaIndex (3,5,8),true,(146141/1000000)⟩⟩, .regular ⟨.polynomial 7,[13, 119, 129, 25, 22],⟨areaIndex (4,5,8),true,(154737/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(154737/1000000)⟩, ⟨areaIndex (3,5,8),true,(146141/1000000)⟩, ⟨areaIndex (1,5,8),true,(28273/250000)⟩,
   ⟨areaIndex (0,5,8),true,(105319/1000000)⟩, ⟨areaIndex (2,3,7),true,(111707/1000000)⟩, ⟨areaIndex (1,2,7),true,(32667/200000)⟩,
   ⟨areaIndex (0,2,7),true,(159591/1000000)⟩, ⟨areaIndex (3,8,9),true,(40253/125000)⟩, ⟨areaIndex (2,4,8),true,(77163/250000)⟩,
   ⟨areaIndex (1,5,7),true,(340277/1000000)⟩, ⟨areaIndex (1,3,5),true,(43357/100000)⟩, ⟨areaIndex (1,2,4),true,(80159/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 45,[131, 151, 120, 13, 130, 28, 114],⟨areaIndex (2,7,8),true,(48941/500000)⟩⟩, .regular ⟨.polynomial 10,[12, 4, 15, 65, 34, 152, 111],⟨areaIndex (0,2,8),true,(165479/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[12, 135, 11, 139, 144, 16, 114],⟨areaIndex (3,5,7),true,(190507/1000000)⟩⟩, .regular ⟨.polynomial 39,[159, 133, 25, 35, 154, 18, 111],⟨areaIndex (0,3,8),true,(24889/200000)⟩⟩,
   .regular ⟨.polynomial 15,[148, 135, 130, 37, 146, 18, 83],⟨areaIndex (1,4,7),true,(38581/250000)⟩⟩, .regular ⟨.polynomial 46,[168, 5, 38, 156, 165, 13, 122],⟨areaIndex (1,4,8),true,(97003/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 34, 139],⟨areaIndex (0,2,4),true,(397411/1000000)⟩⟩, .regular ⟨.polynomial 18,[158, 10, 7],⟨areaIndex (0,4,5),true,(11033/31250)⟩⟩,
   .regular ⟨.polynomial 47,[11, 35, 128],⟨areaIndex (0,5,7),true,(61669/200000)⟩⟩, .regular ⟨.polynomial 19,[14, 151, 13],⟨areaIndex (1,2,3),true,(184021/500000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 5, 143],⟨areaIndex (1,2,4),true,(410659/1000000)⟩⟩, .regular ⟨.polynomial 48,[42, 13, 12],⟨areaIndex (1,3,5),true,(219417/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(219417/500000)⟩, ⟨areaIndex (1,2,4),true,(410659/1000000)⟩, ⟨areaIndex (1,2,3),true,(184021/500000)⟩,
   ⟨areaIndex (0,5,7),true,(61669/200000)⟩, ⟨areaIndex (0,4,5),true,(11033/31250)⟩, ⟨areaIndex (0,2,4),true,(397411/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(97003/1000000)⟩, ⟨areaIndex (1,4,7),true,(38581/250000)⟩, ⟨areaIndex (0,3,8),true,(24889/200000)⟩,
   ⟨areaIndex (3,5,7),true,(190507/1000000)⟩, ⟨areaIndex (0,2,8),true,(165479/1000000)⟩, ⟨areaIndex (2,7,8),true,(48941/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 40,[6, 14, 12],⟨areaIndex (1,4,5),true,(11401/31250)⟩⟩, .regular ⟨.polynomial 41,[15, 43, 133],⟨areaIndex (1,5,7),true,(69081/200000)⟩⟩,
   .regular ⟨.polynomial 42,[122, 144, 14],⟨areaIndex (2,4,8),false,(7923/12500)⟩⟩, .regular ⟨.polynomial 49,[148, 14, 40],⟨areaIndex (2,4,8),true,(156767/500000)⟩⟩,
   .regular ⟨.polynomial 50,[146, 15, 136],⟨areaIndex (2,5,7),true,(141941/500000)⟩⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (1,2,5),true,(184021/500000)⟩⟩,
   .regular ⟨.polynomial 26,[10],⟨areaIndex (0,2,5),true,(11033/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[133, 19, 22, 170, 181, 163, 7],⟨areaIndex (1,3,8),true,(181823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[134, 20, 23, 171, 86, 15, 6],⟨areaIndex (1,7,8),true,(72447/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[135, 21, 24, 172, 176, 147, 18],⟨areaIndex (3,7,8),true,(104687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[135, 26, 164, 27, 183, 15, 178],⟨areaIndex (0,4,7),true,(7389/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[136, 27, 165, 28, 87, 21, 19],⟨areaIndex (0,7,8),true,(113873/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(113873/1000000)⟩, ⟨areaIndex (0,4,7),true,(7389/50000)⟩, ⟨areaIndex (3,7,8),true,(104687/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(72447/500000)⟩, ⟨areaIndex (1,3,8),true,(181823/1000000)⟩, ⟨areaIndex (0,2,5),true,(11033/31250)⟩,
   ⟨areaIndex (1,2,5),true,(184021/500000)⟩, ⟨areaIndex (2,5,7),true,(141941/500000)⟩, ⟨areaIndex (2,4,8),true,(156767/500000)⟩,
   ⟨areaIndex (2,4,8),false,(7923/12500)⟩, ⟨areaIndex (1,5,7),true,(69081/200000)⟩, ⟨areaIndex (1,4,5),true,(11401/31250)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[137, 28, 166, 29, 11, 38, 151],⟨areaIndex (4,5,7),true,(221111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[138, 29, 167, 30, 19, 9, 47],⟨areaIndex (4,7,8),true,(126599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,1,5, false⟩,[138, 159, 21, 31, 137, 136],⟨areaIndex (1,5,7),false,(377443/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,2,5, false⟩,[139, 160, 22, 32, 9, 135],⟨areaIndex (2,5,7),false,(556447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[1, 148, 7, 30, 172, 155, 154],⟨areaIndex (3,4,8),true,(49737/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[108, 26, 12, 33, 192, 191, 189],⟨areaIndex (0,1,7),true,(111203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[138, 5, 13, 163, 23, 11],⟨areaIndex (0,2,7),true,(165217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[139, 6, 14, 164, 20, 13],⟨areaIndex (1,2,7),true,(21383/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[140, 7, 15, 165, 169, 47],⟨areaIndex (2,3,7),true,(112363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[18, 7, 32, 166, 168, 158, 40],⟨areaIndex (3,7,9),true,(126603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[6, 154, 33, 164, 15, 25],⟨areaIndex (0,5,8),true,(110541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[7, 155, 34, 165, 17, 21],⟨areaIndex (1,5,8),true,(119239/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(119239/1000000)⟩, ⟨areaIndex (0,5,8),true,(110541/1000000)⟩, ⟨areaIndex (3,7,9),true,(126603/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(112363/1000000)⟩, ⟨areaIndex (1,2,7),true,(21383/125000)⟩, ⟨areaIndex (0,2,7),true,(165217/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(111203/1000000)⟩, ⟨areaIndex (3,4,8),true,(49737/500000)⟩, ⟨areaIndex (2,5,7),false,(556447/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(377443/500000)⟩, ⟨areaIndex (4,7,8),true,(126599/1000000)⟩, ⟨areaIndex (4,5,7),true,(221111/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[8, 156, 35, 166, 51, 33],⟨areaIndex (3,5,8),true,(149441/1000000)⟩⟩, .regular ⟨.polynomial 28,[15, 157],⟨areaIndex (2,3,5),true,(704537/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 158],⟨areaIndex (2,4,5),true,(726449/1000000)⟩⟩, .regular ⟨.polynomial 51,[8, 194, 6],⟨areaIndex (0,2,3),true,(18529/50000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 17, 173],⟨areaIndex (0,2,4),true,(405997/1000000)⟩⟩, .regular ⟨.polynomial 31,[6, 17, 161],⟨areaIndex (0,5,7),true,(158707/500000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 37, 175],⟨areaIndex (1,2,4),true,(104597/250000)⟩⟩, .regular ⟨.polynomial 43,[23, 7, 6],⟨areaIndex (1,3,5),true,(450503/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 23, 164],⟨areaIndex (1,5,7),true,(357133/1000000)⟩⟩, .regular ⟨.polynomial 52,[124, 175, 8],⟨areaIndex (2,3,8),false,(664559/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[179, 45, 20],⟨areaIndex (2,4,8),true,(317481/1000000)⟩⟩, .regular ⟨.polynomial 35,[25, 13, 166],⟨areaIndex (3,8,9),true,(32429/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(32429/100000)⟩, ⟨areaIndex (2,4,8),true,(317481/1000000)⟩, ⟨areaIndex (2,3,8),false,(664559/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(357133/1000000)⟩, ⟨areaIndex (1,3,5),true,(450503/1000000)⟩, ⟨areaIndex (1,2,4),true,(104597/250000)⟩,
   ⟨areaIndex (0,5,7),true,(158707/500000)⟩, ⟨areaIndex (0,2,4),true,(405997/1000000)⟩, ⟨areaIndex (0,2,3),true,(18529/50000)⟩,
   ⟨areaIndex (2,4,5),true,(726449/1000000)⟩, ⟨areaIndex (2,3,5),true,(704537/1000000)⟩, ⟨areaIndex (3,5,8),true,(149441/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 36,[7, 31, 29, 181, 156],⟨areaIndex (0,2,7),true,(83991/500000)⟩⟩, .regular ⟨.polynomial 37,[6, 32, 31, 182, 157],⟨areaIndex (1,2,7),true,(173553/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[187, 33, 12, 183, 158],⟨areaIndex (2,3,7),true,(112457/1000000)⟩⟩, .regular ⟨.polynomial 44,[32, 171, 9, 181, 23],⟨areaIndex (0,5,8),true,(14007/125000)⟩⟩,
   .regular ⟨.polynomial 38,[34, 172, 7, 182, 24],⟨areaIndex (1,5,8),true,(121199/1000000)⟩⟩, .regular ⟨.polynomial 6,[15, 173, 183, 50, 25],⟨areaIndex (3,5,8),true,(14959/100000)⟩⟩,
   .regular ⟨.polynomial 7,[15, 174, 184, 29, 26],⟨areaIndex (4,5,8),true,(158367/1000000)⟩⟩, .regular ⟨.polynomial 45,[38, 206, 175, 14, 185, 32, 169],⟨areaIndex (2,7,8),true,(100401/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[13, 4, 17, 120, 38, 207, 166],⟨areaIndex (0,2,8),true,(34711/200000)⟩⟩, .regular ⟨.polynomial 13,[13, 190, 12, 194, 199, 18, 169],⟨areaIndex (3,5,7),true,(97791/500000)⟩⟩,
   .regular ⟨.polynomial 39,[214, 188, 29, 39, 209, 20, 166],⟨areaIndex (0,3,8),true,(126653/1000000)⟩⟩, .regular ⟨.polynomial 15,[203, 42, 185, 41, 201, 20, 138],⟨areaIndex (1,4,7),true,(157781/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(157781/1000000)⟩, ⟨areaIndex (0,3,8),true,(126653/1000000)⟩, ⟨areaIndex (3,5,7),true,(97791/500000)⟩,
   ⟨areaIndex (0,2,8),true,(34711/200000)⟩, ⟨areaIndex (2,7,8),true,(100401/1000000)⟩, ⟨areaIndex (4,5,8),true,(158367/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(14959/100000)⟩, ⟨areaIndex (1,5,8),true,(121199/1000000)⟩, ⟨areaIndex (0,5,8),true,(14007/125000)⟩,
   ⟨areaIndex (2,3,7),true,(112457/1000000)⟩, ⟨areaIndex (1,2,7),true,(173553/1000000)⟩, ⟨areaIndex (0,2,7),true,(83991/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 46,[223, 5, 42, 211, 220, 13, 177],⟨areaIndex (1,4,8),true,(25287/250000)⟩⟩, .regular ⟨.polynomial 53,[21, 180, 2, 189, 4, 27, 15],⟨areaIndex (0,7,9),true,(102647/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[13, 39, 195],⟨areaIndex (0,2,4),true,(204381/500000)⟩⟩, .regular ⟨.polynomial 18,[214, 11, 8],⟨areaIndex (0,4,5),true,(363423/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[12, 40, 184],⟨areaIndex (0,5,7),true,(318929/1000000)⟩⟩, .regular ⟨.polynomial 19,[15, 207, 14],⟨areaIndex (1,2,3),true,(37901/100000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 6, 199],⟨areaIndex (1,2,4),true,(212167/500000)⟩⟩, .regular ⟨.polynomial 48,[47, 14, 13],⟨areaIndex (1,3,5),true,(113153/250000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 15, 13],⟨areaIndex (1,4,5),true,(190357/500000)⟩⟩, .regular ⟨.polynomial 41,[16, 48, 189],⟨areaIndex (1,5,7),true,(359093/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[178, 200, 15],⟨areaIndex (2,4,8),false,(63021/100000)⟩⟩, .regular ⟨.polynomial 49,[204, 15, 45],⟨areaIndex (2,4,8),true,(8/25)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(8/25)⟩, ⟨areaIndex (2,4,8),false,(63021/100000)⟩, ⟨areaIndex (1,5,7),true,(359093/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(190357/500000)⟩, ⟨areaIndex (1,3,5),true,(113153/250000)⟩, ⟨areaIndex (1,2,4),true,(212167/500000)⟩,
   ⟨areaIndex (1,2,3),true,(37901/100000)⟩, ⟨areaIndex (0,5,7),true,(318929/1000000)⟩, ⟨areaIndex (0,4,5),true,(363423/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(204381/500000)⟩, ⟨areaIndex (0,7,9),true,(102647/1000000)⟩, ⟨areaIndex (1,4,8),true,(25287/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 50,[202, 16, 192],⟨areaIndex (2,5,7),true,(286401/1000000)⟩⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (1,2,5),true,(37901/100000)⟩⟩,
   .regular ⟨.polynomial 26,[10],⟨areaIndex (0,2,5),true,(363423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[189, 20, 23, 226, 237, 219, 7],⟨areaIndex (1,3,8),true,(183501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[190, 21, 24, 227, 46, 16, 6],⟨areaIndex (1,7,8),true,(147641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[191, 22, 25, 228, 232, 203, 19],⟨areaIndex (3,7,8),true,(21059/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[191, 27, 220, 28, 239, 15, 234],⟨areaIndex (0,4,7),true,(9343/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[192, 28, 221, 29, 143, 22, 20],⟨areaIndex (0,7,8),true,(115883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[193, 29, 222, 30, 11, 41, 207],⟨areaIndex (4,5,7),true,(224507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[194, 30, 223, 31, 20, 9, 52],⟨areaIndex (4,7,8),true,(129297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,1,5, false⟩,[194, 215, 22, 32, 193, 192],⟨areaIndex (1,5,7),false,(150883/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,2,5, false⟩,[195, 216, 23, 33, 9, 191],⟨areaIndex (2,5,7),false,(137801/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(137801/250000)⟩, ⟨areaIndex (1,5,7),false,(150883/200000)⟩, ⟨areaIndex (4,7,8),true,(129297/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(224507/1000000)⟩, ⟨areaIndex (0,7,8),true,(115883/1000000)⟩, ⟨areaIndex (0,4,7),true,(9343/62500)⟩,
   ⟨areaIndex (3,7,8),true,(21059/200000)⟩, ⟨areaIndex (1,7,8),true,(147641/1000000)⟩, ⟨areaIndex (1,3,8),true,(183501/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(363423/1000000)⟩, ⟨areaIndex (1,2,5),true,(37901/100000)⟩, ⟨areaIndex (2,5,7),true,(286401/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[1, 204, 7, 31, 228, 211, 210],⟨areaIndex (3,4,8),true,(49739/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[164, 27, 12, 34, 248, 247, 245],⟨areaIndex (0,1,7),true,(27841/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[194, 5, 13, 219, 23, 11],⟨areaIndex (0,2,7),true,(85567/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[195, 6, 14, 220, 20, 13],⟨areaIndex (1,2,7),true,(177837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[196, 7, 15, 221, 225, 50],⟨areaIndex (2,3,7),true,(28199/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[18, 7, 33, 222, 224, 214, 41],⟨areaIndex (3,7,9),true,(127131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[6, 210, 34, 220, 15, 25],⟨areaIndex (0,5,8),true,(115127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[7, 211, 35, 221, 17, 21],⟨areaIndex (1,5,8),true,(124533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[8, 212, 36, 222, 54, 34],⟨areaIndex (3,5,8),true,(151869/1000000)⟩⟩, .regular ⟨.polynomial 28,[15, 213],⟨areaIndex (2,3,5),true,(141029/200000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 214],⟨areaIndex (2,4,5),true,(729147/1000000)⟩⟩, .regular ⟨.polynomial 51,[8, 250, 6],⟨areaIndex (0,2,3),true,(37693/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(37693/100000)⟩, ⟨areaIndex (2,4,5),true,(729147/1000000)⟩, ⟨areaIndex (2,3,5),true,(141029/200000)⟩,
   ⟨areaIndex (3,5,8),true,(151869/1000000)⟩, ⟨areaIndex (1,5,8),true,(124533/1000000)⟩, ⟨areaIndex (0,5,8),true,(115127/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(127131/1000000)⟩, ⟨areaIndex (2,3,7),true,(28199/250000)⟩, ⟨areaIndex (1,2,7),true,(177837/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(85567/500000)⟩, ⟨areaIndex (0,1,7),true,(27841/250000)⟩, ⟨areaIndex (3,4,8),true,(49739/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 30,[9, 17, 229],⟨areaIndex (0,2,4),true,(206811/500000)⟩⟩, .regular ⟨.polynomial 54,[252, 35, 7],⟨areaIndex (0,3,9),true,(161389/500000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 18, 218],⟨areaIndex (0,5,7),true,(32401/100000)⟩⟩, .regular ⟨.polynomial 32,[11, 39, 232],⟨areaIndex (1,2,4),true,(214309/500000)⟩⟩,
   .regular ⟨.polynomial 43,[24, 8, 7],⟨areaIndex (1,3,5),true,(459903/1000000)⟩⟩, .regular ⟨.polynomial 33,[9, 24, 221],⟨areaIndex (1,5,7),true,(182587/500000)⟩⟩,
   .regular ⟨.polynomial 52,[181, 232, 9],⟨areaIndex (2,3,8),false,(662131/1000000)⟩⟩, .regular ⟨.polynomial 34,[236, 47, 21],⟨areaIndex (2,4,8),true,(161349/500000)⟩⟩,
   .regular ⟨.polynomial 35,[26, 14, 223],⟨areaIndex (3,8,9),true,(162713/500000)⟩⟩, .regular ⟨.polynomial 36,[8, 32, 30, 238, 213],⟨areaIndex (0,2,7),true,(172713/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[32, 241, 251, 12, 219],⟨areaIndex (2,5,9),true,(145283/1000000)⟩⟩, .regular ⟨.polynomial 37,[7, 34, 33, 240, 215],⟨areaIndex (1,2,7),true,(179229/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(179229/1000000)⟩, ⟨areaIndex (2,5,9),true,(145283/1000000)⟩, ⟨areaIndex (0,2,7),true,(172713/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(162713/500000)⟩, ⟨areaIndex (2,4,8),true,(161349/500000)⟩, ⟨areaIndex (2,3,8),false,(662131/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(182587/500000)⟩, ⟨areaIndex (1,3,5),true,(459903/1000000)⟩, ⟨areaIndex (1,2,4),true,(214309/500000)⟩,
   ⟨areaIndex (0,5,7),true,(32401/100000)⟩, ⟨areaIndex (0,3,9),true,(161389/500000)⟩, ⟨areaIndex (0,2,4),true,(206811/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 2,[245, 35, 14, 241, 216],⟨areaIndex (2,3,7),true,(5643/50000)⟩⟩, .regular ⟨.polynomial 44,[34, 229, 10, 239, 25],⟨areaIndex (0,5,8),true,(7249/62500)⟩⟩,
   .regular ⟨.polynomial 38,[36, 230, 8, 240, 26],⟨areaIndex (1,5,8),true,(125559/1000000)⟩⟩, .regular ⟨.polynomial 6,[17, 231, 241, 53, 27],⟨areaIndex (3,5,8),true,(37993/250000)⟩⟩,
   .regular ⟨.polynomial 7,[17, 232, 242, 31, 28],⟨areaIndex (4,5,8),true,(160901/1000000)⟩⟩, .regular ⟨.polynomial 45,[40, 264, 233, 16, 243, 34, 227],⟨areaIndex (2,7,8),true,(101821/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 4, 19, 178, 40, 265, 224],⟨areaIndex (0,2,8),true,(7129/40000)⟩⟩, .regular ⟨.polynomial 13,[14, 248, 13, 252, 257, 20, 227],⟨areaIndex (3,5,7),true,(9913/50000)⟩⟩,
   .regular ⟨.polynomial 39,[272, 246, 31, 41, 267, 22, 224],⟨areaIndex (0,3,8),true,(7993/62500)⟩⟩, .regular ⟨.polynomial 56,[0, 10, 12, 42, 19, 247, 196],⟨areaIndex (0,8,9),true,(7359/40000)⟩⟩,
   .regular ⟨.polynomial 15,[262, 45, 244, 44, 260, 23, 197],⟨areaIndex (1,4,7),true,(79793/500000)⟩⟩, .regular ⟨.polynomial 46,[282, 6, 45, 270, 279, 15, 236],⟨areaIndex (1,4,8),true,(103391/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(103391/1000000)⟩, ⟨areaIndex (1,4,7),true,(79793/500000)⟩, ⟨areaIndex (0,8,9),true,(7359/40000)⟩,
   ⟨areaIndex (0,3,8),true,(7993/62500)⟩, ⟨areaIndex (3,5,7),true,(9913/50000)⟩, ⟨areaIndex (0,2,8),true,(7129/40000)⟩,
   ⟨areaIndex (2,7,8),true,(101821/1000000)⟩, ⟨areaIndex (4,5,8),true,(160901/1000000)⟩, ⟨areaIndex (3,5,8),true,(37993/250000)⟩,
   ⟨areaIndex (1,5,8),true,(125559/1000000)⟩, ⟨areaIndex (0,5,8),true,(7249/62500)⟩, ⟨areaIndex (2,3,7),true,(5643/50000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 53,[24, 239, 3, 248, 5, 30, 17],⟨areaIndex (0,7,9),true,(26281/250000)⟩⟩, .regular ⟨.polynomial 17,[15, 42, 254],⟨areaIndex (0,2,4),true,(415201/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[273, 12, 9],⟨areaIndex (0,4,5),true,(73977/200000)⟩⟩, .regular ⟨.polynomial 47,[13, 43, 243],⟨areaIndex (0,5,7),true,(324867/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[16, 266, 15],⟨areaIndex (1,2,3),true,(385089/1000000)⟩⟩, .regular ⟨.polynomial 20,[17, 6, 258],⟨areaIndex (1,2,4),true,(86363/200000)⟩⟩,
   .regular ⟨.polynomial 48,[50, 15, 14],⟨areaIndex (1,3,5),true,(57629/125000)⟩⟩, .regular ⟨.polynomial 40,[7, 16, 14],⟨areaIndex (1,4,5),true,(389851/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[17, 51, 248],⟨areaIndex (1,5,7),true,(1831/5000)⟩⟩, .regular ⟨.polynomial 42,[237, 259, 16],⟨areaIndex (2,4,8),false,(156919/250000)⟩⟩,
   .regular ⟨.polynomial 49,[263, 16, 48],⟨areaIndex (2,4,8),true,(162059/500000)⟩⟩, .regular ⟨.polynomial 50,[261, 17, 251],⟨areaIndex (2,5,7),true,(287821/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(287821/1000000)⟩, ⟨areaIndex (2,4,8),true,(162059/500000)⟩, ⟨areaIndex (2,4,8),false,(156919/250000)⟩,
   ⟨areaIndex (1,5,7),true,(1831/5000)⟩, ⟨areaIndex (1,4,5),true,(389851/1000000)⟩, ⟨areaIndex (1,3,5),true,(57629/125000)⟩,
   ⟨areaIndex (1,2,4),true,(86363/200000)⟩, ⟨areaIndex (1,2,3),true,(385089/1000000)⟩, ⟨areaIndex (0,5,7),true,(324867/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(73977/200000)⟩, ⟨areaIndex (0,2,4),true,(415201/1000000)⟩, ⟨areaIndex (0,7,9),true,(26281/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 25,[7],⟨areaIndex (1,2,5),true,(385089/1000000)⟩⟩, .regular ⟨.polynomial 26,[10],⟨areaIndex (0,2,5),true,(73977/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[248, 21, 24, 285, 296, 278, 7],⟨areaIndex (1,3,8),true,(11533/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[249, 22, 25, 286, 49, 16, 6],⟨areaIndex (1,7,8),true,(37279/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[250, 23, 26, 287, 291, 262, 20],⟨areaIndex (3,7,8),true,(6601/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[250, 28, 279, 29, 298, 15, 293],⟨areaIndex (0,4,7),true,(30091/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[251, 29, 280, 30, 202, 23, 21],⟨areaIndex (0,7,8),true,(58527/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[252, 30, 281, 31, 11, 44, 266],⟨areaIndex (4,5,7),true,(113261/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[253, 31, 282, 32, 20, 9, 55],⟨areaIndex (4,7,8),true,(130217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,1,5, false⟩,[253, 274, 22, 33, 252, 251],⟨areaIndex (1,5,7),false,(754169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,2,5, false⟩,[254, 275, 23, 34, 9, 250],⟨areaIndex (2,5,7),false,(21937/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[1, 263, 7, 32, 287, 270, 269],⟨areaIndex (3,4,8),true,(2487/25000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(2487/25000)⟩, ⟨areaIndex (2,5,7),false,(21937/40000)⟩, ⟨areaIndex (1,5,7),false,(754169/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(130217/1000000)⟩, ⟨areaIndex (4,5,7),true,(113261/500000)⟩, ⟨areaIndex (0,7,8),true,(58527/500000)⟩,
   ⟨areaIndex (0,4,7),true,(30091/200000)⟩, ⟨areaIndex (3,7,8),true,(6601/62500)⟩, ⟨areaIndex (1,7,8),true,(37279/250000)⟩,
   ⟨areaIndex (1,3,8),true,(11533/62500)⟩, ⟨areaIndex (0,2,5),true,(73977/200000)⟩, ⟨areaIndex (1,2,5),true,(385089/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[223, 28, 12, 35, 307, 306, 304],⟨areaIndex (0,1,7),true,(22291/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[253, 5, 13, 278, 23, 11],⟨areaIndex (0,2,7),true,(10911/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[254, 6, 14, 279, 20, 13],⟨areaIndex (1,2,7),true,(45401/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[255, 7, 15, 280, 284, 53],⟨areaIndex (2,3,7),true,(2261/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[18, 7, 34, 281, 283, 273, 43],⟨areaIndex (3,7,9),true,(127437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[6, 269, 35, 279, 15, 25],⟨areaIndex (0,5,8),true,(117813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[7, 270, 36, 280, 17, 21],⟨areaIndex (1,5,8),true,(637/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[8, 271, 37, 281, 57, 35],⟨areaIndex (3,5,8),true,(38299/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[9, 272, 38, 282, 57, 12],⟨areaIndex (4,5,8),true,(162059/1000000)⟩⟩, .regular ⟨.polynomial 28,[16, 273],⟨areaIndex (2,3,5),true,(352733/500000)⟩⟩,
   .regular ⟨.polynomial 29,[13, 274],⟨areaIndex (2,4,5),true,(730067/1000000)⟩⟩, .regular ⟨.polynomial 30,[9, 17, 288],⟨areaIndex (0,2,4),true,(418031/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(418031/1000000)⟩, ⟨areaIndex (2,4,5),true,(730067/1000000)⟩, ⟨areaIndex (2,3,5),true,(352733/500000)⟩,
   ⟨areaIndex (4,5,8),true,(162059/1000000)⟩, ⟨areaIndex (3,5,8),true,(38299/250000)⟩, ⟨areaIndex (1,5,8),true,(637/5000)⟩,
   ⟨areaIndex (0,5,8),true,(117813/1000000)⟩, ⟨areaIndex (3,7,9),true,(127437/1000000)⟩, ⟨areaIndex (2,3,7),true,(2261/20000)⟩,
   ⟨areaIndex (1,2,7),true,(45401/250000)⟩, ⟨areaIndex (0,2,7),true,(10911/62500)⟩, ⟨areaIndex (0,1,7),true,(22291/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 54,[311, 35, 7],⟨areaIndex (0,3,9),true,(325561/1000000)⟩⟩, .regular ⟨.polynomial 31,[7, 18, 277],⟨areaIndex (0,5,7),true,(327867/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[11, 300, 10],⟨areaIndex (1,2,3),true,(193827/500000)⟩⟩, .regular ⟨.polynomial 32,[12, 40, 292],⟨areaIndex (1,2,4),true,(43419/100000)⟩⟩,
   .regular ⟨.polynomial 43,[25, 9, 8],⟨areaIndex (1,3,5),true,(116281/250000)⟩⟩, .regular ⟨.polynomial 33,[10, 25, 281],⟨areaIndex (1,5,7),true,(92379/250000)⟩⟩,
   .regular ⟨.polynomial 52,[241, 292, 10],⟨areaIndex (2,3,8),false,(165201/250000)⟩⟩, .regular ⟨.polynomial 58,[271, 293, 10],⟨areaIndex (2,4,8),false,(313259/500000)⟩⟩,
   .regular ⟨.polynomial 34,[297, 50, 23],⟨areaIndex (2,4,8),true,(162519/500000)⟩⟩, .regular ⟨.polynomial 35,[28, 16, 284],⟨areaIndex (3,8,9),true,(326053/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 34, 32, 299, 274],⟨areaIndex (0,2,7),true,(351/2000)⟩⟩, .regular ⟨.polynomial 55,[34, 302, 312, 13, 280],⟨areaIndex (2,5,9),true,(7307/50000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(7307/50000)⟩, ⟨areaIndex (0,2,7),true,(351/2000)⟩, ⟨areaIndex (3,8,9),true,(326053/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(162519/500000)⟩, ⟨areaIndex (2,4,8),false,(313259/500000)⟩, ⟨areaIndex (2,3,8),false,(165201/250000)⟩,
   ⟨areaIndex (1,5,7),true,(92379/250000)⟩, ⟨areaIndex (1,3,5),true,(116281/250000)⟩, ⟨areaIndex (1,2,4),true,(43419/100000)⟩,
   ⟨areaIndex (1,2,3),true,(193827/500000)⟩, ⟨areaIndex (0,5,7),true,(327867/1000000)⟩, ⟨areaIndex (0,3,9),true,(325561/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 37,[8, 36, 35, 301, 276],⟨areaIndex (1,2,7),true,(9119/50000)⟩⟩, .regular ⟨.polynomial 59,[9, 299, 36, 4, 277],⟨areaIndex (1,2,8),true,(93893/500000)⟩⟩,
   .regular ⟨.polynomial 2,[307, 38, 16, 303, 278],⟨areaIndex (2,3,7),true,(28271/250000)⟩⟩, .regular ⟨.polynomial 60,[308, 3, 306, 16, 250],⟨areaIndex (2,4,9),true,(46969/500000)⟩⟩,
   .regular ⟨.polynomial 44,[38, 292, 14, 302, 29],⟨areaIndex (0,5,8),true,(59161/500000)⟩⟩, .regular ⟨.polynomial 38,[40, 293, 11, 303, 30],⟨areaIndex (1,5,8),true,(127963/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[20, 294, 304, 58, 31],⟨areaIndex (3,5,8),true,(613/4000)⟩⟩, .regular ⟨.polynomial 7,[20, 295, 305, 35, 32],⟨areaIndex (4,5,8),true,(32443/200000)⟩⟩,
   .regular ⟨.polynomial 45,[44, 327, 296, 20, 306, 38, 290],⟨areaIndex (2,7,8),true,(25659/250000)⟩⟩, .regular ⟨.polynomial 10,[17, 4, 22, 241, 44, 328, 287],⟨areaIndex (0,2,8),true,(90427/500000)⟩⟩,
   .regular ⟨.polynomial 61,[39, 6, 297, 22, 60, 311, 14],⟨areaIndex (0,7,9),true,(3341/31250)⟩⟩, .regular ⟨.polynomial 13,[18, 312, 17, 316, 321, 24, 291],⟨areaIndex (3,5,7),true,(199659/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(199659/1000000)⟩, ⟨areaIndex (0,7,9),true,(3341/31250)⟩, ⟨areaIndex (0,2,8),true,(90427/500000)⟩,
   ⟨areaIndex (2,7,8),true,(25659/250000)⟩, ⟨areaIndex (4,5,8),true,(32443/200000)⟩, ⟨areaIndex (3,5,8),true,(613/4000)⟩,
   ⟨areaIndex (1,5,8),true,(127963/1000000)⟩, ⟨areaIndex (0,5,8),true,(59161/500000)⟩, ⟨areaIndex (2,4,9),true,(46969/500000)⟩,
   ⟨areaIndex (2,3,7),true,(28271/250000)⟩, ⟨areaIndex (1,2,8),true,(93893/500000)⟩, ⟨areaIndex (1,2,7),true,(9119/50000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 39,[336, 310, 36, 46, 331, 26, 288],⟨areaIndex (0,3,8),true,(32163/250000)⟩⟩, .regular ⟨.polynomial 56,[0, 13, 15, 47, 24, 311, 260],⟨areaIndex (0,8,9),true,(93539/500000)⟩⟩,
   .regular ⟨.polynomial 15,[326, 50, 308, 49, 324, 27, 261],⟨areaIndex (1,4,7),true,(40133/250000)⟩⟩, .regular ⟨.polynomial 46,[346, 7, 50, 334, 343, 18, 300],⟨areaIndex (1,4,8),true,(52279/500000)⟩⟩,
   .regular ⟨.polynomial 62,[25, 303, 49, 312, 14, 35, 21],⟨areaIndex (1,7,9),true,(58371/500000)⟩⟩, .regular ⟨.polynomial 17,[18, 47, 318],⟨areaIndex (0,2,4),true,(83791/200000)⟩⟩,
   .regular ⟨.polynomial 18,[337, 13, 10],⟨areaIndex (0,4,5),true,(373537/1000000)⟩⟩, .regular ⟨.polynomial 47,[14, 48, 307],⟨areaIndex (0,5,7),true,(41047/125000)⟩⟩,
   .regular ⟨.polynomial 19,[19, 330, 17],⟨areaIndex (1,2,3),true,(24279/62500)⟩⟩, .regular ⟨.polynomial 20,[20, 6, 322],⟨areaIndex (1,2,4),true,(54489/125000)⟩⟩,
   .regular ⟨.polynomial 48,[55, 16, 15],⟨areaIndex (1,3,5),true,(465741/1000000)⟩⟩, .regular ⟨.polynomial 40,[7, 17, 15],⟨areaIndex (1,4,5),true,(24671/62500)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(24671/62500)⟩, ⟨areaIndex (1,3,5),true,(465741/1000000)⟩, ⟨areaIndex (1,2,4),true,(54489/125000)⟩,
   ⟨areaIndex (1,2,3),true,(24279/62500)⟩, ⟨areaIndex (0,5,7),true,(41047/125000)⟩, ⟨areaIndex (0,4,5),true,(373537/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(83791/200000)⟩, ⟨areaIndex (1,7,9),true,(58371/500000)⟩, ⟨areaIndex (1,4,8),true,(52279/500000)⟩,
   ⟨areaIndex (1,4,7),true,(40133/250000)⟩, ⟨areaIndex (0,8,9),true,(93539/500000)⟩, ⟨areaIndex (0,3,8),true,(32163/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 41,[18, 56, 312],⟨areaIndex (1,5,7),true,(370079/1000000)⟩⟩, .regular ⟨.polynomial 42,[301, 323, 17],⟨areaIndex (2,4,8),false,(313181/500000)⟩⟩,
   .regular ⟨.polynomial 49,[327, 17, 53],⟨areaIndex (2,4,8),true,(325853/1000000)⟩⟩, .regular ⟨.polynomial 50,[325, 18, 315],⟨areaIndex (2,5,7),true,(72159/250000)⟩⟩,
   .regular ⟨.polynomial 25,[7],⟨areaIndex (1,2,5),true,(24279/62500)⟩⟩, .regular ⟨.polynomial 26,[10],⟨areaIndex (0,2,5),true,(373537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[312, 22, 25, 349, 360, 342, 7],⟨areaIndex (1,3,8),true,(92551/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[313, 23, 26, 350, 54, 16, 6],⟨areaIndex (1,7,8),true,(149937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[314, 24, 27, 351, 355, 326, 20],⟨areaIndex (3,7,8),true,(13223/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[314, 30, 343, 32, 362, 15, 357],⟨areaIndex (0,4,7),true,(18877/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[315, 31, 344, 33, 266, 24, 21],⟨areaIndex (0,7,8),true,(58869/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[316, 32, 345, 34, 11, 48, 330],⟨areaIndex (4,5,7),true,(227537/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(227537/1000000)⟩, ⟨areaIndex (0,7,8),true,(58869/500000)⟩, ⟨areaIndex (0,4,7),true,(18877/125000)⟩,
   ⟨areaIndex (3,7,8),true,(13223/125000)⟩, ⟨areaIndex (1,7,8),true,(149937/1000000)⟩, ⟨areaIndex (1,3,8),true,(92551/500000)⟩,
   ⟨areaIndex (0,2,5),true,(373537/1000000)⟩, ⟨areaIndex (1,2,5),true,(24279/62500)⟩, ⟨areaIndex (2,5,7),true,(72159/250000)⟩,
   ⟨areaIndex (2,4,8),true,(325853/1000000)⟩, ⟨areaIndex (2,4,8),false,(313181/500000)⟩, ⟨areaIndex (1,5,7),true,(370079/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[317, 33, 346, 35, 20, 9, 60],⟨areaIndex (4,7,8),true,(65321/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,1,5, false⟩,[317, 338, 22, 36, 316, 315],⟨areaIndex (1,5,7),false,(18851/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,2,5, false⟩,[318, 339, 23, 37, 9, 314],⟨areaIndex (2,5,7),false,(109389/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[1, 327, 7, 33, 351, 334, 333],⟨areaIndex (3,4,8),true,(99481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[287, 28, 12, 37, 371, 370, 368],⟨areaIndex (0,1,7),true,(27877/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[317, 5, 13, 342, 23, 11],⟨areaIndex (0,2,7),true,(88287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[318, 6, 14, 343, 20, 13],⟨areaIndex (1,2,7),true,(183701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[17, 6, 34, 344, 346, 336, 45],⟨areaIndex (3,7,9),true,(63801/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[5, 332, 35, 342, 14, 24],⟨areaIndex (0,5,8),true,(2387/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[6, 333, 36, 343, 16, 20],⟨areaIndex (1,5,8),true,(128979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[7, 334, 37, 344, 60, 34],⟨areaIndex (3,5,8),true,(153903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[8, 335, 38, 345, 60, 11],⟨areaIndex (4,5,8),true,(81413/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(81413/500000)⟩, ⟨areaIndex (3,5,8),true,(153903/1000000)⟩, ⟨areaIndex (1,5,8),true,(128979/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(2387/20000)⟩, ⟨areaIndex (3,7,9),true,(63801/500000)⟩, ⟨areaIndex (1,2,7),true,(183701/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(88287/500000)⟩, ⟨areaIndex (0,1,7),true,(27877/250000)⟩, ⟨areaIndex (3,4,8),true,(99481/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(109389/200000)⟩, ⟨areaIndex (1,5,7),false,(18851/25000)⟩, ⟨areaIndex (4,7,8),true,(65321/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 28,[15, 336],⟨areaIndex (2,3,5),true,(352817/500000)⟩⟩, .regular ⟨.polynomial 29,[12, 337],⟨areaIndex (2,4,5),true,(182623/250000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 16, 351],⟨areaIndex (0,2,4),true,(42059/100000)⟩⟩, .regular ⟨.polynomial 54,[374, 40, 7],⟨areaIndex (0,3,9),true,(163757/500000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 17, 340],⟨areaIndex (0,5,7),true,(41261/125000)⟩⟩, .regular ⟨.polynomial 32,[10, 38, 354],⟨areaIndex (1,2,4),true,(437233/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[23, 8, 7],⟨areaIndex (1,3,5),true,(29249/62500)⟩⟩, .regular ⟨.polynomial 63,[365, 38, 11],⟨areaIndex (1,3,9),true,(5271/15625)⟩⟩,
   .regular ⟨.polynomial 33,[10, 24, 344],⟨areaIndex (1,5,7),true,(92979/250000)⟩⟩, .regular ⟨.polynomial 58,[333, 355, 9],⟨areaIndex (2,4,8),false,(625751/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[359, 49, 21],⟨areaIndex (2,4,8),true,(163139/500000)⟩⟩, .regular ⟨.polynomial 35,[26, 15, 346],⟨areaIndex (3,8,9),true,(163193/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(163193/500000)⟩, ⟨areaIndex (2,4,8),true,(163139/500000)⟩, ⟨areaIndex (2,4,8),false,(625751/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(92979/250000)⟩, ⟨areaIndex (1,3,9),true,(5271/15625)⟩, ⟨areaIndex (1,3,5),true,(29249/62500)⟩,
   ⟨areaIndex (1,2,4),true,(437233/1000000)⟩, ⟨areaIndex (0,5,7),true,(41261/125000)⟩, ⟨areaIndex (0,3,9),true,(163757/500000)⟩,
   ⟨areaIndex (0,2,4),true,(42059/100000)⟩, ⟨areaIndex (2,4,5),true,(182623/250000)⟩, ⟨areaIndex (2,3,5),true,(352817/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 36,[9, 32, 30, 361, 336],⟨areaIndex (0,2,7),true,(17711/100000)⟩⟩, .regular ⟨.polynomial 64,[10, 359, 31, 2, 337],⟨areaIndex (0,2,8),true,(182617/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[33, 365, 375, 13, 343],⟨areaIndex (2,5,9),true,(29323/200000)⟩⟩, .regular ⟨.polynomial 37,[9, 35, 34, 364, 339],⟨areaIndex (1,2,7),true,(92067/500000)⟩⟩,
   .regular ⟨.polynomial 2,[369, 36, 15, 365, 340],⟨areaIndex (2,3,7),true,(28303/250000)⟩⟩, .regular ⟨.polynomial 60,[370, 2, 368, 15, 312],⟨areaIndex (2,4,9),true,(23511/250000)⟩⟩,
   .regular ⟨.polynomial 44,[36, 354, 13, 364, 27],⟨areaIndex (0,5,8),true,(119641/1000000)⟩⟩, .regular ⟨.polynomial 38,[38, 355, 10, 365, 28],⟨areaIndex (1,5,8),true,(129291/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[19, 356, 366, 56, 29],⟨areaIndex (3,5,8),true,(153931/1000000)⟩⟩, .regular ⟨.polynomial 7,[19, 357, 367, 33, 30],⟨areaIndex (4,5,8),true,(81449/500000)⟩⟩,
   .regular ⟨.polynomial 45,[42, 389, 358, 19, 368, 36, 352],⟨areaIndex (2,7,8),true,(25777/250000)⟩⟩, .regular ⟨.polynomial 61,[36, 5, 358, 20, 57, 372, 13],⟨areaIndex (0,7,9),true,(108007/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(108007/1000000)⟩, ⟨areaIndex (2,7,8),true,(25777/250000)⟩, ⟨areaIndex (4,5,8),true,(81449/500000)⟩,
   ⟨areaIndex (3,5,8),true,(153931/1000000)⟩, ⟨areaIndex (1,5,8),true,(129291/1000000)⟩, ⟨areaIndex (0,5,8),true,(119641/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(23511/250000)⟩, ⟨areaIndex (2,3,7),true,(28303/250000)⟩, ⟨areaIndex (1,2,7),true,(92067/500000)⟩,
   ⟨areaIndex (2,5,9),true,(29323/200000)⟩, ⟨areaIndex (0,2,8),true,(182617/1000000)⟩, ⟨areaIndex (0,2,7),true,(17711/100000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 13,[17, 373, 15, 377, 382, 22, 352],⟨areaIndex (3,5,7),true,(200419/1000000)⟩⟩, .regular ⟨.polynomial 39,[397, 371, 33, 43, 392, 24, 349],⟨areaIndex (0,3,8),true,(64541/500000)⟩⟩,
   .regular ⟨.polynomial 56,[0, 11, 14, 44, 22, 372, 321],⟨areaIndex (0,8,9),true,(37773/200000)⟩⟩, .regular ⟨.polynomial 15,[387, 47, 369, 46, 385, 25, 322],⟨areaIndex (1,4,7),true,(40263/250000)⟩⟩,
   .regular ⟨.polynomial 65,[45, 13, 16, 47, 20, 374, 323],⟨areaIndex (1,8,9),true,(2043/10000)⟩⟩, .regular ⟨.polynomial 46,[408, 7, 48, 396, 405, 18, 362],⟨areaIndex (1,4,8),true,(105193/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[17, 44, 379],⟨areaIndex (0,2,4),true,(210563/500000)⟩⟩, .regular ⟨.polynomial 18,[398, 12, 9],⟨areaIndex (0,4,5),true,(375539/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 45, 368],⟨areaIndex (0,5,7),true,(330379/1000000)⟩⟩, .regular ⟨.polynomial 19,[17, 391, 16],⟨areaIndex (1,2,3),true,(195173/500000)⟩⟩,
   .regular ⟨.polynomial 20,[18, 6, 383],⟨areaIndex (1,2,4),true,(219093/500000)⟩⟩, .regular ⟨.polynomial 48,[52, 15, 14],⟨areaIndex (1,3,5),true,(117081/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(117081/250000)⟩, ⟨areaIndex (1,2,4),true,(219093/500000)⟩, ⟨areaIndex (1,2,3),true,(195173/500000)⟩,
   ⟨areaIndex (0,5,7),true,(330379/1000000)⟩, ⟨areaIndex (0,4,5),true,(375539/1000000)⟩, ⟨areaIndex (0,2,4),true,(210563/500000)⟩,
   ⟨areaIndex (1,4,8),true,(105193/1000000)⟩, ⟨areaIndex (1,8,9),true,(2043/10000)⟩, ⟨areaIndex (1,4,7),true,(40263/250000)⟩,
   ⟨areaIndex (0,8,9),true,(37773/200000)⟩, ⟨areaIndex (0,3,8),true,(64541/500000)⟩, ⟨areaIndex (3,5,7),true,(200419/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 40,[6, 16, 14],⟨areaIndex (1,4,5),true,(198691/500000)⟩⟩, .regular ⟨.polynomial 41,[17, 53, 373],⟨areaIndex (1,5,7),true,(93057/250000)⟩⟩,
   .regular ⟨.polynomial 42,[362, 384, 16],⟨areaIndex (2,4,8),false,(625679/1000000)⟩⟩, .regular ⟨.polynomial 49,[388, 16, 50],⟨areaIndex (2,4,8),true,(1307/4000)⟩⟩,
   .regular ⟨.polynomial 50,[386, 17, 376],⟨areaIndex (2,5,7),true,(72277/250000)⟩⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (1,2,5),true,(195173/500000)⟩⟩,
   .regular ⟨.polynomial 26,[10],⟨areaIndex (0,2,5),true,(375539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[373, 21, 24, 410, 421, 403, 7],⟨areaIndex (1,3,8),true,(185417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[374, 22, 25, 411, 51, 16, 6],⟨areaIndex (1,7,8),true,(150397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[375, 23, 26, 412, 416, 387, 20],⟨areaIndex (3,7,8),true,(847/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[375, 29, 404, 30, 423, 15, 418],⟨areaIndex (0,4,7),true,(151339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[376, 30, 405, 31, 327, 33, 21],⟨areaIndex (0,7,8),true,(29541/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(29541/250000)⟩, ⟨areaIndex (0,4,7),true,(151339/1000000)⟩, ⟨areaIndex (3,7,8),true,(847/8000)⟩,
   ⟨areaIndex (1,7,8),true,(150397/1000000)⟩, ⟨areaIndex (1,3,8),true,(185417/1000000)⟩, ⟨areaIndex (0,2,5),true,(375539/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(195173/500000)⟩, ⟨areaIndex (2,5,7),true,(72277/250000)⟩, ⟨areaIndex (2,4,8),true,(1307/4000)⟩,
   ⟨areaIndex (2,4,8),false,(625679/1000000)⟩, ⟨areaIndex (1,5,7),true,(93057/250000)⟩, ⟨areaIndex (1,4,5),true,(198691/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[377, 31, 406, 32, 11, 46, 391],⟨areaIndex (4,5,7),true,(228081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[378, 32, 407, 33, 19, 9, 57],⟨areaIndex (4,7,8),true,(32717/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,1,5, false⟩,[378, 399, 22, 34, 377, 376],⟨areaIndex (1,5,7),false,(753969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,2,5, false⟩,[379, 400, 23, 35, 9, 375],⟨areaIndex (2,5,7),false,(546129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[1, 388, 7, 32, 412, 395, 394],⟨areaIndex (3,4,8),true,(49741/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[348, 28, 12, 36, 432, 431, 429],⟨areaIndex (0,1,7),true,(55769/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[378, 5, 13, 403, 23, 11],⟨areaIndex (0,2,7),true,(88861/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[379, 6, 14, 404, 20, 13],⟨areaIndex (1,2,7),true,(184879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[17, 6, 33, 405, 407, 397, 44],⟨areaIndex (3,7,9),true,(12769/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[5, 393, 34, 403, 14, 24],⟨areaIndex (0,5,8),true,(12021/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[6, 394, 35, 404, 16, 20],⟨areaIndex (1,5,8),true,(64929/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[7, 395, 36, 405, 58, 34],⟨areaIndex (3,5,8),true,(154291/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(154291/1000000)⟩, ⟨areaIndex (1,5,8),true,(64929/500000)⟩, ⟨areaIndex (0,5,8),true,(12021/100000)⟩,
   ⟨areaIndex (3,7,9),true,(12769/100000)⟩, ⟨areaIndex (1,2,7),true,(184879/1000000)⟩, ⟨areaIndex (0,2,7),true,(88861/500000)⟩,
   ⟨areaIndex (0,1,7),true,(55769/500000)⟩, ⟨areaIndex (3,4,8),true,(49741/500000)⟩, ⟨areaIndex (2,5,7),false,(546129/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(753969/1000000)⟩, ⟨areaIndex (4,7,8),true,(32717/250000)⟩, ⟨areaIndex (4,5,7),true,(228081/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[8, 396, 37, 406, 58, 11],⟨areaIndex (4,5,8),true,(81617/500000)⟩⟩, .regular ⟨.polynomial 28,[15, 397],⟨areaIndex (2,3,5),true,(28229/40000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 398],⟨areaIndex (2,4,5),true,(365359/500000)⟩⟩, .regular ⟨.polynomial 30,[8, 16, 412],⟨areaIndex (0,2,4),true,(422061/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[435, 40, 7],⟨areaIndex (0,3,9),true,(328697/1000000)⟩⟩, .regular ⟨.polynomial 31,[7, 17, 401],⟨areaIndex (0,5,7),true,(165687/500000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 38, 415],⟨areaIndex (1,2,4),true,(438931/1000000)⟩⟩, .regular ⟨.polynomial 43,[23, 8, 7],⟨areaIndex (1,3,5),true,(234783/500000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 23, 404],⟨areaIndex (1,5,7),true,(74651/200000)⟩⟩, .regular ⟨.polynomial 58,[393, 415, 8],⟨areaIndex (2,4,8),false,(625343/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[419, 47, 20],⟨areaIndex (2,4,8),true,(5109/15625)⟩⟩, .regular ⟨.polynomial 35,[25, 14, 406],⟨areaIndex (3,8,9),true,(65313/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(65313/200000)⟩, ⟨areaIndex (2,4,8),true,(5109/15625)⟩, ⟨areaIndex (2,4,8),false,(625343/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(74651/200000)⟩, ⟨areaIndex (1,3,5),true,(234783/500000)⟩, ⟨areaIndex (1,2,4),true,(438931/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(165687/500000)⟩, ⟨areaIndex (0,3,9),true,(328697/1000000)⟩, ⟨areaIndex (0,2,4),true,(422061/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(365359/500000)⟩, ⟨areaIndex (2,3,5),true,(28229/40000)⟩, ⟨areaIndex (4,5,8),true,(81617/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 36,[8, 31, 29, 421, 396],⟨areaIndex (0,2,7),true,(178029/1000000)⟩⟩, .regular ⟨.polynomial 64,[9, 419, 30, 2, 397],⟨areaIndex (0,2,8),true,(183811/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[32, 425, 435, 12, 403],⟨areaIndex (2,5,9),true,(146879/1000000)⟩⟩, .regular ⟨.polynomial 37,[8, 34, 33, 424, 399],⟨areaIndex (1,2,7),true,(185123/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[429, 35, 14, 425, 400],⟨areaIndex (2,3,7),true,(22657/200000)⟩⟩, .regular ⟨.polynomial 60,[430, 2, 428, 14, 372],⟨areaIndex (2,4,9),true,(47051/500000)⟩⟩,
   .regular ⟨.polynomial 44,[35, 414, 12, 424, 26],⟨areaIndex (0,5,8),true,(120379/1000000)⟩⟩, .regular ⟨.polynomial 38,[37, 415, 10, 425, 27],⟨areaIndex (1,5,8),true,(130033/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[18, 416, 426, 55, 28],⟨areaIndex (3,5,8),true,(77153/500000)⟩⟩, .regular ⟨.polynomial 7,[18, 417, 427, 32, 29],⟨areaIndex (4,5,8),true,(163273/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[41, 449, 418, 18, 428, 35, 412],⟨areaIndex (2,7,8),true,(103379/1000000)⟩⟩, .regular ⟨.polynomial 61,[35, 5, 418, 19, 56, 432, 13],⟨areaIndex (0,7,9),true,(108637/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(108637/1000000)⟩, ⟨areaIndex (2,7,8),true,(103379/1000000)⟩, ⟨areaIndex (4,5,8),true,(163273/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(77153/500000)⟩, ⟨areaIndex (1,5,8),true,(130033/1000000)⟩, ⟨areaIndex (0,5,8),true,(120379/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(47051/500000)⟩, ⟨areaIndex (2,3,7),true,(22657/200000)⟩, ⟨areaIndex (1,2,7),true,(185123/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(146879/1000000)⟩, ⟨areaIndex (0,2,8),true,(183811/1000000)⟩, ⟨areaIndex (0,2,7),true,(178029/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 13,[16, 433, 15, 437, 442, 21, 412],⟨areaIndex (3,5,7),true,(5021/25000)⟩⟩, .regular ⟨.polynomial 66,[40, 7, 420, 18, 56, 434, 15],⟨areaIndex (1,7,9),true,(29573/250000)⟩⟩,
   .regular ⟨.polynomial 39,[458, 432, 33, 43, 453, 24, 410],⟨areaIndex (0,3,8),true,(64659/500000)⟩⟩, .regular ⟨.polynomial 56,[0, 12, 15, 44, 22, 433, 382],⟨areaIndex (0,8,9),true,(189857/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[448, 47, 430, 46, 446, 25, 383],⟨areaIndex (1,4,7),true,(2521/15625)⟩⟩, .regular ⟨.polynomial 46,[468, 7, 47, 456, 465, 18, 422],⟨areaIndex (1,4,8),true,(105547/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[17, 43, 439],⟨areaIndex (0,2,4),true,(13199/31250)⟩⟩, .regular ⟨.polynomial 18,[458, 12, 9],⟨areaIndex (0,4,5),true,(94163/250000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 44, 428],⟨areaIndex (0,5,7),true,(331543/1000000)⟩⟩, .regular ⟨.polynomial 19,[17, 451, 16],⟨areaIndex (1,2,3),true,(24463/62500)⟩⟩,
   .regular ⟨.polynomial 20,[18, 5, 443],⟨areaIndex (1,2,4),true,(439467/1000000)⟩⟩, .regular ⟨.polynomial 48,[51, 15, 14],⟨areaIndex (1,3,5),true,(117439/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(117439/250000)⟩, ⟨areaIndex (1,2,4),true,(439467/1000000)⟩, ⟨areaIndex (1,2,3),true,(24463/62500)⟩,
   ⟨areaIndex (0,5,7),true,(331543/1000000)⟩, ⟨areaIndex (0,4,5),true,(94163/250000)⟩, ⟨areaIndex (0,2,4),true,(13199/31250)⟩,
   ⟨areaIndex (1,4,8),true,(105547/1000000)⟩, ⟨areaIndex (1,4,7),true,(2521/15625)⟩, ⟨areaIndex (0,8,9),true,(189857/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(64659/500000)⟩, ⟨areaIndex (1,7,9),true,(29573/250000)⟩, ⟨areaIndex (3,5,7),true,(5021/25000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 40,[6, 16, 14],⟨areaIndex (1,4,5),true,(398853/1000000)⟩⟩, .regular ⟨.polynomial 41,[17, 52, 433],⟨areaIndex (1,5,7),true,(37343/100000)⟩⟩,
   .regular ⟨.polynomial 42,[422, 444, 16],⟨areaIndex (2,4,8),false,(78163/125000)⟩⟩, .regular ⟨.polynomial 49,[448, 16, 49],⟨areaIndex (2,4,8),true,(327247/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[446, 17, 436],⟨areaIndex (2,5,7),true,(289379/1000000)⟩⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (1,2,5),true,(24463/62500)⟩⟩,
   .regular ⟨.polynomial 26,[10],⟨areaIndex (0,2,5),true,(94163/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[433, 21, 24, 470, 481, 463, 7],⟨areaIndex (1,3,8),true,(185591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[434, 22, 25, 471, 50, 15, 6],⟨areaIndex (1,7,8),true,(30131/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[435, 23, 26, 472, 476, 447, 20],⟨areaIndex (3,7,8),true,(4237/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[435, 29, 464, 30, 483, 15, 478],⟨areaIndex (0,4,7),true,(151523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[436, 30, 465, 31, 387, 33, 20],⟨areaIndex (0,7,8),true,(11843/100000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(11843/100000)⟩, ⟨areaIndex (0,4,7),true,(151523/1000000)⟩, ⟨areaIndex (3,7,8),true,(4237/40000)⟩,
   ⟨areaIndex (1,7,8),true,(30131/200000)⟩, ⟨areaIndex (1,3,8),true,(185591/1000000)⟩, ⟨areaIndex (0,2,5),true,(94163/250000)⟩,
   ⟨areaIndex (1,2,5),true,(24463/62500)⟩, ⟨areaIndex (2,5,7),true,(289379/1000000)⟩, ⟨areaIndex (2,4,8),true,(327247/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(78163/125000)⟩, ⟨areaIndex (1,5,7),true,(37343/100000)⟩, ⟨areaIndex (1,4,5),true,(398853/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[437, 31, 466, 32, 11, 45, 451],⟨areaIndex (4,5,7),true,(228383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[438, 32, 467, 33, 19, 9, 56],⟨areaIndex (4,7,8),true,(130993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,2,5, false⟩,[438, 459, 21, 34, 8, 434],⟨areaIndex (2,5,7),false,(54567/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[406, 26, 10, 34, 490, 489, 487],⟨areaIndex (0,1,7),true,(22311/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[436, 3, 11, 461, 21, 9],⟨areaIndex (0,2,7),true,(178377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[437, 4, 12, 462, 18, 11],⟨areaIndex (1,2,7),true,(92773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[15, 4, 31, 463, 465, 455, 42],⟨areaIndex (3,7,9),true,(127737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[4, 451, 32, 461, 12, 22],⟨areaIndex (0,5,8),true,(120699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[5, 452, 33, 462, 14, 18],⟨areaIndex (1,5,8),true,(130353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[6, 453, 34, 463, 55, 32],⟨areaIndex (3,5,8),true,(38627/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[7, 454, 35, 464, 55, 9],⟨areaIndex (4,5,8),true,(81731/500000)⟩⟩, .regular ⟨.polynomial 28,[13, 455],⟨areaIndex (2,3,5),true,(28231/40000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(28231/40000)⟩, ⟨areaIndex (4,5,8),true,(81731/500000)⟩, ⟨areaIndex (3,5,8),true,(38627/250000)⟩,
   ⟨areaIndex (1,5,8),true,(130353/1000000)⟩, ⟨areaIndex (0,5,8),true,(120699/1000000)⟩, ⟨areaIndex (3,7,9),true,(127737/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(92773/500000)⟩, ⟨areaIndex (0,2,7),true,(178377/1000000)⟩, ⟨areaIndex (0,1,7),true,(22311/200000)⟩,
   ⟨areaIndex (2,5,7),false,(54567/100000)⟩, ⟨areaIndex (4,7,8),true,(130993/1000000)⟩, ⟨areaIndex (4,5,7),true,(228383/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 29,[10, 456],⟨areaIndex (2,4,5),true,(730843/1000000)⟩⟩, .regular ⟨.polynomial 30,[8, 14, 470],⟨areaIndex (0,2,4),true,(4229/10000)⟩⟩,
   .regular ⟨.polynomial 54,[493, 38, 7],⟨areaIndex (0,3,9),true,(164687/500000)⟩⟩, .regular ⟨.polynomial 31,[7, 15, 459],⟨areaIndex (0,5,7),true,(332129/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 35, 473],⟨areaIndex (1,2,4),true,(43989/100000)⟩⟩, .regular ⟨.polynomial 43,[21, 8, 7],⟨areaIndex (1,3,5),true,(117613/250000)⟩⟩,
   .regular ⟨.polynomial 63,[484, 40, 11],⟨areaIndex (1,3,9),true,(339029/1000000)⟩⟩, .regular ⟨.polynomial 33,[10, 22, 463],⟨areaIndex (1,5,7),true,(46751/125000)⟩⟩,
   .regular ⟨.polynomial 58,[452, 474, 9],⟨areaIndex (2,4,8),false,(125023/200000)⟩⟩, .regular ⟨.polynomial 34,[478, 46, 19],⟨areaIndex (2,4,8),true,(81843/250000)⟩⟩,
   .regular ⟨.polynomial 35,[24, 15, 465],⟨areaIndex (3,8,9),true,(163331/500000)⟩⟩, .regular ⟨.polynomial 36,[9, 30, 28, 480, 455],⟨areaIndex (0,2,7),true,(178551/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(178551/1000000)⟩, ⟨areaIndex (3,8,9),true,(163331/500000)⟩, ⟨areaIndex (2,4,8),true,(81843/250000)⟩,
   ⟨areaIndex (2,4,8),false,(125023/200000)⟩, ⟨areaIndex (1,5,7),true,(46751/125000)⟩, ⟨areaIndex (1,3,9),true,(339029/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(117613/250000)⟩, ⟨areaIndex (1,2,4),true,(43989/100000)⟩, ⟨areaIndex (0,5,7),true,(332129/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(164687/500000)⟩, ⟨areaIndex (0,2,4),true,(4229/10000)⟩, ⟨areaIndex (2,4,5),true,(730843/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 64,[10, 478, 29, 2, 456],⟨areaIndex (0,2,8),true,(184481/1000000)⟩⟩, .regular ⟨.polynomial 55,[31, 484, 494, 13, 462],⟨areaIndex (2,5,9),true,(36757/250000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 33, 32, 483, 458],⟨areaIndex (1,2,7),true,(37137/200000)⟩⟩, .regular ⟨.polynomial 2,[488, 34, 15, 484, 459],⟨areaIndex (2,3,7),true,(56663/500000)⟩⟩,
   .regular ⟨.polynomial 60,[489, 2, 487, 15, 431],⟨areaIndex (2,4,9),true,(47067/500000)⟩⟩, .regular ⟨.polynomial 44,[34, 473, 13, 483, 26],⟨areaIndex (0,5,8),true,(120799/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[36, 474, 10, 484, 27],⟨areaIndex (1,5,8),true,(130451/1000000)⟩⟩, .regular ⟨.polynomial 6,[19, 475, 485, 54, 28],⟨areaIndex (3,5,8),true,(38629/250000)⟩⟩,
   .regular ⟨.polynomial 7,[19, 476, 486, 31, 29],⟨areaIndex (4,5,8),true,(163483/1000000)⟩⟩, .regular ⟨.polynomial 45,[40, 508, 477, 19, 487, 34, 471],⟨areaIndex (2,7,8),true,(51767/500000)⟩⟩,
   .regular ⟨.polynomial 61,[34, 5, 477, 20, 54, 491, 13],⟨areaIndex (0,7,9),true,(21799/200000)⟩⟩, .regular ⟨.polynomial 13,[17, 492, 15, 496, 501, 22, 471],⟨areaIndex (3,5,7),true,(50269/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(50269/250000)⟩, ⟨areaIndex (0,7,9),true,(21799/200000)⟩, ⟨areaIndex (2,7,8),true,(51767/500000)⟩,
   ⟨areaIndex (4,5,8),true,(163483/1000000)⟩, ⟨areaIndex (3,5,8),true,(38629/250000)⟩, ⟨areaIndex (1,5,8),true,(130451/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(120799/1000000)⟩, ⟨areaIndex (2,4,9),true,(47067/500000)⟩, ⟨areaIndex (2,3,7),true,(56663/500000)⟩,
   ⟨areaIndex (1,2,7),true,(37137/200000)⟩, ⟨areaIndex (2,5,9),true,(36757/250000)⟩, ⟨areaIndex (0,2,8),true,(184481/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 39,[516, 490, 91, 41, 511, 24, 468],⟨areaIndex (0,3,8),true,(129449/1000000)⟩⟩, .regular ⟨.polynomial 56,[0, 11, 14, 42, 22, 491, 440],⟨areaIndex (0,8,9),true,(19041/100000)⟩⟩,
   .regular ⟨.polynomial 15,[506, 45, 488, 44, 504, 25, 441],⟨areaIndex (1,4,7),true,(161509/1000000)⟩⟩, .regular ⟨.polynomial 65,[43, 13, 16, 45, 20, 493, 442],⟨areaIndex (1,8,9),true,(41163/200000)⟩⟩,
   .regular ⟨.polynomial 46,[527, 7, 46, 515, 524, 18, 481],⟨areaIndex (1,4,8),true,(105747/1000000)⟩⟩, .regular ⟨.polynomial 17,[17, 42, 498],⟨areaIndex (0,2,4),true,(211537/500000)⟩⟩,
   .regular ⟨.polynomial 18,[517, 12, 9],⟨areaIndex (0,4,5),true,(188641/500000)⟩⟩, .regular ⟨.polynomial 47,[13, 43, 487],⟨areaIndex (0,5,7),true,(332229/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[17, 510, 16],⟨areaIndex (1,2,3),true,(392011/1000000)⟩⟩, .regular ⟨.polynomial 20,[18, 6, 502],⟨areaIndex (1,2,4),true,(220097/500000)⟩⟩,
   .regular ⟨.polynomial 48,[50, 15, 14],⟨areaIndex (1,3,5),true,(235279/500000)⟩⟩, .regular ⟨.polynomial 40,[6, 16, 14],⟨areaIndex (1,4,5),true,(399681/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(399681/1000000)⟩, ⟨areaIndex (1,3,5),true,(235279/500000)⟩, ⟨areaIndex (1,2,4),true,(220097/500000)⟩,
   ⟨areaIndex (1,2,3),true,(392011/1000000)⟩, ⟨areaIndex (0,5,7),true,(332229/1000000)⟩, ⟨areaIndex (0,4,5),true,(188641/500000)⟩,
   ⟨areaIndex (0,2,4),true,(211537/500000)⟩, ⟨areaIndex (1,4,8),true,(105747/1000000)⟩, ⟨areaIndex (1,8,9),true,(41163/200000)⟩,
   ⟨areaIndex (1,4,7),true,(161509/1000000)⟩, ⟨areaIndex (0,8,9),true,(19041/100000)⟩, ⟨areaIndex (0,3,8),true,(129449/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 41,[17, 51, 492],⟨areaIndex (1,5,7),true,(187053/500000)⟩⟩, .regular ⟨.polynomial 42,[481, 503, 16],⟨areaIndex (2,4,8),false,(312547/500000)⟩⟩,
   .regular ⟨.polynomial 49,[507, 16, 48],⟨areaIndex (2,4,8),true,(327527/1000000)⟩⟩, .regular ⟨.polynomial 50,[505, 17, 495],⟨areaIndex (2,5,7),true,(144767/500000)⟩⟩,
   .regular ⟨.polynomial 25,[7],⟨areaIndex (1,2,5),true,(392011/1000000)⟩⟩, .regular ⟨.polynomial 26,[10],⟨areaIndex (0,2,5),true,(188641/500000)⟩⟩,
   .regular ⟨.polynomial 27,[42],⟨areaIndex (3,4,5),false,(11769/40000)⟩⟩, .regular ⟨.polynomial 67,[42],⟨areaIndex (2,3,4),false,(269157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[494, 23, 26, 531, 542, 524, 9],⟨areaIndex (1,3,8),true,(185689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[495, 24, 27, 532, 53, 18, 8],⟨areaIndex (1,7,8),true,(150801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[495, 30, 524, 31, 543, 16, 538],⟨areaIndex (0,4,7),true,(37907/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[496, 31, 525, 32, 447, 34, 22],⟨areaIndex (0,7,8),true,(118579/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(118579/1000000)⟩, ⟨areaIndex (0,4,7),true,(37907/250000)⟩, ⟨areaIndex (1,7,8),true,(150801/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(185689/1000000)⟩, ⟨areaIndex (2,3,4),false,(269157/1000000)⟩, ⟨areaIndex (3,4,5),false,(11769/40000)⟩,
   ⟨areaIndex (0,2,5),true,(188641/500000)⟩, ⟨areaIndex (1,2,5),true,(392011/1000000)⟩, ⟨areaIndex (2,5,7),true,(144767/500000)⟩,
   ⟨areaIndex (2,4,8),true,(327527/1000000)⟩, ⟨areaIndex (2,4,8),false,(312547/500000)⟩, ⟨areaIndex (1,5,7),true,(187053/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[497, 32, 526, 33, 12, 47, 511],⟨areaIndex (4,5,7),true,(228553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[498, 33, 527, 34, 20, 10, 116],⟨areaIndex (4,7,8),true,(16383/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,2,5, false⟩,[498, 519, 23, 35, 9, 494],⟨areaIndex (2,5,7),false,(54541/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[497, 30, 32, 22, 529, 513, 27],⟨areaIndex (3,7,8),true,(105963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[496, 3, 12, 521, 22, 10],⟨areaIndex (0,2,7),true,(178749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[497, 4, 13, 522, 19, 12],⟨areaIndex (1,2,7),true,(92963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,4, false⟩,[498, 5, 14, 523, 502, 18],⟨areaIndex (1,4,7),false,(49631/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[499, 6, 15, 524, 11, 12],⟨areaIndex (3,4,7),false,(38219/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[18, 6, 34, 525, 527, 517, 45],⟨areaIndex (3,7,9),true,(127763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[6, 513, 35, 523, 15, 25],⟨areaIndex (0,5,8),true,(120981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[7, 514, 36, 524, 17, 21],⟨areaIndex (1,5,8),true,(130633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[8, 515, 37, 525, 59, 35],⟨areaIndex (3,5,8),true,(15463/100000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(15463/100000)⟩, ⟨areaIndex (1,5,8),true,(130633/1000000)⟩, ⟨areaIndex (0,5,8),true,(120981/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(127763/1000000)⟩, ⟨areaIndex (3,4,7),false,(38219/200000)⟩, ⟨areaIndex (1,4,7),false,(49631/125000)⟩,
   ⟨areaIndex (1,2,7),true,(92963/500000)⟩, ⟨areaIndex (0,2,7),true,(178749/1000000)⟩, ⟨areaIndex (3,7,8),true,(105963/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(54541/100000)⟩, ⟨areaIndex (4,7,8),true,(16383/125000)⟩, ⟨areaIndex (4,5,7),true,(228553/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[9, 516, 38, 526, 59, 11],⟨areaIndex (4,5,8),true,(16359/100000)⟩⟩, .regular ⟨.polynomial 28,[9, 517],⟨areaIndex (2,3,5),true,(705813/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 518],⟨areaIndex (2,4,5),true,(365457/500000)⟩⟩, .regular ⟨.polynomial 30,[10, 16, 532],⟨areaIndex (0,2,4),true,(423377/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[555, 41, 7],⟨areaIndex (0,3,9),true,(164879/500000)⟩⟩, .regular ⟨.polynomial 31,[7, 17, 521],⟨areaIndex (0,5,7),true,(4157/12500)⟩⟩,
   .regular ⟨.polynomial 32,[12, 39, 535],⟨areaIndex (1,2,4),true,(88087/200000)⟩⟩, .regular ⟨.polynomial 43,[22, 8, 7],⟨areaIndex (1,3,5),true,(58869/125000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 22, 524],⟨areaIndex (1,5,7),true,(187217/500000)⟩⟩, .regular ⟨.polynomial 58,[513, 535, 8],⟨areaIndex (2,4,8),false,(624987/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[539, 48, 20],⟨areaIndex (2,4,8),true,(163799/500000)⟩⟩, .regular ⟨.polynomial 35,[19, 14, 526],⟨areaIndex (3,8,9),true,(163363/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(163363/500000)⟩, ⟨areaIndex (2,4,8),true,(163799/500000)⟩, ⟨areaIndex (2,4,8),false,(624987/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(187217/500000)⟩, ⟨areaIndex (1,3,5),true,(58869/125000)⟩, ⟨areaIndex (1,2,4),true,(88087/200000)⟩,
   ⟨areaIndex (0,5,7),true,(4157/12500)⟩, ⟨areaIndex (0,3,9),true,(164879/500000)⟩, ⟨areaIndex (0,2,4),true,(423377/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(365457/500000)⟩, ⟨areaIndex (2,3,5),true,(705813/1000000)⟩, ⟨areaIndex (4,5,8),true,(16359/100000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 64,[8, 538, 30, 1, 516],⟨areaIndex (0,2,8),true,(92431/500000)⟩⟩, .regular ⟨.polynomial 55,[32, 544, 554, 11, 522],⟨areaIndex (2,5,9),true,(73557/500000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 34, 33, 543, 518],⟨areaIndex (1,2,7),true,(37201/200000)⟩⟩, .regular ⟨.polynomial 2,[548, 35, 13, 544, 519],⟨areaIndex (2,3,7),true,(113351/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[549, 2, 547, 13, 491],⟨areaIndex (2,4,9),true,(11769/125000)⟩⟩, .regular ⟨.polynomial 44,[35, 533, 11, 543, 26],⟨areaIndex (0,5,8),true,(121037/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[37, 534, 9, 544, 27],⟨areaIndex (1,5,8),true,(130689/1000000)⟩⟩, .regular ⟨.polynomial 7,[16, 535, 545, 30, 28],⟨areaIndex (4,5,8),true,(81801/500000)⟩⟩,
   .regular ⟨.polynomial 45,[40, 567, 536, 16, 546, 33, 530],⟨areaIndex (2,7,8),true,(103623/1000000)⟩⟩, .regular ⟨.polynomial 61,[33, 4, 536, 17, 55, 550, 11],⟨areaIndex (0,7,9),true,(27299/250000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 551, 13, 555, 560, 19, 530],⟨areaIndex (3,5,7),true,(201209/1000000)⟩⟩, .regular ⟨.polynomial 66,[37, 6, 538, 16, 55, 552, 13],⟨areaIndex (1,7,9),true,(118881/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(118881/1000000)⟩, ⟨areaIndex (3,5,7),true,(201209/1000000)⟩, ⟨areaIndex (0,7,9),true,(27299/250000)⟩,
   ⟨areaIndex (2,7,8),true,(103623/1000000)⟩, ⟨areaIndex (4,5,8),true,(81801/500000)⟩, ⟨areaIndex (1,5,8),true,(130689/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(121037/1000000)⟩, ⟨areaIndex (2,4,9),true,(11769/125000)⟩, ⟨areaIndex (2,3,7),true,(113351/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(37201/200000)⟩, ⟨areaIndex (2,5,9),true,(73557/500000)⟩, ⟨areaIndex (0,2,8),true,(92431/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 39,[576, 550, 151, 42, 571, 22, 528],⟨areaIndex (0,3,8),true,(32381/250000)⟩⟩, .regular ⟨.polynomial 56,[0, 11, 13, 43, 20, 551, 500],⟨areaIndex (0,8,9),true,(190727/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[566, 46, 548, 45, 564, 23, 501],⟨areaIndex (1,4,7),true,(161603/1000000)⟩⟩, .regular ⟨.polynomial 46,[586, 7, 46, 574, 583, 16, 540],⟨areaIndex (1,4,8),true,(105861/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[579, 6, 31],⟨areaIndex (0,3,9),true,(329959/1000000)⟩⟩, .regular ⟨.polynomial 18,[576, 11, 9],⟨areaIndex (0,4,5),true,(377639/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[12, 42, 546],⟨areaIndex (0,5,7),true,(41577/125000)⟩⟩, .regular ⟨.polynomial 19,[16, 569, 15],⟨areaIndex (1,2,3),true,(98089/250000)⟩⟩,
   .regular ⟨.polynomial 20,[17, 5, 561],⟨areaIndex (1,2,4),true,(13769/31250)⟩⟩, .regular ⟨.polynomial 69,[571, 38, 37],⟨areaIndex (1,3,4),false,(495143/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[572, 10, 37],⟨areaIndex (1,3,9),true,(84911/250000)⟩⟩, .regular ⟨.polynomial 40,[7, 16, 15],⟨areaIndex (1,4,5),true,(50019/125000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(50019/125000)⟩, ⟨areaIndex (1,3,9),true,(84911/250000)⟩, ⟨areaIndex (1,3,4),false,(495143/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(13769/31250)⟩, ⟨areaIndex (1,2,3),true,(98089/250000)⟩, ⟨areaIndex (0,5,7),true,(41577/125000)⟩,
   ⟨areaIndex (0,4,5),true,(377639/1000000)⟩, ⟨areaIndex (0,3,9),true,(329959/1000000)⟩, ⟨areaIndex (1,4,8),true,(105861/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(161603/1000000)⟩, ⟨areaIndex (0,8,9),true,(190727/1000000)⟩, ⟨areaIndex (0,3,8),true,(32381/250000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 41,[17, 50, 552],⟨areaIndex (1,5,7),true,(37449/100000)⟩⟩, .regular ⟨.polynomial 49,[566, 16, 47],⟨areaIndex (2,4,8),true,(327687/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[564, 17, 554],⟨areaIndex (2,5,7),true,(289623/1000000)⟩⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (1,2,5),true,(98089/250000)⟩⟩,
   .regular ⟨.polynomial 26,[10],⟨areaIndex (0,2,5),true,(377639/1000000)⟩⟩, .regular ⟨.polynomial 27,[39],⟨areaIndex (3,4,5),false,(294187/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[39],⟨areaIndex (2,3,4),false,(134543/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[552, 27, 581, 28, 503, 30, 18],⟨areaIndex (0,7,8),true,(14833/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[553, 28, 582, 29, 8, 41, 567],⟨areaIndex (4,5,7),true,(228651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,2,5, false⟩,[553, 574, 18, 30, 5, 549],⟨areaIndex (2,5,7),false,(272631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[552, 26, 27, 18, 584, 568, 23],⟨areaIndex (3,7,8),true,(105993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[551, 2, 8, 576, 14, 7],⟨areaIndex (1,2,7),true,(93071/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(93071/500000)⟩, ⟨areaIndex (3,7,8),true,(105993/1000000)⟩, ⟨areaIndex (2,5,7),false,(272631/500000)⟩,
   ⟨areaIndex (4,5,7),true,(228651/1000000)⟩, ⟨areaIndex (0,7,8),true,(14833/125000)⟩, ⟨areaIndex (2,3,4),false,(134543/500000)⟩,
   ⟨areaIndex (3,4,5),false,(294187/1000000)⟩, ⟨areaIndex (0,2,5),true,(377639/1000000)⟩, ⟨areaIndex (1,2,5),true,(98089/250000)⟩,
   ⟨areaIndex (2,5,7),true,(289623/1000000)⟩, ⟨areaIndex (2,4,8),true,(327687/1000000)⟩, ⟨areaIndex (1,5,7),true,(37449/100000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[552, 28, 574, 10, 15, 8],⟨areaIndex (1,2,8),true,(192321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[3, 565, 28, 575, 8, 18],⟨areaIndex (0,5,8),true,(121141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[4, 566, 29, 576, 47, 5],⟨areaIndex (4,5,8),true,(163663/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(163663/1000000)⟩, ⟨areaIndex (0,5,8),true,(121141/1000000)⟩, ⟨areaIndex (1,2,8),true,(192321/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(377639/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),true,(329959/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(377639/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(41577/125000)⟩,
   ⟨areaIndex (0,5,8),true,(121141/1000000)⟩, ⟨areaIndex (0,7,8),true,(14833/125000)⟩, ⟨areaIndex (0,8,9),true,(190727/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(98089/250000)⟩, ⟨areaIndex (1,2,4),true,(13769/31250)⟩, ⟨areaIndex (1,2,7),true,(93071/500000)⟩,
   ⟨areaIndex (1,2,8),true,(192321/1000000)⟩, ⟨areaIndex (1,3,4),false,(495143/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(84911/250000)⟩, ⟨areaIndex (1,5,7),true,(37449/100000)⟩, ⟨areaIndex (2,3,4),false,(134543/500000)⟩,
   ⟨areaIndex (2,4,5),true,(365457/500000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(327687/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(289623/1000000)⟩, ⟨areaIndex (3,4,5),false,(294187/1000000)⟩, ⟨areaIndex (3,5,7),true,(201209/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(105993/1000000)⟩, ⟨areaIndex (3,8,9),true,(163363/500000)⟩, ⟨areaIndex (4,5,7),true,(228651/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(163663/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hsub : exported.all (state46.contains) = true := by decide +kernel
  intro e he
  exact hb47 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmpStage0
