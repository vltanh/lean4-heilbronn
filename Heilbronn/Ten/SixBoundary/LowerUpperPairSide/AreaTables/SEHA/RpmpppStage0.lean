module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmpppStage0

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) true, Bracket.fact (2,4,7) true, Bracket.fact (1,4,7) true,
   Bracket.fact (1,3,7) true, Bracket.fact (0,3,8) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true,
   Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(19796047149/25000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (519154970409/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (19796047149/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (454853/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (14375809/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,1,4,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 4 2 3 5 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 4 3 5 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 5 0 1 4 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 5 1 3 4 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,1,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,4,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,3,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (2,3,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def terms17 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .fan (0,1,4) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (2,3,8) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (3,8,9) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (2,3,5) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 4 7 1 2 3 5

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,5,7) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 1 4 0 2 5 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 0 7 2 3 4 9

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 2 5 0 3 8 9

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,5,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (2,4,5,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   clause28_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 48, 16],⟨areaIndex (0,5,7),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 44, 16],⟨areaIndex (0,3,8),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 35, 14],⟨areaIndex (1,5,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 3,[4, 33, 14],⟨areaIndex (1,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[53, 18, 52, 19, 2],⟨areaIndex (3,5,7),true,(105441/1000000)⟩⟩, .regular ⟨.polynomial 5,[51, 38, 50, 39, 12],⟨areaIndex (4,5,7),true,(28569/250000)⟩⟩,
   .regular ⟨.polynomial 6,[59, 33, 55, 45, 8],⟨areaIndex (0,2,5),true,(26073/200000)⟩⟩, .regular ⟨.polynomial 7,[56, 16, 50, 2, 6],⟨areaIndex (3,5,8),true,(26777/250000)⟩⟩,
   .regular ⟨.polynomial 8,[42, 17, 38, 2, 5],⟨areaIndex (4,5,8),true,(27017/250000)⟩⟩, .regular ⟨.polynomial 9,[36, 42, 4, 49, 31, 46, 10],⟨areaIndex (2,3,7),true,(130399/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[19, 47, 24, 44, 2, 43, 6],⟨areaIndex (3,5,7),true,(12657/100000)⟩⟩, .regular ⟨.polynomial 11,[65, 33, 44, 4, 56, 50, 11],⟨areaIndex (0,1,7),true,(5593/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(5593/50000)⟩, ⟨areaIndex (3,5,7),true,(12657/100000)⟩, ⟨areaIndex (2,3,7),true,(130399/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(27017/250000)⟩, ⟨areaIndex (3,5,8),true,(26777/250000)⟩, ⟨areaIndex (0,2,5),true,(26073/200000)⟩,
   ⟨areaIndex (4,5,7),true,(28569/250000)⟩, ⟨areaIndex (3,5,7),true,(105441/1000000)⟩, ⟨areaIndex (1,4,8),false,(695577/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(695577/1000000)⟩, ⟨areaIndex (0,3,8),false,(694137/1000000)⟩, ⟨areaIndex (0,5,7),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[49, 34, 30, 51, 45, 39, 12],⟨areaIndex (1,3,7),true,(129087/1000000)⟩⟩, .regular ⟨.polynomial 13,[1, 58, 46],⟨areaIndex (0,1,4),true,(14893/50000)⟩⟩,
   .regular ⟨.polynomial 14,[58, 57, 5],⟨areaIndex (0,4,5),true,(73517/250000)⟩⟩, .regular ⟨.polynomial 15,[2, 44, 29],⟨areaIndex (1,3,8),true,(315087/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 36, 30],⟨areaIndex (2,3,8),true,(316399/1000000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (0,2,5),true,(73517/250000)⟩⟩,
   .regular ⟨.polynomial 18,[37],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 18,[46],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 19,[45],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,0,5, false⟩,[28, 54, 66, 9, 27, 24],⟨areaIndex (0,5,7),false,(5237/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,5, false⟩,[0, 31, 64, 65, 71, 11],⟨areaIndex (3,5,8),true,(4663/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,3, true⟩,[25, 0, 53, 7, 25],⟨areaIndex (1,3,8),false,(195149/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(195149/250000)⟩, ⟨areaIndex (3,5,8),true,(4663/40000)⟩, ⟨areaIndex (0,5,7),false,(5237/8000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(73517/250000)⟩, ⟨areaIndex (2,3,8),true,(316399/1000000)⟩, ⟨areaIndex (1,3,8),true,(315087/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(73517/250000)⟩, ⟨areaIndex (0,1,4),true,(14893/50000)⟩, ⟨areaIndex (1,3,7),true,(129087/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[0, 38, 53, 11, 58, 43, 15],⟨areaIndex (4,5,7),true,(83547/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[26, 0, 56, 58, 26],⟨areaIndex (1,5,7),false,(621483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[27, 1, 57, 59, 67, 54, 53],⟨areaIndex (2,3,7),true,(82223/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,5, false⟩,[28, 2, 58, 60, 66, 27],⟨areaIndex (2,5,7),false,(37741/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,5, false⟩,[2, 37, 57, 58, 64, 17],⟨areaIndex (3,5,8),true,(122791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,5, false⟩,[3, 38, 58, 59, 63, 4],⟨areaIndex (4,5,8),true,(25771/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[11, 1, 51, 13, 70, 67, 31],⟨areaIndex (1,4,8),false,(4027/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[12, 2, 52, 14, 12],⟨areaIndex (2,3,8),false,(691209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[13, 3, 53, 15, 60, 32],⟨areaIndex (2,4,8),false,(164923/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[1, 47, 53, 6, 58, 52, 3],⟨areaIndex (4,5,7),true,(22799/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[34, 0, 56, 58, 89, 20, 87],⟨areaIndex (0,1,7),true,(157833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[2, 45, 55, 59, 61, 52, 48],⟨areaIndex (3,7,9),true,(119221/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(119221/1000000)⟩, ⟨areaIndex (0,1,7),true,(157833/1000000)⟩, ⟨areaIndex (4,5,7),true,(22799/125000)⟩,
   ⟨areaIndex (2,4,8),false,(164923/250000)⟩, ⟨areaIndex (2,3,8),false,(691209/1000000)⟩, ⟨areaIndex (1,4,8),false,(4027/6250)⟩,
   ⟨areaIndex (4,5,8),true,(25771/200000)⟩, ⟨areaIndex (3,5,8),true,(122791/1000000)⟩, ⟨areaIndex (2,5,7),false,(37741/62500)⟩,
   ⟨areaIndex (2,3,7),true,(82223/500000)⟩, ⟨areaIndex (1,5,7),false,(621483/1000000)⟩, ⟨areaIndex (4,5,7),true,(83547/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[8, 45, 56, 57, 63, 25],⟨areaIndex (3,5,8),true,(15797/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[9, 46, 57, 58, 62, 3],⟨areaIndex (4,5,8),true,(134973/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[3, 83, 71],⟨areaIndex (0,1,4),true,(343833/1000000)⟩⟩, .regular ⟨.polynomial 2,[40, 72, 5],⟨areaIndex (1,5,7),false,(121237/200000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 60, 54],⟨areaIndex (2,3,8),true,(175223/500000)⟩⟩, .regular ⟨.polynomial 22,[55, 5, 49],⟨areaIndex (3,8,9),true,(305221/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[97, 67, 24, 82, 47],⟨areaIndex (1,2,5),true,(52117/500000)⟩⟩, .regular ⟨.polynomial 24,[95, 60, 93, 69, 22],⟨areaIndex (0,3,9),true,(1547/10000)⟩⟩,
   .regular ⟨.polynomial 25,[71, 61, 70, 63, 23],⟨areaIndex (3,5,9),true,(119593/500000)⟩⟩, .regular ⟨.polynomial 26,[70, 62, 68, 64, 24],⟨areaIndex (4,5,9),true,(119593/500000)⟩⟩,
   .regular ⟨.polynomial 27,[28, 9, 95, 67, 27],⟨areaIndex (0,5,8),true,(112133/1000000)⟩⟩, .regular ⟨.polynomial 10,[56, 84, 61, 81, 10, 80, 16],⟨areaIndex (3,5,7),true,(6971/50000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(6971/50000)⟩, ⟨areaIndex (0,5,8),true,(112133/1000000)⟩, ⟨areaIndex (4,5,9),true,(119593/500000)⟩,
   ⟨areaIndex (3,5,9),true,(119593/500000)⟩, ⟨areaIndex (0,3,9),true,(1547/10000)⟩, ⟨areaIndex (1,2,5),true,(52117/500000)⟩,
   ⟨areaIndex (3,8,9),true,(305221/1000000)⟩, ⟨areaIndex (2,3,8),true,(175223/500000)⟩, ⟨areaIndex (1,5,7),false,(121237/200000)⟩,
   ⟨areaIndex (0,1,4),true,(343833/1000000)⟩, ⟨areaIndex (4,5,8),true,(134973/1000000)⟩, ⟨areaIndex (3,5,8),true,(15797/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 14,[92, 1, 10],⟨areaIndex (0,4,5),true,(170053/500000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (2,5,9),false,(380407/500000)⟩⟩,
   .regular ⟨.polynomial 17,[1],⟨areaIndex (0,2,5),true,(170053/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,5, false⟩,[52, 17, 82, 84, 8, 51],⟨areaIndex (2,5,7),false,(29231/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,3,9, true⟩,[21, 62, 81, 85, 87, 69, 10],⟨areaIndex (3,7,9),true,(123631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,5, false⟩,[13, 62, 82, 83, 89, 5],⟨areaIndex (3,5,8),true,(63931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[35, 0, 75, 13, 94, 91, 55],⟨areaIndex (1,4,8),false,(638871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[36, 1, 76, 14, 36],⟨areaIndex (2,3,8),false,(343069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[0, 70, 76, 29, 81, 75, 18],⟨areaIndex (4,5,7),true,(184519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[57, 0, 79, 81, 112, 18, 110],⟨areaIndex (0,1,7),true,(172383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[6, 67, 78, 79, 85, 10],⟨areaIndex (3,5,8),true,(66289/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[7, 68, 79, 80, 84, 2],⟨areaIndex (4,5,8),true,(17469/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(17469/125000)⟩, ⟨areaIndex (3,5,8),true,(66289/500000)⟩, ⟨areaIndex (0,1,7),true,(172383/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(184519/1000000)⟩, ⟨areaIndex (2,3,8),false,(343069/500000)⟩, ⟨areaIndex (1,4,8),false,(638871/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(63931/500000)⟩, ⟨areaIndex (3,7,9),true,(123631/1000000)⟩, ⟨areaIndex (2,5,7),false,(29231/50000)⟩,
   ⟨areaIndex (0,2,5),true,(170053/500000)⟩, ⟨areaIndex (2,5,9),false,(380407/500000)⟩, ⟨areaIndex (0,4,5),true,(170053/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 20,[2, 105, 93],⟨areaIndex (0,1,4),true,(358383/1000000)⟩⟩, .regular ⟨.polynomial 29,[42, 82, 2],⟨areaIndex (2,3,8),false,(340711/500000)⟩⟩,
   .regular ⟨.polynomial 22,[76, 9, 70],⟨areaIndex (3,8,9),true,(309631/1000000)⟩⟩, .regular ⟨.polynomial 23,[118, 88, 12, 103, 68],⟨areaIndex (1,2,5),true,(10909/100000)⟩⟩,
   .regular ⟨.polynomial 30,[0, 90, 102, 91, 14],⟨areaIndex (1,2,3),true,(98167/1000000)⟩⟩, .regular ⟨.polynomial 31,[1, 88, 103, 90, 15],⟨areaIndex (1,2,4),true,(98167/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 21, 102, 92, 47],⟨areaIndex (1,3,9),true,(97047/1000000)⟩⟩, .regular ⟨.polynomial 33,[1, 10, 100, 92, 68],⟨areaIndex (2,4,7),true,(46879/500000)⟩⟩,
   .regular ⟨.polynomial 27,[17, 9, 117, 89, 49],⟨areaIndex (0,5,8),true,(120873/1000000)⟩⟩, .regular ⟨.polynomial 10,[78, 106, 83, 103, 10, 102, 14],⟨areaIndex (3,5,7),true,(17689/125000)⟩⟩,
   .regular ⟨.polynomial 14,[114, 1, 10],⟨areaIndex (0,4,5),true,(2829/8000)⟩⟩, .regular ⟨.polynomial 17,[0],⟨areaIndex (0,2,5),true,(2829/8000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(2829/8000)⟩, ⟨areaIndex (0,4,5),true,(2829/8000)⟩, ⟨areaIndex (3,5,7),true,(17689/125000)⟩,
   ⟨areaIndex (0,5,8),true,(120873/1000000)⟩, ⟨areaIndex (2,4,7),true,(46879/500000)⟩, ⟨areaIndex (1,3,9),true,(97047/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(98167/1000000)⟩, ⟨areaIndex (1,2,3),true,(98167/1000000)⟩, ⟨areaIndex (1,2,5),true,(10909/100000)⟩,
   ⟨areaIndex (3,8,9),true,(309631/1000000)⟩, ⟨areaIndex (2,3,8),false,(340711/500000)⟩, ⟨areaIndex (0,1,4),true,(358383/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[73, 15, 103, 105, 7, 100, 99],⟨areaIndex (2,3,7),true,(167433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,5, false⟩,[74, 16, 104, 106, 9, 73],⟨areaIndex (2,5,7),false,(23249/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,3,9, true⟩,[19, 84, 103, 107, 7, 91, 11],⟨areaIndex (3,7,9),true,(125123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[56, 16, 96, 34, 9, 112, 76],⟨areaIndex (1,4,8),false,(633049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[14, 90, 96, 3, 101, 95, 16],⟨areaIndex (4,5,7),true,(186511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[77, 0, 99, 9, 132, 16, 130],⟨areaIndex (0,1,7),true,(176987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 87, 98, 99, 105, 8],⟨areaIndex (3,5,8),true,(133687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[5, 88, 99, 100, 104, 2],⟨areaIndex (4,5,8),true,(140887/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 125, 113],⟨areaIndex (0,1,4),true,(362987/1000000)⟩⟩, .regular ⟨.polynomial 29,[62, 102, 2],⟨areaIndex (2,3,8),false,(680313/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 102, 96],⟨areaIndex (2,3,8),true,(353433/1000000)⟩⟩, .regular ⟨.polynomial 22,[97, 8, 91],⟨areaIndex (3,8,9),true,(311123/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(311123/1000000)⟩, ⟨areaIndex (2,3,8),true,(353433/1000000)⟩, ⟨areaIndex (2,3,8),false,(680313/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(362987/1000000)⟩, ⟨areaIndex (4,5,8),true,(140887/1000000)⟩, ⟨areaIndex (3,5,8),true,(133687/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(176987/1000000)⟩, ⟨areaIndex (4,5,7),true,(186511/1000000)⟩, ⟨areaIndex (1,4,8),false,(633049/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(125123/1000000)⟩, ⟨areaIndex (2,5,7),false,(23249/40000)⟩, ⟨areaIndex (2,3,7),true,(167433/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 23,[139, 109, 12, 18, 89],⟨areaIndex (1,2,5),true,(112589/1000000)⟩⟩, .regular ⟨.polynomial 30,[0, 111, 123, 112, 35],⟨areaIndex (1,2,3),true,(19719/200000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 109, 124, 111, 36],⟨areaIndex (1,2,4),true,(19719/200000)⟩⟩, .regular ⟨.polynomial 32,[1, 42, 123, 113, 68],⟨areaIndex (1,3,9),true,(2429/25000)⟩⟩,
   .regular ⟨.polynomial 27,[16, 9, 137, 109, 69],⟨areaIndex (0,5,8),true,(61641/500000)⟩⟩, .regular ⟨.polynomial 10,[98, 126, 103, 123, 10, 122, 13],⟨areaIndex (3,5,7),true,(2234/15625)⟩⟩,
   .regular ⟨.polynomial 34,[4, 13, 117, 123, 5, 108, 92],⟨areaIndex (2,4,7),true,(94329/1000000)⟩⟩, .regular ⟨.polynomial 14,[135, 2, 11],⟨areaIndex (0,4,5),true,(357169/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[0],⟨areaIndex (0,2,5),true,(357169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[94, 16, 124, 126, 7, 121, 120],⟨areaIndex (2,3,7),true,(167681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,5, false⟩,[95, 17, 125, 127, 9, 94],⟨areaIndex (2,5,7),false,(578247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,3,9, true⟩,[19, 105, 124, 128, 7, 112, 11],⟨areaIndex (3,7,9),true,(25131/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(25131/200000)⟩, ⟨areaIndex (2,5,7),false,(578247/1000000)⟩, ⟨areaIndex (2,3,7),true,(167681/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(357169/1000000)⟩, ⟨areaIndex (0,4,5),true,(357169/1000000)⟩, ⟨areaIndex (2,4,7),true,(94329/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(2234/15625)⟩, ⟨areaIndex (0,5,8),true,(61641/500000)⟩, ⟨areaIndex (1,3,9),true,(2429/25000)⟩,
   ⟨areaIndex (1,2,4),true,(19719/200000)⟩, ⟨areaIndex (1,2,3),true,(19719/200000)⟩, ⟨areaIndex (1,2,5),true,(112589/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[77, 17, 117, 13, 9, 133, 97],⟨areaIndex (1,4,8),false,(157947/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[15, 111, 117, 3, 122, 116, 17],⟨areaIndex (4,5,7),true,(2337/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[98, 0, 120, 7, 153, 17, 151],⟨areaIndex (0,1,7),true,(35689/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 108, 119, 120, 126, 9],⟨areaIndex (3,5,8),true,(134611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[5, 109, 120, 121, 125, 2],⟨areaIndex (4,5,8),true,(28337/200000)⟩⟩, .regular ⟨.polynomial 20,[2, 146, 134],⟨areaIndex (0,1,4),true,(72889/200000)⟩⟩,
   .regular ⟨.polynomial 29,[83, 123, 2],⟨areaIndex (2,3,8),false,(679389/1000000)⟩⟩, .regular ⟨.polynomial 21,[9, 123, 117],⟨areaIndex (2,3,8),true,(353681/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[118, 8, 112],⟨areaIndex (3,8,9),true,(62331/200000)⟩⟩, .regular ⟨.polynomial 23,[160, 130, 12, 18, 110],⟨areaIndex (1,2,5),true,(113157/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[0, 132, 144, 133, 56],⟨areaIndex (1,2,3),true,(12333/125000)⟩⟩, .regular ⟨.polynomial 31,[1, 130, 145, 132, 57],⟨areaIndex (1,2,4),true,(12333/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(12333/125000)⟩, ⟨areaIndex (1,2,3),true,(12333/125000)⟩, ⟨areaIndex (1,2,5),true,(113157/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(62331/200000)⟩, ⟨areaIndex (2,3,8),true,(353681/1000000)⟩, ⟨areaIndex (2,3,8),false,(679389/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(72889/200000)⟩, ⟨areaIndex (4,5,8),true,(28337/200000)⟩, ⟨areaIndex (3,5,8),true,(134611/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(35689/200000)⟩, ⟨areaIndex (4,5,7),true,(2337/12500)⟩, ⟨areaIndex (1,4,8),false,(157947/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 32,[1, 63, 144, 134, 89],⟨areaIndex (1,3,9),true,(48589/500000)⟩⟩, .regular ⟨.polynomial 27,[16, 9, 158, 130, 90],⟨areaIndex (0,5,8),true,(15521/125000)⟩⟩,
   .regular ⟨.polynomial 10,[119, 147, 124, 144, 10, 143, 13],⟨areaIndex (3,5,7),true,(71699/500000)⟩⟩, .regular ⟨.polynomial 34,[4, 13, 138, 144, 5, 129, 113],⟨areaIndex (2,4,7),true,(2361/25000)⟩⟩,
   .regular ⟨.polynomial 14,[156, 2, 11],⟨areaIndex (0,4,5),true,(358853/1000000)⟩⟩, .regular ⟨.polynomial 17,[0],⟨areaIndex (0,2,5),true,(358853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[115, 16, 145, 147, 7, 142, 141],⟨areaIndex (2,3,7),true,(4193/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,5, false⟩,[116, 17, 146, 148, 9, 115],⟨areaIndex (2,5,7),false,(28881/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,3,9, true⟩,[19, 126, 145, 149, 7, 133, 11],⟨areaIndex (3,7,9),true,(125801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[98, 17, 138, 13, 9, 154, 118],⟨areaIndex (1,4,8),false,(630779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[15, 132, 138, 3, 143, 137, 17],⟨areaIndex (4,5,7),true,(23411/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[119, 0, 141, 7, 174, 17, 172],⟨areaIndex (0,1,7),true,(89453/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(89453/500000)⟩, ⟨areaIndex (4,5,7),true,(23411/125000)⟩, ⟨areaIndex (1,4,8),false,(630779/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(125801/1000000)⟩, ⟨areaIndex (2,5,7),false,(28881/50000)⟩, ⟨areaIndex (2,3,7),true,(4193/25000)⟩,
   ⟨areaIndex (0,2,5),true,(358853/1000000)⟩, ⟨areaIndex (0,4,5),true,(358853/1000000)⟩, ⟨areaIndex (2,4,7),true,(2361/25000)⟩,
   ⟨areaIndex (3,5,7),true,(71699/500000)⟩, ⟨areaIndex (0,5,8),true,(15521/125000)⟩, ⟨areaIndex (1,3,9),true,(48589/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 129, 140, 141, 147, 9],⟨areaIndex (3,5,8),true,(5393/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[5, 130, 141, 142, 146, 2],⟨areaIndex (4,5,8),true,(35473/250000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 167, 155],⟨areaIndex (0,1,4),true,(182453/500000)⟩⟩, .regular ⟨.polynomial 29,[104, 144, 2],⟨areaIndex (2,3,8),false,(27167/40000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 144, 138],⟨areaIndex (2,3,8),true,(8843/25000)⟩⟩, .regular ⟨.polynomial 22,[139, 8, 133],⟨areaIndex (3,8,9),true,(311801/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[181, 151, 12, 18, 131],⟨areaIndex (1,2,5),true,(113373/1000000)⟩⟩, .regular ⟨.polynomial 30,[0, 153, 165, 154, 77],⟨areaIndex (1,2,3),true,(98691/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 151, 166, 153, 78],⟨areaIndex (1,2,4),true,(98691/1000000)⟩⟩, .regular ⟨.polynomial 32,[1, 84, 165, 155, 110],⟨areaIndex (1,3,9),true,(19437/200000)⟩⟩,
   .regular ⟨.polynomial 27,[16, 9, 179, 151, 111],⟨areaIndex (0,5,8),true,(124503/1000000)⟩⟩, .regular ⟨.polynomial 10,[140, 168, 145, 165, 10, 164, 13],⟨areaIndex (3,5,7),true,(143659/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(143659/1000000)⟩, ⟨areaIndex (0,5,8),true,(124503/1000000)⟩, ⟨areaIndex (1,3,9),true,(19437/200000)⟩,
   ⟨areaIndex (1,2,4),true,(98691/1000000)⟩, ⟨areaIndex (1,2,3),true,(98691/1000000)⟩, ⟨areaIndex (1,2,5),true,(113373/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(311801/1000000)⟩, ⟨areaIndex (2,3,8),true,(8843/25000)⟩, ⟨areaIndex (2,3,8),false,(27167/40000)⟩,
   ⟨areaIndex (0,1,4),true,(182453/500000)⟩, ⟨areaIndex (4,5,8),true,(35473/250000)⟩, ⟨areaIndex (3,5,8),true,(5393/40000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 34,[4, 13, 159, 165, 5, 150, 134],⟨areaIndex (2,4,7),true,(47249/500000)⟩⟩, .regular ⟨.polynomial 14,[177, 2, 11],⟨areaIndex (0,4,5),true,(71879/200000)⟩⟩,
   .regular ⟨.polynomial 17,[0],⟨areaIndex (0,2,5),true,(71879/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[136, 16, 166, 168, 7, 163, 162],⟨areaIndex (2,3,7),true,(20967/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,5, false⟩,[137, 17, 167, 169, 9, 136],⟨areaIndex (2,5,7),false,(144301/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,3,9, true⟩,[19, 147, 166, 170, 7, 154, 11],⟨areaIndex (3,7,9),true,(31469/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[119, 17, 159, 13, 9, 175, 139],⟨areaIndex (1,4,8),false,(39409/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[15, 153, 159, 3, 164, 158, 17],⟨areaIndex (4,5,7),true,(18737/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[140, 0, 162, 7, 195, 17, 193],⟨areaIndex (0,1,7),true,(44763/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 150, 161, 162, 168, 9],⟨areaIndex (3,5,8),true,(33741/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[5, 151, 162, 163, 167, 2],⟨areaIndex (4,5,8),true,(142007/1000000)⟩⟩, .regular ⟨.polynomial 20,[2, 188, 176],⟨areaIndex (0,1,4),true,(91263/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(91263/250000)⟩, ⟨areaIndex (4,5,8),true,(142007/1000000)⟩, ⟨areaIndex (3,5,8),true,(33741/250000)⟩,
   ⟨areaIndex (0,1,7),true,(44763/250000)⟩, ⟨areaIndex (4,5,7),true,(18737/100000)⟩, ⟨areaIndex (1,4,8),false,(39409/62500)⟩,
   ⟨areaIndex (3,7,9),true,(31469/250000)⟩, ⟨areaIndex (2,5,7),false,(144301/250000)⟩, ⟨areaIndex (2,3,7),true,(20967/125000)⟩,
   ⟨areaIndex (0,2,5),true,(71879/200000)⟩, ⟨areaIndex (0,4,5),true,(71879/200000)⟩, ⟨areaIndex (2,4,7),true,(47249/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 29,[125, 165, 2],⟨areaIndex (2,3,8),false,(169759/250000)⟩⟩, .regular ⟨.polynomial 21,[9, 165, 159],⟨areaIndex (2,3,8),true,(44217/125000)⟩⟩,
   .regular ⟨.polynomial 22,[160, 8, 154],⟨areaIndex (3,8,9),true,(77969/250000)⟩⟩, .regular ⟨.polynomial 23,[202, 172, 12, 18, 152],⟨areaIndex (1,2,5),true,(22689/200000)⟩⟩,
   .regular ⟨.polynomial 30,[0, 174, 186, 175, 98],⟨areaIndex (1,2,3),true,(987/10000)⟩⟩, .regular ⟨.polynomial 31,[1, 172, 187, 174, 99],⟨areaIndex (1,2,4),true,(987/10000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 105, 186, 176, 131],⟨areaIndex (1,3,9),true,(24297/250000)⟩⟩, .regular ⟨.polynomial 27,[16, 9, 200, 172, 132],⟨areaIndex (0,5,8),true,(62319/500000)⟩⟩,
   .regular ⟨.polynomial 10,[161, 189, 166, 186, 10, 185, 13],⟨areaIndex (3,5,7),true,(143733/1000000)⟩⟩, .regular ⟨.polynomial 34,[4, 13, 180, 186, 5, 171, 155],⟨areaIndex (2,4,7),true,(47257/500000)⟩⟩,
   .regular ⟨.polynomial 14,[198, 2, 11],⟨areaIndex (0,4,5),true,(71929/200000)⟩⟩, .regular ⟨.polynomial 17,[0],⟨areaIndex (0,2,5),true,(71929/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(71929/200000)⟩, ⟨areaIndex (0,4,5),true,(71929/200000)⟩, ⟨areaIndex (2,4,7),true,(47257/500000)⟩,
   ⟨areaIndex (3,5,7),true,(143733/1000000)⟩, ⟨areaIndex (0,5,8),true,(62319/500000)⟩, ⟨areaIndex (1,3,9),true,(24297/250000)⟩,
   ⟨areaIndex (1,2,4),true,(987/10000)⟩, ⟨areaIndex (1,2,3),true,(987/10000)⟩, ⟨areaIndex (1,2,5),true,(22689/200000)⟩,
   ⟨areaIndex (3,8,9),true,(77969/250000)⟩, ⟨areaIndex (2,3,8),true,(44217/125000)⟩, ⟨areaIndex (2,3,8),false,(169759/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[157, 16, 187, 189, 7, 184, 183],⟨areaIndex (2,3,7),true,(167741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,5, false⟩,[158, 17, 188, 190, 9, 157],⟨areaIndex (2,5,7),false,(72137/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,3,9, true⟩,[19, 168, 187, 191, 7, 175, 11],⟨areaIndex (3,7,9),true,(1259/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[140, 17, 180, 13, 9, 196, 160],⟨areaIndex (1,4,8),false,(78799/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[15, 174, 180, 3, 185, 179, 17],⟨areaIndex (4,5,7),true,(93709/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[161, 0, 183, 7, 216, 17, 214],⟨areaIndex (0,1,7),true,(89549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 171, 182, 183, 189, 9],⟨areaIndex (3,5,8),true,(67501/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[5, 172, 183, 184, 188, 2],⟨areaIndex (4,5,8),true,(71021/500000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 209, 197],⟨areaIndex (0,1,4),true,(182549/500000)⟩⟩, .regular ⟨.polynomial 29,[146, 186, 2],⟨areaIndex (2,3,8),false,(339499/500000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 186, 180],⟨areaIndex (2,3,8),true,(353741/1000000)⟩⟩, .regular ⟨.polynomial 22,[181, 8, 175],⟨areaIndex (3,8,9),true,(3119/10000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(3119/10000)⟩, ⟨areaIndex (2,3,8),true,(353741/1000000)⟩, ⟨areaIndex (2,3,8),false,(339499/500000)⟩,
   ⟨areaIndex (0,1,4),true,(182549/500000)⟩, ⟨areaIndex (4,5,8),true,(71021/500000)⟩, ⟨areaIndex (3,5,8),true,(67501/500000)⟩,
   ⟨areaIndex (0,1,7),true,(89549/500000)⟩, ⟨areaIndex (4,5,7),true,(93709/500000)⟩, ⟨areaIndex (1,4,8),false,(78799/125000)⟩,
   ⟨areaIndex (3,7,9),true,(1259/10000)⟩, ⟨areaIndex (2,5,7),false,(72137/125000)⟩, ⟨areaIndex (2,3,7),true,(167741/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 23,[223, 193, 12, 18, 173],⟨areaIndex (1,2,5),true,(113477/1000000)⟩⟩, .regular ⟨.polynomial 30,[0, 195, 207, 196, 119],⟨areaIndex (1,2,3),true,(98703/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 193, 208, 195, 120],⟨areaIndex (1,2,4),true,(98703/1000000)⟩⟩, .regular ⟨.polynomial 27,[15, 8, 220, 192, 152],⟨areaIndex (0,5,8),true,(124691/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[181, 209, 186, 206, 9, 205, 12],⟨areaIndex (3,5,7),true,(143773/1000000)⟩⟩, .regular ⟨.polynomial 34,[3, 12, 200, 206, 4, 191, 175],⟨areaIndex (2,4,7),true,(94523/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[218, 2, 10],⟨areaIndex (0,4,5),true,(359733/1000000)⟩⟩, .regular ⟨.polynomial 17,[0],⟨areaIndex (0,2,5),true,(359733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[177, 15, 207, 209, 6, 204, 203],⟨areaIndex (2,3,7),true,(167743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,5, false⟩,[178, 16, 208, 210, 8, 177],⟨areaIndex (2,5,7),false,(115407/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,3,9, true⟩,[18, 188, 207, 211, 27, 195, 10],⟨areaIndex (3,7,9),true,(125911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[160, 16, 200, 12, 3, 228],⟨areaIndex (0,5,8),true,(3897/31250)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(3897/31250)⟩, ⟨areaIndex (3,7,9),true,(125911/1000000)⟩, ⟨areaIndex (2,5,7),false,(115407/200000)⟩,
   ⟨areaIndex (2,3,7),true,(167743/1000000)⟩, ⟨areaIndex (0,2,5),true,(359733/1000000)⟩, ⟨areaIndex (0,4,5),true,(359733/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(94523/1000000)⟩, ⟨areaIndex (3,5,7),true,(143773/1000000)⟩, ⟨areaIndex (0,5,8),true,(124691/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(98703/1000000)⟩, ⟨areaIndex (1,2,3),true,(98703/1000000)⟩, ⟨areaIndex (1,2,5),true,(113477/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[161, 17, 201, 13, 9, 217, 181],⟨areaIndex (1,4,8),false,(630351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[15, 195, 201, 4, 206, 200, 17],⟨areaIndex (4,5,7),true,(23429/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[182, 0, 204, 8, 237, 17, 235],⟨areaIndex (0,1,7),true,(179113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 192, 203, 204, 210, 10],⟨areaIndex (3,5,8),true,(67511/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[6, 193, 204, 205, 209, 2],⟨areaIndex (4,5,8),true,(142059/1000000)⟩⟩, .regular ⟨.polynomial 20,[2, 230, 218],⟨areaIndex (0,1,4),true,(365113/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 228, 195],⟨areaIndex (0,5,7),true,(19419/62500)⟩⟩, .regular ⟨.polynomial 29,[168, 208, 3],⟨areaIndex (2,3,8),false,(339489/500000)⟩⟩,
   .regular ⟨.polynomial 21,[11, 208, 202],⟨areaIndex (2,3,8),true,(353743/1000000)⟩⟩, .regular ⟨.polynomial 22,[203, 10, 197],⟨areaIndex (3,8,9),true,(311911/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[245, 215, 14, 19, 195],⟨areaIndex (1,2,5),true,(7093/62500)⟩⟩, .regular ⟨.polynomial 30,[0, 217, 229, 218, 141],⟨areaIndex (1,2,3),true,(19741/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(19741/200000)⟩, ⟨areaIndex (1,2,5),true,(7093/62500)⟩, ⟨areaIndex (3,8,9),true,(311911/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(353743/1000000)⟩, ⟨areaIndex (2,3,8),false,(339489/500000)⟩, ⟨areaIndex (0,5,7),true,(19419/62500)⟩,
   ⟨areaIndex (0,1,4),true,(365113/1000000)⟩, ⟨areaIndex (4,5,8),true,(142059/1000000)⟩, ⟨areaIndex (3,5,8),true,(67511/500000)⟩,
   ⟨areaIndex (0,1,7),true,(179113/1000000)⟩, ⟨areaIndex (4,5,7),true,(23429/125000)⟩, ⟨areaIndex (1,4,8),false,(630351/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 31,[1, 215, 230, 217, 142],⟨areaIndex (1,2,4),true,(19741/200000)⟩⟩, .regular ⟨.polynomial 32,[1, 148, 229, 219, 174],⟨areaIndex (1,3,9),true,(97189/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[18, 10, 243, 215, 175],⟨areaIndex (0,5,8),true,(15589/125000)⟩⟩, .regular ⟨.polynomial 36,[19, 228, 217, 9, 8, 2, 196],⟨areaIndex (0,2,7),true,(188287/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[205, 233, 210, 230, 12, 229, 15],⟨areaIndex (3,5,7),true,(28757/200000)⟩⟩, .regular ⟨.polynomial 34,[5, 15, 224, 230, 6, 215, 199],⟨areaIndex (2,4,7),true,(47263/500000)⟩⟩,
   .regular ⟨.polynomial 14,[242, 3, 13],⟨areaIndex (0,4,5),true,(359771/1000000)⟩⟩, .regular ⟨.polynomial 17,[0],⟨areaIndex (0,2,5),true,(359771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[201, 18, 231, 233, 8, 228, 227],⟨areaIndex (2,3,7),true,(2621/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,5, false⟩,[202, 19, 232, 234, 10, 201],⟨areaIndex (2,5,7),false,(577017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,3,9, true⟩,[21, 212, 231, 235, 8, 219, 12],⟨areaIndex (3,7,9),true,(25183/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[184, 19, 224, 14, 10, 240, 204],⟨areaIndex (1,4,8),false,(630329/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(630329/1000000)⟩, ⟨areaIndex (3,7,9),true,(25183/200000)⟩, ⟨areaIndex (2,5,7),false,(577017/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(2621/15625)⟩, ⟨areaIndex (0,2,5),true,(359771/1000000)⟩, ⟨areaIndex (0,4,5),true,(359771/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(47263/500000)⟩, ⟨areaIndex (3,5,7),true,(28757/200000)⟩, ⟨areaIndex (0,2,7),true,(188287/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(15589/125000)⟩, ⟨areaIndex (1,3,9),true,(97189/1000000)⟩, ⟨areaIndex (1,2,4),true,(19741/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[16, 218, 224, 3, 229, 223, 19],⟨areaIndex (4,5,7),true,(187439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[205, 0, 227, 7, 260, 19, 258],⟨areaIndex (0,1,7),true,(179117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 215, 226, 227, 233, 9],⟨areaIndex (3,5,8),true,(33757/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[5, 216, 227, 228, 232, 2],⟨areaIndex (4,5,8),true,(8879/62500)⟩⟩,
   .regular ⟨.polynomial 20,[2, 253, 241],⟨areaIndex (0,1,4),true,(365117/1000000)⟩⟩, .regular ⟨.polynomial 29,[190, 230, 2],⟨areaIndex (2,3,8),false,(169743/250000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 230, 224],⟨areaIndex (2,3,8),true,(22109/62500)⟩⟩, .regular ⟨.polynomial 22,[225, 8, 219],⟨areaIndex (3,8,9),true,(62383/200000)⟩⟩,
   .regular ⟨.polynomial 23,[267, 237, 12, 19, 217],⟨areaIndex (1,2,5),true,(113493/1000000)⟩⟩, .regular ⟨.polynomial 37,[13, 236, 264, 238, 218],⟨areaIndex (2,5,9),true,(22233/200000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 7, 263, 235, 195],⟨areaIndex (0,5,8),true,(1559/12500)⟩⟩, .regular ⟨.polynomial 38,[232, 19, 238, 263, 241, 260, 194],⟨areaIndex (0,7,9),true,(113753/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(113753/1000000)⟩, ⟨areaIndex (0,5,8),true,(1559/12500)⟩, ⟨areaIndex (2,5,9),true,(22233/200000)⟩,
   ⟨areaIndex (1,2,5),true,(113493/1000000)⟩, ⟨areaIndex (3,8,9),true,(62383/200000)⟩, ⟨areaIndex (2,3,8),true,(22109/62500)⟩,
   ⟨areaIndex (2,3,8),false,(169743/250000)⟩, ⟨areaIndex (0,1,4),true,(365117/1000000)⟩, ⟨areaIndex (4,5,8),true,(8879/62500)⟩,
   ⟨areaIndex (3,5,8),true,(33757/250000)⟩, ⟨areaIndex (0,1,7),true,(179117/1000000)⟩, ⟨areaIndex (4,5,7),true,(187439/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 10,[225, 253, 230, 250, 9, 249, 12],⟨areaIndex (3,5,7),true,(143791/1000000)⟩⟩, .regular ⟨.polynomial 39,[264, 3, 5, 17, 173, 238, 198],⟨areaIndex (0,8,9),true,(173781/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[26, 13, 245, 251, 5, 236, 220],⟨areaIndex (2,4,7),true,(94527/1000000)⟩⟩, .regular ⟨.polynomial 14,[263, 4, 11],⟨areaIndex (0,4,5),true,(44973/125000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 262, 229],⟨areaIndex (0,5,7),true,(971/3125)⟩⟩, .regular ⟨.polynomial 41,[221, 2, 243],⟨areaIndex (4,5,7),false,(10161/20000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (0,2,5),true,(44973/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,2, false⟩,[227, 6, 2, 271, 278, 31, 10],⟨areaIndex (1,2,7),true,(97179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,5, false⟩,[225, 19, 255, 257, 11, 224],⟨areaIndex (2,5,7),false,(36063/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[206, 18, 246, 14, 2, 274],⟨areaIndex (0,5,8),true,(62361/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[16, 240, 246, 25, 251, 245, 18],⟨areaIndex (4,5,7),true,(187441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[2, 236, 247, 248, 252, 0],⟨areaIndex (4,5,8),true,(142067/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(142067/1000000)⟩, ⟨areaIndex (4,5,7),true,(187441/1000000)⟩, ⟨areaIndex (0,5,8),true,(62361/500000)⟩,
   ⟨areaIndex (2,5,7),false,(36063/62500)⟩, ⟨areaIndex (1,2,7),true,(97179/1000000)⟩, ⟨areaIndex (0,2,5),true,(44973/125000)⟩,
   ⟨areaIndex (4,5,7),false,(10161/20000)⟩, ⟨areaIndex (0,5,7),true,(971/3125)⟩, ⟨areaIndex (0,4,5),true,(44973/125000)⟩,
   ⟨areaIndex (2,4,7),true,(94527/1000000)⟩, ⟨areaIndex (0,8,9),true,(173781/1000000)⟩, ⟨areaIndex (3,5,7),true,(143791/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(365117/1000000)⟩, ⟨areaIndex (0,2,5),true,(44973/125000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(44973/125000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(971/3125)⟩, ⟨areaIndex (0,5,8),true,(62361/500000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(113753/1000000)⟩, ⟨areaIndex (0,8,9),true,(173781/1000000)⟩, ⟨areaIndex (1,2,7),true,(97179/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(94527/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(62383/200000)⟩, ⟨areaIndex (4,5,7),true,(187441/1000000)⟩, ⟨areaIndex (4,5,7),false,(10161/20000)⟩,
   ⟨areaIndex (4,5,8),true,(142067/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state18.contains) = true := by decide +kernel
  intro e he
  exact hb19 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmpppStage0
