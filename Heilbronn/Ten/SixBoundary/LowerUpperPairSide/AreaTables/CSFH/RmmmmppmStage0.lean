module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmmmmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmppmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((206651/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(107659/125000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(42787/50000)), ((119863/1000000),(73427/125000)), ((21133/200000),(17303/25000)), ((12157/40000),(385741/500000)), ((71/100),(1)), ((119863/1000000),(600651/1000000))]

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
   Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,9),false,(230905851813/500000000000)⟩, ⟨areaIndex (2,3,5),false,(480781457/500000000)⟩, ⟨areaIndex (2,3,4),false,(865697549/1000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(175828636357/200000000000)⟩, ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(140197921/1250000000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (230905851813/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (480781457/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (865697549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (175828636357/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (140197921/1250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,8,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨8,0,2,3,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 3 2 5 7 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 9 2 3 4 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 5 7 0 2 3 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (0,2,3,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,2,4,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,8,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,3,4,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,4,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def terms16 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation19 : Relation := .fan (0,2,4) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (1,2,4) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (2,3,4) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (2,4,5) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (4,5,7) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (3,5,7) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 2 4 3 5 7 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (2,3,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (1,2,3) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (1,2,3,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 7 8 1 2 3 5

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (1,4,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33]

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
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 50, 27],⟨areaIndex (0,3,7),false,(352323/500000)⟩⟩, .regular ⟨.polynomial 1,[9, 46, 27],⟨areaIndex (0,2,8),false,(259323/500000)⟩⟩,
   .regular ⟨.polynomial 1,[10, 51, 47],⟨areaIndex (2,3,8),false,(352323/500000)⟩⟩, .regular ⟨.polynomial 2,[4, 30, 24],⟨areaIndex (3,5,7),false,(775563/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[56, 41, 52, 49, 9],⟨areaIndex (0,2,8),true,(114959/1000000)⟩⟩, .regular ⟨.polynomial 4,[57, 25, 0, 32, 2],⟨areaIndex (0,2,7),true,(106767/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[34, 29, 33, 30, 8],⟨areaIndex (2,5,7),true,(104527/1000000)⟩⟩, .regular ⟨.polynomial 6,[53, 33, 52, 35, 15],⟨areaIndex (3,5,8),true,(101599/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[53, 26, 45, 34, 6],⟨areaIndex (3,8,9),true,(12507/125000)⟩⟩, .regular ⟨.polynomial 8,[2, 54, 19, 61, 29, 55, 8],⟨areaIndex (2,5,8),true,(3677/31250)⟩⟩,
   .regular ⟨.polynomial 9,[39, 48, 33, 54, 37, 51, 16],⟨areaIndex (3,4,7),true,(56081/500000)⟩⟩, .regular ⟨.polynomial 10,[63, 21, 37, 51, 56, 4, 7],⟨areaIndex (0,2,8),true,(129209/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(129209/1000000)⟩, ⟨areaIndex (3,4,7),true,(56081/500000)⟩, ⟨areaIndex (2,5,8),true,(3677/31250)⟩,
   ⟨areaIndex (3,8,9),true,(12507/125000)⟩, ⟨areaIndex (3,5,8),true,(101599/1000000)⟩, ⟨areaIndex (2,5,7),true,(104527/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(106767/1000000)⟩, ⟨areaIndex (0,2,8),true,(114959/1000000)⟩, ⟨areaIndex (3,5,7),false,(775563/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(352323/500000)⟩, ⟨areaIndex (0,2,8),false,(259323/500000)⟩, ⟨areaIndex (0,3,7),false,(352323/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[20, 6, 39],⟨areaIndex (0,3,7),false,(690879/1000000)⟩⟩, .regular ⟨.polynomial 12,[1, 55, 35],⟨areaIndex (0,2,4),true,(315209/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[59, 51, 5],⟨areaIndex (0,3,9),true,(35757/125000)⟩⟩, .regular ⟨.polynomial 14,[42, 38, 4],⟨areaIndex (2,3,4),true,(149081/500000)⟩⟩,
   .regular ⟨.polynomial 15,[38, 6, 28],⟨areaIndex (2,4,5),true,(18979/62500)⟩⟩, .regular ⟨.polynomial 16,[53],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 17,[35],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 17,[47],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 18,[4],⟨areaIndex (2,4,5),false,(350919/500000)⟩⟩, .regular ⟨.polynomial 18,[4],⟨areaIndex (2,3,4),false,(43521/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[29, 44, 64, 10, 7, 47, 37],⟨areaIndex (3,8,9),true,(56711/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[29, 42, 61, 17, 70, 7, 38],⟨areaIndex (3,4,7),true,(6153/50000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(6153/50000)⟩, ⟨areaIndex (3,8,9),true,(56711/500000)⟩, ⟨areaIndex (2,3,4),false,(43521/62500)⟩,
   ⟨areaIndex (2,4,5),false,(350919/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(18979/62500)⟩, ⟨areaIndex (2,3,4),true,(149081/500000)⟩,
   ⟨areaIndex (0,3,9),true,(35757/125000)⟩, ⟨areaIndex (0,2,4),true,(315209/1000000)⟩, ⟨areaIndex (0,3,7),false,(690879/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[11, 38, 63, 69, 67, 41, 37],⟨areaIndex (4,5,8),true,(118037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[30, 2, 62, 70, 31, 25],⟨areaIndex (2,8,9),false,(146143/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 2, 49, 53, 78, 12],⟨areaIndex (0,2,7),true,(67393/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[5, 3, 50, 54, 35, 74],⟨areaIndex (0,3,7),false,(159441/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 4, 51, 55, 56, 11],⟨areaIndex (2,5,7),true,(33311/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 5, 52, 56, 10, 46],⟨areaIndex (3,5,7),false,(652309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 6, 53, 57, 9, 10],⟨areaIndex (4,5,7),false,(555237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[5, 40, 50, 51, 15, 47, 46],⟨areaIndex (3,4,7),true,(125639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 42, 46, 24, 84, 83, 5],⟨areaIndex (0,2,8),true,(185193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 43, 47, 25, 61, 4],⟨areaIndex (2,5,8),true,(119697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 44, 45, 9, 69, 16, 68],⟨areaIndex (1,2,8),true,(38827/250000)⟩⟩, .regular ⟨.polynomial 19,[2, 77, 57],⟨areaIndex (0,2,4),true,(371193/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(371193/1000000)⟩, ⟨areaIndex (1,2,8),true,(38827/250000)⟩, ⟨areaIndex (2,5,8),true,(119697/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(185193/1000000)⟩, ⟨areaIndex (3,4,7),true,(125639/1000000)⟩, ⟨areaIndex (4,5,7),false,(555237/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(652309/1000000)⟩, ⟨areaIndex (2,5,7),true,(33311/250000)⟩, ⟨areaIndex (0,3,7),false,(159441/250000)⟩,
   ⟨areaIndex (0,2,7),true,(67393/500000)⟩, ⟨areaIndex (2,8,9),false,(146143/250000)⟩, ⟨areaIndex (4,5,8),true,(118037/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 20,[1, 66, 58],⟨areaIndex (1,2,4),true,(85327/250000)⟩⟩, .regular ⟨.polynomial 21,[64, 60, 5],⟨areaIndex (2,3,4),true,(311639/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[60, 4, 13],⟨areaIndex (2,4,5),true,(165367/500000)⟩⟩, .regular ⟨.polynomial 23,[14, 50, 49],⟨areaIndex (4,5,7),true,(304037/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[68, 63, 67, 1, 18],⟨areaIndex (2,5,7),true,(136859/1000000)⟩⟩, .regular ⟨.polynomial 24,[92, 58, 84, 69, 20],⟨areaIndex (0,3,5),true,(26071/250000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 87, 52, 94, 62, 0, 14],⟨areaIndex (2,5,8),true,(34091/250000)⟩⟩, .regular ⟨.polynomial 15,[65, 0, 18],⟨areaIndex (2,4,5),true,(347401/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[6],⟨areaIndex (2,4,5),false,(688361/1000000)⟩⟩, .regular ⟨.polynomial 18,[1],⟨areaIndex (2,3,4),false,(652599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[54, 72, 91, 13, 52, 46],⟨areaIndex (2,8,9),false,(114651/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[55, 73, 92, 14, 5, 75],⟨areaIndex (3,5,8),true,(52567/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(52567/500000)⟩, ⟨areaIndex (2,8,9),false,(114651/200000)⟩, ⟨areaIndex (2,3,4),false,(652599/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(688361/1000000)⟩, ⟨areaIndex (2,4,5),true,(347401/1000000)⟩, ⟨areaIndex (2,5,8),true,(34091/250000)⟩,
   ⟨areaIndex (0,3,5),true,(26071/250000)⟩, ⟨areaIndex (2,5,7),true,(136859/1000000)⟩, ⟨areaIndex (4,5,7),true,(304037/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(165367/500000)⟩, ⟨areaIndex (2,3,4),true,(311639/1000000)⟩, ⟨areaIndex (1,2,4),true,(85327/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[20, 62, 87, 93, 91, 65, 8],⟨areaIndex (4,5,8),true,(123773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[3, 17, 72, 76, 101, 13],⟨areaIndex (0,2,7),true,(151797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[4, 18, 73, 77, 58, 97],⟨areaIndex (0,3,7),false,(38801/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[5, 19, 74, 78, 32, 68],⟨areaIndex (3,5,7),false,(635239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[6, 20, 75, 79, 7, 32],⟨areaIndex (4,5,7),false,(16743/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[6, 62, 72, 73, 15, 69, 68],⟨areaIndex (3,4,7),true,(12847/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 64, 68, 6, 106, 105, 4],⟨areaIndex (0,2,8),true,(95359/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 65, 66, 6, 18, 37, 89],⟨areaIndex (1,2,8),true,(168387/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 98, 78],⟨areaIndex (0,2,4),true,(188359/500000)⟩⟩, .regular ⟨.polynomial 20,[1, 87, 79],⟨areaIndex (1,2,4),true,(354387/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[85, 81, 4],⟨areaIndex (2,3,4),true,(31447/100000)⟩⟩, .regular ⟨.polynomial 22,[81, 16, 10],⟨areaIndex (2,4,5),true,(353137/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(353137/1000000)⟩, ⟨areaIndex (2,3,4),true,(31447/100000)⟩, ⟨areaIndex (1,2,4),true,(354387/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(188359/500000)⟩, ⟨areaIndex (1,2,8),true,(168387/1000000)⟩, ⟨areaIndex (0,2,8),true,(95359/500000)⟩,
   ⟨areaIndex (3,4,7),true,(12847/100000)⟩, ⟨areaIndex (4,5,7),false,(16743/31250)⟩, ⟨areaIndex (3,5,7),false,(635239/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(38801/62500)⟩, ⟨areaIndex (0,2,7),true,(151797/1000000)⟩, ⟨areaIndex (4,5,8),true,(123773/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 25,[12, 74, 70],⟨areaIndex (3,5,7),true,(145567/500000)⟩⟩, .regular ⟨.polynomial 23,[12, 72, 71],⟨areaIndex (4,5,7),true,(309773/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[90, 85, 89, 2, 16],⟨areaIndex (2,5,7),true,(18653/125000)⟩⟩, .regular ⟨.polynomial 26,[116, 91, 21, 45, 66],⟨areaIndex (0,2,5),true,(47283/500000)⟩⟩,
   .regular ⟨.polynomial 24,[0, 81, 107, 92, 19],⟨areaIndex (0,3,5),true,(53269/500000)⟩⟩, .regular ⟨.polynomial 8,[2, 110, 75, 117, 85, 0, 14],⟨areaIndex (2,5,8),true,(142277/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 88, 76, 7, 18, 89, 21],⟨areaIndex (3,7,8),true,(96023/1000000)⟩⟩, .regular ⟨.polynomial 28,[94, 87, 0],⟨areaIndex (2,3,8),true,(282023/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[90, 2, 19],⟨areaIndex (2,4,5),true,(7181/20000)⟩⟩, .regular ⟨.polynomial 18,[10],⟨areaIndex (2,4,5),false,(68553/100000)⟩⟩,
   .regular ⟨.polynomial 18,[1],⟨areaIndex (2,3,4),false,(12819/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[79, 3, 116, 16, 77, 71],⟨areaIndex (2,8,9),false,(285907/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(285907/500000)⟩, ⟨areaIndex (2,3,4),false,(12819/20000)⟩, ⟨areaIndex (2,4,5),false,(68553/100000)⟩,
   ⟨areaIndex (2,4,5),true,(7181/20000)⟩, ⟨areaIndex (2,3,8),true,(282023/1000000)⟩, ⟨areaIndex (3,7,8),true,(96023/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(142277/1000000)⟩, ⟨areaIndex (0,3,5),true,(53269/500000)⟩, ⟨areaIndex (0,2,5),true,(47283/500000)⟩,
   ⟨areaIndex (2,5,7),true,(18653/125000)⟩, ⟨areaIndex (4,5,7),true,(309773/1000000)⟩, ⟨areaIndex (3,5,7),true,(145567/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[80, 4, 117, 17, 7, 100],⟨areaIndex (3,5,8),true,(106201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[22, 6, 112, 118, 116, 90, 11],⟨areaIndex (4,5,8),true,(125473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[3, 20, 97, 101, 126, 17],⟨areaIndex (0,2,7),true,(77679/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[4, 21, 98, 102, 83, 122],⟨areaIndex (0,3,7),false,(76989/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[5, 22, 99, 103, 57, 93],⟨areaIndex (3,5,7),false,(6303/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[6, 23, 100, 104, 7, 57],⟨areaIndex (4,5,7),false,(530993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[6, 87, 97, 98, 19, 94, 93],⟨areaIndex (3,4,7),true,(129019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 89, 12, 6, 131, 15, 4],⟨areaIndex (0,2,8),true,(96627/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 90, 91, 6, 22, 62, 114],⟨areaIndex (1,2,8),true,(42839/250000)⟩⟩, .regular ⟨.polynomial 19,[1, 123, 103],⟨areaIndex (0,2,4),true,(189627/500000)⟩⟩,
   .regular ⟨.polynomial 20,[1, 112, 104],⟨areaIndex (1,2,4),true,(89339/250000)⟩⟩, .regular ⟨.polynomial 21,[110, 106, 4],⟨areaIndex (2,3,4),true,(315019/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(315019/1000000)⟩, ⟨areaIndex (1,2,4),true,(89339/250000)⟩, ⟨areaIndex (0,2,4),true,(189627/500000)⟩,
   ⟨areaIndex (1,2,8),true,(42839/250000)⟩, ⟨areaIndex (0,2,8),true,(96627/500000)⟩, ⟨areaIndex (3,4,7),true,(129019/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(530993/1000000)⟩, ⟨areaIndex (3,5,7),false,(6303/10000)⟩, ⟨areaIndex (0,3,7),false,(76989/125000)⟩,
   ⟨areaIndex (0,2,7),true,(77679/500000)⟩, ⟨areaIndex (4,5,8),true,(125473/1000000)⟩, ⟨areaIndex (3,5,8),true,(106201/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 22,[106, 18, 10],⟨areaIndex (2,4,5),true,(1443/4000)⟩⟩, .regular ⟨.polynomial 25,[12, 18, 95],⟨areaIndex (3,5,7),true,(36903/125000)⟩⟩,
   .regular ⟨.polynomial 23,[12, 97, 96],⟨areaIndex (4,5,7),true,(311473/1000000)⟩⟩, .regular ⟨.polynomial 5,[115, 110, 114, 2, 16],⟨areaIndex (2,5,7),true,(153041/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[141, 116, 23, 70, 91],⟨areaIndex (0,2,5),true,(95201/1000000)⟩⟩, .regular ⟨.polynomial 24,[0, 106, 132, 117, 19],⟨areaIndex (0,3,5),true,(13383/125000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 135, 100, 142, 110, 0, 14],⟨areaIndex (2,5,8),true,(28813/200000)⟩⟩, .regular ⟨.polynomial 27,[5, 113, 101, 7, 18, 114, 21],⟨areaIndex (3,7,8),true,(97193/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[119, 112, 0],⟨areaIndex (2,3,8),true,(283193/1000000)⟩⟩, .regular ⟨.polynomial 15,[115, 2, 19],⟨areaIndex (2,4,5),true,(181269/500000)⟩⟩,
   .regular ⟨.polynomial 18,[10],⟨areaIndex (2,4,5),false,(684981/1000000)⟩⟩, .regular ⟨.polynomial 18,[1],⟨areaIndex (2,3,4),false,(318731/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(318731/500000)⟩, ⟨areaIndex (2,4,5),false,(684981/1000000)⟩, ⟨areaIndex (2,4,5),true,(181269/500000)⟩,
   ⟨areaIndex (2,3,8),true,(283193/1000000)⟩, ⟨areaIndex (3,7,8),true,(97193/1000000)⟩, ⟨areaIndex (2,5,8),true,(28813/200000)⟩,
   ⟨areaIndex (0,3,5),true,(13383/125000)⟩, ⟨areaIndex (0,2,5),true,(95201/1000000)⟩, ⟨areaIndex (2,5,7),true,(153041/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(311473/1000000)⟩, ⟨areaIndex (3,5,7),true,(36903/125000)⟩, ⟨areaIndex (2,4,5),true,(1443/4000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[104, 3, 141, 16, 102, 96],⟨areaIndex (2,8,9),false,(571153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[105, 4, 142, 17, 7, 125],⟨areaIndex (3,5,8),true,(26627/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[22, 6, 137, 143, 141, 115, 11],⟨areaIndex (4,5,8),true,(31497/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[3, 20, 122, 126, 151, 17],⟨areaIndex (0,2,7),true,(78289/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[4, 21, 123, 127, 108, 147],⟨areaIndex (0,3,7),false,(614409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[5, 22, 124, 128, 82, 118],⟨areaIndex (3,5,7),false,(314393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[6, 23, 125, 129, 7, 82],⟨areaIndex (4,5,7),false,(529759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[6, 112, 122, 123, 19, 119, 118],⟨areaIndex (3,4,7),true,(129151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 114, 12, 6, 156, 15, 4],⟨areaIndex (0,2,8),true,(97081/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 115, 116, 6, 22, 87, 139],⟨areaIndex (1,2,8),true,(8603/50000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 148, 128],⟨areaIndex (0,2,4),true,(190081/500000)⟩⟩, .regular ⟨.polynomial 20,[1, 137, 129],⟨areaIndex (1,2,4),true,(17903/50000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(17903/50000)⟩, ⟨areaIndex (0,2,4),true,(190081/500000)⟩, ⟨areaIndex (1,2,8),true,(8603/50000)⟩,
   ⟨areaIndex (0,2,8),true,(97081/500000)⟩, ⟨areaIndex (3,4,7),true,(129151/1000000)⟩, ⟨areaIndex (4,5,7),false,(529759/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(314393/500000)⟩, ⟨areaIndex (0,3,7),false,(614409/1000000)⟩, ⟨areaIndex (0,2,7),true,(78289/500000)⟩,
   ⟨areaIndex (4,5,8),true,(31497/250000)⟩, ⟨areaIndex (3,5,8),true,(26627/250000)⟩, ⟨areaIndex (2,8,9),false,(571153/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 21,[135, 131, 4],⟨areaIndex (2,3,4),true,(315151/1000000)⟩⟩, .regular ⟨.polynomial 22,[131, 18, 10],⟨areaIndex (2,4,5),true,(363053/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 18, 120],⟨areaIndex (3,5,7),true,(296701/1000000)⟩⟩, .regular ⟨.polynomial 23,[12, 122, 121],⟨areaIndex (4,5,7),true,(77997/250000)⟩⟩,
   .regular ⟨.polynomial 5,[140, 135, 139, 2, 16],⟨areaIndex (2,5,7),true,(77107/500000)⟩⟩, .regular ⟨.polynomial 26,[166, 141, 23, 95, 116],⟨areaIndex (0,2,5),true,(1907/20000)⟩⟩,
   .regular ⟨.polynomial 24,[0, 131, 157, 142, 19],⟨areaIndex (0,3,5),true,(10717/100000)⟩⟩, .regular ⟨.polynomial 8,[2, 160, 125, 167, 135, 0, 14],⟨areaIndex (2,5,8),true,(144611/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 138, 126, 7, 18, 139, 21],⟨areaIndex (3,7,8),true,(97531/1000000)⟩⟩, .regular ⟨.polynomial 28,[144, 137, 0],⟨areaIndex (2,3,8),true,(283531/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[140, 2, 19],⟨areaIndex (2,4,5),true,(363599/1000000)⟩⟩, .regular ⟨.polynomial 18,[10],⟨areaIndex (2,4,5),false,(684849/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(684849/1000000)⟩, ⟨areaIndex (2,4,5),true,(363599/1000000)⟩, ⟨areaIndex (2,3,8),true,(283531/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(97531/1000000)⟩, ⟨areaIndex (2,5,8),true,(144611/1000000)⟩, ⟨areaIndex (0,3,5),true,(10717/100000)⟩,
   ⟨areaIndex (0,2,5),true,(1907/20000)⟩, ⟨areaIndex (2,5,7),true,(77107/500000)⟩, ⟨areaIndex (4,5,7),true,(77997/250000)⟩,
   ⟨areaIndex (3,5,7),true,(296701/1000000)⟩, ⟨areaIndex (2,4,5),true,(363053/1000000)⟩, ⟨areaIndex (2,3,4),true,(315151/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 18,[1],⟨areaIndex (2,3,4),false,(636401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[129, 3, 166, 16, 127, 121],⟨areaIndex (2,8,9),false,(570917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[130, 4, 167, 17, 7, 150],⟨areaIndex (3,5,8),true,(106583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[22, 6, 162, 168, 166, 140, 11],⟨areaIndex (4,5,8),true,(126147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[3, 20, 147, 151, 176, 17],⟨areaIndex (0,2,7),true,(156971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[4, 21, 148, 152, 133, 172],⟨areaIndex (0,3,7),false,(153487/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[5, 22, 149, 153, 162, 18],⟨areaIndex (1,2,7),true,(11637/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 23, 150, 154, 108, 144],⟨areaIndex (3,5,7),false,(314161/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 24, 151, 155, 8, 108],⟨areaIndex (4,5,7),false,(529407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[7, 138, 148, 149, 20, 145, 144],⟨areaIndex (3,4,7),true,(129187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 140, 13, 7, 182, 16, 5],⟨areaIndex (0,2,8),true,(19441/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 141, 142, 7, 23, 113, 4],⟨areaIndex (1,2,8),true,(172299/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(172299/1000000)⟩, ⟨areaIndex (0,2,8),true,(19441/100000)⟩, ⟨areaIndex (3,4,7),true,(129187/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(529407/1000000)⟩, ⟨areaIndex (3,5,7),false,(314161/500000)⟩, ⟨areaIndex (1,2,7),true,(11637/125000)⟩,
   ⟨areaIndex (0,3,7),false,(153487/250000)⟩, ⟨areaIndex (0,2,7),true,(156971/1000000)⟩, ⟨areaIndex (4,5,8),true,(126147/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(106583/1000000)⟩, ⟨areaIndex (2,8,9),false,(570917/1000000)⟩, ⟨areaIndex (2,3,4),false,(636401/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 19,[1, 174, 154],⟨areaIndex (0,2,4),true,(38041/100000)⟩⟩, .regular ⟨.polynomial 29,[6, 165, 160],⟨areaIndex (1,2,3),true,(34887/125000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 164, 156],⟨areaIndex (1,2,4),true,(358299/1000000)⟩⟩, .regular ⟨.polynomial 21,[162, 158, 5],⟨areaIndex (2,3,4),true,(315187/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[158, 20, 12],⟨areaIndex (2,4,5),true,(181879/500000)⟩⟩, .regular ⟨.polynomial 25,[14, 20, 147],⟨areaIndex (3,5,7),true,(148557/500000)⟩⟩,
   .regular ⟨.polynomial 23,[14, 149, 148],⟨areaIndex (4,5,7),true,(312147/1000000)⟩⟩, .regular ⟨.polynomial 30,[5, 162, 4, 166, 18],⟨areaIndex (1,2,7),true,(18629/200000)⟩⟩,
   .regular ⟨.polynomial 5,[168, 163, 167, 3, 19],⟨areaIndex (2,5,7),true,(77287/500000)⟩⟩, .regular ⟨.polynomial 26,[194, 169, 26, 123, 144],⟨areaIndex (0,2,5),true,(95379/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[0, 159, 185, 170, 22],⟨areaIndex (0,3,5),true,(53597/500000)⟩⟩, .regular ⟨.polynomial 8,[2, 188, 153, 195, 163, 0, 17],⟨areaIndex (2,5,8),true,(72389/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(72389/500000)⟩, ⟨areaIndex (0,3,5),true,(53597/500000)⟩, ⟨areaIndex (0,2,5),true,(95379/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(77287/500000)⟩, ⟨areaIndex (1,2,7),true,(18629/200000)⟩, ⟨areaIndex (4,5,7),true,(312147/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(148557/500000)⟩, ⟨areaIndex (2,4,5),true,(181879/500000)⟩, ⟨areaIndex (2,3,4),true,(315187/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(358299/1000000)⟩, ⟨areaIndex (1,2,3),true,(34887/125000)⟩, ⟨areaIndex (0,2,4),true,(38041/100000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 27,[6, 166, 154, 8, 21, 167, 24],⟨areaIndex (3,7,8),true,(97621/1000000)⟩⟩, .regular ⟨.polynomial 31,[5, 177, 172],⟨areaIndex (1,2,3),true,(55829/200000)⟩⟩,
   .regular ⟨.polynomial 28,[173, 166, 1],⟨areaIndex (2,3,8),true,(283621/1000000)⟩⟩, .regular ⟨.polynomial 15,[169, 3, 23],⟨areaIndex (2,4,5),true,(14557/40000)⟩⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (1,2,5),true,(55829/200000)⟩⟩, .regular ⟨.polynomial 18,[13],⟨areaIndex (2,4,5),false,(684813/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[2],⟨areaIndex (2,3,4),false,(25443/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[159, 4, 196, 20, 157, 151],⟨areaIndex (2,8,9),false,(142713/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[160, 5, 197, 21, 9, 180],⟨areaIndex (3,5,8),true,(106601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[27, 8, 192, 198, 196, 170, 14],⟨areaIndex (4,5,8),true,(31549/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[3, 24, 177, 181, 206, 21],⟨areaIndex (0,2,7),true,(4909/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[4, 25, 178, 182, 163, 202],⟨areaIndex (0,3,7),false,(613807/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(613807/1000000)⟩, ⟨areaIndex (0,2,7),true,(4909/31250)⟩, ⟨areaIndex (4,5,8),true,(31549/250000)⟩,
   ⟨areaIndex (3,5,8),true,(106601/1000000)⟩, ⟨areaIndex (2,8,9),false,(142713/250000)⟩, ⟨areaIndex (2,3,4),false,(25443/40000)⟩,
   ⟨areaIndex (2,4,5),false,(684813/1000000)⟩, ⟨areaIndex (1,2,5),true,(55829/200000)⟩, ⟨areaIndex (2,4,5),true,(14557/40000)⟩,
   ⟨areaIndex (2,3,8),true,(283621/1000000)⟩, ⟨areaIndex (1,2,3),true,(55829/200000)⟩, ⟨areaIndex (3,7,8),true,(97621/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[5, 26, 179, 183, 10, 21],⟨areaIndex (1,2,7),true,(233/2500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 27, 180, 184, 138, 174],⟨areaIndex (3,5,7),false,(31409/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 28, 181, 185, 8, 138],⟨areaIndex (4,5,7),false,(264651/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[7, 168, 178, 179, 23, 175, 174],⟨areaIndex (3,4,7),true,(129197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 170, 15, 7, 212, 18, 5],⟨areaIndex (0,2,8),true,(97237/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 171, 172, 7, 26, 12, 4],⟨areaIndex (1,2,8),true,(172449/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 204, 184],⟨areaIndex (0,2,4),true,(190237/500000)⟩⟩, .regular ⟨.polynomial 29,[6, 195, 190],⟨areaIndex (1,2,3),true,(349/1250)⟩⟩,
   .regular ⟨.polynomial 20,[2, 194, 186],⟨areaIndex (1,2,4),true,(358449/1000000)⟩⟩, .regular ⟨.polynomial 21,[192, 188, 5],⟨areaIndex (2,3,4),true,(315197/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[188, 22, 12],⟨areaIndex (2,4,5),true,(181987/500000)⟩⟩, .regular ⟨.polynomial 25,[14, 22, 177],⟨areaIndex (3,5,7),true,(148611/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(148611/500000)⟩, ⟨areaIndex (2,4,5),true,(181987/500000)⟩, ⟨areaIndex (2,3,4),true,(315197/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(358449/1000000)⟩, ⟨areaIndex (1,2,3),true,(349/1250)⟩, ⟨areaIndex (0,2,4),true,(190237/500000)⟩,
   ⟨areaIndex (1,2,8),true,(172449/1000000)⟩, ⟨areaIndex (0,2,8),true,(97237/500000)⟩, ⟨areaIndex (3,4,7),true,(129197/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(264651/500000)⟩, ⟨areaIndex (3,5,7),false,(31409/50000)⟩, ⟨areaIndex (1,2,7),true,(233/2500)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 23,[14, 179, 178],⟨areaIndex (4,5,7),true,(78049/250000)⟩⟩, .regular ⟨.polynomial 30,[5, 192, 4, 196, 18],⟨areaIndex (1,2,7),true,(9323/100000)⟩⟩,
   .regular ⟨.polynomial 5,[198, 193, 197, 3, 19],⟨areaIndex (2,5,7),true,(30937/200000)⟩⟩, .regular ⟨.polynomial 26,[224, 199, 28, 22, 174],⟨areaIndex (0,2,5),true,(47701/500000)⟩⟩,
   .regular ⟨.polynomial 24,[0, 189, 215, 200, 22],⟨areaIndex (0,3,5),true,(107203/1000000)⟩⟩, .regular ⟨.polynomial 8,[2, 218, 183, 225, 193, 0, 17],⟨areaIndex (2,5,8),true,(144829/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 196, 184, 8, 21, 197, 24],⟨areaIndex (3,7,8),true,(19529/200000)⟩⟩, .regular ⟨.polynomial 31,[5, 207, 202],⟨areaIndex (1,2,3),true,(27923/100000)⟩⟩,
   .regular ⟨.polynomial 28,[203, 196, 1],⟨areaIndex (2,3,8),true,(56729/200000)⟩⟩, .regular ⟨.polynomial 15,[199, 3, 23],⟨areaIndex (2,4,5),true,(14561/40000)⟩⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (1,2,5),true,(27923/100000)⟩⟩, .regular ⟨.polynomial 18,[13],⟨areaIndex (2,4,5),false,(684803/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(684803/1000000)⟩, ⟨areaIndex (1,2,5),true,(27923/100000)⟩, ⟨areaIndex (2,4,5),true,(14561/40000)⟩,
   ⟨areaIndex (2,3,8),true,(56729/200000)⟩, ⟨areaIndex (1,2,3),true,(27923/100000)⟩, ⟨areaIndex (3,7,8),true,(19529/200000)⟩,
   ⟨areaIndex (2,5,8),true,(144829/1000000)⟩, ⟨areaIndex (0,3,5),true,(107203/1000000)⟩, ⟨areaIndex (0,2,5),true,(47701/500000)⟩,
   ⟨areaIndex (2,5,7),true,(30937/200000)⟩, ⟨areaIndex (1,2,7),true,(9323/100000)⟩, ⟨areaIndex (4,5,7),true,(78049/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 18,[2],⟨areaIndex (2,3,4),false,(25439/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[189, 4, 226, 20, 187, 181],⟨areaIndex (2,8,9),false,(114167/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[190, 5, 227, 21, 9, 210],⟨areaIndex (3,5,8),true,(106607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[27, 8, 222, 228, 226, 200, 14],⟨areaIndex (4,5,8),true,(126211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[3, 24, 207, 211, 236, 21],⟨areaIndex (0,2,7),true,(78561/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[4, 25, 208, 212, 193, 232],⟨areaIndex (0,3,7),false,(613763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[5, 26, 209, 213, 10, 21],⟨areaIndex (1,2,7),true,(93249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 27, 210, 214, 168, 204],⟨areaIndex (3,5,7),false,(78517/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 28, 211, 215, 8, 168],⟨areaIndex (4,5,7),false,(52927/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[7, 198, 208, 209, 23, 205, 204],⟨areaIndex (3,4,7),true,(323/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 200, 15, 7, 242, 18, 5],⟨areaIndex (0,2,8),true,(194503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 201, 202, 7, 26, 12, 4],⟨areaIndex (1,2,8),true,(172527/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(172527/1000000)⟩, ⟨areaIndex (0,2,8),true,(194503/1000000)⟩, ⟨areaIndex (3,4,7),true,(323/2500)⟩,
   ⟨areaIndex (4,5,7),false,(52927/100000)⟩, ⟨areaIndex (3,5,7),false,(78517/125000)⟩, ⟨areaIndex (1,2,7),true,(93249/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(613763/1000000)⟩, ⟨areaIndex (0,2,7),true,(78561/500000)⟩, ⟨areaIndex (4,5,8),true,(126211/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(106607/1000000)⟩, ⟨areaIndex (2,8,9),false,(114167/200000)⟩, ⟨areaIndex (2,3,4),false,(25439/40000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 29,[5, 224, 219],⟨areaIndex (1,2,3),true,(279249/1000000)⟩⟩, .regular ⟨.polynomial 20,[1, 223, 215],⟨areaIndex (1,2,4),true,(358527/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[221, 217, 4],⟨areaIndex (2,3,4),true,(197/625)⟩⟩, .regular ⟨.polynomial 22,[217, 21, 11],⟨areaIndex (2,4,5),true,(9101/25000)⟩⟩,
   .regular ⟨.polynomial 25,[13, 21, 206],⟨areaIndex (3,5,7),true,(74313/250000)⟩⟩, .regular ⟨.polynomial 23,[13, 208, 207],⟨areaIndex (4,5,7),true,(312211/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 221, 4, 225, 17],⟨areaIndex (1,2,7),true,(93263/1000000)⟩⟩, .regular ⟨.polynomial 5,[227, 222, 226, 3, 18],⟨areaIndex (2,5,7),true,(154719/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[253, 228, 27, 21, 203],⟨areaIndex (0,2,5),true,(47707/500000)⟩⟩, .regular ⟨.polynomial 24,[0, 218, 244, 229, 21],⟨areaIndex (0,3,5),true,(53603/500000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 247, 212, 254, 222, 0, 16],⟨areaIndex (2,5,8),true,(28969/200000)⟩⟩, .regular ⟨.polynomial 27,[6, 225, 213, 8, 20, 226, 23],⟨areaIndex (3,7,8),true,(24413/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(24413/250000)⟩, ⟨areaIndex (2,5,8),true,(28969/200000)⟩, ⟨areaIndex (0,3,5),true,(53603/500000)⟩,
   ⟨areaIndex (0,2,5),true,(47707/500000)⟩, ⟨areaIndex (2,5,7),true,(154719/1000000)⟩, ⟨areaIndex (1,2,7),true,(93263/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(312211/1000000)⟩, ⟨areaIndex (3,5,7),true,(74313/250000)⟩, ⟨areaIndex (2,4,5),true,(9101/25000)⟩,
   ⟨areaIndex (2,3,4),true,(197/625)⟩, ⟨areaIndex (1,2,4),true,(358527/1000000)⟩, ⟨areaIndex (1,2,3),true,(279249/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 31,[5, 236, 231],⟨areaIndex (1,2,3),true,(279263/1000000)⟩⟩, .regular ⟨.polynomial 28,[232, 225, 1],⟨areaIndex (2,3,8),true,(70913/250000)⟩⟩,
   .regular ⟨.polynomial 15,[228, 3, 22],⟨areaIndex (2,4,5),true,(45507/125000)⟩⟩, .regular ⟨.polynomial 16,[2],⟨areaIndex (1,2,5),true,(279263/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[13],⟨areaIndex (2,4,5),false,(428/625)⟩⟩, .regular ⟨.polynomial 18,[2],⟨areaIndex (2,3,4),false,(79493/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[218, 4, 255, 19, 216, 210],⟨areaIndex (2,8,9),false,(142707/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[219, 5, 256, 20, 9, 239],⟨areaIndex (3,5,8),true,(106609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[26, 8, 251, 257, 255, 229, 14],⟨areaIndex (4,5,8),true,(25243/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[217, 229, 243, 244, 266, 11, 256],⟨areaIndex (0,5,8),true,(94477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[4, 24, 237, 241, 222, 261],⟨areaIndex (0,3,7),false,(491/800)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[5, 25, 238, 242, 10, 21],⟨areaIndex (1,2,7),true,(93269/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(93269/1000000)⟩, ⟨areaIndex (0,3,7),false,(491/800)⟩, ⟨areaIndex (0,5,8),true,(94477/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(25243/200000)⟩, ⟨areaIndex (3,5,8),true,(106609/1000000)⟩, ⟨areaIndex (2,8,9),false,(142707/250000)⟩,
   ⟨areaIndex (2,3,4),false,(79493/125000)⟩, ⟨areaIndex (2,4,5),false,(428/625)⟩, ⟨areaIndex (1,2,5),true,(279263/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(45507/125000)⟩, ⟨areaIndex (2,3,8),true,(70913/250000)⟩, ⟨areaIndex (1,2,3),true,(279263/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 26, 239, 243, 244, 9],⟨areaIndex (2,5,7),true,(154729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 27, 240, 244, 8, 197],⟨areaIndex (4,5,7),false,(26463/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[7, 227, 237, 238, 23, 234, 233],⟨areaIndex (3,4,7),true,(129201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 229, 230, 6, 25, 11, 3],⟨areaIndex (1,2,8),true,(172561/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 252, 247],⟨areaIndex (1,2,3),true,(279269/1000000)⟩⟩, .regular ⟨.polynomial 20,[1, 251, 243],⟨areaIndex (1,2,4),true,(358561/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[249, 245, 3],⟨areaIndex (2,3,4),true,(315201/1000000)⟩⟩, .regular ⟨.polynomial 25,[11, 19, 233],⟨areaIndex (3,5,7),true,(297261/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 235, 234],⟨areaIndex (4,5,7),true,(62443/200000)⟩⟩, .regular ⟨.polynomial 30,[4, 248, 3, 252, 15],⟨areaIndex (1,2,7),true,(3731/40000)⟩⟩,
   .regular ⟨.polynomial 26,[279, 254, 24, 18, 229],⟨areaIndex (0,2,5),true,(47709/500000)⟩⟩, .regular ⟨.polynomial 24,[0, 244, 270, 255, 18],⟨areaIndex (0,3,5),true,(107207/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(107207/1000000)⟩, ⟨areaIndex (0,2,5),true,(47709/500000)⟩, ⟨areaIndex (1,2,7),true,(3731/40000)⟩,
   ⟨areaIndex (4,5,7),true,(62443/200000)⟩, ⟨areaIndex (3,5,7),true,(297261/1000000)⟩, ⟨areaIndex (2,3,4),true,(315201/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(358561/1000000)⟩, ⟨areaIndex (1,2,3),true,(279269/1000000)⟩, ⟨areaIndex (1,2,8),true,(172561/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(129201/1000000)⟩, ⟨areaIndex (4,5,7),false,(26463/50000)⟩, ⟨areaIndex (2,5,7),true,(154729/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 8,[11, 273, 238, 280, 248, 0, 13],⟨areaIndex (2,5,8),true,(2897/20000)⟩⟩, .regular ⟨.polynomial 27,[5, 251, 239, 6, 17, 252, 20],⟨areaIndex (3,7,8),true,(48827/500000)⟩⟩,
   .regular ⟨.polynomial 31,[4, 262, 257],⟨areaIndex (1,2,3),true,(11171/40000)⟩⟩, .regular ⟨.polynomial 28,[258, 251, 1],⟨areaIndex (2,3,8),true,(141827/500000)⟩⟩,
   .regular ⟨.polynomial 15,[254, 3, 19],⟨areaIndex (2,4,5),true,(72813/200000)⟩⟩, .regular ⟨.polynomial 16,[2],⟨areaIndex (1,2,5),true,(11171/40000)⟩⟩,
   .regular ⟨.polynomial 18,[11],⟨areaIndex (2,4,5),false,(684799/1000000)⟩⟩, .regular ⟨.polynomial 18,[2],⟨areaIndex (2,3,4),false,(127187/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[21, 6, 275, 281, 279, 253, 11],⟨areaIndex (4,5,8),true,(126217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[1, 18, 260, 264, 245, 284],⟨areaIndex (0,3,7),false,(306873/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[2, 19, 261, 265, 7, 16],⟨areaIndex (1,2,7),true,(46639/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[3, 20, 262, 266, 4, 219],⟨areaIndex (4,5,7),false,(529257/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(529257/1000000)⟩, ⟨areaIndex (1,2,7),true,(46639/500000)⟩, ⟨areaIndex (0,3,7),false,(306873/500000)⟩,
   ⟨areaIndex (4,5,8),true,(126217/1000000)⟩, ⟨areaIndex (2,3,4),false,(127187/200000)⟩, ⟨areaIndex (2,4,5),false,(684799/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(11171/40000)⟩, ⟨areaIndex (2,4,5),true,(72813/200000)⟩, ⟨areaIndex (2,3,8),true,(141827/500000)⟩,
   ⟨areaIndex (1,2,3),true,(11171/40000)⟩, ⟨areaIndex (3,7,8),true,(48827/500000)⟩, ⟨areaIndex (2,5,8),true,(2897/20000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[0, 250, 251, 3, 18, 6, 1],⟨areaIndex (1,2,8),true,(5393/31250)⟩⟩, .regular ⟨.polynomial 29,[2, 273, 268],⟨areaIndex (1,2,3),true,(139639/500000)⟩⟩,
   .regular ⟨.polynomial 20,[1, 272, 264],⟨areaIndex (1,2,4),true,(22411/62500)⟩⟩, .regular ⟨.polynomial 22,[265, 14, 6],⟨areaIndex (2,4,5),true,(364067/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[2, 267, 1, 271, 8],⟨areaIndex (1,2,7),true,(583/6250)⟩⟩, .regular ⟨.polynomial 5,[273, 268, 272, 1, 9],⟨areaIndex (2,5,7),true,(154733/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[299, 274, 18, 12, 249],⟨areaIndex (0,2,5),true,(4771/50000)⟩⟩, .regular ⟨.polynomial 24,[0, 264, 290, 275, 12],⟨areaIndex (0,3,5),true,(13401/125000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 293, 258, 300, 268, 0, 10],⟨areaIndex (2,5,8),true,(36213/250000)⟩⟩, .regular ⟨.polynomial 32,[7, 259, 282, 269, 15, 19, 230],⟨areaIndex (1,7,8),true,(120847/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 282, 277],⟨areaIndex (1,2,3),true,(3491/12500)⟩⟩, .regular ⟨.polynomial 33,[281, 1, 262],⟨areaIndex (1,4,7),true,(306847/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(306847/1000000)⟩, ⟨areaIndex (1,2,3),true,(3491/12500)⟩, ⟨areaIndex (1,7,8),true,(120847/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(36213/250000)⟩, ⟨areaIndex (0,3,5),true,(13401/125000)⟩, ⟨areaIndex (0,2,5),true,(4771/50000)⟩,
   ⟨areaIndex (2,5,7),true,(154733/1000000)⟩, ⟨areaIndex (1,2,7),true,(583/6250)⟩, ⟨areaIndex (2,4,5),true,(364067/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(22411/62500)⟩, ⟨areaIndex (1,2,3),true,(139639/500000)⟩, ⟨areaIndex (1,2,8),true,(5393/31250)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 15,[274, 3, 15],⟨areaIndex (2,4,5),true,(364069/1000000)⟩⟩, .regular ⟨.polynomial 18,[0],⟨areaIndex (2,3,4),false,(635931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[0, 35, 277, 281, 3, 11],⟨areaIndex (1,2,7),true,(93281/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(93281/1000000)⟩, ⟨areaIndex (2,3,4),false,(635931/1000000)⟩, ⟨areaIndex (2,4,5),true,(364069/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(94477/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(3491/12500)⟩, ⟨areaIndex (1,2,4),true,(22411/62500)⟩, ⟨areaIndex (1,2,7),true,(93281/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(306847/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(315201/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(141827/500000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state21.contains) = true := by decide +kernel
  intro e he
  exact hb22 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmppmStage0
