module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmpmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(692393/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((42747/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((79249/250000),(907/1000)), ((60083/500000),(397021/500000)), ((21133/200000),(645551/1000000)), ((4883/20000),(434453/500000)), ((71/100),(1)), ((119863/1000000),(595037/1000000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(818980441199/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (818980441199/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,3,4,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 1 2 3 5 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 3 0 2 5 7

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 4 3 5 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 5 7 1 3 4 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,1,3,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,2,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,2,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def terms17 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[(3,8,9),(1,3,8)]), ((-1023/1000),[(3,8,9)]), ((-1023/1000),[(1,3,9)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms20 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation22 : Relation := .fan (0,1,3) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (0,2,3) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,3,4) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,3,5) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,5,7) 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (1,2,4) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 0 3 1 2 4 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 0 8 1 2 3 5

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,2,4,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def terms33 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation34 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 0 3 1 4 5 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 0 3 1 4 7 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,4,7,8)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (1,3,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   clause17_holds S hbox hs,
   clause18_holds S hbox hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 34, 19],⟨areaIndex (1,4,7),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 1,[6, 34, 30],⟨areaIndex (3,4,8),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 36, 20],⟨areaIndex (1,5,7),false,(804171/1000000)⟩⟩, .regular ⟨.polynomial 3,[41, 35, 40, 39, 5],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[39, 33, 37, 35, 9],⟨areaIndex (1,5,8),true,(13143/125000)⟩⟩, .regular ⟨.polynomial 5,[52, 39, 51, 40, 14],⟨areaIndex (3,5,7),true,(110489/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 30, 35, 31, 4],⟨areaIndex (1,2,8),true,(19871/200000)⟩⟩, .regular ⟨.polynomial 7,[1, 62, 30, 61, 33, 59, 8],⟨areaIndex (0,1,7),true,(100233/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[58, 42, 31, 62, 50, 4, 12],⟨areaIndex (0,2,7),true,(57929/500000)⟩⟩, .regular ⟨.polynomial 9,[3, 38, 20, 45, 26, 40, 8],⟨areaIndex (3,5,8),true,(59753/500000)⟩⟩,
   .regular ⟨.polynomial 10,[46, 21, 39, 4, 43, 24, 7],⟨areaIndex (3,4,8),true,(62651/500000)⟩⟩, .regular ⟨.polynomial 11,[3, 57, 45],⟨areaIndex (0,1,3),true,(286233/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(286233/1000000)⟩, ⟨areaIndex (3,4,8),true,(62651/500000)⟩, ⟨areaIndex (3,5,8),true,(59753/500000)⟩,
   ⟨areaIndex (0,2,7),true,(57929/500000)⟩, ⟨areaIndex (0,1,7),true,(100233/1000000)⟩, ⟨areaIndex (1,2,8),true,(19871/200000)⟩,
   ⟨areaIndex (3,5,7),true,(110489/1000000)⟩, ⟨areaIndex (1,5,8),true,(13143/125000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(804171/1000000)⟩, ⟨areaIndex (3,4,8),false,(104461/200000)⟩, ⟨areaIndex (1,4,7),false,(141661/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[3, 58, 38],⟨areaIndex (0,2,3),true,(150929/500000)⟩⟩, .regular ⟨.polynomial 13,[58, 56, 2],⟨areaIndex (0,3,4),true,(155651/500000)⟩⟩,
   .regular ⟨.polynomial 14,[59, 55, 4],⟨areaIndex (0,3,5),true,(152753/500000)⟩⟩, .regular ⟨.polynomial 15,[8, 44, 39],⟨areaIndex (1,2,4),true,(57071/200000)⟩⟩,
   .regular ⟨.polynomial 16,[21, 45, 5],⟨areaIndex (1,3,8),false,(676003/1000000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (0,1,3),false,(344349/500000)⟩⟩,
   .regular ⟨.polynomial 17,[6],⟨areaIndex (0,3,4),false,(713767/1000000)⟩⟩, .regular ⟨.polynomial 18,[55],⟨areaIndex (0,1,4),false,(153/500)⟩⟩,
   .support 19 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [35, 3] ⟨areaIndex (1,3,9),true,(18927/200000)⟩, .regular ⟨.polynomial 20,[17],⟨areaIndex (1,2,5),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[42],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[5, 57, 69, 15, 3, 4],⟨areaIndex (0,4,7),false,(281159/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(281159/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(101183/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(18927/200000)⟩, ⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,3,4),false,(713767/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(344349/500000)⟩, ⟨areaIndex (1,3,8),false,(676003/1000000)⟩, ⟨areaIndex (1,2,4),true,(57071/200000)⟩,
   ⟨areaIndex (0,3,5),true,(152753/500000)⟩, ⟨areaIndex (0,3,4),true,(155651/500000)⟩, ⟨areaIndex (0,2,3),true,(150929/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[6, 58, 70, 16, 32, 31],⟨areaIndex (0,5,7),false,(35627/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[7, 59, 71, 17, 78, 30],⟨areaIndex (1,4,7),false,(638503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[8, 60, 72, 18, 78, 30],⟨areaIndex (1,5,7),false,(44387/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[9, 61, 73, 19, 77, 5, 4],⟨areaIndex (2,5,7),false,(635821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[10, 62, 74, 20, 14, 64],⟨areaIndex (3,4,7),true,(135753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[11, 63, 75, 21, 14, 64],⟨areaIndex (3,5,7),true,(13497/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[36, 46, 69, 76, 85, 26, 67],⟨areaIndex (1,2,7),true,(46983/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[7, 43, 71, 74, 86, 15, 0],⟨areaIndex (1,2,8),true,(31243/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[7, 43, 72, 73, 18, 52, 3],⟨areaIndex (3,4,8),true,(3971/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, false⟩,[38, 0, 62, 66, 36, 33],⟨areaIndex (3,8,9),false,(156909/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[8, 46, 62, 63, 86, 78, 76],⟨areaIndex (0,5,8),true,(120091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[8, 46, 63, 30, 71, 55, 6],⟨areaIndex (3,4,8),true,(17803/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(17803/100000)⟩, ⟨areaIndex (0,5,8),true,(120091/1000000)⟩, ⟨areaIndex (3,8,9),false,(156909/250000)⟩,
   ⟨areaIndex (3,4,8),true,(3971/31250)⟩, ⟨areaIndex (1,2,8),true,(31243/250000)⟩, ⟨areaIndex (1,2,7),true,(46983/500000)⟩,
   ⟨areaIndex (3,5,7),true,(13497/100000)⟩, ⟨areaIndex (3,4,7),true,(135753/1000000)⟩, ⟨areaIndex (2,5,7),false,(635821/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(44387/62500)⟩, ⟨areaIndex (1,4,7),false,(638503/1000000)⟩, ⟨areaIndex (0,5,7),false,(35627/50000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[13, 6, 59, 62, 91, 24, 88],⟨areaIndex (0,1,7),true,(152439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[14, 27, 59, 62, 92, 25, 89],⟨areaIndex (0,1,8),true,(112813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 49, 59, 60, 65, 8],⟨areaIndex (3,5,8),true,(121251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[5, 49, 55, 56, 26, 88, 87],⟨areaIndex (0,2,7),true,(123947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[6, 50, 56, 57, 36, 8, 77],⟨areaIndex (1,2,7),true,(98949/1000000)⟩⟩, .regular ⟨.polynomial 22,[4, 87, 75],⟨areaIndex (0,1,3),true,(338439/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[2, 88, 68],⟨areaIndex (0,2,3),true,(309947/1000000)⟩⟩, .regular ⟨.polynomial 24,[88, 86, 7],⟨areaIndex (0,3,4),true,(36403/100000)⟩⟩,
   .regular ⟨.polynomial 25,[89, 9, 5],⟨areaIndex (0,3,5),true,(167171/500000)⟩⟩, .regular ⟨.polynomial 26,[10, 85, 56],⟨areaIndex (0,5,7),true,(306091/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 75, 70],⟨areaIndex (1,2,4),true,(77743/250000)⟩⟩, .regular ⟨.polynomial 1,[52, 76, 11],⟨areaIndex (1,3,8),false,(24931/40000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(24931/40000)⟩, ⟨areaIndex (1,2,4),true,(77743/250000)⟩, ⟨areaIndex (0,5,7),true,(306091/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(167171/500000)⟩, ⟨areaIndex (0,3,4),true,(36403/100000)⟩, ⟨areaIndex (0,2,3),true,(309947/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(338439/1000000)⟩, ⟨areaIndex (1,2,7),true,(98949/1000000)⟩, ⟨areaIndex (0,2,7),true,(123947/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(121251/1000000)⟩, ⟨areaIndex (0,1,8),true,(112813/1000000)⟩, ⟨areaIndex (0,1,7),true,(152439/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[103, 92, 100, 99, 28],⟨areaIndex (0,2,5),true,(56529/500000)⟩⟩, .regular ⟨.polynomial 29,[104, 80, 101, 2, 29],⟨areaIndex (1,2,5),true,(63317/500000)⟩⟩,
   .regular ⟨.polynomial 3,[3, 29, 87, 86, 52],⟨areaIndex (1,2,3),true,(26269/250000)⟩⟩, .regular ⟨.polynomial 5,[6, 85, 97, 86, 33],⟨areaIndex (3,5,7),true,(8679/62500)⟩⟩,
   .regular ⟨.polynomial 30,[5, 97, 76, 10, 81, 9, 33],⟨areaIndex (1,2,8),true,(124999/1000000)⟩⟩, .regular ⟨.polynomial 31,[2, 18, 80, 15, 3, 98, 57],⟨areaIndex (0,2,8),true,(103707/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 88, 77, 12, 8, 3, 58],⟨areaIndex (0,2,7),true,(69231/500000)⟩⟩, .regular ⟨.polynomial 9,[3, 84, 66, 91, 72, 86, 29],⟨areaIndex (3,5,8),true,(2136/15625)⟩⟩,
   .regular ⟨.polynomial 12,[1, 102, 82],⟨areaIndex (0,2,3),true,(162231/500000)⟩⟩, .regular ⟨.polynomial 32,[3, 100, 81],⟨areaIndex (0,2,4),true,(289707/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[103, 23, 2],⟨areaIndex (0,3,5),true,(69959/200000)⟩⟩, .regular ⟨.polynomial 15,[6, 88, 83],⟨areaIndex (1,2,4),true,(310999/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(310999/1000000)⟩, ⟨areaIndex (0,3,5),true,(69959/200000)⟩, ⟨areaIndex (0,2,4),true,(289707/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(162231/500000)⟩, ⟨areaIndex (3,5,8),true,(2136/15625)⟩, ⟨areaIndex (0,2,7),true,(69231/500000)⟩,
   ⟨areaIndex (0,2,8),true,(103707/1000000)⟩, ⟨areaIndex (1,2,8),true,(124999/1000000)⟩, ⟨areaIndex (3,5,7),true,(8679/62500)⟩,
   ⟨areaIndex (1,2,3),true,(26269/250000)⟩, ⟨areaIndex (1,2,5),true,(63317/500000)⟩, ⟨areaIndex (0,2,5),true,(56529/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 17,[16],⟨areaIndex (0,1,3),false,(63597/100000)⟩⟩, .regular ⟨.polynomial 17,[19],⟨areaIndex (0,3,4),false,(661561/1000000)⟩⟩,
   .support 33 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [16, 34] ⟨areaIndex (0,2,5),true,(115847/1000000)⟩, .support 19 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [78, 15] ⟨areaIndex (1,3,9),true,(21803/200000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[3, 98, 110, 27, 44, 2],⟨areaIndex (0,4,7),false,(64103/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[4, 99, 111, 28, 118, 70],⟨areaIndex (1,4,7),false,(123459/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[5, 100, 112, 29, 118, 70],⟨areaIndex (1,5,7),false,(686979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[6, 101, 113, 30, 4, 17, 44],⟨areaIndex (2,5,7),false,(303137/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[7, 102, 114, 31, 24, 104],⟨areaIndex (3,4,7),true,(154719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[8, 103, 115, 32, 10, 104],⟨areaIndex (3,5,7),true,(152637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[5, 82, 110, 113, 125, 10, 29],⟨areaIndex (1,2,8),true,(33403/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[5, 83, 99, 100, 123, 115, 25],⟨areaIndex (0,5,8),true,(125103/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(125103/1000000)⟩, ⟨areaIndex (1,2,8),true,(33403/250000)⟩, ⟨areaIndex (3,5,7),true,(152637/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(154719/1000000)⟩, ⟨areaIndex (2,5,7),false,(303137/500000)⟩, ⟨areaIndex (1,5,7),false,(686979/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(123459/200000)⟩, ⟨areaIndex (0,4,7),false,(64103/125000)⟩, ⟨areaIndex (1,3,9),true,(21803/200000)⟩,
   ⟨areaIndex (0,2,5),true,(115847/1000000)⟩, ⟨areaIndex (0,3,4),false,(661561/1000000)⟩, ⟨areaIndex (0,1,3),false,(63597/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[5, 83, 100, 67, 108, 92, 3],⟨areaIndex (3,4,8),true,(91903/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[50, 3, 96, 99, 128, 31, 125],⟨areaIndex (0,1,7),true,(84249/500000)⟩⟩,
   .regular ⟨.polynomial 22,[0, 120, 108],⟨areaIndex (0,1,3),true,(177249/500000)⟩⟩, .regular ⟨.polynomial 24,[120, 118, 2],⟨areaIndex (0,3,4),true,(184903/500000)⟩⟩,
   .regular ⟨.polynomial 25,[121, 4, 20],⟨areaIndex (0,3,5),true,(354807/1000000)⟩⟩, .regular ⟨.polynomial 26,[5, 117, 88],⟨areaIndex (0,5,7),true,(311103/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 107, 102],⟨areaIndex (1,2,4),true,(79903/250000)⟩⟩, .regular ⟨.polynomial 1,[84, 108, 6],⟨areaIndex (1,3,8),false,(617499/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[135, 124, 132, 22, 60],⟨areaIndex (0,2,5),true,(14539/125000)⟩⟩, .regular ⟨.polynomial 29,[136, 112, 133, 2, 61],⟨areaIndex (1,2,5),true,(129259/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[3, 18, 119, 118, 84],⟨areaIndex (1,2,3),true,(11113/100000)⟩⟩, .regular ⟨.polynomial 5,[6, 117, 129, 118, 22],⟨areaIndex (3,5,7),true,(15337/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(15337/100000)⟩, ⟨areaIndex (1,2,3),true,(11113/100000)⟩, ⟨areaIndex (1,2,5),true,(129259/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(14539/125000)⟩, ⟨areaIndex (1,3,8),false,(617499/1000000)⟩, ⟨areaIndex (1,2,4),true,(79903/250000)⟩,
   ⟨areaIndex (0,5,7),true,(311103/1000000)⟩, ⟨areaIndex (0,3,5),true,(354807/1000000)⟩, ⟨areaIndex (0,3,4),true,(184903/500000)⟩,
   ⟨areaIndex (0,1,3),true,(177249/500000)⟩, ⟨areaIndex (0,1,7),true,(84249/500000)⟩, ⟨areaIndex (3,4,8),true,(91903/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 34,[137, 104, 128, 120, 22],⟨areaIndex (1,4,5),true,(56209/500000)⟩⟩, .regular ⟨.polynomial 30,[6, 130, 109, 10, 114, 28, 23],⟨areaIndex (1,2,8),true,(1123/8000)⟩⟩,
   .regular ⟨.polynomial 35,[1, 131, 99, 11, 115, 9, 24],⟨areaIndex (1,5,8),true,(23103/200000)⟩⟩, .regular ⟨.polynomial 36,[117, 132, 99, 12, 116, 133, 25],⟨areaIndex (1,7,8),true,(6383/62500)⟩⟩,
   .regular ⟨.polynomial 8,[7, 122, 111, 13, 10, 5, 92],⟨areaIndex (0,2,7),true,(145727/1000000)⟩⟩, .regular ⟨.polynomial 9,[5, 118, 100, 125, 106, 4, 23],⟨areaIndex (3,5,8),true,(144599/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[1, 136, 116],⟨areaIndex (0,2,3),true,(331727/1000000)⟩⟩, .regular ⟨.polynomial 14,[136, 19, 1],⟨areaIndex (0,3,5),true,(181351/500000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 121, 116],⟨areaIndex (1,2,4),true,(2611/8000)⟩⟩, .regular ⟨.polynomial 37,[122, 5, 105],⟨areaIndex (1,4,7),true,(4502/15625)⟩⟩,
   .regular ⟨.polynomial 17,[18],⟨areaIndex (0,1,3),false,(315097/500000)⟩⟩, .regular ⟨.polynomial 17,[20],⟨areaIndex (0,3,4),false,(322751/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(322751/500000)⟩, ⟨areaIndex (0,1,3),false,(315097/500000)⟩, ⟨areaIndex (1,4,7),true,(4502/15625)⟩,
   ⟨areaIndex (1,2,4),true,(2611/8000)⟩, ⟨areaIndex (0,3,5),true,(181351/500000)⟩, ⟨areaIndex (0,2,3),true,(331727/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(144599/1000000)⟩, ⟨areaIndex (0,2,7),true,(145727/1000000)⟩, ⟨areaIndex (1,7,8),true,(6383/62500)⟩,
   ⟨areaIndex (1,5,8),true,(23103/200000)⟩, ⟨areaIndex (1,2,8),true,(1123/8000)⟩, ⟨areaIndex (1,4,5),true,(56209/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.support 33 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [18, 28] ⟨areaIndex (0,2,5),true,(126729/1000000)⟩, .support 19 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [112, 17] ⟨areaIndex (1,3,9),true,(110591/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[3, 132, 144, 24, 151, 103],⟨areaIndex (1,4,7),false,(153689/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[4, 133, 145, 25, 151, 103],⟨areaIndex (1,5,7),false,(684201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[5, 134, 146, 26, 3, 18, 77],⟨areaIndex (2,5,7),false,(24061/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[6, 135, 147, 27, 25, 137],⟨areaIndex (3,4,7),true,(156989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[7, 136, 148, 28, 10, 137],⟨areaIndex (3,5,7),true,(155941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[4, 115, 15, 132, 155, 147, 25],⟨areaIndex (0,5,8),true,(62997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[4, 115, 16, 17, 140, 124, 2],⟨areaIndex (3,4,8),true,(92747/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[82, 2, 128, 131, 160, 30, 157],⟨areaIndex (0,1,7),true,(86719/500000)⟩⟩,
   .regular ⟨.polynomial 22,[0, 152, 140],⟨areaIndex (0,1,3),true,(179719/500000)⟩⟩, .regular ⟨.polynomial 24,[152, 150, 2],⟨areaIndex (0,3,4),true,(185747/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(185747/500000)⟩, ⟨areaIndex (0,1,3),true,(179719/500000)⟩, ⟨areaIndex (0,1,7),true,(86719/500000)⟩,
   ⟨areaIndex (3,4,8),true,(92747/500000)⟩, ⟨areaIndex (0,5,8),true,(62997/500000)⟩, ⟨areaIndex (3,5,7),true,(155941/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(156989/1000000)⟩, ⟨areaIndex (2,5,7),false,(24061/40000)⟩, ⟨areaIndex (1,5,7),false,(684201/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(153689/250000)⟩, ⟨areaIndex (1,3,9),true,(110591/1000000)⟩, ⟨areaIndex (0,2,5),true,(126729/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 25,[153, 4, 18],⟨areaIndex (0,3,5),true,(363593/1000000)⟩⟩, .regular ⟨.polynomial 26,[5, 149, 120],⟨areaIndex (0,5,7),true,(155997/500000)⟩⟩,
   .regular ⟨.polynomial 1,[115, 139, 5],⟨areaIndex (1,3,8),false,(615811/1000000)⟩⟩, .regular ⟨.polynomial 29,[166, 26, 163, 18, 91],⟨areaIndex (1,2,5),true,(66679/500000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 27, 164, 148, 116],⟨areaIndex (0,1,4),true,(105991/1000000)⟩⟩, .regular ⟨.polynomial 3,[20, 15, 150, 149, 115],⟨areaIndex (1,2,3),true,(112529/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[5, 148, 160, 149, 19],⟨areaIndex (3,5,7),true,(19509/125000)⟩⟩, .regular ⟨.polynomial 34,[2, 135, 159, 151, 19],⟨areaIndex (1,4,5),true,(115257/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[23, 161, 140, 9, 145, 25, 20],⟨areaIndex (1,2,8),true,(733/5000)⟩⟩, .regular ⟨.polynomial 35,[1, 162, 130, 10, 146, 8, 21],⟨areaIndex (1,5,8),true,(4831/40000)⟩⟩,
   .regular ⟨.polynomial 36,[24, 163, 130, 11, 147, 164, 22],⟨areaIndex (1,7,8),true,(13337/125000)⟩⟩, .regular ⟨.polynomial 8,[22, 153, 142, 12, 9, 5, 123],⟨areaIndex (0,2,7),true,(74319/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(74319/500000)⟩, ⟨areaIndex (1,7,8),true,(13337/125000)⟩, ⟨areaIndex (1,5,8),true,(4831/40000)⟩,
   ⟨areaIndex (1,2,8),true,(733/5000)⟩, ⟨areaIndex (1,4,5),true,(115257/1000000)⟩, ⟨areaIndex (3,5,7),true,(19509/125000)⟩,
   ⟨areaIndex (1,2,3),true,(112529/1000000)⟩, ⟨areaIndex (0,1,4),true,(105991/1000000)⟩, ⟨areaIndex (1,2,5),true,(66679/500000)⟩,
   ⟨areaIndex (1,3,8),false,(615811/1000000)⟩, ⟨areaIndex (0,5,7),true,(155997/500000)⟩, ⟨areaIndex (0,3,5),true,(363593/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 9,[5, 149, 131, 156, 137, 4, 21],⟨areaIndex (3,5,8),true,(73017/500000)⟩⟩, .regular ⟨.polynomial 12,[1, 167, 147],⟨areaIndex (0,2,3),true,(167319/500000)⟩⟩,
   .regular ⟨.polynomial 14,[167, 18, 1],⟨areaIndex (0,3,5),true,(91257/250000)⟩⟩, .regular ⟨.polynomial 15,[6, 152, 147],⟨areaIndex (1,2,4),true,(1663/5000)⟩⟩,
   .regular ⟨.polynomial 37,[153, 5, 136],⟨areaIndex (1,4,7),true,(36587/125000)⟩⟩, .regular ⟨.polynomial 17,[17],⟨areaIndex (0,1,3),false,(314253/500000)⟩⟩,
   .regular ⟨.polynomial 17,[19],⟨areaIndex (0,3,4),false,(320281/500000)⟩⟩, .regular ⟨.polynomial 18,[14],⟨areaIndex (1,3,4),false,(894009/1000000)⟩⟩,
   .support 33 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [18, 27] ⟨areaIndex (0,2,5),true,(128541/1000000)⟩, .support 19 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [144, 18] ⟨areaIndex (1,3,9),true,(111051/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[4, 164, 176, 24, 17, 2],⟨areaIndex (1,4,7),false,(613753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[5, 165, 177, 25, 183, 135],⟨areaIndex (1,5,7),false,(683379/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(683379/1000000)⟩, ⟨areaIndex (1,4,7),false,(613753/1000000)⟩, ⟨areaIndex (1,3,9),true,(111051/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(128541/1000000)⟩, ⟨areaIndex (1,3,4),false,(894009/1000000)⟩, ⟨areaIndex (0,3,4),false,(320281/500000)⟩,
   ⟨areaIndex (0,1,3),false,(314253/500000)⟩, ⟨areaIndex (1,4,7),true,(36587/125000)⟩, ⟨areaIndex (1,2,4),true,(1663/5000)⟩,
   ⟨areaIndex (0,3,5),true,(91257/250000)⟩, ⟨areaIndex (0,2,3),true,(167319/500000)⟩, ⟨areaIndex (3,5,8),true,(73017/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[6, 166, 178, 26, 3, 20, 109],⟨areaIndex (2,5,7),false,(59983/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[7, 167, 179, 27, 25, 169],⟨areaIndex (3,4,7),true,(157661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[8, 168, 180, 28, 11, 169],⟨areaIndex (3,5,7),true,(4897/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[4, 147, 16, 164, 187, 179, 25],⟨areaIndex (0,5,8),true,(126183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[4, 147, 17, 18, 172, 156, 2],⟨areaIndex (3,4,8),true,(23277/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[114, 2, 160, 163, 192, 30, 189],⟨areaIndex (0,1,7),true,(87479/500000)⟩⟩,
   .regular ⟨.polynomial 22,[0, 184, 172],⟨areaIndex (0,1,3),true,(180479/500000)⟩⟩, .regular ⟨.polynomial 24,[184, 182, 2],⟨areaIndex (0,3,4),true,(46527/125000)⟩⟩,
   .regular ⟨.polynomial 25,[185, 4, 19],⟨areaIndex (0,3,5),true,(365217/1000000)⟩⟩, .regular ⟨.polynomial 26,[5, 181, 152],⟨areaIndex (0,5,7),true,(312183/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[14, 171, 5],⟨areaIndex (1,3,8),false,(614793/1000000)⟩⟩, .regular ⟨.polynomial 29,[198, 27, 195, 19, 123],⟨areaIndex (1,2,5),true,(136113/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(136113/1000000)⟩, ⟨areaIndex (1,3,8),false,(614793/1000000)⟩, ⟨areaIndex (0,5,7),true,(312183/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(365217/1000000)⟩, ⟨areaIndex (0,3,4),true,(46527/125000)⟩, ⟨areaIndex (0,1,3),true,(180479/500000)⟩,
   ⟨areaIndex (0,1,7),true,(87479/500000)⟩, ⟨areaIndex (3,4,8),true,(23277/125000)⟩, ⟨areaIndex (0,5,8),true,(126183/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(4897/31250)⟩, ⟨areaIndex (3,4,7),true,(157661/1000000)⟩, ⟨areaIndex (2,5,7),false,(59983/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 38,[5, 28, 196, 180, 148],⟨areaIndex (0,1,4),true,(53599/500000)⟩⟩, .regular ⟨.polynomial 3,[21, 15, 182, 181, 147],⟨areaIndex (1,2,3),true,(11347/100000)⟩⟩,
   .regular ⟨.polynomial 5,[5, 180, 192, 181, 20],⟨areaIndex (3,5,7),true,(39183/250000)⟩⟩, .regular ⟨.polynomial 34,[2, 167, 191, 183, 20],⟨areaIndex (1,4,5),true,(116321/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[24, 193, 172, 9, 177, 26, 21],⟨areaIndex (1,2,8),true,(74639/500000)⟩⟩, .regular ⟨.polynomial 35,[1, 194, 162, 10, 178, 8, 22],⟨areaIndex (1,5,8),true,(122317/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[25, 195, 162, 11, 179, 196, 23],⟨areaIndex (1,7,8),true,(54201/500000)⟩⟩, .regular ⟨.polynomial 8,[22, 185, 174, 12, 9, 5, 155],⟨areaIndex (0,2,7),true,(29911/200000)⟩⟩,
   .regular ⟨.polynomial 9,[5, 181, 163, 188, 169, 4, 21],⟨areaIndex (3,5,8),true,(73267/500000)⟩⟩, .regular ⟨.polynomial 12,[1, 199, 179],⟨areaIndex (0,2,3),true,(67111/200000)⟩⟩,
   .regular ⟨.polynomial 14,[199, 18, 1],⟨areaIndex (0,3,5),true,(365717/1000000)⟩⟩, .regular ⟨.polynomial 15,[6, 184, 179],⟨areaIndex (1,2,4),true,(167639/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(167639/500000)⟩, ⟨areaIndex (0,3,5),true,(365717/1000000)⟩, ⟨areaIndex (0,2,3),true,(67111/200000)⟩,
   ⟨areaIndex (3,5,8),true,(73267/500000)⟩, ⟨areaIndex (0,2,7),true,(29911/200000)⟩, ⟨areaIndex (1,7,8),true,(54201/500000)⟩,
   ⟨areaIndex (1,5,8),true,(122317/1000000)⟩, ⟨areaIndex (1,2,8),true,(74639/500000)⟩, ⟨areaIndex (1,4,5),true,(116321/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(39183/250000)⟩, ⟨areaIndex (1,2,3),true,(11347/100000)⟩, ⟨areaIndex (0,1,4),true,(53599/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 37,[185, 5, 168],⟨areaIndex (1,4,7),true,(147201/500000)⟩⟩, .regular ⟨.polynomial 17,[17],⟨areaIndex (0,1,3),false,(78473/125000)⟩⟩,
   .regular ⟨.polynomial 17,[19],⟨areaIndex (0,3,4),false,(319521/500000)⟩⟩, .regular ⟨.polynomial 18,[14],⟨areaIndex (1,3,4),false,(446401/500000)⟩⟩,
   .support 33 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [18, 27] ⟨areaIndex (0,2,5),true,(8071/62500)⟩, .support 19 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [176, 18] ⟨areaIndex (1,3,9),true,(111329/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[4, 196, 208, 24, 17, 2],⟨areaIndex (1,4,7),false,(612403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[5, 197, 209, 25, 215, 167],⟨areaIndex (1,5,7),false,(341513/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[6, 198, 210, 26, 3, 20, 141],⟨areaIndex (2,5,7),false,(29949/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[7, 199, 211, 27, 25, 201],⟨areaIndex (3,4,7),true,(157949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[8, 200, 212, 28, 11, 201],⟨areaIndex (3,5,7),true,(78493/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[4, 179, 16, 196, 219, 211, 25],⟨areaIndex (0,5,8),true,(25257/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(25257/200000)⟩, ⟨areaIndex (3,5,7),true,(78493/500000)⟩, ⟨areaIndex (3,4,7),true,(157949/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(29949/50000)⟩, ⟨areaIndex (1,5,7),false,(341513/500000)⟩, ⟨areaIndex (1,4,7),false,(612403/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(111329/1000000)⟩, ⟨areaIndex (0,2,5),true,(8071/62500)⟩, ⟨areaIndex (1,3,4),false,(446401/500000)⟩,
   ⟨areaIndex (0,3,4),false,(319521/500000)⟩, ⟨areaIndex (0,1,3),false,(78473/125000)⟩, ⟨areaIndex (1,4,7),true,(147201/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[4, 179, 17, 18, 204, 188, 2],⟨areaIndex (3,4,8),true,(93231/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[146, 2, 192, 195, 224, 30, 221],⟨areaIndex (0,1,7),true,(7017/40000)⟩⟩,
   .regular ⟨.polynomial 22,[0, 216, 204],⟨areaIndex (0,1,3),true,(14457/40000)⟩⟩, .regular ⟨.polynomial 24,[216, 214, 2],⟨areaIndex (0,3,4),true,(186231/500000)⟩⟩,
   .regular ⟨.polynomial 25,[217, 4, 19],⟨areaIndex (0,3,5),true,(365819/1000000)⟩⟩, .regular ⟨.polynomial 26,[5, 213, 184],⟨areaIndex (0,5,7),true,(62457/200000)⟩⟩,
   .regular ⟨.polynomial 1,[14, 203, 5],⟨areaIndex (1,3,8),false,(30667/50000)⟩⟩, .regular ⟨.polynomial 29,[230, 27, 227, 19, 155],⟨areaIndex (1,2,5),true,(549/4000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 28, 228, 212, 180],⟨areaIndex (0,1,4),true,(107641/1000000)⟩⟩, .regular ⟨.polynomial 3,[21, 15, 214, 213, 179],⟨areaIndex (1,2,3),true,(113907/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[5, 212, 224, 213, 20],⟨areaIndex (3,5,7),true,(157001/1000000)⟩⟩, .regular ⟨.polynomial 34,[2, 199, 223, 215, 20],⟨areaIndex (1,4,5),true,(116663/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(116663/1000000)⟩, ⟨areaIndex (3,5,7),true,(157001/1000000)⟩, ⟨areaIndex (1,2,3),true,(113907/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(107641/1000000)⟩, ⟨areaIndex (1,2,5),true,(549/4000)⟩, ⟨areaIndex (1,3,8),false,(30667/50000)⟩,
   ⟨areaIndex (0,5,7),true,(62457/200000)⟩, ⟨areaIndex (0,3,5),true,(365819/1000000)⟩, ⟨areaIndex (0,3,4),true,(186231/500000)⟩,
   ⟨areaIndex (0,1,3),true,(14457/40000)⟩, ⟨areaIndex (0,1,7),true,(7017/40000)⟩, ⟨areaIndex (3,4,8),true,(93231/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 30,[24, 225, 204, 9, 209, 26, 21],⟨areaIndex (1,2,8),true,(9389/62500)⟩⟩, .regular ⟨.polynomial 35,[1, 226, 194, 10, 210, 8, 22],⟨areaIndex (1,5,8),true,(61407/500000)⟩⟩,
   .regular ⟨.polynomial 36,[25, 227, 194, 11, 211, 228, 23],⟨areaIndex (1,7,8),true,(108977/1000000)⟩⟩, .regular ⟨.polynomial 8,[22, 217, 206, 12, 9, 5, 187],⟨areaIndex (0,2,7),true,(37473/250000)⟩⟩,
   .regular ⟨.polynomial 9,[5, 213, 195, 220, 201, 4, 21],⟨areaIndex (3,5,8),true,(2939/20000)⟩⟩, .regular ⟨.polynomial 12,[1, 231, 211],⟨areaIndex (0,2,3),true,(83973/250000)⟩⟩,
   .regular ⟨.polynomial 14,[231, 18, 1],⟨areaIndex (0,3,5),true,(73247/200000)⟩⟩, .regular ⟨.polynomial 15,[6, 216, 211],⟨areaIndex (1,2,4),true,(10507/31250)⟩⟩,
   .regular ⟨.polynomial 37,[217, 5, 200],⟨areaIndex (1,4,7),true,(294977/1000000)⟩⟩, .regular ⟨.polynomial 17,[17],⟨areaIndex (0,1,3),false,(313769/500000)⟩⟩,
   .regular ⟨.polynomial 17,[19],⟨areaIndex (0,3,4),false,(25543/40000)⟩⟩, .regular ⟨.polynomial 18,[14],⟨areaIndex (1,3,4),false,(892359/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(892359/1000000)⟩, ⟨areaIndex (0,3,4),false,(25543/40000)⟩, ⟨areaIndex (0,1,3),false,(313769/500000)⟩,
   ⟨areaIndex (1,4,7),true,(294977/1000000)⟩, ⟨areaIndex (1,2,4),true,(10507/31250)⟩, ⟨areaIndex (0,3,5),true,(73247/200000)⟩,
   ⟨areaIndex (0,2,3),true,(83973/250000)⟩, ⟨areaIndex (3,5,8),true,(2939/20000)⟩, ⟨areaIndex (0,2,7),true,(37473/250000)⟩,
   ⟨areaIndex (1,7,8),true,(108977/1000000)⟩, ⟨areaIndex (1,5,8),true,(61407/500000)⟩, ⟨areaIndex (1,2,8),true,(9389/62500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.support 33 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [18, 27] ⟨areaIndex (0,2,5),true,(64719/500000)⟩, .support 19 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [208, 18] ⟨areaIndex (1,3,9),true,(4469/40000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[4, 228, 240, 24, 17, 2],⟨areaIndex (1,4,7),false,(122383/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[5, 229, 241, 25, 247, 199],⟨areaIndex (1,5,7),false,(341453/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[6, 230, 242, 26, 3, 20, 173],⟨areaIndex (2,5,7),false,(299323/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[7, 231, 243, 27, 25, 233],⟨areaIndex (3,4,7),true,(158047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[8, 232, 244, 28, 11, 233],⟨areaIndex (3,5,7),true,(39281/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[4, 211, 16, 228, 251, 243, 25],⟨areaIndex (0,5,8),true,(126327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[4, 211, 17, 18, 236, 220, 2],⟨areaIndex (3,4,8),true,(186543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[178, 2, 224, 227, 256, 30, 253],⟨areaIndex (0,1,7),true,(175569/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[0, 248, 236],⟨areaIndex (0,1,3),true,(361569/1000000)⟩⟩, .regular ⟨.polynomial 24,[248, 246, 2],⟨areaIndex (0,3,4),true,(372543/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(372543/1000000)⟩, ⟨areaIndex (0,1,3),true,(361569/1000000)⟩, ⟨areaIndex (0,1,7),true,(175569/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(186543/1000000)⟩, ⟨areaIndex (0,5,8),true,(126327/1000000)⟩, ⟨areaIndex (3,5,7),true,(39281/250000)⟩,
   ⟨areaIndex (3,4,7),true,(158047/1000000)⟩, ⟨areaIndex (2,5,7),false,(299323/500000)⟩, ⟨areaIndex (1,5,7),false,(341453/500000)⟩,
   ⟨areaIndex (1,4,7),false,(122383/200000)⟩, ⟨areaIndex (1,3,9),true,(4469/40000)⟩, ⟨areaIndex (0,2,5),true,(64719/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 25,[249, 4, 19],⟨areaIndex (0,3,5),true,(366277/1000000)⟩⟩, .regular ⟨.polynomial 26,[5, 245, 216],⟨areaIndex (0,5,7),true,(312327/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[14, 235, 5],⟨areaIndex (1,3,8),false,(38301/62500)⟩⟩, .regular ⟨.polynomial 29,[262, 27, 259, 19, 187],⟨areaIndex (1,2,5),true,(68821/500000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 28, 260, 244, 212],⟨areaIndex (0,1,4),true,(107783/1000000)⟩⟩, .regular ⟨.polynomial 3,[21, 15, 246, 245, 211],⟨areaIndex (1,2,3),true,(57087/500000)⟩⟩,
   .regular ⟨.polynomial 5,[5, 244, 256, 245, 20],⟨areaIndex (3,5,7),true,(157131/1000000)⟩⟩, .regular ⟨.polynomial 34,[2, 231, 255, 247, 20],⟨areaIndex (1,4,5),true,(116769/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[24, 257, 236, 9, 241, 26, 21],⟨areaIndex (1,2,8),true,(75271/500000)⟩⟩, .regular ⟨.polynomial 35,[1, 258, 226, 10, 242, 8, 22],⟨areaIndex (1,5,8),true,(61503/500000)⟩⟩,
   .regular ⟨.polynomial 36,[25, 259, 226, 11, 243, 260, 23],⟨areaIndex (1,7,8),true,(109161/1000000)⟩⟩, .regular ⟨.polynomial 8,[22, 249, 238, 12, 9, 5, 219],⟨areaIndex (0,2,7),true,(3001/20000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(3001/20000)⟩, ⟨areaIndex (1,7,8),true,(109161/1000000)⟩, ⟨areaIndex (1,5,8),true,(61503/500000)⟩,
   ⟨areaIndex (1,2,8),true,(75271/500000)⟩, ⟨areaIndex (1,4,5),true,(116769/1000000)⟩, ⟨areaIndex (3,5,7),true,(157131/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(57087/500000)⟩, ⟨areaIndex (0,1,4),true,(107783/1000000)⟩, ⟨areaIndex (1,2,5),true,(68821/500000)⟩,
   ⟨areaIndex (1,3,8),false,(38301/62500)⟩, ⟨areaIndex (0,5,7),true,(312327/1000000)⟩, ⟨areaIndex (0,3,5),true,(366277/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 9,[5, 245, 227, 252, 233, 4, 21],⟨areaIndex (3,5,8),true,(147103/1000000)⟩⟩, .regular ⟨.polynomial 12,[1, 263, 243],⟨areaIndex (0,2,3),true,(6721/20000)⟩⟩,
   .regular ⟨.polynomial 14,[263, 18, 1],⟨areaIndex (0,3,5),true,(36643/100000)⟩⟩, .regular ⟨.polynomial 15,[6, 248, 243],⟨areaIndex (1,2,4),true,(168271/500000)⟩⟩,
   .regular ⟨.polynomial 37,[249, 5, 232],⟨areaIndex (1,4,7),true,(295161/1000000)⟩⟩, .regular ⟨.polynomial 17,[17],⟨areaIndex (0,1,3),false,(627457/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[19],⟨areaIndex (0,3,4),false,(638431/1000000)⟩⟩, .regular ⟨.polynomial 18,[14],⟨areaIndex (1,3,4),false,(892217/1000000)⟩⟩,
   .support 33 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [18, 27] ⟨areaIndex (0,2,5),true,(129557/1000000)⟩, .support 19 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [240, 18] ⟨areaIndex (1,3,9),true,(27967/250000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[4, 260, 272, 24, 17, 2],⟨areaIndex (1,4,7),false,(305879/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[5, 261, 273, 25, 279, 231],⟨areaIndex (1,5,7),false,(341433/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(341433/500000)⟩, ⟨areaIndex (1,4,7),false,(305879/500000)⟩, ⟨areaIndex (1,3,9),true,(27967/250000)⟩,
   ⟨areaIndex (0,2,5),true,(129557/1000000)⟩, ⟨areaIndex (1,3,4),false,(892217/1000000)⟩, ⟨areaIndex (0,3,4),false,(638431/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(627457/1000000)⟩, ⟨areaIndex (1,4,7),true,(295161/1000000)⟩, ⟨areaIndex (1,2,4),true,(168271/500000)⟩,
   ⟨areaIndex (0,3,5),true,(36643/100000)⟩, ⟨areaIndex (0,2,3),true,(6721/20000)⟩, ⟨areaIndex (3,5,8),true,(147103/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[6, 262, 274, 26, 3, 20, 205],⟨areaIndex (2,5,7),false,(598531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[7, 263, 275, 27, 25, 265],⟨areaIndex (3,4,7),true,(494/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[8, 264, 276, 28, 11, 265],⟨areaIndex (3,5,7),true,(78587/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[4, 243, 16, 260, 283, 275, 25],⟨areaIndex (0,5,8),true,(63171/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[4, 243, 17, 18, 268, 252, 2],⟨areaIndex (3,4,8),true,(186573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[210, 2, 256, 259, 288, 30, 285],⟨areaIndex (0,1,7),true,(175613/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[0, 280, 268],⟨areaIndex (0,1,3),true,(361613/1000000)⟩⟩, .regular ⟨.polynomial 24,[280, 278, 2],⟨areaIndex (0,3,4),true,(372573/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[281, 4, 19],⟨areaIndex (0,3,5),true,(73289/200000)⟩⟩, .regular ⟨.polynomial 26,[5, 277, 248],⟨areaIndex (0,5,7),true,(156171/500000)⟩⟩,
   .regular ⟨.polynomial 1,[14, 267, 5],⟨areaIndex (1,3,8),false,(153161/250000)⟩⟩, .regular ⟨.polynomial 38,[4, 27, 291, 275, 243],⟨areaIndex (0,1,4),true,(107827/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(107827/1000000)⟩, ⟨areaIndex (1,3,8),false,(153161/250000)⟩, ⟨areaIndex (0,5,7),true,(156171/500000)⟩,
   ⟨areaIndex (0,3,5),true,(73289/200000)⟩, ⟨areaIndex (0,3,4),true,(372573/1000000)⟩, ⟨areaIndex (0,1,3),true,(361613/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(175613/1000000)⟩, ⟨areaIndex (3,4,8),true,(186573/1000000)⟩, ⟨areaIndex (0,5,8),true,(63171/500000)⟩,
   ⟨areaIndex (3,5,7),true,(78587/500000)⟩, ⟨areaIndex (3,4,7),true,(494/3125)⟩, ⟨areaIndex (2,5,7),false,(598531/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 3,[20, 14, 277, 276, 242],⟨areaIndex (1,2,3),true,(114267/1000000)⟩⟩, .regular ⟨.polynomial 5,[4, 275, 287, 276, 19],⟨areaIndex (3,5,7),true,(19647/125000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 262, 286, 278, 19],⟨areaIndex (1,4,5),true,(116801/1000000)⟩⟩, .regular ⟨.polynomial 30,[23, 288, 267, 8, 272, 25, 20],⟨areaIndex (1,2,8),true,(37663/250000)⟩⟩,
   .regular ⟨.polynomial 35,[1, 289, 257, 9, 273, 7, 21],⟨areaIndex (1,5,8),true,(12307/100000)⟩⟩, .regular ⟨.polynomial 36,[24, 290, 257, 10, 274, 291, 22],⟨areaIndex (1,7,8),true,(109219/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[21, 280, 269, 11, 8, 5, 250],⟨areaIndex (0,2,7),true,(18763/125000)⟩⟩, .regular ⟨.polynomial 9,[5, 276, 258, 283, 264, 4, 20],⟨areaIndex (3,5,8),true,(9197/62500)⟩⟩,
   .regular ⟨.polynomial 12,[1, 294, 274],⟨areaIndex (0,2,3),true,(42013/125000)⟩⟩, .regular ⟨.polynomial 14,[294, 17, 1],⟨areaIndex (0,3,5),true,(183247/500000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 279, 274],⟨areaIndex (1,2,4),true,(84163/250000)⟩⟩, .regular ⟨.polynomial 37,[280, 5, 263],⟨areaIndex (1,4,7),true,(295219/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(295219/1000000)⟩, ⟨areaIndex (1,2,4),true,(84163/250000)⟩, ⟨areaIndex (0,3,5),true,(183247/500000)⟩,
   ⟨areaIndex (0,2,3),true,(42013/125000)⟩, ⟨areaIndex (3,5,8),true,(9197/62500)⟩, ⟨areaIndex (0,2,7),true,(18763/125000)⟩,
   ⟨areaIndex (1,7,8),true,(109219/1000000)⟩, ⟨areaIndex (1,5,8),true,(12307/100000)⟩, ⟨areaIndex (1,2,8),true,(37663/250000)⟩,
   ⟨areaIndex (1,4,5),true,(116801/1000000)⟩, ⟨areaIndex (3,5,7),true,(19647/125000)⟩, ⟨areaIndex (1,2,3),true,(114267/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 17,[16],⟨areaIndex (0,1,3),false,(627427/1000000)⟩⟩, .regular ⟨.polynomial 17,[18],⟨areaIndex (0,3,4),false,(638387/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[14],⟨areaIndex (1,3,4),false,(892173/1000000)⟩⟩, .support 33 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [17, 26] ⟨areaIndex (0,2,5),true,(64799/500000)⟩,
   .support 19 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [271, 17] ⟨areaIndex (1,3,9),true,(22383/200000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[4, 291, 303, 23, 17, 2],⟨areaIndex (1,4,7),false,(611707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[5, 292, 304, 24, 310, 262],⟨areaIndex (1,5,7),false,(682851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[6, 293, 305, 25, 23, 295],⟨areaIndex (3,4,7),true,(39523/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[7, 294, 306, 26, 10, 295],⟨areaIndex (3,5,7),true,(157191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[3, 273, 15, 290, 313, 305, 23],⟨areaIndex (0,5,8),true,(126347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[3, 273, 16, 17, 298, 282, 2],⟨areaIndex (3,4,8),true,(186583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[240, 2, 286, 289, 318, 28, 315],⟨areaIndex (0,1,7),true,(175627/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(175627/1000000)⟩, ⟨areaIndex (3,4,8),true,(186583/1000000)⟩, ⟨areaIndex (0,5,8),true,(126347/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(157191/1000000)⟩, ⟨areaIndex (3,4,7),true,(39523/250000)⟩, ⟨areaIndex (1,5,7),false,(682851/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(611707/1000000)⟩, ⟨areaIndex (1,3,9),true,(22383/200000)⟩, ⟨areaIndex (0,2,5),true,(64799/500000)⟩,
   ⟨areaIndex (1,3,4),false,(892173/1000000)⟩, ⟨areaIndex (0,3,4),false,(638387/1000000)⟩, ⟨areaIndex (0,1,3),false,(627427/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 22,[0, 310, 298],⟨areaIndex (0,1,3),true,(361627/1000000)⟩⟩, .regular ⟨.polynomial 24,[310, 308, 2],⟨areaIndex (0,3,4),true,(372583/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[311, 4, 18],⟨areaIndex (0,3,5),true,(366499/1000000)⟩⟩, .regular ⟨.polynomial 26,[5, 307, 278],⟨areaIndex (0,5,7),true,(312347/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[13, 297, 5],⟨areaIndex (1,3,8),false,(61259/100000)⟩⟩, .regular ⟨.polynomial 38,[4, 26, 321, 305, 273],⟨areaIndex (0,1,4),true,(337/3125)⟩⟩,
   .regular ⟨.polynomial 3,[19, 13, 307, 306, 272],⟨areaIndex (1,2,3),true,(114299/1000000)⟩⟩, .regular ⟨.polynomial 34,[1, 291, 315, 307, 17],⟨areaIndex (1,4,5),true,(116811/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[21, 317, 296, 7, 301, 23, 18],⟨areaIndex (1,2,8),true,(4709/31250)⟩⟩, .regular ⟨.polynomial 35,[1, 318, 286, 8, 302, 6, 19],⟨areaIndex (1,5,8),true,(12309/100000)⟩⟩,
   .regular ⟨.polynomial 36,[22, 319, 286, 9, 303, 320, 20],⟨areaIndex (1,7,8),true,(109237/1000000)⟩⟩, .regular ⟨.polynomial 8,[19, 309, 298, 10, 7, 4, 279],⟨areaIndex (0,2,7),true,(150123/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(150123/1000000)⟩, ⟨areaIndex (1,7,8),true,(109237/1000000)⟩, ⟨areaIndex (1,5,8),true,(12309/100000)⟩,
   ⟨areaIndex (1,2,8),true,(4709/31250)⟩, ⟨areaIndex (1,4,5),true,(116811/1000000)⟩, ⟨areaIndex (1,2,3),true,(114299/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(337/3125)⟩, ⟨areaIndex (1,3,8),false,(61259/100000)⟩, ⟨areaIndex (0,5,7),true,(312347/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(366499/1000000)⟩, ⟨areaIndex (0,3,4),true,(372583/1000000)⟩, ⟨areaIndex (0,1,3),true,(361627/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 9,[15, 305, 287, 312, 293, 4, 18],⟨areaIndex (3,5,8),true,(4599/31250)⟩⟩, .regular ⟨.polynomial 12,[1, 323, 303],⟨areaIndex (0,2,3),true,(336123/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[323, 16, 1],⟨areaIndex (0,3,5),true,(73303/200000)⟩⟩, .regular ⟨.polynomial 15,[6, 308, 303],⟨areaIndex (1,2,4),true,(21043/62500)⟩⟩,
   .regular ⟨.polynomial 37,[309, 5, 292],⟨areaIndex (1,4,7),true,(295237/1000000)⟩⟩, .regular ⟨.polynomial 17,[15],⟨areaIndex (0,1,3),false,(627417/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[17],⟨areaIndex (0,3,4),false,(638373/1000000)⟩⟩, .regular ⟨.polynomial 18,[13],⟨areaIndex (1,3,4),false,(2788/3125)⟩⟩,
   .support 19 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [299, 15] ⟨areaIndex (1,3,9),true,(11193/100000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[3, 319, 331, 21, 15, 1],⟨areaIndex (1,4,7),false,(152923/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[4, 320, 332, 22, 338, 290],⟨areaIndex (1,5,7),false,(341423/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[5, 321, 333, 23, 21, 323],⟨areaIndex (3,4,7),true,(9881/62500)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(9881/62500)⟩, ⟨areaIndex (1,5,7),false,(341423/500000)⟩, ⟨areaIndex (1,4,7),false,(152923/250000)⟩,
   ⟨areaIndex (1,3,9),true,(11193/100000)⟩, ⟨areaIndex (1,3,4),false,(2788/3125)⟩, ⟨areaIndex (0,3,4),false,(638373/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(627417/1000000)⟩, ⟨areaIndex (1,4,7),true,(295237/1000000)⟩, ⟨areaIndex (1,2,4),true,(21043/62500)⟩,
   ⟨areaIndex (0,3,5),true,(73303/200000)⟩, ⟨areaIndex (0,2,3),true,(336123/1000000)⟩, ⟨areaIndex (3,5,8),true,(4599/31250)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 322, 334, 24, 9, 323],⟨areaIndex (3,5,7),true,(39299/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[3, 301, 14, 318, 341, 333, 21],⟨areaIndex (0,5,8),true,(31587/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[3, 301, 15, 16, 326, 310, 2],⟨areaIndex (3,4,8),true,(186587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[268, 2, 314, 317, 346, 26, 343],⟨areaIndex (0,1,7),true,(175631/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[0, 338, 326],⟨areaIndex (0,1,3),true,(361631/1000000)⟩⟩, .regular ⟨.polynomial 24,[338, 336, 2],⟨areaIndex (0,3,4),true,(372587/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 334, 305],⟨areaIndex (0,5,7),true,(78087/250000)⟩⟩, .regular ⟨.polynomial 38,[2, 23, 347, 331, 299],⟨areaIndex (0,1,4),true,(26961/250000)⟩⟩,
   .regular ⟨.polynomial 3,[16, 11, 333, 332, 298],⟨areaIndex (1,2,3),true,(114309/1000000)⟩⟩, .regular ⟨.polynomial 39,[14, 301, 4, 317, 333],⟨areaIndex (0,3,5),false,(107793/125000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 318, 342, 334, 15],⟨areaIndex (1,4,5),true,(58407/500000)⟩⟩, .regular ⟨.polynomial 30,[19, 344, 323, 6, 328, 21, 16],⟨areaIndex (1,2,8),true,(1507/10000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(1507/10000)⟩, ⟨areaIndex (1,4,5),true,(58407/500000)⟩, ⟨areaIndex (0,3,5),false,(107793/125000)⟩,
   ⟨areaIndex (1,2,3),true,(114309/1000000)⟩, ⟨areaIndex (0,1,4),true,(26961/250000)⟩, ⟨areaIndex (0,5,7),true,(78087/250000)⟩,
   ⟨areaIndex (0,3,4),true,(372587/1000000)⟩, ⟨areaIndex (0,1,3),true,(361631/1000000)⟩, ⟨areaIndex (0,1,7),true,(175631/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(186587/1000000)⟩, ⟨areaIndex (0,5,8),true,(31587/250000)⟩, ⟨areaIndex (3,5,7),true,(39299/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 36,[19, 345, 312, 7, 329, 346, 17],⟨areaIndex (1,7,8),true,(54621/500000)⟩⟩, .regular ⟨.polynomial 9,[12, 330, 312, 337, 318, 2, 15],⟨areaIndex (3,5,8),true,(147173/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[347, 12, 0],⟨areaIndex (0,3,5),true,(366521/1000000)⟩⟩, .regular ⟨.polynomial 15,[3, 332, 327],⟨areaIndex (1,2,4),true,(3367/10000)⟩⟩,
   .regular ⟨.polynomial 40,[338, 3, 321],⟨areaIndex (1,3,8),true,(147621/500000)⟩⟩, .regular ⟨.polynomial 37,[334, 4, 317],⟨areaIndex (1,4,7),true,(147621/500000)⟩⟩,
   .regular ⟨.polynomial 17,[12],⟨areaIndex (0,1,3),false,(627413/1000000)⟩⟩, .regular ⟨.polynomial 18,[11],⟨areaIndex (1,3,4),false,(223039/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[1, 342, 354, 16, 12, 0],⟨areaIndex (1,4,7),false,(611687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, false⟩,[1, 18, 338, 4, 312, 309],⟨areaIndex (3,8,9),false,(627271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[1, 322, 9, 339, 362, 354, 15],⟨areaIndex (0,5,8),true,(126349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[1, 321, 327, 328, 14, 11, 348],⟨areaIndex (1,2,7),true,(104713/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(104713/1000000)⟩, ⟨areaIndex (0,5,8),true,(126349/1000000)⟩, ⟨areaIndex (3,8,9),false,(627271/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(611687/1000000)⟩, ⟨areaIndex (1,3,4),false,(223039/250000)⟩, ⟨areaIndex (0,1,3),false,(627413/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(147621/500000)⟩, ⟨areaIndex (1,3,8),true,(147621/500000)⟩, ⟨areaIndex (1,2,4),true,(3367/10000)⟩,
   ⟨areaIndex (0,3,5),true,(366521/1000000)⟩, ⟨areaIndex (3,5,8),true,(147173/1000000)⟩, ⟨areaIndex (1,7,8),true,(54621/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(366521/1000000)⟩, ⟨areaIndex (0,3,5),false,(107793/125000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(78087/250000)⟩, ⟨areaIndex (0,5,8),true,(126349/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(3367/10000)⟩, ⟨areaIndex (1,2,7),true,(104713/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,4,7),true,(147621/500000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(147173/1000000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state25.contains) = true := by decide +kernel
  intro e he
  exact hb26 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpmStage0
