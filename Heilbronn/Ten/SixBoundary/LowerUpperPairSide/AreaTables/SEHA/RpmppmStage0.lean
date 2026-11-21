module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmppmStage0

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
   Bracket.fact (0,4,8) true, Bracket.fact (2,4,7) true, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,7) true, Bracket.fact (0,3,8) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true,
   Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(818980441199/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (818980441199/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (14375809/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation2 : Relation := .fan (2,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 4 3 5 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,5,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,4,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,2,4,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,3,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def terms17 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation22 : Relation := .fan (0,3,8) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (1,2,4) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,3,5) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (3,8,9) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,5,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 4 7 0 1 3 5

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,3,4,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (0,4,5) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,5,7) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 5 0 3 7 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 2 5 0 3 8 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 43, 19],⟨areaIndex (0,5,7),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 40, 19],⟨areaIndex (0,3,8),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 29, 17],⟨areaIndex (2,5,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 2,[3, 30, 28],⟨areaIndex (4,5,7),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[4, 28, 18],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 4,[54, 49, 52, 50, 14],⟨areaIndex (0,2,5),true,(104927/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[55, 34, 0, 43, 14],⟨areaIndex (1,2,5),true,(106419/1000000)⟩⟩, .regular ⟨.polynomial 6,[38, 32, 37, 34, 7],⟨areaIndex (2,3,7),true,(11069/100000)⟩⟩,
   .regular ⟨.polynomial 7,[52, 25, 51, 26, 6],⟨areaIndex (3,5,7),true,(105441/1000000)⟩⟩, .regular ⟨.polynomial 8,[43, 36, 42, 37, 13],⟨areaIndex (4,5,7),true,(116627/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[54, 21, 49, 1, 9],⟨areaIndex (3,5,8),true,(26777/250000)⟩⟩, .regular ⟨.polynomial 10,[39, 22, 35, 1, 8],⟨areaIndex (4,5,8),true,(54191/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(54191/500000)⟩, ⟨areaIndex (3,5,8),true,(26777/250000)⟩, ⟨areaIndex (4,5,7),true,(116627/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(105441/1000000)⟩, ⟨areaIndex (2,3,7),true,(11069/100000)⟩, ⟨areaIndex (1,2,5),true,(106419/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(104927/1000000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (4,5,7),false,(509577/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(695577/1000000)⟩, ⟨areaIndex (0,3,8),false,(694137/1000000)⟩, ⟨areaIndex (0,5,7),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[45, 37, 44, 39, 8],⟨areaIndex (1,2,7),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 12,[24, 44, 30, 41, 2, 40, 8],⟨areaIndex (3,5,7),true,(122943/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[21, 57, 0],⟨areaIndex (0,5,7),false,(332097/500000)⟩⟩, .regular ⟨.polynomial 14,[56, 54, 3],⟨areaIndex (0,4,5),true,(147191/500000)⟩⟩,
   .regular ⟨.polynomial 15,[3, 49, 43],⟨areaIndex (1,2,4),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 16,[9, 40, 34],⟨areaIndex (2,3,8),true,(29669/100000)⟩⟩,
   .regular ⟨.polynomial 17,[46],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 18,[39],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4],⟨areaIndex (0,2,5),true,(147191/500000)⟩⟩, .regular ⟨.polynomial 20,[43],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 20,[52],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 21,[51],⟨areaIndex (2,3,4),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(147191/500000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (2,3,8),true,(29669/100000)⟩, ⟨areaIndex (1,2,4),true,(287837/1000000)⟩, ⟨areaIndex (0,4,5),true,(147191/500000)⟩,
   ⟨areaIndex (0,5,7),false,(332097/500000)⟩, ⟨areaIndex (3,5,7),true,(122943/1000000)⟩, ⟨areaIndex (1,2,7),true,(101837/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[31, 10, 64, 67, 72, 59],⟨areaIndex (1,3,7),true,(47223/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[31, 13, 64, 66, 74, 8, 18],⟨areaIndex (1,2,8),true,(117961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,5, false⟩,[11, 37, 64, 65, 70, 12],⟨areaIndex (3,5,8),true,(114387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[30, 48, 60, 2, 73, 69, 68],⟨areaIndex (0,7,8),true,(56171/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[6, 1, 52, 10, 77, 76, 75],⟨areaIndex (0,1,8),true,(98963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[7, 2, 53, 11, 7],⟨areaIndex (2,3,8),false,(699613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[8, 3, 54, 12, 61, 30],⟨areaIndex (2,4,8),false,(667861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[9, 4, 55, 13, 12, 51, 11],⟨areaIndex (4,8,9),false,(636213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[2, 49, 55, 24, 60, 54, 20],⟨areaIndex (4,5,7),true,(43831/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[33, 0, 58, 60, 33],⟨areaIndex (2,5,7),false,(613253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[3, 47, 57, 61, 63, 54, 50],⟨areaIndex (3,7,9),true,(1189/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 46, 58, 59, 65, 21],⟨areaIndex (3,5,8),true,(123889/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(123889/1000000)⟩, ⟨areaIndex (3,7,9),true,(1189/10000)⟩, ⟨areaIndex (2,5,7),false,(613253/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(43831/250000)⟩, ⟨areaIndex (4,8,9),false,(636213/1000000)⟩, ⟨areaIndex (2,4,8),false,(667861/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(699613/1000000)⟩, ⟨areaIndex (0,1,8),true,(98963/1000000)⟩, ⟨areaIndex (0,7,8),true,(56171/500000)⟩,
   ⟨areaIndex (3,5,8),true,(114387/1000000)⟩, ⟨areaIndex (1,2,8),true,(117961/1000000)⟩, ⟨areaIndex (1,3,7),true,(47223/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[2, 47, 59, 60, 64, 3],⟨areaIndex (4,5,8),true,(131833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[5, 47, 49, 50, 20, 11, 73],⟨areaIndex (1,2,7),true,(125129/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[81, 10, 55],⟨areaIndex (0,3,8),true,(149171/500000)⟩⟩, .regular ⟨.polynomial 23,[1, 72, 66],⟨areaIndex (1,2,4),true,(311129/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[18, 64, 4],⟨areaIndex (2,3,8),false,(690111/1000000)⟩⟩, .regular ⟨.polynomial 3,[41, 65, 4],⟨areaIndex (2,4,8),false,(82093/125000)⟩⟩,
   .regular ⟨.polynomial 25,[59, 7, 52],⟨areaIndex (3,8,9),true,(3049/10000)⟩⟩, .regular ⟨.polynomial 5,[92, 71, 22, 3, 51],⟨areaIndex (1,2,5),true,(88553/500000)⟩⟩,
   .regular ⟨.polynomial 26,[48, 21, 45, 20, 72],⟨areaIndex (1,3,4),false,(730811/1000000)⟩⟩, .regular ⟨.polynomial 27,[24, 9, 89, 69, 23],⟨areaIndex (0,5,8),true,(11137/100000)⟩⟩,
   .regular ⟨.polynomial 12,[57, 77, 63, 74, 10, 73, 4],⟨areaIndex (3,5,7),true,(33147/250000)⟩⟩, .regular ⟨.polynomial 14,[88, 1, 10],⟨areaIndex (0,4,5),true,(336203/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(336203/1000000)⟩, ⟨areaIndex (3,5,7),true,(33147/250000)⟩, ⟨areaIndex (0,5,8),true,(11137/100000)⟩,
   ⟨areaIndex (1,3,4),false,(730811/1000000)⟩, ⟨areaIndex (1,2,5),true,(88553/500000)⟩, ⟨areaIndex (3,8,9),true,(3049/10000)⟩,
   ⟨areaIndex (2,4,8),false,(82093/125000)⟩, ⟨areaIndex (2,3,8),false,(690111/1000000)⟩, ⟨areaIndex (1,2,4),true,(311129/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(149171/500000)⟩, ⟨areaIndex (1,2,7),true,(125129/1000000)⟩, ⟨areaIndex (4,5,8),true,(131833/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[2, 20, 59],⟨areaIndex (0,5,7),true,(39589/125000)⟩⟩, .regular ⟨.polynomial 19,[1],⟨areaIndex (0,2,5),true,(336203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[57, 3, 1, 93, 98, 85],⟨areaIndex (1,3,7),true,(96103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[57, 14, 5, 92, 100, 11, 7],⟨areaIndex (1,2,8),true,(13439/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[7, 73, 85, 1, 23, 13, 93],⟨areaIndex (0,7,8),true,(119889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[31, 17, 77, 35, 34, 73, 33],⟨areaIndex (4,8,9),false,(157793/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[13, 71, 77, 46, 82, 76, 17],⟨areaIndex (4,5,7),true,(180219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[55, 0, 80, 82, 55],⟨areaIndex (2,5,7),false,(304179/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[14, 69, 79, 83, 85, 76, 13],⟨areaIndex (3,7,9),true,(61503/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 68, 80, 81, 87, 10],⟨areaIndex (3,5,8),true,(3159/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[2, 69, 81, 82, 86, 3],⟨areaIndex (4,5,8),true,(66821/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[5, 69, 71, 72, 19, 7, 95],⟨areaIndex (1,2,7),true,(65619/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(65619/500000)⟩, ⟨areaIndex (4,5,8),true,(66821/500000)⟩, ⟨areaIndex (3,5,8),true,(3159/25000)⟩,
   ⟨areaIndex (3,7,9),true,(61503/500000)⟩, ⟨areaIndex (2,5,7),false,(304179/500000)⟩, ⟨areaIndex (4,5,7),true,(180219/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(157793/250000)⟩, ⟨areaIndex (0,7,8),true,(119889/1000000)⟩, ⟨areaIndex (1,2,8),true,(13439/100000)⟩,
   ⟨areaIndex (1,3,7),true,(96103/1000000)⟩, ⟨areaIndex (0,2,5),true,(336203/1000000)⟩, ⟨areaIndex (0,5,7),true,(39589/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 22,[103, 7, 77],⟨areaIndex (0,3,8),true,(305889/1000000)⟩⟩, .regular ⟨.polynomial 23,[1, 94, 88],⟨areaIndex (1,2,4),true,(158619/500000)⟩⟩,
   .regular ⟨.polynomial 24,[40, 86, 4],⟨areaIndex (2,3,8),false,(17191/25000)⟩⟩, .regular ⟨.polynomial 3,[63, 87, 4],⟨areaIndex (2,4,8),false,(130987/200000)⟩⟩,
   .regular ⟨.polynomial 25,[81, 7, 74],⟨areaIndex (3,8,9),true,(154503/500000)⟩⟩, .regular ⟨.polynomial 5,[114, 93, 15, 3, 73],⟨areaIndex (1,2,5),true,(38839/200000)⟩⟩,
   .regular ⟨.polynomial 27,[16, 8, 110, 90, 44],⟨areaIndex (0,5,8),true,(58999/500000)⟩⟩, .regular ⟨.polynomial 12,[78, 98, 84, 95, 9, 94, 3],⟨areaIndex (3,5,7),true,(66653/500000)⟩⟩,
   .regular ⟨.polynomial 14,[109, 1, 9],⟨areaIndex (0,4,5),true,(1077/3125)⟩⟩, .regular ⟨.polynomial 28,[2, 16, 80],⟨areaIndex (0,5,7),true,(330887/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[1],⟨areaIndex (0,2,5),true,(1077/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[78, 3, 1, 114, 119, 106],⟨areaIndex (1,3,7),true,(48113/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(48113/500000)⟩, ⟨areaIndex (0,2,5),true,(1077/3125)⟩, ⟨areaIndex (0,5,7),true,(330887/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(1077/3125)⟩, ⟨areaIndex (3,5,7),true,(66653/500000)⟩, ⟨areaIndex (0,5,8),true,(58999/500000)⟩,
   ⟨areaIndex (1,2,5),true,(38839/200000)⟩, ⟨areaIndex (3,8,9),true,(154503/500000)⟩, ⟨areaIndex (2,4,8),false,(130987/200000)⟩,
   ⟨areaIndex (2,3,8),false,(17191/25000)⟩, ⟨areaIndex (1,2,4),true,(158619/500000)⟩, ⟨areaIndex (0,3,8),true,(305889/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[78, 13, 5, 113, 121, 10, 6],⟨areaIndex (1,2,8),true,(13923/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[28, 94, 106, 1, 44, 12, 114],⟨areaIndex (0,7,8),true,(2417/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[52, 16, 98, 56, 55, 94, 54],⟨areaIndex (4,8,9),false,(314931/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[12, 92, 98, 67, 103, 97, 16],⟨areaIndex (4,5,7),true,(22603/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[76, 0, 101, 103, 76],⟨areaIndex (2,5,7),false,(607753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[13, 90, 100, 104, 106, 97, 12],⟨areaIndex (3,7,9),true,(15459/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 89, 101, 102, 108, 10],⟨areaIndex (3,5,8),true,(31649/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[2, 90, 102, 103, 107, 3],⟨areaIndex (4,5,8),true,(133867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[5, 90, 92, 93, 18, 7, 116],⟨areaIndex (1,2,7),true,(66467/500000)⟩⟩, .regular ⟨.polynomial 22,[124, 7, 98],⟨areaIndex (0,3,8),true,(6137/20000)⟩⟩,
   .regular ⟨.polynomial 23,[1, 115, 109],⟨areaIndex (1,2,4),true,(159467/500000)⟩⟩, .regular ⟨.polynomial 24,[61, 107, 4],⟨areaIndex (2,3,8),false,(171851/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(171851/250000)⟩, ⟨areaIndex (1,2,4),true,(159467/500000)⟩, ⟨areaIndex (0,3,8),true,(6137/20000)⟩,
   ⟨areaIndex (1,2,7),true,(66467/500000)⟩, ⟨areaIndex (4,5,8),true,(133867/1000000)⟩, ⟨areaIndex (3,5,8),true,(31649/250000)⟩,
   ⟨areaIndex (3,7,9),true,(15459/125000)⟩, ⟨areaIndex (2,5,7),false,(607753/1000000)⟩, ⟨areaIndex (4,5,7),true,(22603/125000)⟩,
   ⟨areaIndex (4,8,9),false,(314931/500000)⟩, ⟨areaIndex (0,7,8),true,(2417/20000)⟩, ⟨areaIndex (1,2,8),true,(13923/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 3,[84, 108, 4],⟨areaIndex (2,4,8),false,(65471/100000)⟩⟩, .regular ⟨.polynomial 25,[102, 7, 95],⟨areaIndex (3,8,9),true,(38709/125000)⟩⟩,
   .regular ⟨.polynomial 5,[135, 114, 15, 3, 94],⟨areaIndex (1,2,5),true,(98947/500000)⟩⟩, .regular ⟨.polynomial 27,[16, 8, 131, 111, 65],⟨areaIndex (0,5,8),true,(119263/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[99, 119, 105, 116, 9, 115, 3],⟨areaIndex (3,5,7),true,(26677/200000)⟩⟩, .regular ⟨.polynomial 14,[130, 1, 9],⟨areaIndex (0,4,5),true,(34613/100000)⟩⟩,
   .regular ⟨.polynomial 28,[2, 16, 101],⟨areaIndex (0,5,7),true,(333113/1000000)⟩⟩, .regular ⟨.polynomial 19,[1],⟨areaIndex (0,2,5),true,(34613/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[99, 3, 1, 135, 140, 127],⟨areaIndex (1,3,7),true,(1203/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[99, 13, 5, 134, 142, 10, 6],⟨areaIndex (1,2,8),true,(1403/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[49, 115, 127, 1, 65, 12, 135],⟨areaIndex (0,7,8),true,(30243/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[73, 16, 119, 77, 76, 115, 75],⟨areaIndex (4,8,9),false,(78717/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(78717/125000)⟩, ⟨areaIndex (0,7,8),true,(30243/250000)⟩, ⟨areaIndex (1,2,8),true,(1403/10000)⟩,
   ⟨areaIndex (1,3,7),true,(1203/12500)⟩, ⟨areaIndex (0,2,5),true,(34613/100000)⟩, ⟨areaIndex (0,5,7),true,(333113/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(34613/100000)⟩, ⟨areaIndex (3,5,7),true,(26677/200000)⟩, ⟨areaIndex (0,5,8),true,(119263/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(98947/500000)⟩, ⟨areaIndex (3,8,9),true,(38709/125000)⟩, ⟨areaIndex (2,4,8),false,(65471/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[12, 113, 119, 88, 124, 118, 16],⟨areaIndex (4,5,7),true,(18089/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[97, 0, 122, 124, 97],⟨areaIndex (2,5,7),false,(607687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[13, 111, 121, 125, 127, 118, 12],⟨areaIndex (3,7,9),true,(123777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 110, 122, 123, 129, 10],⟨areaIndex (3,5,8),true,(63311/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[2, 111, 123, 124, 128, 3],⟨areaIndex (4,5,8),true,(33473/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[5, 111, 113, 114, 18, 7, 137],⟨areaIndex (1,2,7),true,(133351/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[145, 7, 119],⟨areaIndex (0,3,8),true,(76743/250000)⟩⟩, .regular ⟨.polynomial 23,[1, 136, 130],⟨areaIndex (1,2,4),true,(319351/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[82, 128, 4],⟨areaIndex (2,3,8),false,(343689/500000)⟩⟩, .regular ⟨.polynomial 3,[105, 129, 4],⟨areaIndex (2,4,8),false,(130937/200000)⟩⟩,
   .regular ⟨.polynomial 25,[123, 7, 116],⟨areaIndex (3,8,9),true,(309777/1000000)⟩⟩, .regular ⟨.polynomial 5,[156, 135, 15, 3, 115],⟨areaIndex (1,2,5),true,(198597/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(198597/1000000)⟩, ⟨areaIndex (3,8,9),true,(309777/1000000)⟩, ⟨areaIndex (2,4,8),false,(130937/200000)⟩,
   ⟨areaIndex (2,3,8),false,(343689/500000)⟩, ⟨areaIndex (1,2,4),true,(319351/1000000)⟩, ⟨areaIndex (0,3,8),true,(76743/250000)⟩,
   ⟨areaIndex (1,2,7),true,(133351/1000000)⟩, ⟨areaIndex (4,5,8),true,(33473/250000)⟩, ⟨areaIndex (3,5,8),true,(63311/500000)⟩,
   ⟨areaIndex (3,7,9),true,(123777/1000000)⟩, ⟨areaIndex (2,5,7),false,(607687/1000000)⟩, ⟨areaIndex (4,5,7),true,(18089/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 27,[16, 8, 152, 132, 86],⟨areaIndex (0,5,8),true,(119481/1000000)⟩⟩, .regular ⟨.polynomial 12,[120, 140, 126, 137, 9, 136, 3],⟨areaIndex (3,5,7),true,(66697/500000)⟩⟩,
   .regular ⟨.polynomial 29,[158, 13, 154, 143, 157, 131, 112],⟨areaIndex (0,4,7),true,(25383/250000)⟩⟩, .regular ⟨.polynomial 30,[154, 0, 132],⟨areaIndex (0,3,4),true,(71883/250000)⟩⟩,
   .regular ⟨.polynomial 14,[153, 3, 11],⟨areaIndex (0,4,5),true,(346373/1000000)⟩⟩, .regular ⟨.polynomial 28,[4, 18, 124],⟨areaIndex (0,5,7),true,(333453/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[1],⟨areaIndex (0,2,5),true,(346373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[122, 5, 1, 158, 163, 150],⟨areaIndex (1,3,7),true,(96241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[122, 15, 7, 157, 165, 12, 8],⟨areaIndex (1,2,8),true,(4391/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[72, 138, 150, 1, 88, 14, 158],⟨areaIndex (0,7,8),true,(30247/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[96, 18, 142, 100, 99, 138, 98],⟨areaIndex (4,8,9),false,(629723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[14, 136, 142, 111, 147, 141, 18],⟨areaIndex (4,5,7),true,(90449/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(90449/500000)⟩, ⟨areaIndex (4,8,9),false,(629723/1000000)⟩, ⟨areaIndex (0,7,8),true,(30247/250000)⟩,
   ⟨areaIndex (1,2,8),true,(4391/31250)⟩, ⟨areaIndex (1,3,7),true,(96241/1000000)⟩, ⟨areaIndex (0,2,5),true,(346373/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(333453/1000000)⟩, ⟨areaIndex (0,4,5),true,(346373/1000000)⟩, ⟨areaIndex (0,3,4),true,(71883/250000)⟩,
   ⟨areaIndex (0,4,7),true,(25383/250000)⟩, ⟨areaIndex (3,5,7),true,(66697/500000)⟩, ⟨areaIndex (0,5,8),true,(119481/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[120, 0, 145, 147, 120],⟨areaIndex (2,5,7),false,(607679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[15, 134, 144, 148, 150, 141, 14],⟨areaIndex (3,7,9),true,(123793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 133, 145, 146, 152, 12],⟨areaIndex (3,5,8),true,(1013/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[2, 134, 146, 147, 151, 3],⟨areaIndex (4,5,8),true,(26779/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[5, 134, 136, 137, 20, 7, 160],⟨areaIndex (1,2,7),true,(26689/200000)⟩⟩, .regular ⟨.polynomial 22,[168, 7, 142],⟨areaIndex (0,3,8),true,(76747/250000)⟩⟩,
   .regular ⟨.polynomial 23,[1, 159, 153],⟨areaIndex (1,2,4),true,(63889/200000)⟩⟩, .regular ⟨.polynomial 24,[105, 151, 4],⟨areaIndex (2,3,8),false,(5499/8000)⟩⟩,
   .regular ⟨.polynomial 3,[128, 152, 4],⟨areaIndex (2,4,8),false,(327341/500000)⟩⟩, .regular ⟨.polynomial 25,[146, 7, 139],⟨areaIndex (3,8,9),true,(309793/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[179, 158, 15, 3, 138],⟨areaIndex (1,2,5),true,(99361/500000)⟩⟩, .regular ⟨.polynomial 31,[176, 151, 19, 160, 107],⟨areaIndex (0,3,9),true,(157293/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(157293/1000000)⟩, ⟨areaIndex (1,2,5),true,(99361/500000)⟩, ⟨areaIndex (3,8,9),true,(309793/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(327341/500000)⟩, ⟨areaIndex (2,3,8),false,(5499/8000)⟩, ⟨areaIndex (1,2,4),true,(63889/200000)⟩,
   ⟨areaIndex (0,3,8),true,(76747/250000)⟩, ⟨areaIndex (1,2,7),true,(26689/200000)⟩, ⟨areaIndex (4,5,8),true,(26779/200000)⟩,
   ⟨areaIndex (3,5,8),true,(1013/8000)⟩, ⟨areaIndex (3,7,9),true,(123793/1000000)⟩, ⟨areaIndex (2,5,7),false,(607679/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 27,[17, 9, 176, 156, 110],⟨areaIndex (0,5,8),true,(29879/250000)⟩⟩, .regular ⟨.polynomial 14,[174, 0, 9],⟨areaIndex (0,4,5),true,(346411/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[0],⟨areaIndex (0,2,5),true,(346411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[141, 11, 2, 176, 184, 8, 4],⟨areaIndex (1,2,8),true,(140551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[91, 157, 169, 20, 107, 10, 177],⟨areaIndex (0,7,8),true,(12099/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[115, 14, 161, 119, 2, 181],⟨areaIndex (0,5,8),true,(119521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[116, 15, 162, 120, 119, 158, 118],⟨areaIndex (4,8,9),false,(629721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[11, 156, 162, 131, 167, 161, 15],⟨areaIndex (4,5,7),true,(180899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[11, 153, 163, 167, 169, 160, 10],⟨areaIndex (3,7,9),true,(30949/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[2, 151, 153, 154, 14, 5, 177],⟨areaIndex (1,2,7),true,(16683/125000)⟩⟩,
   .regular ⟨.polynomial 22,[185, 5, 159],⟨areaIndex (0,3,8),true,(30699/100000)⟩⟩, .regular ⟨.polynomial 32,[184, 5, 19],⟨areaIndex (0,4,5),true,(21651/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(21651/62500)⟩, ⟨areaIndex (0,3,8),true,(30699/100000)⟩, ⟨areaIndex (1,2,7),true,(16683/125000)⟩,
   ⟨areaIndex (3,7,9),true,(30949/250000)⟩, ⟨areaIndex (4,5,7),true,(180899/1000000)⟩, ⟨areaIndex (4,8,9),false,(629721/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(119521/1000000)⟩, ⟨areaIndex (0,7,8),true,(12099/100000)⟩, ⟨areaIndex (1,2,8),true,(140551/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(346411/1000000)⟩, ⟨areaIndex (0,4,5),true,(346411/1000000)⟩, ⟨areaIndex (0,5,8),true,(29879/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 23,[2, 177, 171],⟨areaIndex (1,2,4),true,(39933/125000)⟩⟩, .regular ⟨.polynomial 25,[162, 4, 155],⟨areaIndex (3,8,9),true,(77449/250000)⟩⟩,
   .regular ⟨.polynomial 5,[195, 174, 11, 1, 154],⟨areaIndex (1,2,5),true,(198743/1000000)⟩⟩, .regular ⟨.polynomial 19,[3],⟨areaIndex (0,2,5),true,(21651/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[154, 24, 10, 189, 197, 3, 1],⟨areaIndex (1,2,8),true,(70279/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[127, 26, 173, 131, 1, 193],⟨areaIndex (0,5,8),true,(59761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[11, 160, 162, 163, 5, 1, 186],⟨areaIndex (1,2,7),true,(33367/250000)⟩⟩, .regular ⟨.polynomial 32,[192, 1, 27],⟨areaIndex (0,4,5),true,(346417/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 15, 163],⟨areaIndex (0,5,7),true,(41689/125000)⟩⟩, .regular ⟨.polynomial 23,[2, 186, 180],⟨areaIndex (1,2,4),true,(79867/250000)⟩⟩,
   .regular ⟨.polynomial 5,[203, 182, 6, 0, 162],⟨areaIndex (1,2,5),true,(198747/1000000)⟩⟩, .regular ⟨.polynomial 34,[0, 184, 191, 185, 160],⟨areaIndex (2,5,9),true,(119633/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(119633/1000000)⟩, ⟨areaIndex (1,2,5),true,(198747/1000000)⟩, ⟨areaIndex (1,2,4),true,(79867/250000)⟩,
   ⟨areaIndex (0,5,7),true,(41689/125000)⟩, ⟨areaIndex (0,4,5),true,(346417/1000000)⟩, ⟨areaIndex (1,2,7),true,(33367/250000)⟩,
   ⟨areaIndex (0,5,8),true,(59761/500000)⟩, ⟨areaIndex (1,2,8),true,(70279/500000)⟩, ⟨areaIndex (0,2,5),true,(21651/62500)⟩,
   ⟨areaIndex (1,2,5),true,(198743/1000000)⟩, ⟨areaIndex (3,8,9),true,(77449/250000)⟩, ⟨areaIndex (1,2,4),true,(39933/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 35,[199, 0, 15, 8, 24, 181, 134],⟨areaIndex (0,7,9),true,(107933/1000000)⟩⟩, .regular ⟨.polynomial 36,[14, 1, 11, 9, 25, 181, 135],⟨areaIndex (0,8,9),true,(87471/500000)⟩⟩,
   .regular ⟨.polynomial 19,[6],⟨areaIndex (0,2,5),true,(346417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[165, 35, 9, 200, 208, 5, 4],⟨areaIndex (1,2,8),true,(1757/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[21, 170, 172, 173, 6, 0, 196],⟨areaIndex (1,2,7),true,(133469/1000000)⟩⟩, .regular ⟨.polynomial 23,[0, 194, 188],⟨areaIndex (1,2,4),true,(319469/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(319469/1000000)⟩, ⟨areaIndex (1,2,7),true,(133469/1000000)⟩, ⟨areaIndex (1,2,8),true,(1757/12500)⟩,
   ⟨areaIndex (0,2,5),true,(346417/1000000)⟩, ⟨areaIndex (0,8,9),true,(87471/500000)⟩, ⟨areaIndex (0,7,9),true,(107933/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(346417/1000000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(30699/100000)⟩, ⟨areaIndex (0,4,5),true,(346417/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(41689/125000)⟩, ⟨areaIndex (0,5,8),true,(59761/500000)⟩,
   ⟨areaIndex (0,7,8),true,(12099/100000)⟩, ⟨areaIndex (0,7,9),true,(107933/1000000)⟩, ⟨areaIndex (0,8,9),true,(87471/500000)⟩,
   ⟨areaIndex (1,2,4),true,(319469/1000000)⟩, ⟨areaIndex (1,2,7),true,(133469/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(77449/250000)⟩, ⟨areaIndex (4,5,7),true,(180899/1000000)⟩, ⟨areaIndex (4,5,8),true,(26779/200000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state13.contains) = true := by decide +kernel
  intro e he
  exact hb14 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmppmStage0
