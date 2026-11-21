module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(161163/250000)), ((21139/200000),(201211/500000)), ((459417/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((3347/8000),(881851/1000000)), ((173771/1000000),(683183/1000000)), ((39739/200000),(645551/1000000)), ((77367/250000),(823157/1000000)), ((71/100),(1)), ((119863/1000000),(279409/500000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,7),false,(736299884311/1000000000000)⟩,
   ⟨areaIndex (2,3,4),false,(430704427/500000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(93778325857/125000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(171615313283/500000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (736299884311/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (430704427/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (82874830239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (93778325857/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (171615313283/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 0 8 1 2 3 5

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 2 3 0 4 7 9

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 3 5 2 4 7 9

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .affine (2,3,4,7)

def clause7 : Clause := [(relation7.index facts true).getD []]

def terms8 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause8 : Clause := [(terms8.index facts).getD []]

theorem clause8_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause8).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms9 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause9 : Clause := [(terms9.index facts).getD []]

theorem clause9_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause9).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms10 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms11 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation12 : Relation := .fan (0,5,7) 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .fan (1,2,3) 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .fan (1,4,7) 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .fan (2,3,8) 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (2,5,7) 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 9 2 3 4 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (1,5,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨2,1,3,5,8⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 7 9 1 2 3 5

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (3,8,9) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,3,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   clause8_holds S hbox hs,
   clause9_holds S hs,
   clause10_holds S hs,
   clause11_holds S hs,
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[54, 37, 52, 40, 12],⟨areaIndex (1,2,5),true,(54857/500000)⟩⟩, .regular ⟨.polynomial 1,[0, 30, 39, 33, 9],⟨areaIndex (2,5,9),true,(53851/500000)⟩⟩,
   .regular ⟨.polynomial 2,[39, 33, 38, 34, 10],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩, .regular ⟨.polynomial 3,[35, 16, 27, 0, 5],⟨areaIndex (3,5,8),true,(109661/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[44, 45, 36, 54, 3, 51, 8],⟨areaIndex (0,2,8),true,(101691/1000000)⟩⟩, .regular ⟨.polynomial 5,[50, 34, 19, 54, 48, 36, 8],⟨areaIndex (0,7,9),true,(97299/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[20, 38, 28, 27, 32, 3, 6],⟨areaIndex (2,4,7),true,(27451/250000)⟩⟩, .regular ⟨.polynomial 7,[38, 0, 27],⟨areaIndex (2,3,4),true,(73951/250000)⟩⟩,
   .regular ⟨.polynomial 8,[29],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 9,[49],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 10,[31],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 11,[39],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,3,4),true,(73951/250000)⟩, ⟨areaIndex (2,4,7),true,(27451/250000)⟩,
   ⟨areaIndex (0,7,9),true,(97299/1000000)⟩, ⟨areaIndex (0,2,8),true,(101691/1000000)⟩, ⟨areaIndex (3,5,8),true,(109661/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(34843/200000)⟩, ⟨areaIndex (2,5,9),true,(53851/500000)⟩, ⟨areaIndex (1,2,5),true,(54857/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[23, 31, 56, 59, 63, 48, 47],⟨areaIndex (1,7,8),true,(7117/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[22, 29, 7, 61, 67, 53, 51],⟨areaIndex (1,2,7),true,(115991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[22, 45, 50, 0, 64, 9, 61],⟨areaIndex (0,7,8),true,(23541/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,4, false⟩,[23, 46, 51, 1, 22, 20],⟨areaIndex (1,4,7),false,(379297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[24, 47, 52, 2, 22, 20],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[25, 48, 53, 3, 7, 6],⟨areaIndex (2,5,7),false,(313263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[2, 33, 5, 52, 70, 64, 60],⟨areaIndex (0,5,8),true,(57901/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[2, 32, 6, 52, 57, 17, 41],⟨areaIndex (2,8,9),true,(4751/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[9, 17, 45, 51, 74, 73, 72],⟨areaIndex (0,1,7),true,(11707/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[10, 17, 45, 51, 75, 74, 73],⟨areaIndex (0,1,8),true,(101023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 35, 45, 46, 14, 43, 42],⟨areaIndex (3,4,8),true,(123103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 36, 46, 47, 55, 20],⟨areaIndex (3,5,8),true,(1031/8000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(1031/8000)⟩, ⟨areaIndex (3,4,8),true,(123103/1000000)⟩, ⟨areaIndex (0,1,8),true,(101023/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(11707/100000)⟩, ⟨areaIndex (2,8,9),true,(4751/50000)⟩, ⟨areaIndex (0,5,8),true,(57901/500000)⟩,
   ⟨areaIndex (2,5,7),false,(313263/500000)⟩, ⟨areaIndex (1,5,7),false,(414383/500000)⟩, ⟨areaIndex (1,4,7),false,(379297/500000)⟩,
   ⟨areaIndex (0,7,8),true,(23541/250000)⟩, ⟨areaIndex (1,2,7),true,(115991/1000000)⟩, ⟨areaIndex (1,7,8),true,(7117/62500)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[25, 38, 40, 44, 64, 63, 62],⟨areaIndex (1,2,7),true,(2857/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[26, 39, 41, 45, 55, 52, 5],⟨areaIndex (2,7,8),true,(23639/200000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 11, 39],⟨areaIndex (0,5,7),true,(151483/500000)⟩⟩, .regular ⟨.polynomial 13,[2, 63, 58],⟨areaIndex (1,2,3),true,(6577/20000)⟩⟩,
   .regular ⟨.polynomial 14,[62, 15, 43],⟨areaIndex (1,4,7),true,(9371/31250)⟩⟩, .regular ⟨.polynomial 15,[60, 3, 46],⟨areaIndex (2,3,8),true,(60839/200000)⟩⟩,
   .regular ⟨.polynomial 16,[54, 4, 43],⟨areaIndex (2,5,7),true,(60839/200000)⟩⟩, .regular ⟨.polynomial 1,[21, 60, 69, 63, 39],⟨areaIndex (2,5,9),true,(130387/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[22, 8, 69, 56, 21],⟨areaIndex (1,5,8),true,(20357/200000)⟩⟩, .regular ⟨.polynomial 4,[5, 14, 65, 11, 23, 80, 37],⟨areaIndex (0,2,8),true,(13547/100000)⟩⟩,
   .regular ⟨.polynomial 6,[48, 66, 56, 55, 60, 31, 25],⟨areaIndex (2,4,7),true,(113567/1000000)⟩⟩, .regular ⟨.polynomial 18,[56, 57, 63, 51, 67, 49, 23],⟨areaIndex (5,7,9),true,(11/80)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(11/80)⟩, ⟨areaIndex (2,4,7),true,(113567/1000000)⟩, ⟨areaIndex (0,2,8),true,(13547/100000)⟩,
   ⟨areaIndex (1,5,8),true,(20357/200000)⟩, ⟨areaIndex (2,5,9),true,(130387/1000000)⟩, ⟨areaIndex (2,5,7),true,(60839/200000)⟩,
   ⟨areaIndex (2,3,8),true,(60839/200000)⟩, ⟨areaIndex (1,4,7),true,(9371/31250)⟩, ⟨areaIndex (1,2,3),true,(6577/20000)⟩,
   ⟨areaIndex (0,5,7),true,(151483/500000)⟩, ⟨areaIndex (2,7,8),true,(23639/200000)⟩, ⟨areaIndex (1,2,7),true,(2857/20000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 7,[67, 1, 56],⟨areaIndex (2,3,4),true,(299567/1000000)⟩⟩, .regular ⟨.polynomial 9,[9],⟨areaIndex (1,2,5),true,(6577/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[49, 15, 82, 85, 17, 74, 9],⟨areaIndex (1,7,8),true,(11979/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[47, 70, 75, 14, 17, 5, 86],⟨areaIndex (0,7,8),true,(49883/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[48, 71, 76, 15, 2, 29],⟨areaIndex (2,5,7),false,(309923/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[25, 56, 2, 75, 93, 87, 14],⟨areaIndex (0,5,8),true,(5937/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[25, 55, 3, 9, 80, 10, 64],⟨areaIndex (2,8,9),true,(98403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[32, 40, 12, 74, 97, 96, 95],⟨areaIndex (0,1,7),true,(29811/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 57, 18, 68, 76, 41],⟨areaIndex (3,5,8),true,(16283/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[46, 59, 61, 65, 15, 72, 2],⟨areaIndex (2,7,8),true,(4881/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[37, 10, 62, 43, 18, 8, 84],⟨areaIndex (1,2,7),true,(10129/62500)⟩⟩, .regular ⟨.polynomial 12,[5, 7, 60],⟨areaIndex (0,5,7),true,(155753/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(155753/500000)⟩, ⟨areaIndex (1,2,7),true,(10129/62500)⟩, ⟨areaIndex (2,7,8),true,(4881/40000)⟩,
   ⟨areaIndex (3,5,8),true,(16283/125000)⟩, ⟨areaIndex (0,1,7),true,(29811/250000)⟩, ⟨areaIndex (2,8,9),true,(98403/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(5937/50000)⟩, ⟨areaIndex (2,5,7),false,(309923/500000)⟩, ⟨areaIndex (0,7,8),true,(49883/500000)⟩,
   ⟨areaIndex (1,7,8),true,(11979/100000)⟩, ⟨areaIndex (1,2,5),true,(6577/20000)⟩, ⟨areaIndex (2,3,4),true,(299567/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 13,[1, 84, 79],⟨areaIndex (1,2,3),true,(10877/31250)⟩⟩, .regular ⟨.polynomial 15,[80, 3, 66],⟨areaIndex (2,3,8),true,(12321/40000)⟩⟩,
   .regular ⟨.polynomial 16,[74, 4, 63],⟨areaIndex (2,5,7),true,(12321/40000)⟩⟩, .regular ⟨.polynomial 1,[13, 80, 89, 83, 59],⟨areaIndex (2,5,9),true,(137067/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[14, 7, 89, 76, 41],⟨areaIndex (1,5,8),true,(27343/250000)⟩⟩, .regular ⟨.polynomial 4,[4, 11, 85, 31, 15, 100, 57],⟨areaIndex (0,2,8),true,(17929/125000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 15, 67],⟨areaIndex (1,5,7),true,(161081/500000)⟩⟩, .regular ⟨.polynomial 9,[6],⟨areaIndex (1,2,5),true,(10877/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[66, 11, 14, 103, 12, 92, 1],⟨areaIndex (1,7,8),true,(60549/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[65, 88, 93, 10, 35, 3, 104],⟨areaIndex (0,7,8),true,(100833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[66, 89, 94, 11, 2, 47],⟨areaIndex (2,5,7),false,(617271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[43, 74, 2, 93, 111, 105, 11],⟨areaIndex (0,5,8),true,(119787/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(119787/1000000)⟩, ⟨areaIndex (2,5,7),false,(617271/1000000)⟩, ⟨areaIndex (0,7,8),true,(100833/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(60549/500000)⟩, ⟨areaIndex (1,2,5),true,(10877/31250)⟩, ⟨areaIndex (1,5,7),true,(161081/500000)⟩,
   ⟨areaIndex (0,2,8),true,(17929/125000)⟩, ⟨areaIndex (1,5,8),true,(27343/250000)⟩, ⟨areaIndex (2,5,9),true,(137067/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(12321/40000)⟩, ⟨areaIndex (2,3,8),true,(12321/40000)⟩, ⟨areaIndex (1,2,3),true,(10877/31250)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[43, 73, 3, 7, 98, 8, 82],⟨areaIndex (2,8,9),true,(99439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[50, 58, 10, 92, 115, 114, 113],⟨areaIndex (0,1,7),true,(59787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 75, 16, 86, 94, 59],⟨areaIndex (3,5,8),true,(16351/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[64, 77, 79, 83, 13, 90, 2],⟨areaIndex (2,7,8),true,(122677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[55, 28, 80, 61, 15, 8, 102],⟨areaIndex (1,2,7),true,(167691/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 7, 78],⟨areaIndex (0,5,7),true,(15681/50000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 102, 97],⟨areaIndex (1,2,3),true,(353691/1000000)⟩⟩, .regular ⟨.polynomial 15,[98, 3, 84],⟨areaIndex (2,3,8),true,(308677/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[92, 4, 81],⟨areaIndex (2,5,7),true,(308677/1000000)⟩⟩, .regular ⟨.polynomial 1,[13, 98, 107, 101, 77],⟨areaIndex (2,5,9),true,(69821/500000)⟩⟩,
   .regular ⟨.polynomial 17,[14, 7, 107, 94, 59],⟨areaIndex (1,5,8),true,(5617/50000)⟩⟩, .regular ⟨.polynomial 4,[4, 11, 103, 49, 15, 118, 75],⟨areaIndex (0,2,8),true,(29257/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(29257/200000)⟩, ⟨areaIndex (1,5,8),true,(5617/50000)⟩, ⟨areaIndex (2,5,9),true,(69821/500000)⟩,
   ⟨areaIndex (2,5,7),true,(308677/1000000)⟩, ⟨areaIndex (2,3,8),true,(308677/1000000)⟩, ⟨areaIndex (1,2,3),true,(353691/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(15681/50000)⟩, ⟨areaIndex (1,2,7),true,(167691/1000000)⟩, ⟨areaIndex (2,7,8),true,(122677/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(16351/125000)⟩, ⟨areaIndex (0,1,7),true,(59787/500000)⟩, ⟨areaIndex (2,8,9),true,(99439/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 19,[1, 15, 85],⟨areaIndex (1,5,7),true,(163219/500000)⟩⟩, .regular ⟨.polynomial 9,[6],⟨areaIndex (1,2,5),true,(353691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[84, 11, 14, 121, 12, 110, 1],⟨areaIndex (1,7,8),true,(24323/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[83, 106, 111, 10, 53, 3, 122],⟨areaIndex (0,7,8),true,(20243/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[84, 107, 112, 11, 2, 65],⟨areaIndex (2,5,7),false,(616517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[61, 92, 2, 111, 129, 123, 11],⟨areaIndex (0,5,8),true,(60023/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[61, 91, 3, 7, 116, 8, 100],⟨areaIndex (2,8,9),true,(24961/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[68, 76, 10, 110, 133, 132, 131],⟨areaIndex (0,1,7),true,(119631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 93, 16, 104, 112, 77],⟨areaIndex (3,5,8),true,(130967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[82, 95, 97, 101, 13, 108, 2],⟨areaIndex (2,7,8),true,(122819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[73, 46, 98, 79, 15, 8, 120],⟨areaIndex (1,2,7),true,(169339/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 7, 96],⟨areaIndex (0,5,7),true,(314261/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(314261/1000000)⟩, ⟨areaIndex (1,2,7),true,(169339/1000000)⟩, ⟨areaIndex (2,7,8),true,(122819/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(130967/1000000)⟩, ⟨areaIndex (0,1,7),true,(119631/1000000)⟩, ⟨areaIndex (2,8,9),true,(24961/250000)⟩,
   ⟨areaIndex (0,5,8),true,(60023/500000)⟩, ⟨areaIndex (2,5,7),false,(616517/1000000)⟩, ⟨areaIndex (0,7,8),true,(20243/200000)⟩,
   ⟨areaIndex (1,7,8),true,(24323/200000)⟩, ⟨areaIndex (1,2,5),true,(353691/1000000)⟩, ⟨areaIndex (1,5,7),true,(163219/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 13,[1, 120, 115],⟨areaIndex (1,2,3),true,(355339/1000000)⟩⟩, .regular ⟨.polynomial 15,[116, 3, 102],⟨areaIndex (2,3,8),true,(308819/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[110, 4, 99],⟨areaIndex (2,5,7),true,(308819/1000000)⟩⟩, .regular ⟨.polynomial 1,[13, 116, 125, 119, 95],⟨areaIndex (2,5,9),true,(35099/250000)⟩⟩,
   .regular ⟨.polynomial 17,[14, 7, 125, 112, 77],⟨areaIndex (1,5,8),true,(56607/500000)⟩⟩, .regular ⟨.polynomial 4,[4, 11, 121, 67, 15, 136, 93],⟨areaIndex (0,2,8),true,(73553/500000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 15, 103],⟨areaIndex (1,5,7),true,(327829/1000000)⟩⟩, .regular ⟨.polynomial 9,[6],⟨areaIndex (1,2,5),true,(355339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[102, 11, 14, 139, 12, 128, 1],⟨areaIndex (1,7,8),true,(7611/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[101, 124, 129, 10, 71, 3, 140],⟨areaIndex (0,7,8),true,(4053/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[102, 125, 130, 11, 2, 83],⟨areaIndex (2,5,7),false,(616297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[79, 110, 2, 129, 147, 141, 11],⟨areaIndex (0,5,8),true,(961/8000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(961/8000)⟩, ⟨areaIndex (2,5,7),false,(616297/1000000)⟩, ⟨areaIndex (0,7,8),true,(4053/40000)⟩,
   ⟨areaIndex (1,7,8),true,(7611/62500)⟩, ⟨areaIndex (1,2,5),true,(355339/1000000)⟩, ⟨areaIndex (1,5,7),true,(327829/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(73553/500000)⟩, ⟨areaIndex (1,5,8),true,(56607/500000)⟩, ⟨areaIndex (2,5,9),true,(35099/250000)⟩,
   ⟨areaIndex (2,5,7),true,(308819/1000000)⟩, ⟨areaIndex (2,3,8),true,(308819/1000000)⟩, ⟨areaIndex (1,2,3),true,(355339/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[79, 109, 3, 7, 134, 8, 118],⟨areaIndex (2,8,9),true,(24991/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[86, 94, 10, 128, 151, 150, 149],⟨areaIndex (0,1,7),true,(119643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 111, 16, 122, 130, 95],⟨areaIndex (3,5,8),true,(65507/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[100, 113, 115, 119, 13, 126, 2],⟨areaIndex (2,7,8),true,(61427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[91, 64, 116, 97, 15, 8, 138],⟨areaIndex (1,2,7),true,(169821/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 7, 114],⟨areaIndex (0,5,7),true,(6289/20000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 138, 133],⟨areaIndex (1,2,3),true,(355821/1000000)⟩⟩, .regular ⟨.polynomial 15,[134, 3, 120],⟨areaIndex (2,3,8),true,(154427/500000)⟩⟩,
   .regular ⟨.polynomial 16,[128, 4, 117],⟨areaIndex (2,5,7),true,(154427/500000)⟩⟩, .regular ⟨.polynomial 1,[13, 134, 143, 137, 113],⟨areaIndex (2,5,9),true,(140617/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[14, 7, 143, 130, 95],⟨areaIndex (1,5,8),true,(11347/100000)⟩⟩, .regular ⟨.polynomial 4,[4, 11, 139, 85, 15, 154, 111],⟨areaIndex (0,2,8),true,(147347/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(147347/1000000)⟩, ⟨areaIndex (1,5,8),true,(11347/100000)⟩, ⟨areaIndex (2,5,9),true,(140617/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(154427/500000)⟩, ⟨areaIndex (2,3,8),true,(154427/500000)⟩, ⟨areaIndex (1,2,3),true,(355821/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(6289/20000)⟩, ⟨areaIndex (1,2,7),true,(169821/1000000)⟩, ⟨areaIndex (2,7,8),true,(61427/500000)⟩,
   ⟨areaIndex (3,5,8),true,(65507/500000)⟩, ⟨areaIndex (0,1,7),true,(119643/1000000)⟩, ⟨areaIndex (2,8,9),true,(24991/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 19,[1, 15, 121],⟨areaIndex (1,5,7),true,(164123/500000)⟩⟩, .regular ⟨.polynomial 9,[6],⟨areaIndex (1,2,5),true,(355821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[120, 11, 14, 157, 12, 146, 1],⟨areaIndex (1,7,8),true,(121823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[119, 142, 147, 10, 89, 3, 158],⟨areaIndex (0,7,8),true,(101357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[120, 143, 148, 11, 2, 101],⟨areaIndex (2,5,7),false,(77029/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[97, 128, 2, 147, 165, 159, 11],⟨areaIndex (0,5,8),true,(30037/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[97, 127, 3, 7, 152, 8, 136],⟨areaIndex (2,8,9),true,(99999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[104, 112, 10, 146, 169, 168, 167],⟨areaIndex (0,1,7),true,(59823/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 129, 16, 140, 148, 113],⟨areaIndex (3,5,8),true,(32757/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[118, 131, 133, 137, 13, 144, 2],⟨areaIndex (2,7,8),true,(122863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[109, 82, 134, 115, 15, 8, 156],⟨areaIndex (1,2,7),true,(84981/500000)⟩⟩, .regular ⟨.polynomial 12,[5, 7, 132],⟨areaIndex (0,5,7),true,(62901/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(62901/200000)⟩, ⟨areaIndex (1,2,7),true,(84981/500000)⟩, ⟨areaIndex (2,7,8),true,(122863/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(32757/250000)⟩, ⟨areaIndex (0,1,7),true,(59823/500000)⟩, ⟨areaIndex (2,8,9),true,(99999/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(30037/250000)⟩, ⟨areaIndex (2,5,7),false,(77029/125000)⟩, ⟨areaIndex (0,7,8),true,(101357/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(121823/1000000)⟩, ⟨areaIndex (1,2,5),true,(355821/1000000)⟩, ⟨areaIndex (1,5,7),true,(164123/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 13,[1, 156, 151],⟨areaIndex (1,2,3),true,(177981/500000)⟩⟩, .regular ⟨.polynomial 15,[152, 3, 138],⟨areaIndex (2,3,8),true,(308863/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[146, 4, 135],⟨areaIndex (2,5,7),true,(308863/1000000)⟩⟩, .regular ⟨.polynomial 1,[13, 152, 161, 155, 131],⟨areaIndex (2,5,9),true,(70341/500000)⟩⟩,
   .regular ⟨.polynomial 17,[14, 7, 161, 148, 113],⟨areaIndex (1,5,8),true,(22709/200000)⟩⟩, .regular ⟨.polynomial 4,[4, 11, 157, 103, 15, 172, 129],⟨areaIndex (0,2,8),true,(73709/500000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 15, 139],⟨areaIndex (1,5,7),true,(20523/62500)⟩⟩, .regular ⟨.polynomial 9,[6],⟨areaIndex (1,2,5),true,(177981/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[138, 11, 14, 175, 12, 164, 1],⟨areaIndex (1,7,8),true,(121837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[137, 160, 165, 10, 107, 3, 176],⟨areaIndex (0,7,8),true,(101367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[138, 161, 166, 11, 2, 119],⟨areaIndex (2,5,7),false,(616213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[115, 146, 2, 165, 183, 177, 11],⟨areaIndex (0,5,8),true,(24031/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(24031/200000)⟩, ⟨areaIndex (2,5,7),false,(616213/1000000)⟩, ⟨areaIndex (0,7,8),true,(101367/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(121837/1000000)⟩, ⟨areaIndex (1,2,5),true,(177981/500000)⟩, ⟨areaIndex (1,5,7),true,(20523/62500)⟩,
   ⟨areaIndex (0,2,8),true,(73709/500000)⟩, ⟨areaIndex (1,5,8),true,(22709/200000)⟩, ⟨areaIndex (2,5,9),true,(70341/500000)⟩,
   ⟨areaIndex (2,5,7),true,(308863/1000000)⟩, ⟨areaIndex (2,3,8),true,(308863/1000000)⟩, ⟨areaIndex (1,2,3),true,(177981/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[115, 145, 3, 7, 170, 8, 154],⟨areaIndex (2,8,9),true,(100009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[122, 130, 10, 164, 187, 186, 185],⟨areaIndex (0,1,7),true,(119647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 147, 16, 158, 166, 131],⟨areaIndex (3,5,8),true,(16379/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[136, 149, 151, 155, 13, 162, 2],⟨areaIndex (2,7,8),true,(61433/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[127, 100, 152, 133, 15, 8, 174],⟨areaIndex (1,2,7),true,(42501/250000)⟩⟩, .regular ⟨.polynomial 12,[5, 7, 150],⟨areaIndex (0,5,7),true,(157261/500000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 174, 169],⟨areaIndex (1,2,3),true,(89001/250000)⟩⟩, .regular ⟨.polynomial 15,[170, 3, 156],⟨areaIndex (2,3,8),true,(154433/500000)⟩⟩,
   .regular ⟨.polynomial 20,[1, 164, 12, 0, 129],⟨areaIndex (1,2,8),true,(3943/25000)⟩⟩, .regular ⟨.polynomial 17,[13, 6, 178, 165, 130],⟨areaIndex (1,5,8),true,(113567/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[3, 10, 174, 120, 14, 189, 146],⟨areaIndex (0,2,8),true,(147439/1000000)⟩⟩, .regular ⟨.polynomial 21,[4, 107, 180, 165, 15, 159, 132],⟨areaIndex (1,7,9),true,(152611/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(152611/1000000)⟩, ⟨areaIndex (0,2,8),true,(147439/1000000)⟩, ⟨areaIndex (1,5,8),true,(113567/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(3943/25000)⟩, ⟨areaIndex (2,3,8),true,(154433/500000)⟩, ⟨areaIndex (1,2,3),true,(89001/250000)⟩,
   ⟨areaIndex (0,5,7),true,(157261/500000)⟩, ⟨areaIndex (1,2,7),true,(42501/250000)⟩, ⟨areaIndex (2,7,8),true,(61433/500000)⟩,
   ⟨areaIndex (3,5,8),true,(16379/125000)⟩, ⟨areaIndex (0,1,7),true,(119647/1000000)⟩, ⟨areaIndex (2,8,9),true,(100009/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 19,[2, 15, 157],⟨areaIndex (1,5,7),true,(82101/250000)⟩⟩, .regular ⟨.polynomial 9,[6],⟨areaIndex (1,2,5),true,(89001/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[156, 11, 14, 193, 12, 182, 1],⟨areaIndex (1,7,8),true,(121841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[155, 178, 183, 10, 125, 4, 194],⟨areaIndex (0,7,8),true,(10137/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[156, 179, 184, 11, 2, 137],⟨areaIndex (2,5,7),false,(616207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[156, 176, 183, 8, 5, 171, 163],⟨areaIndex (7,8,9),true,(20029/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[134, 165, 3, 184, 202, 196, 12],⟨areaIndex (0,5,8),true,(120157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 164, 15, 175, 183, 148],⟨areaIndex (3,5,8),true,(131033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[143, 116, 168, 149, 13, 6, 190],⟨areaIndex (1,2,7),true,(5313/31250)⟩⟩, .regular ⟨.polynomial 12,[2, 5, 166],⟨areaIndex (0,5,7),true,(314527/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 190, 185],⟨areaIndex (1,2,3),true,(22251/62500)⟩⟩, .regular ⟨.polynomial 22,[172, 171, 5],⟨areaIndex (3,8,9),true,(57229/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(57229/200000)⟩, ⟨areaIndex (1,2,3),true,(22251/62500)⟩, ⟨areaIndex (0,5,7),true,(314527/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(5313/31250)⟩, ⟨areaIndex (3,5,8),true,(131033/1000000)⟩, ⟨areaIndex (0,5,8),true,(120157/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(20029/200000)⟩, ⟨areaIndex (2,5,7),false,(616207/1000000)⟩, ⟨areaIndex (0,7,8),true,(10137/100000)⟩,
   ⟨areaIndex (1,7,8),true,(121841/1000000)⟩, ⟨areaIndex (1,2,5),true,(89001/250000)⟩, ⟨areaIndex (1,5,7),true,(82101/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 17,[10, 4, 193, 180, 145],⟨areaIndex (1,5,8),true,(56787/500000)⟩⟩, .regular ⟨.polynomial 4,[2, 6, 189, 135, 11, 204, 161],⟨areaIndex (0,2,8),true,(29489/200000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 11, 171],⟨areaIndex (1,5,7),true,(65683/200000)⟩⟩, .regular ⟨.polynomial 9,[4],⟨areaIndex (1,2,5),true,(22251/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[170, 8, 9, 207, 26, 196, 1],⟨areaIndex (1,7,8),true,(60921/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[169, 192, 197, 8, 139, 3, 208],⟨areaIndex (0,7,8),true,(101371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[146, 177, 1, 196, 214, 208, 8],⟨areaIndex (0,5,8),true,(60079/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[154, 127, 179, 160, 8, 3, 201],⟨areaIndex (1,2,7),true,(170019/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[1, 2, 177],⟨areaIndex (0,5,7),true,(314529/1000000)⟩⟩, .regular ⟨.polynomial 13,[1, 201, 196],⟨areaIndex (1,2,3),true,(356019/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[0, 130, 203, 188, 6, 182, 155],⟨areaIndex (1,7,9),true,(152619/1000000)⟩⟩, .regular ⟨.polynomial 23,[203, 0, 183],⟨areaIndex (1,3,9),true,(338619/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(338619/1000000)⟩, ⟨areaIndex (1,7,9),true,(152619/1000000)⟩, ⟨areaIndex (1,2,3),true,(356019/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(314529/1000000)⟩, ⟨areaIndex (1,2,7),true,(170019/1000000)⟩, ⟨areaIndex (0,5,8),true,(60079/500000)⟩,
   ⟨areaIndex (0,7,8),true,(101371/1000000)⟩, ⟨areaIndex (1,7,8),true,(60921/500000)⟩, ⟨areaIndex (1,2,5),true,(22251/62500)⟩,
   ⟨areaIndex (1,5,7),true,(65683/200000)⟩, ⟨areaIndex (0,2,8),true,(29489/200000)⟩, ⟨areaIndex (1,5,8),true,(56787/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 9,[2],⟨areaIndex (1,2,5),true,(356019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[160, 133, 185, 166, 3, 0, 207],⟨areaIndex (1,2,7),true,(8501/50000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(8501/50000)⟩, ⟨areaIndex (1,2,5),true,(356019/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(314529/1000000)⟩, ⟨areaIndex (1,2,3),true,(356019/1000000)⟩, ⟨areaIndex (1,2,7),true,(8501/50000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(338619/1000000)⟩, ⟨areaIndex (2,3,4),true,(299567/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(57229/200000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state14.contains) = true := by decide +kernel
  intro e he
  exact hb15 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmStage0
