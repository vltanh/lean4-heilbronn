module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(631243/1000000)), ((21139/200000),(201211/500000)), ((206651/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((66159/200000),(849749/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((454911/1000000),(862817/1000000)), ((119863/1000000),(38929/62500)), ((119471/1000000),(643569/1000000)), ((7061/20000),(89589/100000)), ((71/100),(1)), ((119863/1000000),(368199/500000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(222763191549/250000000000)⟩, ⟨areaIndex (2,4,5),false,(215571822623/250000000000)⟩, ⟨areaIndex (2,3,5),false,(480781457/500000000)⟩,
   ⟨areaIndex (2,3,4),false,(661531849/1000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,9),false,(142839488259/250000000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(747895535613/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(371106841727/500000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(66159/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(361220033799/1000000000000)⟩,
   ⟨areaIndex (0,2,3),true,(80202401449/250000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (222763191549/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (215571822623/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (661531849/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (142839488259/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (747895535613/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (371106841727/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (66159/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (361220033799/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (80202401449/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation1 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 0 8 1 2 3 5

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 0 8 2 3 4 5

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 5 1 3 7 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 3 4 1 2 7 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 3 5 0 2 4 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 7 9 1 2 3 5

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 7 9 2 3 4 5

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (0,3,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,2,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,3,4,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,4,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,5,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def terms17 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[(4,5,7),(5,7,9)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(4,5,9)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 4) (c := 3) (d := 9) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms19 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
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

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (0,2,3) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,4,5) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,3,4) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,4,5) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (3,5,7) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (4,5,7) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨5,0,4,7,8⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 2 5 0 3 4 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 4 8 0 2 3 5

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,2,3,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,4,5,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,4,5,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   clause17_holds S hbox hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   clause38_holds S hs,
   clause39_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[43, 29, 41, 32, 9],⟨areaIndex (1,2,5),true,(55449/500000)⟩⟩, .regular ⟨.polynomial 1,[40, 21, 39, 24, 4],⟨areaIndex (0,2,7),true,(95881/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[26, 22, 25, 23, 5],⟨areaIndex (2,5,7),true,(36017/250000)⟩⟩, .regular ⟨.polynomial 3,[35, 21, 32, 28, 5],⟨areaIndex (1,3,4),true,(101417/500000)⟩⟩,
   .regular ⟨.polynomial 4,[28, 20, 26, 22, 7],⟨areaIndex (3,5,9),true,(55319/500000)⟩⟩, .regular ⟨.polynomial 5,[37, 38, 29, 45, 4, 42, 9],⟨areaIndex (0,2,8),true,(101803/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[31, 39, 24, 0, 30, 40, 7],⟨areaIndex (0,3,8),true,(1449/12500)⟩⟩, .regular ⟨.polynomial 7,[21, 6, 33, 31, 35, 4, 7],⟨areaIndex (1,3,7),true,(24761/250000)⟩⟩,
   .regular ⟨.polynomial 8,[39, 24, 27, 4, 34, 33, 13],⟨areaIndex (3,4,7),true,(18713/200000)⟩⟩, .regular ⟨.polynomial 9,[47, 24, 43, 33, 3, 27, 17],⟨areaIndex (2,4,8),true,(122257/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[34, 36, 39, 29, 9, 24, 16],⟨areaIndex (5,7,9),true,(47269/250000)⟩⟩, .regular ⟨.polynomial 11,[36, 0, 29, 30, 32, 25, 13],⟨areaIndex (4,7,9),true,(95849/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(95849/1000000)⟩, ⟨areaIndex (5,7,9),true,(47269/250000)⟩, ⟨areaIndex (2,4,8),true,(122257/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(18713/200000)⟩, ⟨areaIndex (1,3,7),true,(24761/250000)⟩, ⟨areaIndex (0,3,8),true,(1449/12500)⟩,
   ⟨areaIndex (0,2,8),true,(101803/1000000)⟩, ⟨areaIndex (3,5,9),true,(55319/500000)⟩, ⟨areaIndex (1,3,4),true,(101417/500000)⟩,
   ⟨areaIndex (2,5,7),true,(36017/250000)⟩, ⟨areaIndex (0,2,7),true,(95881/1000000)⟩, ⟨areaIndex (1,2,5),true,(55449/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[5, 45, 27],⟨areaIndex (0,3,5),true,(1887/6250)⟩⟩, .regular ⟨.polynomial 13,[44, 5, 36],⟨areaIndex (1,2,3),true,(71261/250000)⟩⟩,
   .regular ⟨.polynomial 14,[37, 34, 5],⟨areaIndex (2,3,4),true,(55913/200000)⟩⟩, .regular ⟨.polynomial 15,[35, 34, 3],⟨areaIndex (2,4,9),true,(281849/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[13, 16, 35],⟨areaIndex (5,7,9),false,(130797/200000)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (2,4,5),false,(718151/1000000)⟩⟩,
   .support 18 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [31, 1] ⟨areaIndex (4,5,9),true,(629/6250)⟩, .regular ⟨.polynomial 19,[5],⟨areaIndex (1,2,5),true,(71261/250000)⟩⟩,
   .regular ⟨.polynomial 20,[55],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 21,[39],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 21,[46],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[30, 35, 56, 57, 65, 19, 52],⟨areaIndex (1,3,8),true,(114623/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(114623/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(71261/250000)⟩, ⟨areaIndex (4,5,9),true,(629/6250)⟩,
   ⟨areaIndex (2,4,5),false,(718151/1000000)⟩, ⟨areaIndex (5,7,9),false,(130797/200000)⟩, ⟨areaIndex (2,4,9),true,(281849/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(55913/200000)⟩, ⟨areaIndex (1,2,3),true,(71261/250000)⟩, ⟨areaIndex (0,3,5),true,(1887/6250)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[31, 36, 57, 58, 63, 9, 48],⟨areaIndex (2,3,8),true,(84057/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[32, 37, 58, 59, 23, 45, 22],⟨areaIndex (2,7,8),true,(24927/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[33, 38, 59, 60, 62, 42, 21],⟨areaIndex (3,8,9),true,(95193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[32, 46, 53, 58, 69, 66, 63],⟨areaIndex (0,3,7),true,(142817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[33, 47, 54, 59, 24, 13, 44],⟨areaIndex (3,4,7),true,(35311/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[34, 48, 55, 60, 5, 4, 2],⟨areaIndex (3,7,8),true,(78123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[35, 49, 56, 61, 57, 20, 41],⟨areaIndex (4,7,8),true,(48881/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[34, 2, 51, 54, 10, 18, 66],⟨areaIndex (0,5,7),true,(141111/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[35, 3, 52, 55, 10, 50],⟨areaIndex (3,5,7),false,(638909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[36, 4, 53, 56, 15, 10],⟨areaIndex (4,5,7),false,(2237/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[37, 5, 54, 57, 34, 29, 15],⟨areaIndex (5,7,9),false,(305409/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 45, 5, 50, 59, 32],⟨areaIndex (2,5,8),true,(121989/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(121989/1000000)⟩, ⟨areaIndex (5,7,9),false,(305409/500000)⟩, ⟨areaIndex (4,5,7),false,(2237/4000)⟩,
   ⟨areaIndex (3,5,7),false,(638909/1000000)⟩, ⟨areaIndex (0,5,7),true,(141111/500000)⟩, ⟨areaIndex (4,7,8),true,(48881/500000)⟩,
   ⟨areaIndex (3,7,8),true,(78123/500000)⟩, ⟨areaIndex (3,4,7),true,(35311/250000)⟩, ⟨areaIndex (0,3,7),true,(142817/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(95193/1000000)⟩, ⟨areaIndex (2,7,8),true,(24927/250000)⟩, ⟨areaIndex (2,3,8),true,(84057/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[2, 46, 5, 48, 71, 4],⟨areaIndex (0,5,8),true,(93327/1000000)⟩⟩, .regular ⟨.polynomial 22,[11, 47],⟨areaIndex (2,3,5),true,(349779/500000)⟩⟩,
   .regular ⟨.polynomial 23,[36, 10, 61],⟨areaIndex (0,2,3),true,(165849/500000)⟩⟩, .regular ⟨.polynomial 24,[73, 2, 51],⟨areaIndex (0,4,5),true,(279327/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[63, 60, 11],⟨areaIndex (2,3,4),true,(81811/250000)⟩⟩, .regular ⟨.polynomial 26,[31, 5, 53],⟨areaIndex (2,4,5),true,(168623/500000)⟩⟩,
   .regular ⟨.polynomial 27,[57, 12, 52],⟨areaIndex (3,5,7),true,(171123/500000)⟩⟩, .regular ⟨.polynomial 28,[55, 12, 53],⟨areaIndex (4,5,7),true,(141881/500000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 64, 82, 67, 47],⟨areaIndex (0,2,7),true,(24353/250000)⟩⟩, .regular ⟨.polynomial 2,[7, 65, 68, 3, 48],⟨areaIndex (2,5,7),true,(36439/250000)⟩⟩,
   .regular ⟨.polynomial 3,[32, 64, 75, 5, 24],⟨areaIndex (1,3,4),true,(61973/250000)⟩⟩, .regular ⟨.polynomial 29,[76, 61, 39, 42, 14],⟨areaIndex (1,3,9),true,(105369/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(105369/1000000)⟩, ⟨areaIndex (1,3,4),true,(61973/250000)⟩, ⟨areaIndex (2,5,7),true,(36439/250000)⟩,
   ⟨areaIndex (0,2,7),true,(24353/250000)⟩, ⟨areaIndex (4,5,7),true,(141881/500000)⟩, ⟨areaIndex (3,5,7),true,(171123/500000)⟩,
   ⟨areaIndex (2,4,5),true,(168623/500000)⟩, ⟨areaIndex (2,3,4),true,(81811/250000)⟩, ⟨areaIndex (0,4,5),true,(279327/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(165849/500000)⟩, ⟨areaIndex (2,3,5),true,(349779/500000)⟩, ⟨areaIndex (0,5,8),true,(93327/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 4,[10, 64, 70, 66, 51],⟨areaIndex (3,5,9),true,(5571/50000)⟩⟩, .regular ⟨.polynomial 30,[87, 67, 9, 8, 31],⟨areaIndex (0,3,4),true,(8703/50000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 60, 18, 62, 16],⟨areaIndex (0,5,8),true,(46691/500000)⟩⟩, .regular ⟨.polynomial 32,[13, 61, 5, 66, 18],⟨areaIndex (2,5,8),true,(30761/250000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 0, 69, 31, 86, 14, 34],⟨areaIndex (0,3,8),true,(2446/15625)⟩⟩, .regular ⟨.polynomial 7,[67, 33, 79, 15, 5, 7, 53],⟨areaIndex (1,3,7),true,(119999/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[15, 66, 16, 88, 33, 71, 62],⟨areaIndex (2,4,8),true,(8653/62500)⟩⟩, .regular ⟨.polynomial 35,[10, 27, 78],⟨areaIndex (0,2,3),true,(333229/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[3, 5, 71],⟨areaIndex (0,3,5),true,(171463/500000)⟩⟩, .regular ⟨.polynomial 36,[91, 6, 69],⟨areaIndex (0,4,5),true,(139691/500000)⟩⟩,
   .regular ⟨.polynomial 13,[89, 4, 81],⟨areaIndex (1,2,3),true,(305999/1000000)⟩⟩, .regular ⟨.polynomial 37,[4, 7, 71],⟨areaIndex (2,4,5),true,(88623/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(88623/250000)⟩, ⟨areaIndex (1,2,3),true,(305999/1000000)⟩, ⟨areaIndex (0,4,5),true,(139691/500000)⟩,
   ⟨areaIndex (0,3,5),true,(171463/500000)⟩, ⟨areaIndex (0,2,3),true,(333229/1000000)⟩, ⟨areaIndex (2,4,8),true,(8653/62500)⟩,
   ⟨areaIndex (1,3,7),true,(119999/1000000)⟩, ⟨areaIndex (0,3,8),true,(2446/15625)⟩, ⟨areaIndex (2,5,8),true,(30761/250000)⟩,
   ⟨areaIndex (0,5,8),true,(46691/500000)⟩, ⟨areaIndex (0,3,4),true,(8703/50000)⟩, ⟨areaIndex (3,5,9),true,(5571/50000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.support 18 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [16, 25] ⟨areaIndex (4,5,9),true,(114331/1000000)⟩, .regular ⟨.polynomial 19,[2],⟨areaIndex (1,2,5),true,(305999/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (0,2,5),true,(139691/500000)⟩⟩, .regular ⟨.polynomial 21,[25],⟨areaIndex (3,4,5),false,(150221/500000)⟩⟩,
   .regular ⟨.polynomial 38,[23],⟨areaIndex (2,4,5),false,(168189/250000)⟩⟩, .regular ⟨.polynomial 38,[5],⟨areaIndex (2,3,4),false,(161377/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[73, 78, 15, 100, 21, 86, 20],⟨areaIndex (2,7,8),true,(25027/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[74, 79, 16, 101, 39, 38, 24],⟨areaIndex (3,7,8),true,(166433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[74, 91, 14, 99, 95, 13, 85],⟨areaIndex (4,7,8),true,(50429/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[74, 88, 95, 100, 111, 13, 105],⟨areaIndex (0,3,7),true,(144839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[75, 89, 96, 101, 23, 29, 86],⟨areaIndex (3,4,7),true,(156339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[5, 0, 91, 94, 15, 109],⟨areaIndex (0,2,7),true,(100051/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(100051/1000000)⟩, ⟨areaIndex (3,4,7),true,(156339/1000000)⟩, ⟨areaIndex (0,3,7),true,(144839/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(50429/500000)⟩, ⟨areaIndex (3,7,8),true,(166433/1000000)⟩, ⟨areaIndex (2,7,8),true,(25027/250000)⟩,
   ⟨areaIndex (2,3,4),false,(161377/250000)⟩, ⟨areaIndex (2,4,5),false,(168189/250000)⟩, ⟨areaIndex (3,4,5),false,(150221/500000)⟩,
   ⟨areaIndex (0,2,5),true,(139691/500000)⟩, ⟨areaIndex (1,2,5),true,(305999/1000000)⟩, ⟨areaIndex (4,5,9),true,(114331/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[6, 1, 92, 95, 9, 15, 14],⟨areaIndex (0,5,7),true,(36067/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 2, 93, 96, 35, 13],⟨areaIndex (2,5,7),true,(151859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 3, 94, 97, 52, 92],⟨areaIndex (3,5,7),false,(316127/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 4, 95, 98, 10, 11],⟨areaIndex (4,5,7),false,(522191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[10, 5, 96, 99, 76, 27, 15],⟨areaIndex (5,7,9),false,(37611/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 87, 9, 92, 21, 14, 5],⟨areaIndex (0,2,8),true,(45389/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 88, 10, 93, 40, 4],⟨areaIndex (2,5,8),true,(125237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[3, 89, 10, 91, 21, 6],⟨areaIndex (0,5,8),true,(101143/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[13, 90],⟨areaIndex (2,3,5),true,(349979/500000)⟩⟩, .regular ⟨.polynomial 23,[9, 11, 104],⟨areaIndex (0,2,3),true,(33789/100000)⟩⟩,
   .regular ⟨.polynomial 24,[116, 2, 94],⟨areaIndex (0,4,5),true,(287143/1000000)⟩⟩, .regular ⟨.polynomial 25,[106, 103, 12],⟨areaIndex (2,3,4),true,(342339/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(342339/1000000)⟩, ⟨areaIndex (0,4,5),true,(287143/1000000)⟩, ⟨areaIndex (0,2,3),true,(33789/100000)⟩,
   ⟨areaIndex (2,3,5),true,(349979/500000)⟩, ⟨areaIndex (0,5,8),true,(101143/1000000)⟩, ⟨areaIndex (2,5,8),true,(125237/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(45389/250000)⟩, ⟨areaIndex (5,7,9),false,(37611/62500)⟩, ⟨areaIndex (4,5,7),false,(522191/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(316127/500000)⟩, ⟨areaIndex (2,5,7),true,(151859/1000000)⟩, ⟨areaIndex (0,5,7),true,(36067/125000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 26,[29, 5, 96],⟨areaIndex (2,4,5),true,(71337/200000)⟩⟩, .regular ⟨.polynomial 27,[100, 17, 95],⟨areaIndex (3,5,7),true,(352433/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[98, 17, 96],⟨areaIndex (4,5,7),true,(143429/500000)⟩⟩, .regular ⟨.polynomial 1,[5, 107, 125, 110, 21],⟨areaIndex (0,2,7),true,(50361/500000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 108, 111, 3, 22],⟨areaIndex (2,5,7),true,(152233/1000000)⟩⟩, .regular ⟨.polynomial 3,[30, 107, 118, 5, 67],⟨areaIndex (1,3,4),true,(8129/31250)⟩⟩,
   .regular ⟨.polynomial 29,[119, 104, 36, 41, 15],⟨areaIndex (1,3,9),true,(55147/500000)⟩⟩, .regular ⟨.polynomial 4,[10, 107, 113, 109, 25],⟨areaIndex (3,5,9),true,(114243/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 102, 19, 104, 16],⟨areaIndex (0,5,8),true,(4101/40000)⟩⟩, .regular ⟨.polynomial 32,[12, 103, 4, 108, 18],⟨areaIndex (2,5,8),true,(125351/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[10, 1, 112, 16, 13, 128, 29],⟨areaIndex (0,3,8),true,(174029/1000000)⟩⟩, .regular ⟨.polynomial 7,[109, 33, 121, 14, 4, 6, 95],⟨areaIndex (1,3,7),true,(24767/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(24767/200000)⟩, ⟨areaIndex (0,3,8),true,(174029/1000000)⟩, ⟨areaIndex (2,5,8),true,(125351/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(4101/40000)⟩, ⟨areaIndex (3,5,9),true,(114243/1000000)⟩, ⟨areaIndex (1,3,9),true,(55147/500000)⟩,
   ⟨areaIndex (1,3,4),true,(8129/31250)⟩, ⟨areaIndex (2,5,7),true,(152233/1000000)⟩, ⟨areaIndex (0,2,7),true,(50361/500000)⟩,
   ⟨areaIndex (4,5,7),true,(143429/500000)⟩, ⟨areaIndex (3,5,7),true,(352433/1000000)⟩, ⟨areaIndex (2,4,5),true,(71337/200000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 34,[14, 108, 15, 130, 33, 113, 104],⟨areaIndex (2,4,8),true,(27837/200000)⟩⟩, .regular ⟨.polynomial 35,[9, 27, 120],⟨areaIndex (0,2,3),true,(338561/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[3, 5, 113],⟨areaIndex (0,3,5),true,(184777/500000)⟩⟩, .regular ⟨.polynomial 36,[133, 6, 111],⟨areaIndex (0,4,5),true,(11541/40000)⟩⟩,
   .regular ⟨.polynomial 13,[131, 4, 123],⟨areaIndex (1,2,3),true,(61967/200000)⟩⟩, .regular ⟨.polynomial 37,[4, 7, 113],⟨areaIndex (2,4,5),true,(11173/31250)⟩⟩,
   .regular ⟨.polynomial 39,[41],⟨areaIndex (2,5,9),false,(885669/1000000)⟩⟩, .support 18 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [16, 26] ⟨areaIndex (4,5,9),true,(59057/500000)⟩,
   .regular ⟨.polynomial 19,[3],⟨areaIndex (1,2,5),true,(61967/200000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (0,2,5),true,(11541/40000)⟩⟩,
   .regular ⟨.polynomial 21,[25],⟨areaIndex (3,4,5),false,(150021/500000)⟩⟩, .regular ⟨.polynomial 38,[23],⟨areaIndex (2,4,5),false,(657661/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(657661/1000000)⟩, ⟨areaIndex (3,4,5),false,(150021/500000)⟩, ⟨areaIndex (0,2,5),true,(11541/40000)⟩,
   ⟨areaIndex (1,2,5),true,(61967/200000)⟩, ⟨areaIndex (4,5,9),true,(59057/500000)⟩, ⟨areaIndex (2,5,9),false,(885669/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(11173/31250)⟩, ⟨areaIndex (1,2,3),true,(61967/200000)⟩, ⟨areaIndex (0,4,5),true,(11541/40000)⟩,
   ⟨areaIndex (0,3,5),true,(184777/500000)⟩, ⟨areaIndex (0,2,3),true,(338561/1000000)⟩, ⟨areaIndex (2,4,8),true,(27837/200000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 38,[6],⟨areaIndex (2,3,4),false,(20077/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[116, 121, 16, 143, 21, 129, 20],⟨areaIndex (2,7,8),true,(4053/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[117, 122, 17, 144, 40, 39, 24],⟨areaIndex (3,7,8),true,(172229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[117, 134, 15, 142, 138, 14, 128],⟨areaIndex (4,7,8),true,(101241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[117, 131, 138, 143, 154, 14, 148],⟨areaIndex (0,3,7),true,(145707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[118, 132, 139, 144, 23, 29, 129],⟨areaIndex (3,4,7),true,(40197/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[5, 0, 134, 137, 16, 152],⟨areaIndex (0,2,7),true,(6331/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[6, 1, 135, 138, 9, 16, 15],⟨areaIndex (0,5,7),true,(150127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 2, 136, 139, 35, 14],⟨areaIndex (2,5,7),true,(153077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 3, 137, 140, 95, 135],⟨areaIndex (3,5,7),false,(78869/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 4, 138, 141, 10, 11],⟨areaIndex (4,5,7),false,(255347/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[10, 5, 139, 142, 16, 27, 15],⟨areaIndex (5,7,9),false,(74453/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(74453/125000)⟩, ⟨areaIndex (4,5,7),false,(255347/500000)⟩, ⟨areaIndex (3,5,7),false,(78869/125000)⟩,
   ⟨areaIndex (2,5,7),true,(153077/1000000)⟩, ⟨areaIndex (0,5,7),true,(150127/500000)⟩, ⟨areaIndex (0,2,7),true,(6331/62500)⟩,
   ⟨areaIndex (3,4,7),true,(40197/250000)⟩, ⟨areaIndex (0,3,7),true,(145707/1000000)⟩, ⟨areaIndex (4,7,8),true,(101241/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(172229/1000000)⟩, ⟨areaIndex (2,7,8),true,(4053/40000)⟩, ⟨areaIndex (2,3,4),false,(20077/31250)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 130, 9, 135, 22, 14, 5],⟨areaIndex (0,2,8),true,(1499/8000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 131, 10, 136, 40, 4],⟨areaIndex (2,5,8),true,(62867/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[3, 132, 10, 134, 22, 6],⟨areaIndex (0,5,8),true,(107219/1000000)⟩⟩, .regular ⟨.polynomial 22,[13, 133],⟨areaIndex (2,3,5),true,(28047/40000)⟩⟩,
   .regular ⟨.polynomial 23,[9, 11, 147],⟨areaIndex (0,2,3),true,(340003/1000000)⟩⟩, .regular ⟨.polynomial 24,[159, 2, 137],⟨areaIndex (0,4,5),true,(293219/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[149, 146, 12],⟨areaIndex (2,3,4),true,(86697/250000)⟩⟩, .regular ⟨.polynomial 26,[30, 5, 139],⟨areaIndex (2,4,5),true,(357919/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[143, 17, 138],⟨areaIndex (3,5,7),true,(358229/1000000)⟩⟩, .regular ⟨.polynomial 28,[141, 17, 139],⟨areaIndex (4,5,7),true,(287241/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 150, 168, 153, 21],⟨areaIndex (0,2,7),true,(20301/200000)⟩⟩, .regular ⟨.polynomial 2,[7, 151, 154, 3, 22],⟨areaIndex (2,5,7),true,(153309/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(153309/1000000)⟩, ⟨areaIndex (0,2,7),true,(20301/200000)⟩, ⟨areaIndex (4,5,7),true,(287241/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(358229/1000000)⟩, ⟨areaIndex (2,4,5),true,(357919/1000000)⟩, ⟨areaIndex (2,3,4),true,(86697/250000)⟩,
   ⟨areaIndex (0,4,5),true,(293219/1000000)⟩, ⟨areaIndex (0,2,3),true,(340003/1000000)⟩, ⟨areaIndex (2,3,5),true,(28047/40000)⟩,
   ⟨areaIndex (0,5,8),true,(107219/1000000)⟩, ⟨areaIndex (2,5,8),true,(62867/500000)⟩, ⟨areaIndex (0,2,8),true,(1499/8000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 3,[31, 150, 161, 5, 110],⟨areaIndex (1,3,4),true,(131747/500000)⟩⟩, .regular ⟨.polynomial 29,[162, 147, 37, 41, 15],⟨areaIndex (1,3,9),true,(111753/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 150, 156, 152, 25],⟨areaIndex (3,5,9),true,(1437/12500)⟩⟩, .regular ⟨.polynomial 31,[9, 145, 19, 147, 16],⟨areaIndex (0,5,8),true,(54037/500000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 146, 4, 151, 18],⟨areaIndex (2,5,8),true,(125947/1000000)⟩⟩, .regular ⟨.polynomial 6,[10, 1, 155, 16, 13, 171, 29],⟨areaIndex (0,3,8),true,(91319/500000)⟩⟩,
   .regular ⟨.polynomial 7,[152, 33, 164, 14, 4, 6, 35],⟨areaIndex (1,3,7),true,(25101/200000)⟩⟩, .regular ⟨.polynomial 34,[14, 151, 15, 173, 33, 156, 147],⟨areaIndex (2,4,8),true,(140503/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[9, 27, 163],⟨areaIndex (0,2,3),true,(85053/250000)⟩⟩, .regular ⟨.polynomial 12,[3, 5, 156],⟨areaIndex (0,3,5),true,(11991/31250)⟩⟩,
   .regular ⟨.polynomial 36,[176, 6, 154],⟨areaIndex (0,4,5),true,(147037/500000)⟩⟩, .regular ⟨.polynomial 13,[174, 4, 166],⟨areaIndex (1,2,3),true,(62301/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(62301/200000)⟩, ⟨areaIndex (0,4,5),true,(147037/500000)⟩, ⟨areaIndex (0,3,5),true,(11991/31250)⟩,
   ⟨areaIndex (0,2,3),true,(85053/250000)⟩, ⟨areaIndex (2,4,8),true,(140503/1000000)⟩, ⟨areaIndex (1,3,7),true,(25101/200000)⟩,
   ⟨areaIndex (0,3,8),true,(91319/500000)⟩, ⟨areaIndex (2,5,8),true,(125947/1000000)⟩, ⟨areaIndex (0,5,8),true,(54037/500000)⟩,
   ⟨areaIndex (3,5,9),true,(1437/12500)⟩, ⟨areaIndex (1,3,9),true,(111753/1000000)⟩, ⟨areaIndex (1,3,4),true,(131747/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 37,[4, 7, 156],⟨areaIndex (2,4,5),true,(7189/20000)⟩⟩, .regular ⟨.polynomial 39,[41],⟨areaIndex (2,5,9),false,(440943/500000)⟩⟩,
   .support 18 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [16, 26] ⟨areaIndex (4,5,9),true,(119999/1000000)⟩, .regular ⟨.polynomial 19,[3],⟨areaIndex (1,2,5),true,(62301/200000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (0,2,5),true,(147037/500000)⟩⟩, .regular ⟨.polynomial 21,[25],⟨areaIndex (3,4,5),false,(11953/40000)⟩⟩,
   .regular ⟨.polynomial 38,[23],⟨areaIndex (2,4,5),false,(163303/250000)⟩⟩, .regular ⟨.polynomial 38,[6],⟨areaIndex (2,3,4),false,(12811/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[159, 164, 16, 186, 21, 172, 20],⟨areaIndex (2,7,8),true,(25389/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[160, 165, 17, 187, 40, 39, 24],⟨areaIndex (3,7,8),true,(174313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[160, 177, 15, 185, 181, 14, 171],⟨areaIndex (4,7,8),true,(10159/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[160, 174, 181, 186, 197, 14, 191],⟨areaIndex (0,3,7),true,(5839/40000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(5839/40000)⟩, ⟨areaIndex (4,7,8),true,(10159/100000)⟩, ⟨areaIndex (3,7,8),true,(174313/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(25389/250000)⟩, ⟨areaIndex (2,3,4),false,(12811/20000)⟩, ⟨areaIndex (2,4,5),false,(163303/250000)⟩,
   ⟨areaIndex (3,4,5),false,(11953/40000)⟩, ⟨areaIndex (0,2,5),true,(147037/500000)⟩, ⟨areaIndex (1,2,5),true,(62301/200000)⟩,
   ⟨areaIndex (4,5,9),true,(119999/1000000)⟩, ⟨areaIndex (2,5,9),false,(440943/500000)⟩, ⟨areaIndex (2,4,5),true,(7189/20000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[161, 175, 182, 187, 23, 29, 172],⟨areaIndex (3,4,7),true,(8103/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[5, 0, 177, 180, 16, 195],⟨areaIndex (0,2,7),true,(101839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[6, 1, 178, 181, 9, 16, 15],⟨areaIndex (0,5,7),true,(19193/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 2, 179, 182, 35, 14],⟨areaIndex (2,5,7),true,(153989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 3, 180, 183, 138, 178],⟨areaIndex (3,5,7),false,(39383/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 4, 181, 184, 10, 11],⟨areaIndex (4,5,7),false,(506921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[10, 5, 182, 185, 16, 27, 15],⟨areaIndex (5,7,9),false,(118339/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 173, 9, 178, 22, 14, 5],⟨areaIndex (0,2,8),true,(95099/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 174, 10, 179, 40, 4],⟨areaIndex (2,5,8),true,(31553/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[3, 175, 10, 177, 22, 6],⟨areaIndex (0,5,8),true,(110289/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[13, 176],⟨areaIndex (2,3,5),true,(350703/500000)⟩⟩, .regular ⟨.polynomial 23,[9, 11, 190],⟨areaIndex (0,2,3),true,(170407/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(170407/500000)⟩, ⟨areaIndex (2,3,5),true,(350703/500000)⟩, ⟨areaIndex (0,5,8),true,(110289/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(31553/250000)⟩, ⟨areaIndex (0,2,8),true,(95099/500000)⟩, ⟨areaIndex (5,7,9),false,(118339/200000)⟩,
   ⟨areaIndex (4,5,7),false,(506921/1000000)⟩, ⟨areaIndex (3,5,7),false,(39383/62500)⟩, ⟨areaIndex (2,5,7),true,(153989/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(19193/62500)⟩, ⟨areaIndex (0,2,7),true,(101839/1000000)⟩, ⟨areaIndex (3,4,7),true,(8103/50000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 24,[202, 2, 180],⟨areaIndex (0,4,5),true,(296289/1000000)⟩⟩, .regular ⟨.polynomial 25,[192, 189, 12],⟨areaIndex (2,3,4),true,(17403/50000)⟩⟩,
   .regular ⟨.polynomial 26,[30, 5, 182],⟨areaIndex (2,4,5),true,(71943/200000)⟩⟩, .regular ⟨.polynomial 27,[186, 17, 181],⟨areaIndex (3,5,7),true,(360313/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[184, 17, 182],⟨areaIndex (4,5,7),true,(28759/100000)⟩⟩, .regular ⟨.polynomial 1,[5, 193, 211, 196, 21],⟨areaIndex (0,2,7),true,(50963/500000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 194, 197, 3, 22],⟨areaIndex (2,5,7),true,(154061/1000000)⟩⟩, .regular ⟨.polynomial 3,[31, 193, 204, 5, 153],⟨areaIndex (1,3,4),true,(52903/200000)⟩⟩,
   .regular ⟨.polynomial 29,[205, 190, 37, 41, 15],⟨areaIndex (1,3,9),true,(14043/125000)⟩⟩, .regular ⟨.polynomial 4,[10, 193, 199, 195, 25],⟨areaIndex (3,5,9),true,(57669/500000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 188, 19, 190, 16],⟨areaIndex (0,5,8),true,(22139/200000)⟩⟩, .regular ⟨.polynomial 32,[12, 189, 4, 194, 18],⟨areaIndex (2,5,8),true,(126257/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(126257/1000000)⟩, ⟨areaIndex (0,5,8),true,(22139/200000)⟩, ⟨areaIndex (3,5,9),true,(57669/500000)⟩,
   ⟨areaIndex (1,3,9),true,(14043/125000)⟩, ⟨areaIndex (1,3,4),true,(52903/200000)⟩, ⟨areaIndex (2,5,7),true,(154061/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(50963/500000)⟩, ⟨areaIndex (4,5,7),true,(28759/100000)⟩, ⟨areaIndex (3,5,7),true,(360313/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(71943/200000)⟩, ⟨areaIndex (2,3,4),true,(17403/50000)⟩, ⟨areaIndex (0,4,5),true,(296289/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 6,[10, 1, 198, 16, 13, 214, 29],⟨areaIndex (0,3,8),true,(185923/1000000)⟩⟩, .regular ⟨.polynomial 7,[195, 33, 207, 14, 4, 6, 35],⟨areaIndex (1,3,7),true,(126443/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 194, 15, 216, 33, 199, 190],⟨areaIndex (2,4,8),true,(141199/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 27, 206],⟨areaIndex (0,2,3),true,(340901/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[3, 5, 199],⟨areaIndex (0,3,5),true,(194809/500000)⟩⟩, .regular ⟨.polynomial 36,[219, 6, 197],⟨areaIndex (0,4,5),true,(59339/200000)⟩⟩,
   .regular ⟨.polynomial 13,[217, 4, 209],⟨areaIndex (1,2,3),true,(312443/1000000)⟩⟩, .regular ⟨.polynomial 37,[4, 7, 199],⟨areaIndex (2,4,5),true,(45057/125000)⟩⟩,
   .regular ⟨.polynomial 39,[41],⟨areaIndex (2,5,9),false,(880001/1000000)⟩⟩, .support 18 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [16, 26] ⟨areaIndex (4,5,9),true,(97/800)⟩,
   .regular ⟨.polynomial 19,[3],⟨areaIndex (1,2,5),true,(312443/1000000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (0,2,5),true,(59339/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(59339/200000)⟩, ⟨areaIndex (1,2,5),true,(312443/1000000)⟩, ⟨areaIndex (4,5,9),true,(97/800)⟩,
   ⟨areaIndex (2,5,9),false,(880001/1000000)⟩, ⟨areaIndex (2,4,5),true,(45057/125000)⟩, ⟨areaIndex (1,2,3),true,(312443/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(59339/200000)⟩, ⟨areaIndex (0,3,5),true,(194809/500000)⟩, ⟨areaIndex (0,2,3),true,(340901/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(141199/1000000)⟩, ⟨areaIndex (1,3,7),true,(126443/1000000)⟩, ⟨areaIndex (0,3,8),true,(185923/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 21,[25],⟨areaIndex (3,4,5),false,(149297/500000)⟩⟩, .regular ⟨.polynomial 38,[23],⟨areaIndex (2,4,5),false,(32597/50000)⟩⟩,
   .regular ⟨.polynomial 38,[6],⟨areaIndex (2,3,4),false,(79943/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[202, 207, 16, 229, 21, 215, 20],⟨areaIndex (2,7,8),true,(50851/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[203, 208, 17, 230, 40, 39, 24],⟨areaIndex (3,7,8),true,(5469/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[203, 220, 15, 228, 224, 14, 214],⟨areaIndex (4,7,8),true,(101781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[203, 217, 224, 229, 240, 14, 234],⟨areaIndex (0,3,7),true,(146087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[204, 218, 225, 230, 23, 29, 215],⟨areaIndex (3,4,7),true,(162433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[5, 0, 220, 223, 16, 238],⟨areaIndex (0,2,7),true,(102099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[6, 1, 221, 224, 9, 16, 15],⟨areaIndex (0,5,7),true,(310207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 2, 222, 225, 35, 14],⟨areaIndex (2,5,7),true,(154411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 3, 223, 226, 181, 221],⟨areaIndex (3,5,7),false,(157423/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(157423/250000)⟩, ⟨areaIndex (2,5,7),true,(154411/1000000)⟩, ⟨areaIndex (0,5,7),true,(310207/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(102099/1000000)⟩, ⟨areaIndex (3,4,7),true,(162433/1000000)⟩, ⟨areaIndex (0,3,7),true,(146087/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(101781/1000000)⟩, ⟨areaIndex (3,7,8),true,(5469/31250)⟩, ⟨areaIndex (2,7,8),true,(50851/500000)⟩,
   ⟨areaIndex (2,3,4),false,(79943/125000)⟩, ⟨areaIndex (2,4,5),false,(32597/50000)⟩, ⟨areaIndex (3,4,5),false,(149297/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 4, 224, 227, 10, 11],⟨areaIndex (4,5,7),false,(126439/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[10, 5, 225, 228, 16, 27, 15],⟨areaIndex (5,7,9),false,(117933/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 216, 9, 221, 22, 14, 5],⟨areaIndex (0,2,8),true,(191451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 217, 10, 222, 40, 4],⟨areaIndex (2,5,8),true,(31599/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[3, 218, 10, 220, 22, 6],⟨areaIndex (0,5,8),true,(111599/1000000)⟩⟩, .regular ⟨.polynomial 22,[13, 219],⟨areaIndex (2,3,5),true,(43847/62500)⟩⟩,
   .regular ⟨.polynomial 23,[9, 11, 233],⟨areaIndex (0,2,3),true,(170593/500000)⟩⟩, .regular ⟨.polynomial 24,[245, 2, 223],⟨areaIndex (0,4,5),true,(297599/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[235, 232, 12],⟨areaIndex (2,3,4),true,(348433/1000000)⟩⟩, .regular ⟨.polynomial 26,[30, 5, 225],⟨areaIndex (2,4,5),true,(72119/200000)⟩⟩,
   .regular ⟨.polynomial 27,[229, 17, 224],⟨areaIndex (3,5,7),true,(22563/62500)⟩⟩, .regular ⟨.polynomial 28,[227, 17, 225],⟨areaIndex (4,5,7),true,(287781/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(287781/1000000)⟩, ⟨areaIndex (3,5,7),true,(22563/62500)⟩, ⟨areaIndex (2,4,5),true,(72119/200000)⟩,
   ⟨areaIndex (2,3,4),true,(348433/1000000)⟩, ⟨areaIndex (0,4,5),true,(297599/1000000)⟩, ⟨areaIndex (0,2,3),true,(170593/500000)⟩,
   ⟨areaIndex (2,3,5),true,(43847/62500)⟩, ⟨areaIndex (0,5,8),true,(111599/1000000)⟩, ⟨areaIndex (2,5,8),true,(31599/250000)⟩,
   ⟨areaIndex (0,2,8),true,(191451/1000000)⟩, ⟨areaIndex (5,7,9),false,(117933/200000)⟩, ⟨areaIndex (4,5,7),false,(126439/250000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 1,[5, 236, 254, 239, 21],⟨areaIndex (0,2,7),true,(102141/1000000)⟩⟩, .regular ⟨.polynomial 2,[7, 237, 240, 3, 22],⟨areaIndex (2,5,7),true,(154453/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[31, 236, 247, 5, 196],⟨areaIndex (1,3,4),true,(13243/50000)⟩⟩, .regular ⟨.polynomial 29,[248, 233, 37, 41, 15],⟨areaIndex (1,3,9),true,(112669/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 236, 242, 238, 25],⟨areaIndex (3,5,9),true,(5777/50000)⟩⟩, .regular ⟨.polynomial 31,[9, 231, 19, 233, 16],⟨areaIndex (0,5,8),true,(22353/200000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 232, 4, 237, 18],⟨areaIndex (2,5,8),true,(15803/125000)⟩⟩, .regular ⟨.polynomial 6,[10, 1, 241, 16, 13, 257, 29],⟨areaIndex (0,3,8),true,(187121/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[238, 33, 250, 14, 4, 6, 35],⟨areaIndex (1,3,7),true,(25387/200000)⟩⟩, .regular ⟨.polynomial 34,[14, 237, 15, 259, 33, 242, 233],⟨areaIndex (2,4,8),true,(141531/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[9, 27, 249],⟨areaIndex (0,2,3),true,(85307/250000)⟩⟩, .regular ⟨.polynomial 12,[3, 5, 242],⟨areaIndex (0,3,5),true,(195943/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(195943/500000)⟩, ⟨areaIndex (0,2,3),true,(85307/250000)⟩, ⟨areaIndex (2,4,8),true,(141531/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(25387/200000)⟩, ⟨areaIndex (0,3,8),true,(187121/1000000)⟩, ⟨areaIndex (2,5,8),true,(15803/125000)⟩,
   ⟨areaIndex (0,5,8),true,(22353/200000)⟩, ⟨areaIndex (3,5,9),true,(5777/50000)⟩, ⟨areaIndex (1,3,9),true,(112669/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(13243/50000)⟩, ⟨areaIndex (2,5,7),true,(154453/1000000)⟩, ⟨areaIndex (0,2,7),true,(102141/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 36,[262, 6, 240],⟨areaIndex (0,4,5),true,(59553/200000)⟩⟩, .regular ⟨.polynomial 13,[260, 4, 252],⟨areaIndex (1,2,3),true,(62587/200000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 7, 242],⟨areaIndex (2,4,5),true,(72191/200000)⟩⟩, .regular ⟨.polynomial 39,[41],⟨areaIndex (2,5,9),false,(703/800)⟩⟩,
   .support 18 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [16, 26] ⟨areaIndex (4,5,9),true,(121901/1000000)⟩, .regular ⟨.polynomial 19,[3],⟨areaIndex (1,2,5),true,(62587/200000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (0,2,5),true,(59553/200000)⟩⟩, .regular ⟨.polynomial 21,[25],⟨areaIndex (3,4,5),false,(18653/62500)⟩⟩,
   .regular ⟨.polynomial 38,[23],⟨areaIndex (2,4,5),false,(651567/1000000)⟩⟩, .regular ⟨.polynomial 38,[6],⟨areaIndex (2,3,4),false,(127809/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[245, 250, 16, 272, 21, 258, 20],⟨areaIndex (2,7,8),true,(50889/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[246, 251, 17, 273, 40, 39, 24],⟨areaIndex (3,7,8),true,(87627/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(87627/500000)⟩, ⟨areaIndex (2,7,8),true,(50889/500000)⟩, ⟨areaIndex (2,3,4),false,(127809/200000)⟩,
   ⟨areaIndex (2,4,5),false,(651567/1000000)⟩, ⟨areaIndex (3,4,5),false,(18653/62500)⟩, ⟨areaIndex (0,2,5),true,(59553/200000)⟩,
   ⟨areaIndex (1,2,5),true,(62587/200000)⟩, ⟨areaIndex (4,5,9),true,(121901/1000000)⟩, ⟨areaIndex (2,5,9),false,(703/800)⟩,
   ⟨areaIndex (2,4,5),true,(72191/200000)⟩, ⟨areaIndex (1,2,3),true,(62587/200000)⟩, ⟨areaIndex (0,4,5),true,(59553/200000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[246, 263, 15, 271, 267, 14, 257],⟨areaIndex (4,7,8),true,(25469/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[246, 260, 267, 272, 283, 14, 277],⟨areaIndex (0,3,7),true,(146141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[247, 261, 268, 273, 23, 29, 258],⟨areaIndex (3,4,7),true,(3251/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[5, 0, 263, 266, 16, 281],⟨areaIndex (0,2,7),true,(102227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[6, 1, 264, 267, 9, 16, 15],⟨areaIndex (0,5,7),true,(155731/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 2, 265, 268, 35, 14],⟨areaIndex (2,5,7),true,(77313/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 3, 266, 269, 224, 264],⟨areaIndex (3,5,7),false,(25179/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 4, 267, 270, 10, 11],⟨areaIndex (4,5,7),false,(126339/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[10, 5, 268, 271, 16, 27, 15],⟨areaIndex (5,7,9),false,(588427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 259, 9, 264, 22, 14, 5],⟨areaIndex (0,2,8),true,(191977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 260, 10, 265, 40, 4],⟨areaIndex (2,5,8),true,(126493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[3, 261, 10, 263, 22, 6],⟨areaIndex (0,5,8),true,(22423/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(22423/200000)⟩, ⟨areaIndex (2,5,8),true,(126493/1000000)⟩, ⟨areaIndex (0,2,8),true,(191977/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(588427/1000000)⟩, ⟨areaIndex (4,5,7),false,(126339/250000)⟩, ⟨areaIndex (3,5,7),false,(25179/40000)⟩,
   ⟨areaIndex (2,5,7),true,(77313/500000)⟩, ⟨areaIndex (0,5,7),true,(155731/500000)⟩, ⟨areaIndex (0,2,7),true,(102227/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(3251/20000)⟩, ⟨areaIndex (0,3,7),true,(146141/1000000)⟩, ⟨areaIndex (4,7,8),true,(25469/250000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 22,[13, 262],⟨areaIndex (2,3,5),true,(175407/250000)⟩⟩, .regular ⟨.polynomial 23,[9, 11, 276],⟨areaIndex (0,2,3),true,(42671/125000)⟩⟩,
   .regular ⟨.polynomial 24,[288, 2, 266],⟨areaIndex (0,4,5),true,(59623/200000)⟩⟩, .regular ⟨.polynomial 25,[278, 275, 12],⟨areaIndex (2,3,4),true,(6971/20000)⟩⟩,
   .regular ⟨.polynomial 26,[30, 5, 268],⟨areaIndex (2,4,5),true,(5641/15625)⟩⟩, .regular ⟨.polynomial 27,[272, 17, 267],⟨areaIndex (3,5,7),true,(180627/500000)⟩⟩,
   .regular ⟨.polynomial 28,[270, 17, 268],⟨areaIndex (4,5,7),true,(71969/250000)⟩⟩, .regular ⟨.polynomial 1,[5, 279, 297, 282, 21],⟨areaIndex (0,2,7),true,(102247/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 280, 283, 3, 22],⟨areaIndex (2,5,7),true,(154647/1000000)⟩⟩, .regular ⟨.polynomial 3,[31, 279, 290, 5, 239],⟨areaIndex (1,3,4),true,(264989/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[291, 276, 37, 41, 15],⟨areaIndex (1,3,9),true,(112839/1000000)⟩⟩, .regular ⟨.polynomial 4,[10, 279, 285, 281, 25],⟨areaIndex (3,5,9),true,(115641/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(115641/1000000)⟩, ⟨areaIndex (1,3,9),true,(112839/1000000)⟩, ⟨areaIndex (1,3,4),true,(264989/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(154647/1000000)⟩, ⟨areaIndex (0,2,7),true,(102247/1000000)⟩, ⟨areaIndex (4,5,7),true,(71969/250000)⟩,
   ⟨areaIndex (3,5,7),true,(180627/500000)⟩, ⟨areaIndex (2,4,5),true,(5641/15625)⟩, ⟨areaIndex (2,3,4),true,(6971/20000)⟩,
   ⟨areaIndex (0,4,5),true,(59623/200000)⟩, ⟨areaIndex (0,2,3),true,(42671/125000)⟩, ⟨areaIndex (2,3,5),true,(175407/250000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 31,[9, 274, 19, 276, 16],⟨areaIndex (0,5,8),true,(112179/1000000)⟩⟩, .regular ⟨.polynomial 32,[12, 275, 4, 280, 18],⟨areaIndex (2,5,8),true,(126507/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[10, 1, 284, 16, 13, 300, 29],⟨areaIndex (0,3,8),true,(37511/200000)⟩⟩, .regular ⟨.polynomial 7,[281, 33, 293, 14, 4, 6, 35],⟨areaIndex (1,3,7),true,(127231/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 280, 15, 302, 33, 285, 276],⟨areaIndex (2,4,8),true,(17709/125000)⟩⟩, .regular ⟨.polynomial 35,[9, 27, 292],⟨areaIndex (0,2,3),true,(85347/250000)⟩⟩,
   .regular ⟨.polynomial 12,[3, 5, 285],⟨areaIndex (0,3,5),true,(196367/500000)⟩⟩, .regular ⟨.polynomial 36,[305, 6, 283],⟨areaIndex (0,4,5),true,(298179/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[303, 4, 295],⟨areaIndex (1,2,3),true,(313231/1000000)⟩⟩, .regular ⟨.polynomial 37,[4, 7, 285],⟨areaIndex (2,4,5),true,(361179/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[41],⟨areaIndex (2,5,9),false,(878099/1000000)⟩⟩, .support 18 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [16, 26] ⟨areaIndex (4,5,9),true,(12229/100000)⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(12229/100000)⟩, ⟨areaIndex (2,5,9),false,(878099/1000000)⟩, ⟨areaIndex (2,4,5),true,(361179/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(313231/1000000)⟩, ⟨areaIndex (0,4,5),true,(298179/1000000)⟩, ⟨areaIndex (0,3,5),true,(196367/500000)⟩,
   ⟨areaIndex (0,2,3),true,(85347/250000)⟩, ⟨areaIndex (2,4,8),true,(17709/125000)⟩, ⟨areaIndex (1,3,7),true,(127231/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(37511/200000)⟩, ⟨areaIndex (2,5,8),true,(126507/1000000)⟩, ⟨areaIndex (0,5,8),true,(112179/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 19,[3],⟨areaIndex (1,2,5),true,(313231/1000000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (0,2,5),true,(298179/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[25],⟨areaIndex (3,4,5),false,(74593/250000)⟩⟩, .regular ⟨.polynomial 38,[23],⟨areaIndex (2,4,5),false,(13029/20000)⟩⟩,
   .regular ⟨.polynomial 38,[6],⟨areaIndex (2,3,4),false,(638821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[288, 293, 16, 315, 21, 301, 20],⟨areaIndex (2,7,8),true,(20363/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[289, 294, 17, 316, 40, 39, 24],⟨areaIndex (3,7,8),true,(175351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[289, 306, 15, 314, 310, 14, 300],⟨areaIndex (4,7,8),true,(101923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[289, 303, 310, 315, 326, 14, 320],⟨areaIndex (0,3,7),true,(146167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[290, 304, 311, 316, 23, 29, 301],⟨areaIndex (3,4,7),true,(16259/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[5, 0, 306, 309, 16, 324],⟨areaIndex (0,2,7),true,(51143/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[6, 1, 307, 310, 9, 16, 15],⟨areaIndex (0,5,7),true,(38993/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(38993/125000)⟩, ⟨areaIndex (0,2,7),true,(51143/500000)⟩, ⟨areaIndex (3,4,7),true,(16259/100000)⟩,
   ⟨areaIndex (0,3,7),true,(146167/1000000)⟩, ⟨areaIndex (4,7,8),true,(101923/1000000)⟩, ⟨areaIndex (3,7,8),true,(175351/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(20363/200000)⟩, ⟨areaIndex (2,3,4),false,(638821/1000000)⟩, ⟨areaIndex (2,4,5),false,(13029/20000)⟩,
   ⟨areaIndex (3,4,5),false,(74593/250000)⟩, ⟨areaIndex (0,2,5),true,(298179/1000000)⟩, ⟨areaIndex (1,2,5),true,(313231/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 2, 308, 311, 35, 14],⟨areaIndex (2,5,7),true,(38681/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 3, 309, 312, 267, 307],⟨areaIndex (3,5,7),false,(314689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 4, 310, 313, 10, 11],⟨areaIndex (4,5,7),false,(505211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[10, 5, 311, 314, 16, 27, 15],⟨areaIndex (5,7,9),false,(587793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 302, 9, 307, 22, 14, 5],⟨areaIndex (0,2,8),true,(96097/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 303, 10, 308, 40, 4],⟨areaIndex (2,5,8),true,(63269/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[3, 304, 10, 306, 22, 6],⟨areaIndex (0,5,8),true,(14039/125000)⟩⟩, .regular ⟨.polynomial 22,[13, 305],⟨areaIndex (2,3,5),true,(140333/200000)⟩⟩,
   .regular ⟨.polynomial 23,[9, 11, 319],⟨areaIndex (0,2,3),true,(341453/1000000)⟩⟩, .regular ⟨.polynomial 24,[331, 2, 309],⟨areaIndex (0,4,5),true,(37289/125000)⟩⟩,
   .regular ⟨.polynomial 25,[321, 318, 12],⟨areaIndex (2,3,4),true,(34859/100000)⟩⟩, .regular ⟨.polynomial 26,[30, 5, 311],⟨areaIndex (2,4,5),true,(36121/100000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(36121/100000)⟩, ⟨areaIndex (2,3,4),true,(34859/100000)⟩, ⟨areaIndex (0,4,5),true,(37289/125000)⟩,
   ⟨areaIndex (0,2,3),true,(341453/1000000)⟩, ⟨areaIndex (2,3,5),true,(140333/200000)⟩, ⟨areaIndex (0,5,8),true,(14039/125000)⟩,
   ⟨areaIndex (2,5,8),true,(63269/500000)⟩, ⟨areaIndex (0,2,8),true,(96097/500000)⟩, ⟨areaIndex (5,7,9),false,(587793/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(505211/1000000)⟩, ⟨areaIndex (3,5,7),false,(314689/500000)⟩, ⟨areaIndex (2,5,7),true,(38681/250000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 27,[315, 17, 310],⟨areaIndex (3,5,7),true,(361351/1000000)⟩⟩, .regular ⟨.polynomial 28,[313, 17, 311],⟨areaIndex (4,5,7),true,(287923/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 322, 340, 325, 21],⟨areaIndex (0,2,7),true,(20459/200000)⟩⟩, .regular ⟨.polynomial 2,[7, 323, 326, 3, 22],⟨areaIndex (2,5,7),true,(77367/500000)⟩⟩,
   .regular ⟨.polynomial 3,[31, 322, 333, 5, 282],⟨areaIndex (1,3,4),true,(132523/500000)⟩⟩, .regular ⟨.polynomial 29,[334, 319, 37, 41, 15],⟨areaIndex (1,3,9),true,(112931/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 322, 328, 324, 25],⟨areaIndex (3,5,9),true,(115687/1000000)⟩⟩, .regular ⟨.polynomial 31,[9, 317, 19, 319, 16],⟨areaIndex (0,5,8),true,(7021/62500)⟩⟩,
   .regular ⟨.polynomial 32,[12, 318, 4, 323, 18],⟨areaIndex (2,5,8),true,(25309/200000)⟩⟩, .regular ⟨.polynomial 6,[10, 1, 327, 16, 13, 343, 29],⟨areaIndex (0,3,8),true,(46929/250000)⟩⟩,
   .regular ⟨.polynomial 7,[324, 33, 336, 14, 4, 6, 35],⟨areaIndex (1,3,7),true,(31847/250000)⟩⟩, .regular ⟨.polynomial 34,[14, 323, 15, 345, 33, 328, 319],⟨areaIndex (2,4,8),true,(4429/31250)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(4429/31250)⟩, ⟨areaIndex (1,3,7),true,(31847/250000)⟩, ⟨areaIndex (0,3,8),true,(46929/250000)⟩,
   ⟨areaIndex (2,5,8),true,(25309/200000)⟩, ⟨areaIndex (0,5,8),true,(7021/62500)⟩, ⟨areaIndex (3,5,9),true,(115687/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(112931/1000000)⟩, ⟨areaIndex (1,3,4),true,(132523/500000)⟩, ⟨areaIndex (2,5,7),true,(77367/500000)⟩,
   ⟨areaIndex (0,2,7),true,(20459/200000)⟩, ⟨areaIndex (4,5,7),true,(287923/1000000)⟩, ⟨areaIndex (3,5,7),true,(361351/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 35,[9, 27, 335],⟨areaIndex (0,2,3),true,(170731/500000)⟩⟩, .regular ⟨.polynomial 12,[3, 5, 328],⟨areaIndex (0,3,5),true,(98263/250000)⟩⟩,
   .regular ⟨.polynomial 36,[348, 6, 326],⟨areaIndex (0,4,5),true,(9323/31250)⟩⟩, .regular ⟨.polynomial 13,[346, 4, 338],⟨areaIndex (1,2,3),true,(78347/250000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 7, 328],⟨areaIndex (2,4,5),true,(361273/1000000)⟩⟩, .regular ⟨.polynomial 39,[41],⟨areaIndex (2,5,9),false,(87771/100000)⟩⟩,
   .support 18 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [16, 26] ⟨areaIndex (4,5,9),true,(15311/125000)⟩, .regular ⟨.polynomial 19,[3],⟨areaIndex (1,2,5),true,(78347/250000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (0,2,5),true,(9323/31250)⟩⟩, .regular ⟨.polynomial 21,[25],⟨areaIndex (3,4,5),false,(59667/200000)⟩⟩,
   .regular ⟨.polynomial 38,[23],⟨areaIndex (2,4,5),false,(65141/100000)⟩⟩, .regular ⟨.polynomial 38,[6],⟨areaIndex (2,3,4),false,(638727/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(638727/1000000)⟩, ⟨areaIndex (2,4,5),false,(65141/100000)⟩, ⟨areaIndex (3,4,5),false,(59667/200000)⟩,
   ⟨areaIndex (0,2,5),true,(9323/31250)⟩, ⟨areaIndex (1,2,5),true,(78347/250000)⟩, ⟨areaIndex (4,5,9),true,(15311/125000)⟩,
   ⟨areaIndex (2,5,9),false,(87771/100000)⟩, ⟨areaIndex (2,4,5),true,(361273/1000000)⟩, ⟨areaIndex (1,2,3),true,(78347/250000)⟩,
   ⟨areaIndex (0,4,5),true,(9323/31250)⟩, ⟨areaIndex (0,3,5),true,(98263/250000)⟩, ⟨areaIndex (0,2,3),true,(170731/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[331, 336, 16, 358, 21, 344, 20],⟨areaIndex (2,7,8),true,(12729/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[332, 337, 17, 359, 40, 39, 24],⟨areaIndex (3,7,8),true,(175391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[332, 349, 15, 357, 353, 14, 343],⟨areaIndex (4,7,8),true,(12743/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[332, 346, 353, 358, 369, 14, 363],⟨areaIndex (0,3,7),true,(146179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[333, 347, 354, 359, 23, 29, 344],⟨areaIndex (3,4,7),true,(81303/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[5, 0, 349, 352, 16, 367],⟨areaIndex (0,2,7),true,(102311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[6, 1, 350, 353, 9, 16, 15],⟨areaIndex (0,5,7),true,(156063/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 2, 351, 354, 35, 14],⟨areaIndex (2,5,7),true,(77383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 3, 352, 355, 310, 350],⟨areaIndex (3,5,7),false,(629337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 4, 353, 356, 10, 11],⟨areaIndex (4,5,7),false,(101031/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[1, 344, 8, 349, 21, 13, 4],⟨areaIndex (0,2,8),true,(192281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 345, 9, 350, 39, 3],⟨areaIndex (2,5,8),true,(63279/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(63279/500000)⟩, ⟨areaIndex (0,2,8),true,(192281/1000000)⟩, ⟨areaIndex (4,5,7),false,(101031/200000)⟩,
   ⟨areaIndex (3,5,7),false,(629337/1000000)⟩, ⟨areaIndex (2,5,7),true,(77383/500000)⟩, ⟨areaIndex (0,5,7),true,(156063/500000)⟩,
   ⟨areaIndex (0,2,7),true,(102311/1000000)⟩, ⟨areaIndex (3,4,7),true,(81303/500000)⟩, ⟨areaIndex (0,3,7),true,(146179/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(12743/125000)⟩, ⟨areaIndex (3,7,8),true,(175391/1000000)⟩, ⟨areaIndex (2,7,8),true,(12729/125000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[2, 346, 9, 348, 21, 5],⟨areaIndex (0,5,8),true,(112387/1000000)⟩⟩, .regular ⟨.polynomial 22,[12, 347],⟨areaIndex (2,3,5),true,(350841/500000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 10, 361],⟨areaIndex (0,2,3),true,(34149/100000)⟩⟩, .regular ⟨.polynomial 24,[373, 2, 351],⟨areaIndex (0,4,5),true,(298387/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[363, 360, 11],⟨areaIndex (2,3,4),true,(174303/500000)⟩⟩, .regular ⟨.polynomial 26,[29, 5, 353],⟨areaIndex (2,4,5),true,(180643/500000)⟩⟩,
   .regular ⟨.polynomial 27,[357, 16, 352],⟨areaIndex (3,5,7),true,(361391/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 363, 381, 366, 19],⟨areaIndex (0,2,7),true,(25579/250000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 364, 367, 2, 20],⟨areaIndex (2,5,7),true,(15477/100000)⟩⟩, .regular ⟨.polynomial 3,[29, 363, 374, 4, 323],⟨areaIndex (1,3,4),true,(265073/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[375, 360, 35, 39, 13],⟨areaIndex (1,3,9),true,(112977/1000000)⟩⟩, .regular ⟨.polynomial 4,[9, 363, 369, 365, 23],⟨areaIndex (3,5,9),true,(115707/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(115707/1000000)⟩, ⟨areaIndex (1,3,9),true,(112977/1000000)⟩, ⟨areaIndex (1,3,4),true,(265073/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(15477/100000)⟩, ⟨areaIndex (0,2,7),true,(25579/250000)⟩, ⟨areaIndex (3,5,7),true,(361391/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(180643/500000)⟩, ⟨areaIndex (2,3,4),true,(174303/500000)⟩, ⟨areaIndex (0,4,5),true,(298387/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(34149/100000)⟩, ⟨areaIndex (2,3,5),true,(350841/500000)⟩, ⟨areaIndex (0,5,8),true,(112387/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 31,[8, 358, 17, 360, 14],⟨areaIndex (0,5,8),true,(28099/250000)⟩⟩, .regular ⟨.polynomial 32,[11, 359, 4, 364, 16],⟨areaIndex (2,5,8),true,(126561/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 1, 368, 15, 12, 384, 27],⟨areaIndex (0,3,8),true,(93889/500000)⟩⟩, .regular ⟨.polynomial 7,[365, 31, 377, 13, 4, 6, 33],⟨areaIndex (1,3,7),true,(31869/250000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 364, 14, 386, 31, 369, 360],⟨areaIndex (2,4,8),true,(567/4000)⟩⟩, .regular ⟨.polynomial 35,[9, 25, 376],⟨areaIndex (0,2,3),true,(68299/200000)⟩⟩,
   .regular ⟨.polynomial 12,[3, 5, 369],⟨areaIndex (0,3,5),true,(196587/500000)⟩⟩, .regular ⟨.polynomial 36,[389, 6, 367],⟨areaIndex (0,4,5),true,(74599/250000)⟩⟩,
   .regular ⟨.polynomial 13,[387, 4, 379],⟨areaIndex (1,2,3),true,(78369/250000)⟩⟩, .regular ⟨.polynomial 37,[4, 7, 369],⟨areaIndex (2,4,5),true,(361311/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[39],⟨areaIndex (2,5,9),false,(109689/125000)⟩⟩, .regular ⟨.polynomial 19,[2],⟨areaIndex (1,2,5),true,(78369/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(78369/250000)⟩, ⟨areaIndex (2,5,9),false,(109689/125000)⟩, ⟨areaIndex (2,4,5),true,(361311/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(78369/250000)⟩, ⟨areaIndex (0,4,5),true,(74599/250000)⟩, ⟨areaIndex (0,3,5),true,(196587/500000)⟩,
   ⟨areaIndex (0,2,3),true,(68299/200000)⟩, ⟨areaIndex (2,4,8),true,(567/4000)⟩, ⟨areaIndex (1,3,7),true,(31869/250000)⟩,
   ⟨areaIndex (0,3,8),true,(93889/500000)⟩, ⟨areaIndex (2,5,8),true,(126561/1000000)⟩, ⟨areaIndex (0,5,8),true,(28099/250000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 20,[4],⟨areaIndex (0,2,5),true,(74599/250000)⟩⟩, .regular ⟨.polynomial 21,[23],⟨areaIndex (3,4,5),false,(149159/500000)⟩⟩,
   .regular ⟨.polynomial 38,[21],⟨areaIndex (2,4,5),false,(325697/500000)⟩⟩, .regular ⟨.polynomial 38,[5],⟨areaIndex (2,3,4),false,(638689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[371, 376, 15, 398, 20, 384, 19],⟨areaIndex (2,7,8),true,(101839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[372, 377, 16, 399, 37, 36, 22],⟨areaIndex (3,7,8),true,(175409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[372, 389, 14, 397, 393, 13, 383],⟨areaIndex (4,7,8),true,(50977/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[372, 386, 393, 398, 409, 13, 403],⟨areaIndex (0,3,7),true,(18273/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[373, 387, 394, 399, 22, 27, 384],⟨areaIndex (3,4,7),true,(162613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[5, 0, 389, 392, 15, 407],⟨areaIndex (0,2,7),true,(51161/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[6, 1, 390, 393, 9, 15, 14],⟨areaIndex (0,5,7),true,(78049/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 2, 391, 394, 33, 13],⟨areaIndex (2,5,7),true,(154783/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(154783/1000000)⟩, ⟨areaIndex (0,5,7),true,(78049/250000)⟩, ⟨areaIndex (0,2,7),true,(51161/500000)⟩,
   ⟨areaIndex (3,4,7),true,(162613/1000000)⟩, ⟨areaIndex (0,3,7),true,(18273/125000)⟩, ⟨areaIndex (4,7,8),true,(50977/500000)⟩,
   ⟨areaIndex (3,7,8),true,(175409/1000000)⟩, ⟨areaIndex (2,7,8),true,(101839/1000000)⟩, ⟨areaIndex (2,3,4),false,(638689/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(325697/500000)⟩, ⟨areaIndex (3,4,5),false,(149159/500000)⟩, ⟨areaIndex (0,2,5),true,(74599/250000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 3, 392, 395, 350, 390],⟨areaIndex (3,5,7),false,(629321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 4, 393, 396, 10, 11],⟨areaIndex (4,5,7),false,(505133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[1, 384, 8, 389, 20, 13, 4],⟨areaIndex (0,2,8),true,(192317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 385, 9, 390, 37, 3],⟨areaIndex (2,5,8),true,(63283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[2, 386, 9, 388, 20, 5],⟨areaIndex (0,5,8),true,(3513/31250)⟩⟩, .regular ⟨.polynomial 22,[12, 387],⟨areaIndex (2,3,5),true,(701689/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 10, 401],⟨areaIndex (0,2,3),true,(170753/500000)⟩⟩, .regular ⟨.polynomial 24,[413, 2, 391],⟨areaIndex (0,4,5),true,(18651/62500)⟩⟩,
   .regular ⟨.polynomial 25,[403, 400, 11],⟨areaIndex (2,3,4),true,(348613/1000000)⟩⟩, .regular ⟨.polynomial 26,[28, 5, 393],⟨areaIndex (2,4,5),true,(90329/250000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 402, 420, 405, 18],⟨areaIndex (0,2,7),true,(25581/250000)⟩⟩, .regular ⟨.polynomial 2,[5, 403, 406, 1, 19],⟨areaIndex (2,5,7),true,(4837/31250)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(4837/31250)⟩, ⟨areaIndex (0,2,7),true,(25581/250000)⟩, ⟨areaIndex (2,4,5),true,(90329/250000)⟩,
   ⟨areaIndex (2,3,4),true,(348613/1000000)⟩, ⟨areaIndex (0,4,5),true,(18651/62500)⟩, ⟨areaIndex (0,2,3),true,(170753/500000)⟩,
   ⟨areaIndex (2,3,5),true,(701689/1000000)⟩, ⟨areaIndex (0,5,8),true,(3513/31250)⟩, ⟨areaIndex (2,5,8),true,(63283/500000)⟩,
   ⟨areaIndex (0,2,8),true,(192317/1000000)⟩, ⟨areaIndex (4,5,7),false,(505133/1000000)⟩, ⟨areaIndex (3,5,7),false,(629321/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 3,[27, 402, 413, 3, 362],⟨areaIndex (1,3,4),true,(265087/1000000)⟩⟩, .regular ⟨.polynomial 29,[414, 399, 33, 37, 12],⟨areaIndex (1,3,9),true,(113/1000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 396, 15, 398, 12],⟨areaIndex (0,5,8),true,(112419/1000000)⟩⟩, .regular ⟨.polynomial 32,[9, 397, 3, 402, 14],⟨areaIndex (2,5,8),true,(15821/125000)⟩⟩,
   .regular ⟨.polynomial 6,[7, 1, 406, 13, 10, 422, 25],⟨areaIndex (0,3,8),true,(93901/500000)⟩⟩, .regular ⟨.polynomial 7,[403, 29, 415, 11, 3, 5, 30],⟨areaIndex (1,3,7),true,(797/6250)⟩⟩,
   .regular ⟨.polynomial 34,[11, 402, 12, 424, 29, 407, 398],⟨areaIndex (2,4,8),true,(141759/1000000)⟩⟩, .regular ⟨.polynomial 35,[8, 23, 414],⟨areaIndex (0,2,3),true,(85377/250000)⟩⟩,
   .regular ⟨.polynomial 12,[3, 5, 407],⟨areaIndex (0,3,5),true,(393221/1000000)⟩⟩, .regular ⟨.polynomial 36,[427, 6, 405],⟨areaIndex (0,4,5),true,(298419/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 6, 406],⟨areaIndex (2,4,5),true,(361327/1000000)⟩⟩, .regular ⟨.polynomial 20,[1],⟨areaIndex (0,2,5),true,(298419/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(298419/1000000)⟩, ⟨areaIndex (2,4,5),true,(361327/1000000)⟩, ⟨areaIndex (0,4,5),true,(298419/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(393221/1000000)⟩, ⟨areaIndex (0,2,3),true,(85377/250000)⟩, ⟨areaIndex (2,4,8),true,(141759/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(797/6250)⟩, ⟨areaIndex (0,3,8),true,(93901/500000)⟩, ⟨areaIndex (2,5,8),true,(15821/125000)⟩,
   ⟨areaIndex (0,5,8),true,(112419/1000000)⟩, ⟨areaIndex (1,3,9),true,(113/1000)⟩, ⟨areaIndex (1,3,4),true,(265087/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 21,[18],⟨areaIndex (3,4,5),false,(298311/1000000)⟩⟩, .regular ⟨.polynomial 38,[16],⟨areaIndex (2,4,5),false,(651387/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[3],⟨areaIndex (2,3,4),false,(638673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[406, 411, 12, 433, 7, 18, 21],⟨areaIndex (2,3,8),true,(96841/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[406, 423, 10, 431, 427, 9, 417],⟨areaIndex (4,7,8),true,(101959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[406, 420, 427, 432, 16, 20, 417],⟨areaIndex (3,4,7),true,(20327/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[3, 0, 422, 425, 6, 9, 8],⟨areaIndex (0,5,7),true,(312223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[4, 1, 423, 426, 5, 6],⟨areaIndex (4,5,7),false,(505123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[0, 414, 3, 416, 10, 1],⟨areaIndex (0,5,8),true,(112427/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(112427/1000000)⟩, ⟨areaIndex (4,5,7),false,(505123/1000000)⟩, ⟨areaIndex (0,5,7),true,(312223/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(20327/125000)⟩, ⟨areaIndex (4,7,8),true,(101959/1000000)⟩, ⟨areaIndex (2,3,8),true,(96841/250000)⟩,
   ⟨areaIndex (2,3,4),false,(638673/1000000)⟩, ⟨areaIndex (2,4,5),false,(651387/1000000)⟩, ⟨areaIndex (3,4,5),false,(298311/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(393221/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(93901/500000)⟩, ⟨areaIndex (0,4,5),true,(298419/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(112427/1000000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(797/6250)⟩, ⟨areaIndex (2,3,4),true,(348613/1000000)⟩, ⟨areaIndex (2,3,8),true,(96841/250000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hsub : exported.all (state33.contains) = true := by decide +kernel
  intro e he
  exact hb34 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpppStage0
