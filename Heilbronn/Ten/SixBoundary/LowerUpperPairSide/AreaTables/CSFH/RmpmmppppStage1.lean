module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmpppp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmppppStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(721/1000)), ((21139/200000),(201211/500000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(907/1000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(788577/1000000)), ((119863/1000000),(117717/200000)), ((21133/200000),(284409/500000)), ((312019/1000000),(417923/500000)), ((365581/500000),(1)), ((119863/1000000),(1659/2500))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (2,4,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,4),false,(17117/40000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,4),false,(12039905583/20000000000)⟩, ⟨areaIndex (0,2,9),false,(137632579/200000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(442486661/500000000)⟩, ⟨areaIndex (0,1,4),false,(149578551/200000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(7960094417/20000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (17117/40000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (12039905583/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (137632579/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (442486661/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (149578551/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (7960094417/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 4 2 5 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 7 8 0 2 4 5

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 9 0 2 3 4

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,4,7,8)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (4,5,7,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def terms16 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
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

def terms20 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation21 : Relation := .fan (0,1,4) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (0,2,9) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (0,3,4) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,3,8) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,4,5) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,4,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,8,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 2 7 0 3 4 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,2,4,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,2,4,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,2,4,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,2,7,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def terms35 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation36 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,2,3,4)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (2,3,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 0 7 2 3 4 9

def clause40 : Clause := [(relation40.index facts false).getD []]

def terms41 : SignedPoly := [((-1),[(0,3,4),(0,4,7)]), ((-1023/1000),[(0,3,4)]), ((1023/1000),[(3,4,7)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 3) (c := 9) (d := 7) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation42 : Relation := .fan (0,2,3) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   clause16_holds S hbox hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 36, 18],⟨areaIndex (0,4,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 31, 18],⟨areaIndex (0,2,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[8, 37, 32],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 2,[45, 34, 43, 40, 11],⟨areaIndex (0,2,5),true,(48931/500000)⟩⟩,
   .regular ⟨.polynomial 3,[42, 34, 41, 36, 8],⟨areaIndex (0,2,8),true,(168699/1000000)⟩⟩, .regular ⟨.polynomial 4,[42, 20, 0, 23, 2],⟨areaIndex (0,2,7),true,(7209/62500)⟩⟩,
   .regular ⟨.polynomial 5,[25, 21, 24, 22, 3],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩, .regular ⟨.polynomial 6,[45, 19, 41, 27, 8],⟨areaIndex (0,3,9),true,(147131/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[31, 20, 28, 21, 9],⟨areaIndex (3,5,9),true,(42759/250000)⟩⟩, .regular ⟨.polynomial 8,[40, 26, 39, 28, 15],⟨areaIndex (4,5,8),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 9,[42, 27, 40, 31, 8],⟨areaIndex (3,4,8),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 10,[4, 41, 20, 48, 26, 42, 10],⟨areaIndex (2,5,8),true,(119291/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(119291/1000000)⟩, ⟨areaIndex (3,4,8),true,(101837/1000000)⟩, ⟨areaIndex (4,5,8),true,(25661/250000)⟩,
   ⟨areaIndex (3,5,9),true,(42759/250000)⟩, ⟨areaIndex (0,3,9),true,(147131/1000000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(7209/62500)⟩, ⟨areaIndex (0,2,8),true,(168699/1000000)⟩, ⟨areaIndex (0,2,5),true,(48931/500000)⟩,
   ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (0,2,8),false,(509577/1000000)⟩, ⟨areaIndex (0,4,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[49, 21, 43, 27, 8, 22, 12],⟨areaIndex (0,7,8),true,(46673/500000)⟩⟩, .regular ⟨.polynomial 12,[37, 42, 47, 27, 50, 24, 20],⟨areaIndex (4,7,9),true,(22939/200000)⟩⟩,
   .regular ⟨.polynomial 13,[46, 44, 3],⟨areaIndex (0,3,4),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 14,[45, 2, 25],⟨areaIndex (0,4,7),true,(139673/500000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 26, 25],⟨areaIndex (4,5,7),true,(72161/250000)⟩⟩, .regular ⟨.polynomial 16,[36],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 17,[46],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 18,[42],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 19,[39],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[27, 39, 5, 15, 13, 41, 33],⟨areaIndex (3,7,9),true,(9871/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[28, 39, 52, 17, 7, 46],⟨areaIndex (3,4,8),true,(51793/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[29, 40, 53, 18, 15, 43, 35],⟨areaIndex (3,8,9),true,(110131/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(110131/1000000)⟩, ⟨areaIndex (3,4,8),true,(51793/500000)⟩, ⟨areaIndex (3,7,9),true,(9871/100000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (4,5,7),true,(72161/250000)⟩, ⟨areaIndex (0,4,7),true,(139673/500000)⟩,
   ⟨areaIndex (0,3,4),true,(287837/1000000)⟩, ⟨areaIndex (4,7,9),true,(22939/200000)⟩, ⟨areaIndex (0,7,8),true,(46673/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[29, 38, 53, 18, 56, 45, 0],⟨areaIndex (3,7,8),true,(121007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, true⟩,[29, 2, 55, 57, 32, 4],⟨areaIndex (2,3,8),false,(329407/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[30, 3, 56, 58, 32, 50],⟨areaIndex (2,4,8),false,(5909/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[31, 4, 57, 59, 56, 5, 13],⟨areaIndex (7,8,9),true,(97233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[31, 50, 54, 55, 69, 65, 13],⟨areaIndex (0,4,7),true,(83949/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[32, 51, 55, 56, 68, 24, 61],⟨areaIndex (0,7,8),true,(12893/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[33, 52, 56, 57, 55, 47, 7],⟨areaIndex (4,7,8),true,(119343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[5, 6, 46, 53, 54, 19],⟨areaIndex (2,5,7),true,(57403/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[32, 15, 0, 50, 52, 44, 23],⟨areaIndex (3,7,9),true,(6327/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[33, 16, 1, 51, 33],⟨areaIndex (4,5,7),false,(673771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[34, 24, 22, 51, 76, 75, 74],⟨areaIndex (0,1,8),true,(14771/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[35, 25, 23, 52, 14, 15],⟨areaIndex (3,4,8),false,(132297/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(132297/500000)⟩, ⟨areaIndex (0,1,8),true,(14771/125000)⟩, ⟨areaIndex (4,5,7),false,(673771/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(6327/62500)⟩, ⟨areaIndex (2,5,7),true,(57403/500000)⟩, ⟨areaIndex (4,7,8),true,(119343/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(12893/125000)⟩, ⟨areaIndex (0,4,7),true,(83949/250000)⟩, ⟨areaIndex (7,8,9),true,(97233/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(5909/10000)⟩, ⟨areaIndex (2,3,8),false,(329407/500000)⟩, ⟨areaIndex (3,7,8),true,(121007/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[9, 5, 51, 54, 78, 77, 1],⟨areaIndex (0,1,7),true,(25247/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[10, 6, 52, 55, 74, 32],⟨areaIndex (0,2,7),true,(135777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[11, 7, 53, 56, 57, 26],⟨areaIndex (2,5,7),true,(128001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[12, 8, 54, 57, 18, 3],⟨areaIndex (3,4,7),false,(251323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[6, 49, 9, 30, 81, 80, 3],⟨areaIndex (0,1,8),true,(15467/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[7, 50, 10, 31, 21, 1],⟨areaIndex (3,4,8),false,(127717/500000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 57],⟨areaIndex (0,2,4),true,(351497/500000)⟩⟩, .regular ⟨.polynomial 21,[2, 73, 68],⟨areaIndex (0,1,4),true,(38717/125000)⟩⟩,
   .regular ⟨.polynomial 0,[50, 6, 62],⟨areaIndex (0,4,7),false,(408/625)⟩⟩, .regular ⟨.polynomial 22,[7, 74, 59],⟨areaIndex (0,2,9),true,(321777/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[78, 76, 23],⟨areaIndex (0,3,4),true,(144793/500000)⟩⟩, .regular ⟨.polynomial 24,[69, 62, 22],⟨areaIndex (2,3,8),true,(307007/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(307007/1000000)⟩, ⟨areaIndex (0,3,4),true,(144793/500000)⟩, ⟨areaIndex (0,2,9),true,(321777/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(408/625)⟩, ⟨areaIndex (0,1,4),true,(38717/125000)⟩, ⟨areaIndex (0,2,4),true,(351497/500000)⟩,
   ⟨areaIndex (3,4,8),false,(127717/500000)⟩, ⟨areaIndex (0,1,8),true,(15467/125000)⟩, ⟨areaIndex (3,4,7),false,(251323/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(128001/1000000)⟩, ⟨areaIndex (0,2,7),true,(135777/1000000)⟩, ⟨areaIndex (0,1,7),true,(25247/200000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 25,[48, 66, 9],⟨areaIndex (4,5,7),false,(20643/31250)⟩⟩, .regular ⟨.polynomial 26,[67, 64, 18],⟨areaIndex (2,4,8),true,(305343/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[65, 64, 22],⟨areaIndex (2,8,9),true,(283233/1000000)⟩⟩, .regular ⟨.polynomial 6,[89, 63, 4, 71, 30],⟨areaIndex (0,3,9),true,(208973/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[75, 64, 72, 65, 31],⟨areaIndex (3,5,9),true,(119593/500000)⟩⟩, .regular ⟨.polynomial 28,[6, 3, 83, 77, 59],⟨areaIndex (3,4,8),true,(112793/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[85, 4, 84, 73, 60],⟨areaIndex (4,5,8),true,(105423/1000000)⟩⟩, .regular ⟨.polynomial 29,[95, 78, 88, 36, 57],⟨areaIndex (0,2,5),true,(35949/250000)⟩⟩,
   .regular ⟨.polynomial 9,[88, 6, 86, 8, 14],⟨areaIndex (0,2,8),true,(55737/250000)⟩⟩, .regular ⟨.polynomial 10,[18, 87, 66, 14, 72, 88, 12],⟨areaIndex (2,5,8),true,(26327/200000)⟩⟩,
   .regular ⟨.polynomial 30,[11, 73, 88, 80, 90, 76, 16],⟨areaIndex (0,2,7),true,(86577/500000)⟩⟩, .regular ⟨.polynomial 12,[83, 88, 12, 73, 16, 26, 66],⟨areaIndex (4,7,9),true,(30823/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(30823/250000)⟩, ⟨areaIndex (0,2,7),true,(86577/500000)⟩, ⟨areaIndex (2,5,8),true,(26327/200000)⟩,
   ⟨areaIndex (0,2,8),true,(55737/250000)⟩, ⟨areaIndex (0,2,5),true,(35949/250000)⟩, ⟨areaIndex (4,5,8),true,(105423/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(112793/1000000)⟩, ⟨areaIndex (3,5,9),true,(119593/500000)⟩, ⟨areaIndex (0,3,9),true,(208973/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(283233/1000000)⟩, ⟨areaIndex (2,4,8),true,(305343/1000000)⟩, ⟨areaIndex (4,5,7),false,(20643/31250)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 31,[66, 1, 78],⟨areaIndex (0,4,7),false,(615423/1000000)⟩⟩, .regular ⟨.polynomial 32,[67, 91, 11],⟨areaIndex (0,2,8),false,(241617/500000)⟩⟩,
   .regular ⟨.polynomial 32,[68, 5, 92],⟨areaIndex (2,4,8),false,(565629/1000000)⟩⟩, .regular ⟨.polynomial 33,[69, 17, 45],⟨areaIndex (0,4,9),false,(4329/5000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 93, 78],⟨areaIndex (0,2,9),true,(179577/500000)⟩⟩, .regular ⟨.polynomial 13,[97, 95, 11],⟨areaIndex (0,3,4),true,(298793/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[11, 35, 75],⟨areaIndex (4,5,7),true,(158883/500000)⟩⟩, .support 35 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [16, 4] ⟨areaIndex (2,4,9),true,(12663/100000)⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[74, 86, 39, 9, 16, 88, 80],⟨areaIndex (3,7,9),true,(52617/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[75, 19, 99, 12, 3, 93],⟨areaIndex (3,4,8),true,(57991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[76, 20, 100, 13, 18, 90, 82],⟨areaIndex (3,8,9),true,(8323/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[76, 85, 100, 12, 103, 23, 0],⟨areaIndex (3,7,8),true,(33007/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(33007/250000)⟩, ⟨areaIndex (3,8,9),true,(8323/62500)⟩, ⟨areaIndex (3,4,8),true,(57991/500000)⟩,
   ⟨areaIndex (3,7,9),true,(52617/500000)⟩, ⟨areaIndex (2,4,9),true,(12663/100000)⟩, ⟨areaIndex (4,5,7),true,(158883/500000)⟩,
   ⟨areaIndex (0,3,4),true,(298793/1000000)⟩, ⟨areaIndex (0,2,9),true,(179577/500000)⟩, ⟨areaIndex (0,4,9),false,(4329/5000)⟩,
   ⟨areaIndex (2,4,8),false,(565629/1000000)⟩, ⟨areaIndex (0,2,8),false,(241617/500000)⟩, ⟨areaIndex (0,4,7),false,(615423/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[76, 2, 102, 104, 101, 3, 12],⟨areaIndex (7,8,9),true,(99569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[76, 95, 99, 100, 32, 16, 105],⟨areaIndex (0,7,8),true,(28633/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[77, 96, 100, 101, 99, 24, 4],⟨areaIndex (4,7,8),true,(62267/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[75, 8, 36, 93, 95, 87, 22],⟨areaIndex (3,7,9),true,(108421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[76, 21, 18, 26, 118, 32, 116],⟨areaIndex (0,1,8),true,(62681/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[77, 22, 19, 27, 97, 89, 24],⟨areaIndex (3,8,9),true,(8977/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[15, 3, 93, 96, 120, 34, 1],⟨areaIndex (0,1,7),true,(33489/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[16, 4, 94, 97, 58, 37],⟨areaIndex (3,4,7),false,(123687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[31, 89, 5, 25, 36, 120, 1],⟨areaIndex (0,1,8),true,(130049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[32, 90, 6, 26, 38, 25, 22],⟨areaIndex (0,2,8),true,(28401/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[33, 91, 7, 27, 62, 2],⟨areaIndex (3,4,8),false,(63391/250000)⟩⟩, .regular ⟨.polynomial 20,[9, 98],⟨areaIndex (0,2,4),true,(357191/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(357191/500000)⟩, ⟨areaIndex (3,4,8),false,(63391/250000)⟩, ⟨areaIndex (0,2,8),true,(28401/125000)⟩,
   ⟨areaIndex (0,1,8),true,(130049/1000000)⟩, ⟨areaIndex (3,4,7),false,(123687/500000)⟩, ⟨areaIndex (0,1,7),true,(33489/250000)⟩,
   ⟨areaIndex (3,8,9),true,(8977/62500)⟩, ⟨areaIndex (0,1,8),true,(62681/500000)⟩, ⟨areaIndex (3,7,9),true,(108421/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(62267/500000)⟩, ⟨areaIndex (0,7,8),true,(28633/250000)⟩, ⟨areaIndex (7,8,9),true,(99569/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 21,[3, 114, 109],⟨areaIndex (0,1,4),true,(316049/1000000)⟩⟩, .regular ⟨.polynomial 1,[91, 3, 115],⟨areaIndex (2,4,8),false,(561369/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[118, 116, 16],⟨areaIndex (0,3,4),true,(150991/500000)⟩⟩, .regular ⟨.polynomial 24,[109, 102, 15],⟨areaIndex (2,3,8),true,(79507/250000)⟩⟩,
   .regular ⟨.polynomial 26,[106, 103, 13],⟨areaIndex (2,4,8),true,(155267/500000)⟩⟩, .regular ⟨.polynomial 27,[104, 103, 16],⟨areaIndex (2,8,9),true,(285569/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[109, 105, 108, 32, 4],⟨areaIndex (2,5,7),true,(6839/50000)⟩⟩, .regular ⟨.polynomial 36,[7, 103, 4, 23, 27],⟨areaIndex (2,3,4),true,(60451/500000)⟩⟩,
   .regular ⟨.polynomial 8,[123, 3, 122, 111, 98],⟨areaIndex (4,5,8),true,(105971/1000000)⟩⟩, .regular ⟨.polynomial 9,[125, 4, 123, 5, 10],⟨areaIndex (0,2,8),true,(115269/500000)⟩⟩,
   .regular ⟨.polynomial 9,[126, 5, 124, 6, 32],⟨areaIndex (3,4,8),true,(15121/125000)⟩⟩, .regular ⟨.polynomial 10,[4, 125, 104, 11, 110, 126, 34],⟨areaIndex (2,5,8),true,(142677/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(142677/1000000)⟩, ⟨areaIndex (3,4,8),true,(15121/125000)⟩, ⟨areaIndex (0,2,8),true,(115269/500000)⟩,
   ⟨areaIndex (4,5,8),true,(105971/1000000)⟩, ⟨areaIndex (2,3,4),true,(60451/500000)⟩, ⟨areaIndex (2,5,7),true,(6839/50000)⟩,
   ⟨areaIndex (2,8,9),true,(285569/1000000)⟩, ⟨areaIndex (2,4,8),true,(155267/500000)⟩, ⟨areaIndex (2,3,8),true,(79507/250000)⟩,
   ⟨areaIndex (0,3,4),true,(150991/500000)⟩, ⟨areaIndex (2,4,8),false,(561369/1000000)⟩, ⟨areaIndex (0,1,4),true,(316049/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 30,[9, 111, 126, 118, 128, 114, 13],⟨areaIndex (0,2,7),true,(178977/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 126, 10, 111, 13, 21, 104],⟨areaIndex (4,7,9),true,(131961/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[104, 1, 116],⟨areaIndex (0,4,7),false,(381/625)⟩⟩, .regular ⟨.polynomial 32,[105, 129, 10],⟨areaIndex (0,2,8),false,(478043/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[106, 6, 130],⟨areaIndex (2,4,8),false,(558039/1000000)⟩⟩, .regular ⟨.polynomial 33,[107, 36, 83],⟨areaIndex (0,4,9),false,(828423/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 131, 116],⟨areaIndex (0,2,9),true,(364977/1000000)⟩⟩, .regular ⟨.polynomial 13,[135, 133, 8],⟨areaIndex (0,3,4),true,(38371/125000)⟩⟩,
   .regular ⟨.polynomial 15,[11, 29, 113],⟨areaIndex (4,5,7),true,(64701/200000)⟩⟩, .regular ⟨.polynomial 16,[37],⟨areaIndex (2,4,5),false,(87337/100000)⟩⟩,
   .support 35 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [16, 5] ⟨areaIndex (2,4,9),true,(129793/1000000)⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[112, 121, 136, 10, 139, 19, 29],⟨areaIndex (3,7,8),true,(136579/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(136579/1000000)⟩, ⟨areaIndex (2,4,9),true,(129793/1000000)⟩, ⟨areaIndex (2,4,5),false,(87337/100000)⟩,
   ⟨areaIndex (4,5,7),true,(64701/200000)⟩, ⟨areaIndex (0,3,4),true,(38371/125000)⟩, ⟨areaIndex (0,2,9),true,(364977/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(828423/1000000)⟩, ⟨areaIndex (2,4,8),false,(558039/1000000)⟩, ⟨areaIndex (0,2,8),false,(478043/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(381/625)⟩, ⟨areaIndex (4,7,9),true,(131961/1000000)⟩, ⟨areaIndex (0,2,7),true,(178977/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[112, 13, 138, 140, 137, 32, 10],⟨areaIndex (7,8,9),true,(101401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[112, 131, 135, 136, 28, 15, 141],⟨areaIndex (0,7,8),true,(23279/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[113, 132, 136, 137, 135, 21, 15],⟨areaIndex (4,7,8),true,(62949/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[5, 6, 20, 129, 131, 123, 58],⟨areaIndex (3,7,9),true,(54283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[6, 7, 21, 130, 6],⟨areaIndex (4,5,7),false,(64359/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[7, 20, 17, 24, 133, 125, 60],⟨areaIndex (3,8,9),true,(144977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[13, 3, 129, 132, 156, 29, 33],⟨areaIndex (0,1,7),true,(68173/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[14, 4, 130, 133, 134, 19],⟨areaIndex (2,5,7),true,(34859/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[15, 5, 131, 134, 95, 33],⟨areaIndex (3,4,7),false,(49253/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[4, 126, 6, 24, 32, 157, 2],⟨areaIndex (0,1,8),true,(8273/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 127, 7, 25, 34, 62, 21],⟨areaIndex (0,2,8),true,(232039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[6, 128, 8, 26, 99, 2],⟨areaIndex (3,4,8),false,(251947/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(251947/1000000)⟩, ⟨areaIndex (0,2,8),true,(232039/1000000)⟩, ⟨areaIndex (0,1,8),true,(8273/62500)⟩,
   ⟨areaIndex (3,4,7),false,(49253/200000)⟩, ⟨areaIndex (2,5,7),true,(34859/250000)⟩, ⟨areaIndex (0,1,7),true,(68173/500000)⟩,
   ⟨areaIndex (3,8,9),true,(144977/1000000)⟩, ⟨areaIndex (4,5,7),false,(64359/100000)⟩, ⟨areaIndex (3,7,9),true,(54283/500000)⟩,
   ⟨areaIndex (4,7,8),true,(62949/500000)⟩, ⟨areaIndex (0,7,8),true,(23279/200000)⟩, ⟨areaIndex (7,8,9),true,(101401/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 20,[10, 135],⟨areaIndex (0,2,4),true,(143249/200000)⟩⟩, .regular ⟨.polynomial 21,[3, 151, 146],⟨areaIndex (0,1,4),true,(9949/31250)⟩⟩,
   .regular ⟨.polynomial 1,[128, 3, 152],⟨areaIndex (2,4,8),false,(278269/500000)⟩⟩, .regular ⟨.polynomial 24,[145, 138, 15],⟨areaIndex (2,3,8),true,(322579/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[142, 139, 13],⟨areaIndex (2,4,8),true,(155949/500000)⟩⟩, .regular ⟨.polynomial 27,[140, 139, 16],⟨areaIndex (2,8,9),true,(287401/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[34, 10, 149, 144, 20],⟨areaIndex (2,3,7),true,(46601/500000)⟩⟩, .regular ⟨.polynomial 5,[146, 142, 145, 31, 4],⟨areaIndex (2,5,7),true,(34953/250000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 140, 24, 21, 26],⟨areaIndex (2,3,4),true,(257/2000)⟩⟩, .regular ⟨.polynomial 8,[160, 4, 159, 148, 135],⟨areaIndex (4,5,8),true,(53057/500000)⟩⟩,
   .regular ⟨.polynomial 9,[162, 5, 160, 6, 10],⟨areaIndex (0,2,8),true,(234201/1000000)⟩⟩, .regular ⟨.polynomial 9,[163, 6, 161, 7, 31],⟨areaIndex (3,4,8),true,(123433/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(123433/1000000)⟩, ⟨areaIndex (0,2,8),true,(234201/1000000)⟩, ⟨areaIndex (4,5,8),true,(53057/500000)⟩,
   ⟨areaIndex (2,3,4),true,(257/2000)⟩, ⟨areaIndex (2,5,7),true,(34953/250000)⟩, ⟨areaIndex (2,3,7),true,(46601/500000)⟩,
   ⟨areaIndex (2,8,9),true,(287401/1000000)⟩, ⟨areaIndex (2,4,8),true,(155949/500000)⟩, ⟨areaIndex (2,3,8),true,(322579/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(278269/500000)⟩, ⟨areaIndex (0,1,4),true,(9949/31250)⟩, ⟨areaIndex (0,2,4),true,(143249/200000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 10,[4, 162, 141, 11, 147, 163, 33],⟨areaIndex (2,5,8),true,(144787/1000000)⟩⟩, .regular ⟨.polynomial 30,[29, 148, 163, 6, 165, 151, 13],⟨areaIndex (0,2,7),true,(182041/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 163, 30, 148, 13, 22, 141],⟨areaIndex (4,7,9),true,(133629/1000000)⟩⟩, .regular ⟨.polynomial 38,[141, 31, 114],⟨areaIndex (0,2,3),false,(880609/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[142, 2, 154],⟨areaIndex (0,4,7),false,(75817/125000)⟩⟩, .regular ⟨.polynomial 32,[143, 167, 12],⟨areaIndex (0,2,8),false,(476679/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[144, 7, 168],⟨areaIndex (2,4,8),false,(69297/125000)⟩⟩, .regular ⟨.polynomial 33,[145, 36, 121],⟨areaIndex (0,4,9),false,(4113/5000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 169, 154],⟨areaIndex (0,2,9),true,(368041/1000000)⟩⟩, .regular ⟨.polynomial 13,[173, 171, 9],⟨areaIndex (0,3,4),true,(309433/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 157, 34],⟨areaIndex (2,3,8),true,(322781/1000000)⟩⟩, .regular ⟨.polynomial 15,[13, 32, 152],⟨areaIndex (4,5,7),true,(81253/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(81253/250000)⟩, ⟨areaIndex (2,3,8),true,(322781/1000000)⟩, ⟨areaIndex (0,3,4),true,(309433/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(368041/1000000)⟩, ⟨areaIndex (0,4,9),false,(4113/5000)⟩, ⟨areaIndex (2,4,8),false,(69297/125000)⟩,
   ⟨areaIndex (0,2,8),false,(476679/1000000)⟩, ⟨areaIndex (0,4,7),false,(75817/125000)⟩, ⟨areaIndex (0,2,3),false,(880609/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(133629/1000000)⟩, ⟨areaIndex (0,2,7),true,(182041/1000000)⟩, ⟨areaIndex (2,5,8),true,(144787/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 16,[37],⟨areaIndex (2,4,5),false,(870207/1000000)⟩⟩, .support 35 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [19, 6] ⟨areaIndex (2,4,9),true,(65827/500000)⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[151, 160, 175, 12, 178, 3, 32],⟨areaIndex (3,7,8),true,(68901/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[151, 15, 177, 179, 176, 35, 12],⟨areaIndex (7,8,9),true,(101681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[151, 21, 174, 175, 26, 27, 6],⟨areaIndex (0,4,7),true,(91287/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[152, 22, 175, 176, 31, 18, 181],⟨areaIndex (0,7,8),true,(14651/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[153, 23, 176, 177, 175, 25, 18],⟨areaIndex (4,7,8),true,(126411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[6, 7, 23, 169, 22, 174],⟨areaIndex (2,3,7),true,(47407/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 8, 24, 170, 172, 164, 99],⟨areaIndex (3,7,9),true,(108623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[8, 9, 25, 171, 8],⟨areaIndex (4,5,7),false,(127479/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[9, 24, 21, 29, 174, 166, 101],⟨areaIndex (3,8,9),true,(29079/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[16, 4, 170, 173, 197, 33, 37],⟨areaIndex (0,1,7),true,(137411/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(137411/1000000)⟩, ⟨areaIndex (3,8,9),true,(29079/200000)⟩, ⟨areaIndex (4,5,7),false,(127479/200000)⟩,
   ⟨areaIndex (3,7,9),true,(108623/1000000)⟩, ⟨areaIndex (2,3,7),true,(47407/500000)⟩, ⟨areaIndex (4,7,8),true,(126411/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(14651/125000)⟩, ⟨areaIndex (0,4,7),true,(91287/250000)⟩, ⟨areaIndex (7,8,9),true,(101681/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(68901/500000)⟩, ⟨areaIndex (2,4,9),true,(65827/500000)⟩, ⟨areaIndex (2,4,5),false,(870207/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[17, 5, 171, 174, 175, 23],⟨areaIndex (2,5,7),true,(140711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[18, 6, 172, 175, 136, 37],⟨areaIndex (3,4,7),false,(245599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[4, 167, 7, 28, 36, 198, 2],⟨areaIndex (0,1,8),true,(33319/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[5, 168, 8, 29, 139, 1],⟨areaIndex (3,4,8),false,(125649/500000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 175],⟨areaIndex (0,2,4),true,(358529/500000)⟩⟩, .regular ⟨.polynomial 21,[2, 191, 186],⟨areaIndex (0,1,4),true,(79819/250000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 177, 15],⟨areaIndex (2,3,8),true,(20351/62500)⟩⟩, .regular ⟨.polynomial 26,[181, 178, 12],⟨areaIndex (2,4,8),true,(312411/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[179, 178, 16],⟨areaIndex (2,8,9),true,(287681/1000000)⟩⟩, .regular ⟨.polynomial 37,[36, 8, 188, 183, 20],⟨areaIndex (2,3,7),true,(47473/500000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 178, 24, 20, 26],⟨areaIndex (2,3,4),true,(130591/1000000)⟩⟩, .regular ⟨.polynomial 8,[198, 3, 197, 186, 173],⟨areaIndex (4,5,8),true,(106169/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(106169/1000000)⟩, ⟨areaIndex (2,3,4),true,(130591/1000000)⟩, ⟨areaIndex (2,3,7),true,(47473/500000)⟩,
   ⟨areaIndex (2,8,9),true,(287681/1000000)⟩, ⟨areaIndex (2,4,8),true,(312411/1000000)⟩, ⟨areaIndex (2,3,8),true,(20351/62500)⟩,
   ⟨areaIndex (0,1,4),true,(79819/250000)⟩, ⟨areaIndex (0,2,4),true,(358529/500000)⟩, ⟨areaIndex (3,4,8),false,(125649/500000)⟩,
   ⟨areaIndex (0,1,8),true,(33319/250000)⟩, ⟨areaIndex (3,4,7),false,(245599/1000000)⟩, ⟨areaIndex (2,5,7),true,(140711/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 9,[200, 4, 198, 5, 8],⟨areaIndex (0,2,8),true,(5903/25000)⟩⟩, .regular ⟨.polynomial 9,[201, 5, 199, 6, 31],⟨areaIndex (3,4,8),true,(62239/500000)⟩⟩,
   .regular ⟨.polynomial 10,[13, 200, 179, 9, 185, 201, 33],⟨areaIndex (2,5,8),true,(145781/1000000)⟩⟩, .regular ⟨.polynomial 40,[4, 200, 183, 37, 191, 22, 153],⟨areaIndex (0,3,7),true,(205991/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[30, 187, 202, 6, 204, 190, 12],⟨areaIndex (0,2,7),true,(184069/1000000)⟩⟩, .regular ⟨.polynomial 12,[6, 202, 31, 187, 12, 20, 37],⟨areaIndex (4,7,9),true,(134919/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[180, 32, 153],⟨areaIndex (0,2,3),false,(13721/15625)⟩⟩, .regular ⟨.polynomial 31,[181, 2, 193],⟨areaIndex (0,4,7),false,(151127/250000)⟩⟩,
   .regular ⟨.polynomial 32,[182, 206, 12],⟨areaIndex (0,2,8),false,(238083/500000)⟩⟩, .regular ⟨.polynomial 32,[183, 8, 207],⟨areaIndex (2,4,8),false,(552457/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[184, 37, 160],⟨areaIndex (0,4,9),false,(51221/62500)⟩⟩, .regular ⟨.polynomial 34,[6, 208, 193],⟨areaIndex (0,2,9),true,(370069/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(370069/1000000)⟩, ⟨areaIndex (0,4,9),false,(51221/62500)⟩, ⟨areaIndex (2,4,8),false,(552457/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(238083/500000)⟩, ⟨areaIndex (0,4,7),false,(151127/250000)⟩, ⟨areaIndex (0,2,3),false,(13721/15625)⟩,
   ⟨areaIndex (4,7,9),true,(134919/1000000)⟩, ⟨areaIndex (0,2,7),true,(184069/1000000)⟩, ⟨areaIndex (0,3,7),true,(205991/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(145781/1000000)⟩, ⟨areaIndex (3,4,8),true,(62239/500000)⟩, ⟨areaIndex (0,2,8),true,(5903/25000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 13,[212, 210, 10],⟨areaIndex (0,3,4),true,(155239/500000)⟩⟩, .regular ⟨.polynomial 39,[15, 196, 34],⟨areaIndex (2,3,8),true,(81437/250000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 31, 191],⟨areaIndex (4,5,7),true,(16279/50000)⟩⟩, .regular ⟨.polynomial 16,[37],⟨areaIndex (2,4,5),false,(434173/500000)⟩⟩,
   .support 41 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [26, 8] ⟨areaIndex (0,3,4),false,(120073/200000)⟩, .support 35 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [20, 7] ⟨areaIndex (2,4,9),true,(66161/500000)⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[191, 200, 215, 13, 218, 4, 31],⟨areaIndex (3,7,8),true,(34617/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[2, 17, 217, 219, 216, 34, 13],⟨areaIndex (7,8,9),true,(101913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[191, 22, 214, 215, 26, 27, 7],⟨areaIndex (0,4,7),true,(73233/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[192, 23, 215, 216, 30, 20, 221],⟨areaIndex (0,7,8),true,(117689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[193, 24, 216, 217, 215, 26, 20],⟨areaIndex (4,7,8),true,(6331/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[7, 8, 34, 209, 24, 214],⟨areaIndex (2,3,7),true,(95489/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(95489/1000000)⟩, ⟨areaIndex (4,7,8),true,(6331/50000)⟩, ⟨areaIndex (0,7,8),true,(117689/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(73233/200000)⟩, ⟨areaIndex (7,8,9),true,(101913/1000000)⟩, ⟨areaIndex (3,7,8),true,(34617/250000)⟩,
   ⟨areaIndex (2,4,9),true,(66161/500000)⟩, ⟨areaIndex (0,3,4),false,(120073/200000)⟩, ⟨areaIndex (2,4,5),false,(434173/500000)⟩,
   ⟨areaIndex (4,5,7),true,(16279/50000)⟩, ⟨areaIndex (2,3,8),true,(81437/250000)⟩, ⟨areaIndex (0,3,4),true,(155239/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[8, 9, 35, 210, 212, 204, 139],⟨areaIndex (3,7,9),true,(6791/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[9, 10, 36, 211, 9],⟨areaIndex (4,5,7),false,(126927/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[16, 3, 209, 212, 236, 32, 35],⟨areaIndex (0,1,7),true,(137871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[17, 4, 210, 213, 214, 24],⟨areaIndex (2,5,7),true,(141367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[18, 5, 211, 214, 175, 36],⟨areaIndex (3,4,7),false,(1533/6250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 206, 6, 29, 35, 237, 2],⟨areaIndex (0,1,8),true,(26733/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[4, 207, 7, 30, 178, 1],⟨areaIndex (3,4,8),false,(251001/1000000)⟩⟩, .regular ⟨.polynomial 20,[9, 214],⟨areaIndex (0,2,4),true,(717539/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 230, 225],⟨areaIndex (0,1,4),true,(63933/200000)⟩⟩, .regular ⟨.polynomial 42,[28, 29, 9],⟨areaIndex (0,2,3),true,(485549/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 217, 15],⟨areaIndex (2,3,8),true,(326957/1000000)⟩⟩, .regular ⟨.polynomial 26,[221, 218, 12],⟨areaIndex (2,4,8),true,(15631/50000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(15631/50000)⟩, ⟨areaIndex (2,3,8),true,(326957/1000000)⟩, ⟨areaIndex (0,2,3),true,(485549/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(63933/200000)⟩, ⟨areaIndex (0,2,4),true,(717539/1000000)⟩, ⟨areaIndex (3,4,8),false,(251001/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(26733/200000)⟩, ⟨areaIndex (3,4,7),false,(1533/6250)⟩, ⟨areaIndex (2,5,7),true,(141367/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(137871/1000000)⟩, ⟨areaIndex (4,5,7),false,(126927/200000)⟩, ⟨areaIndex (3,7,9),true,(6791/62500)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 27,[219, 218, 16],⟨areaIndex (2,8,9),true,(287913/1000000)⟩⟩, .regular ⟨.polynomial 37,[38, 9, 228, 223, 21],⟨areaIndex (2,3,7),true,(95587/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 218, 25, 226, 185],⟨areaIndex (0,3,9),true,(241929/1000000)⟩⟩, .regular ⟨.polynomial 36,[7, 219, 26, 21, 28],⟨areaIndex (2,3,4),true,(26311/200000)⟩⟩,
   .regular ⟨.polynomial 8,[239, 4, 238, 227, 214],⟨areaIndex (4,5,8),true,(106191/1000000)⟩⟩, .regular ⟨.polynomial 9,[241, 5, 239, 6, 10],⟨areaIndex (0,2,8),true,(236973/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[242, 6, 240, 7, 33],⟨areaIndex (3,4,8),true,(24983/200000)⟩⟩, .regular ⟨.polynomial 10,[15, 241, 220, 11, 226, 242, 35],⟨areaIndex (2,5,8),true,(29289/200000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 241, 224, 39, 232, 23, 194],⟨areaIndex (0,3,7),true,(20721/100000)⟩⟩, .regular ⟨.polynomial 30,[32, 228, 243, 7, 245, 231, 14],⟨areaIndex (0,2,7),true,(184911/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 243, 33, 228, 14, 21, 39],⟨areaIndex (4,7,9),true,(135597/1000000)⟩⟩, .regular ⟨.polynomial 38,[221, 34, 194],⟨areaIndex (0,2,3),false,(877099/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(877099/1000000)⟩, ⟨areaIndex (4,7,9),true,(135597/1000000)⟩, ⟨areaIndex (0,2,7),true,(184911/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(20721/100000)⟩, ⟨areaIndex (2,5,8),true,(29289/200000)⟩, ⟨areaIndex (3,4,8),true,(24983/200000)⟩,
   ⟨areaIndex (0,2,8),true,(236973/1000000)⟩, ⟨areaIndex (4,5,8),true,(106191/1000000)⟩, ⟨areaIndex (2,3,4),true,(26311/200000)⟩,
   ⟨areaIndex (0,3,9),true,(241929/1000000)⟩, ⟨areaIndex (2,3,7),true,(95587/1000000)⟩, ⟨areaIndex (2,8,9),true,(287913/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 31,[222, 2, 234],⟨areaIndex (0,4,7),false,(301833/500000)⟩⟩, .regular ⟨.polynomial 32,[223, 247, 13],⟨areaIndex (0,2,8),false,(475957/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[224, 8, 248],⟨areaIndex (2,4,8),false,(137901/250000)⟩⟩, .regular ⟨.polynomial 33,[225, 39, 201],⟨areaIndex (0,4,9),false,(204377/250000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 249, 234],⟨areaIndex (0,2,9),true,(370911/1000000)⟩⟩, .regular ⟨.polynomial 13,[253, 251, 10],⟨areaIndex (0,3,4),true,(62183/200000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 237, 35],⟨areaIndex (2,3,8),true,(65411/200000)⟩⟩, .regular ⟨.polynomial 15,[14, 32, 232],⟨areaIndex (4,5,7),true,(325811/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[38],⟨areaIndex (2,4,5),false,(433839/500000)⟩⟩, .support 41 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [28, 8] ⟨areaIndex (0,3,4),false,(598381/1000000)⟩,
   .support 35 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [21, 7] ⟨areaIndex (2,4,9),true,(132669/1000000)⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[233, 245, 38, 13, 20, 247, 239],⟨areaIndex (3,7,9),true,(10871/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(10871/100000)⟩, ⟨areaIndex (2,4,9),true,(132669/1000000)⟩, ⟨areaIndex (0,3,4),false,(598381/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(433839/500000)⟩, ⟨areaIndex (4,5,7),true,(325811/1000000)⟩, ⟨areaIndex (2,3,8),true,(65411/200000)⟩,
   ⟨areaIndex (0,3,4),true,(62183/200000)⟩, ⟨areaIndex (0,2,9),true,(370911/1000000)⟩, ⟨areaIndex (0,4,9),false,(204377/250000)⟩,
   ⟨areaIndex (2,4,8),false,(137901/250000)⟩, ⟨areaIndex (0,2,8),false,(475957/1000000)⟩, ⟨areaIndex (0,4,7),false,(301833/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[234, 24, 258, 18, 21, 248, 240],⟨areaIndex (3,8,9),true,(36453/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[234, 243, 258, 15, 261, 6, 0],⟨areaIndex (3,7,8),true,(138821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[4, 19, 260, 262, 259, 2, 15],⟨areaIndex (7,8,9),true,(51031/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[234, 25, 257, 258, 30, 31, 9],⟨areaIndex (0,4,7),true,(36661/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[235, 26, 258, 259, 34, 22, 264],⟨areaIndex (0,7,8),true,(58947/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[236, 27, 259, 260, 258, 29, 22],⟨areaIndex (4,7,8),true,(126707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 10, 38, 252, 26, 257],⟨areaIndex (2,3,7),true,(47909/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[10, 11, 39, 253, 10],⟨areaIndex (4,5,7),false,(633311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[17, 2, 251, 254, 278, 35, 38],⟨areaIndex (0,1,7),true,(138071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[18, 3, 252, 255, 256, 25],⟨areaIndex (2,5,7),true,(70849/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[19, 4, 253, 256, 217, 39],⟨areaIndex (3,4,7),false,(15321/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 248, 5, 30, 38, 279, 2],⟨areaIndex (0,1,8),true,(66921/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(66921/500000)⟩, ⟨areaIndex (3,4,7),false,(15321/62500)⟩, ⟨areaIndex (2,5,7),true,(70849/500000)⟩,
   ⟨areaIndex (0,1,7),true,(138071/1000000)⟩, ⟨areaIndex (4,5,7),false,(633311/1000000)⟩, ⟨areaIndex (2,3,7),true,(47909/500000)⟩,
   ⟨areaIndex (4,7,8),true,(126707/1000000)⟩, ⟨areaIndex (0,7,8),true,(58947/500000)⟩, ⟨areaIndex (0,4,7),true,(36661/100000)⟩,
   ⟨areaIndex (7,8,9),true,(51031/500000)⟩, ⟨areaIndex (3,7,8),true,(138821/1000000)⟩, ⟨areaIndex (3,8,9),true,(36453/250000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[4, 249, 6, 31, 220, 1],⟨areaIndex (3,4,8),false,(12543/50000)⟩⟩, .regular ⟨.polynomial 20,[8, 256],⟨areaIndex (0,2,4),true,(44859/62500)⟩⟩,
   .regular ⟨.polynomial 21,[2, 272, 267],⟨areaIndex (0,1,4),true,(159921/500000)⟩⟩, .regular ⟨.polynomial 42,[29, 30, 8],⟨areaIndex (0,2,3),true,(487939/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 259, 14],⟨areaIndex (2,3,8),true,(327639/1000000)⟩⟩, .regular ⟨.polynomial 26,[263, 260, 11],⟨areaIndex (2,4,8),true,(312707/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[261, 260, 15],⟨areaIndex (2,8,9),true,(144031/500000)⟩⟩, .regular ⟨.polynomial 37,[39, 9, 270, 265, 22],⟨areaIndex (2,3,7),true,(23967/250000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 260, 26, 268, 227],⟨areaIndex (0,3,9),true,(60697/250000)⟩⟩, .regular ⟨.polynomial 36,[7, 261, 27, 22, 29],⟨areaIndex (2,3,4),true,(132107/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[281, 4, 280, 269, 256],⟨areaIndex (4,5,8),true,(531/5000)⟩⟩, .regular ⟨.polynomial 9,[283, 5, 281, 6, 10],⟨areaIndex (0,2,8),true,(14837/62500)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(14837/62500)⟩, ⟨areaIndex (4,5,8),true,(531/5000)⟩, ⟨areaIndex (2,3,4),true,(132107/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(60697/250000)⟩, ⟨areaIndex (2,3,7),true,(23967/250000)⟩, ⟨areaIndex (2,8,9),true,(144031/500000)⟩,
   ⟨areaIndex (2,4,8),true,(312707/1000000)⟩, ⟨areaIndex (2,3,8),true,(327639/1000000)⟩, ⟨areaIndex (0,2,3),true,(487939/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(159921/500000)⟩, ⟨areaIndex (0,2,4),true,(44859/62500)⟩, ⟨areaIndex (3,4,8),false,(12543/50000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 9,[284, 6, 282, 7, 34],⟨areaIndex (3,4,8),true,(391/3125)⟩⟩, .regular ⟨.polynomial 10,[15, 283, 262, 11, 268, 284, 36],⟨areaIndex (2,5,8),true,(146731/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 283, 266, 40, 274, 22, 236],⟨areaIndex (0,3,7),true,(207769/1000000)⟩⟩, .regular ⟨.polynomial 30,[33, 270, 285, 7, 287, 273, 14],⟨areaIndex (0,2,7),true,(185281/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 285, 34, 270, 14, 28, 40],⟨areaIndex (4,7,9),true,(135933/1000000)⟩⟩, .regular ⟨.polynomial 31,[263, 1, 275],⟨areaIndex (0,4,7),false,(18853/31250)⟩⟩,
   .regular ⟨.polynomial 32,[264, 288, 12],⟨areaIndex (0,2,8),false,(47587/100000)⟩⟩, .regular ⟨.polynomial 32,[265, 7, 289],⟨areaIndex (2,4,8),false,(110237/200000)⟩⟩,
   .regular ⟨.polynomial 33,[266, 39, 242],⟨areaIndex (0,4,9),false,(408333/500000)⟩⟩, .regular ⟨.polynomial 34,[5, 290, 275],⟨areaIndex (0,2,9),true,(371281/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[294, 292, 9],⟨areaIndex (0,3,4),true,(3889/12500)⟩⟩, .regular ⟨.polynomial 39,[15, 278, 33],⟨areaIndex (2,3,8),true,(327689/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(327689/1000000)⟩, ⟨areaIndex (0,3,4),true,(3889/12500)⟩, ⟨areaIndex (0,2,9),true,(371281/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(408333/500000)⟩, ⟨areaIndex (2,4,8),false,(110237/200000)⟩, ⟨areaIndex (0,2,8),false,(47587/100000)⟩,
   ⟨areaIndex (0,4,7),false,(18853/31250)⟩, ⟨areaIndex (4,7,9),true,(135933/1000000)⟩, ⟨areaIndex (0,2,7),true,(185281/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(207769/1000000)⟩, ⟨areaIndex (2,5,8),true,(146731/1000000)⟩, ⟨areaIndex (3,4,8),true,(391/3125)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 15,[13, 30, 273],⟨areaIndex (4,5,7),true,(325907/1000000)⟩⟩, .regular ⟨.polynomial 16,[38],⟨areaIndex (2,4,5),false,(867331/1000000)⟩⟩,
   .support 41 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [27, 8] ⟨areaIndex (0,3,4),false,(597503/1000000)⟩, .support 35 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [20, 7] ⟨areaIndex (2,4,9),true,(16607/125000)⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[274, 286, 36, 12, 19, 288, 280],⟨areaIndex (3,7,9),true,(108801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[275, 23, 299, 17, 20, 289, 281],⟨areaIndex (3,8,9),true,(146131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[275, 284, 299, 14, 302, 6, 0],⟨areaIndex (3,7,8),true,(139021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[4, 18, 301, 303, 300, 2, 14],⟨areaIndex (7,8,9),true,(102141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[275, 24, 298, 299, 29, 30, 9],⟨areaIndex (0,4,7),true,(183407/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[276, 25, 299, 300, 33, 21, 305],⟨areaIndex (0,7,8),true,(117991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[277, 26, 300, 301, 299, 28, 21],⟨areaIndex (4,7,8),true,(63373/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 10, 37, 293, 25, 298],⟨areaIndex (2,3,7),true,(95997/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(95997/1000000)⟩, ⟨areaIndex (4,7,8),true,(63373/500000)⟩, ⟨areaIndex (0,7,8),true,(117991/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(183407/500000)⟩, ⟨areaIndex (7,8,9),true,(102141/1000000)⟩, ⟨areaIndex (3,7,8),true,(139021/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(146131/1000000)⟩, ⟨areaIndex (3,7,9),true,(108801/1000000)⟩, ⟨areaIndex (2,4,9),true,(16607/125000)⟩,
   ⟨areaIndex (0,3,4),false,(597503/1000000)⟩, ⟨areaIndex (2,4,5),false,(867331/1000000)⟩, ⟨areaIndex (4,5,7),true,(325907/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[10, 11, 38, 294, 10],⟨areaIndex (4,5,7),false,(632633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[17, 2, 292, 295, 319, 34, 37],⟨areaIndex (0,1,7),true,(27633/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[18, 3, 293, 296, 297, 24],⟨areaIndex (2,5,7),true,(70927/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[19, 4, 294, 297, 258, 38],⟨areaIndex (3,4,7),false,(122533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 289, 5, 29, 37, 320, 2],⟨areaIndex (0,1,8),true,(16741/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[4, 290, 6, 30, 261, 1],⟨areaIndex (3,4,8),false,(62697/250000)⟩⟩,
   .regular ⟨.polynomial 20,[8, 297],⟨areaIndex (0,2,4),true,(717841/1000000)⟩⟩, .regular ⟨.polynomial 21,[2, 313, 308],⟨areaIndex (0,1,4),true,(39991/125000)⟩⟩,
   .regular ⟨.polynomial 42,[28, 29, 8],⟨areaIndex (0,2,3),true,(489047/1000000)⟩⟩, .regular ⟨.polynomial 24,[9, 300, 14],⟨areaIndex (2,3,8),true,(164009/500000)⟩⟩,
   .regular ⟨.polynomial 26,[304, 301, 11],⟨areaIndex (2,4,8),true,(156373/500000)⟩⟩, .regular ⟨.polynomial 27,[302, 301, 15],⟨areaIndex (2,8,9),true,(288141/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(288141/1000000)⟩, ⟨areaIndex (2,4,8),true,(156373/500000)⟩, ⟨areaIndex (2,3,8),true,(164009/500000)⟩,
   ⟨areaIndex (0,2,3),true,(489047/1000000)⟩, ⟨areaIndex (0,1,4),true,(39991/125000)⟩, ⟨areaIndex (0,2,4),true,(717841/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(62697/250000)⟩, ⟨areaIndex (0,1,8),true,(16741/125000)⟩, ⟨areaIndex (3,4,7),false,(122533/500000)⟩,
   ⟨areaIndex (2,5,7),true,(70927/500000)⟩, ⟨areaIndex (0,1,7),true,(27633/200000)⟩, ⟨areaIndex (4,5,7),false,(632633/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 37,[38, 9, 311, 306, 22],⟨areaIndex (2,3,7),true,(4801/50000)⟩⟩, .regular ⟨.polynomial 6,[4, 301, 26, 309, 268],⟨areaIndex (0,3,9),true,(60797/250000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 302, 27, 22, 29],⟨areaIndex (2,3,4),true,(132359/1000000)⟩⟩, .regular ⟨.polynomial 8,[322, 4, 321, 310, 297],⟨areaIndex (4,5,8),true,(26551/250000)⟩⟩,
   .regular ⟨.polynomial 9,[324, 5, 322, 6, 10],⟨areaIndex (0,2,8),true,(47523/200000)⟩⟩, .regular ⟨.polynomial 9,[325, 6, 323, 7, 34],⟨areaIndex (3,4,8),true,(5009/40000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 324, 303, 11, 309, 325, 36],⟨areaIndex (2,5,8),true,(7343/50000)⟩⟩, .regular ⟨.polynomial 40,[4, 324, 307, 39, 315, 22, 277],⟨areaIndex (0,3,7),true,(10401/50000)⟩⟩,
   .regular ⟨.polynomial 30,[33, 311, 326, 7, 328, 314, 14],⟨areaIndex (0,2,7),true,(185467/1000000)⟩⟩, .regular ⟨.polynomial 32,[303, 327, 10],⟨areaIndex (0,2,8),false,(475831/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[304, 5, 328],⟨areaIndex (2,4,8),false,(275481/500000)⟩⟩, .regular ⟨.polynomial 33,[305, 37, 281],⟨areaIndex (0,4,9),false,(102037/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,9),false,(102037/125000)⟩, ⟨areaIndex (2,4,8),false,(275481/500000)⟩, ⟨areaIndex (0,2,8),false,(475831/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(185467/1000000)⟩, ⟨areaIndex (0,3,7),true,(10401/50000)⟩, ⟨areaIndex (2,5,8),true,(7343/50000)⟩,
   ⟨areaIndex (3,4,8),true,(5009/40000)⟩, ⟨areaIndex (0,2,8),true,(47523/200000)⟩, ⟨areaIndex (4,5,8),true,(26551/250000)⟩,
   ⟨areaIndex (2,3,4),true,(132359/1000000)⟩, ⟨areaIndex (0,3,9),true,(60797/250000)⟩, ⟨areaIndex (2,3,7),true,(4801/50000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 13,[332, 330, 6],⟨areaIndex (0,3,4),true,(12449/40000)⟩⟩, .regular ⟨.polynomial 39,[12, 316, 30],⟨areaIndex (2,3,8),true,(328041/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[10, 27, 311],⟨areaIndex (4,5,7),true,(6519/20000)⟩⟩, .regular ⟨.polynomial 16,[35],⟨areaIndex (2,4,5),false,(108393/125000)⟩⟩,
   .support 35 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [16, 5] ⟨areaIndex (2,4,9),true,(26591/200000)⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[311, 18, 335, 12, 15, 325, 317],⟨areaIndex (3,8,9),true,(3657/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[311, 320, 335, 9, 338, 4, 0],⟨areaIndex (3,7,8),true,(139123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[310, 18, 333, 334, 23, 24, 6],⟨areaIndex (0,4,7),true,(183459/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[311, 19, 334, 335, 27, 15, 340],⟨areaIndex (0,7,8),true,(118041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[312, 20, 335, 336, 334, 22, 15],⟨areaIndex (4,7,8),true,(25353/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[6, 7, 31, 328, 19, 333],⟨areaIndex (2,3,7),true,(48041/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[7, 8, 32, 329, 7],⟨areaIndex (4,5,7),false,(63229/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(63229/100000)⟩, ⟨areaIndex (2,3,7),true,(48041/500000)⟩, ⟨areaIndex (4,7,8),true,(25353/200000)⟩,
   ⟨areaIndex (0,7,8),true,(118041/1000000)⟩, ⟨areaIndex (0,4,7),true,(183459/500000)⟩, ⟨areaIndex (3,7,8),true,(139123/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(3657/25000)⟩, ⟨areaIndex (2,4,9),true,(26591/200000)⟩, ⟨areaIndex (2,4,5),false,(108393/125000)⟩,
   ⟨areaIndex (4,5,7),true,(6519/20000)⟩, ⟨areaIndex (2,3,8),true,(328041/1000000)⟩, ⟨areaIndex (0,3,4),true,(12449/40000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[13, 2, 327, 330, 331, 17],⟨areaIndex (2,5,7),true,(141933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[14, 3, 328, 331, 292, 31],⟨areaIndex (3,4,7),false,(245029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[2, 323, 4, 22, 294, 0],⟨areaIndex (3,4,8),false,(3918/15625)⟩⟩, .regular ⟨.polynomial 20,[6, 330],⟨areaIndex (0,2,4),true,(717891/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[19, 20, 5],⟨areaIndex (0,2,3),true,(489569/1000000)⟩⟩, .regular ⟨.polynomial 24,[6, 332, 10],⟨areaIndex (2,3,8),true,(65641/200000)⟩⟩,
   .regular ⟨.polynomial 26,[336, 333, 8],⟨areaIndex (2,4,8),true,(62553/200000)⟩⟩, .regular ⟨.polynomial 37,[28, 6, 342, 337, 15],⟨areaIndex (2,3,7),true,(48047/500000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 332, 19, 340, 299],⟨areaIndex (0,3,9),true,(121689/500000)⟩⟩, .regular ⟨.polynomial 36,[5, 333, 20, 16, 21],⟨areaIndex (2,3,4),true,(132479/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[353, 3, 352, 341, 328],⟨areaIndex (4,5,8),true,(53103/500000)⟩⟩, .regular ⟨.polynomial 9,[355, 4, 353, 5, 8],⟨areaIndex (0,2,8),true,(9509/40000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(9509/40000)⟩, ⟨areaIndex (4,5,8),true,(53103/500000)⟩, ⟨areaIndex (2,3,4),true,(132479/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(121689/500000)⟩, ⟨areaIndex (2,3,7),true,(48047/500000)⟩, ⟨areaIndex (2,4,8),true,(62553/200000)⟩,
   ⟨areaIndex (2,3,8),true,(65641/200000)⟩, ⟨areaIndex (0,2,3),true,(489569/1000000)⟩, ⟨areaIndex (0,2,4),true,(717891/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(3918/15625)⟩, ⟨areaIndex (3,4,7),false,(245029/1000000)⟩, ⟨areaIndex (2,5,7),true,(141933/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 9,[356, 5, 354, 6, 26],⟨areaIndex (3,4,8),true,(31319/250000)⟩⟩, .regular ⟨.polynomial 40,[3, 354, 337, 28, 345, 17, 307],⟨areaIndex (0,3,7),true,(13009/62500)⟩⟩,
   .regular ⟨.polynomial 30,[25, 341, 356, 6, 358, 344, 11],⟨areaIndex (0,2,7),true,(4639/25000)⟩⟩, .regular ⟨.polynomial 32,[333, 3, 357],⟨areaIndex (2,4,8),false,(137713/250000)⟩⟩,
   .regular ⟨.polynomial 13,[360, 358, 3],⟨areaIndex (0,3,4),true,(77819/250000)⟩⟩, .regular ⟨.polynomial 39,[9, 344, 22],⟨areaIndex (2,3,8),true,(328217/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 20, 339],⟨areaIndex (4,5,7),true,(325971/1000000)⟩⟩, .regular ⟨.polynomial 16,[26],⟨areaIndex (2,4,5),false,(173409/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[338, 13, 362, 8, 11, 352, 344],⟨areaIndex (3,8,9),true,(2927/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[338, 347, 362, 6, 365, 3, 0],⟨areaIndex (3,7,8),true,(139173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[337, 14, 360, 361, 359, 15, 9],⟨areaIndex (4,7,8),true,(63387/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[3, 4, 22, 353, 13, 358],⟨areaIndex (2,3,7),true,(769/8000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(769/8000)⟩, ⟨areaIndex (4,7,8),true,(63387/500000)⟩, ⟨areaIndex (3,7,8),true,(139173/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(2927/20000)⟩, ⟨areaIndex (2,4,5),false,(173409/200000)⟩, ⟨areaIndex (4,5,7),true,(325971/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(328217/1000000)⟩, ⟨areaIndex (0,3,4),true,(77819/250000)⟩, ⟨areaIndex (2,4,8),false,(137713/250000)⟩,
   ⟨areaIndex (0,2,7),true,(4639/25000)⟩, ⟨areaIndex (0,3,7),true,(13009/62500)⟩, ⟨areaIndex (3,4,8),true,(31319/250000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[4, 5, 23, 354, 4],⟨areaIndex (4,5,7),false,(39507/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[9, 2, 352, 355, 316, 22],⟨areaIndex (3,4,7),false,(245011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[1, 347, 3, 15, 318, 0],⟨areaIndex (3,4,8),false,(250733/1000000)⟩⟩, .regular ⟨.polynomial 42,[12, 13, 3],⟨areaIndex (0,2,3),true,(489829/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 355, 6],⟨areaIndex (2,3,8),true,(164149/500000)⟩⟩, .regular ⟨.polynomial 26,[359, 356, 6],⟨areaIndex (2,4,8),true,(156387/500000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 354, 13, 362, 321],⟨areaIndex (0,3,9),true,(243473/1000000)⟩⟩, .regular ⟨.polynomial 9,[375, 1, 373, 2, 4],⟨areaIndex (0,2,8),true,(237781/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(237781/1000000)⟩, ⟨areaIndex (0,3,9),true,(243473/1000000)⟩, ⟨areaIndex (2,4,8),true,(156387/500000)⟩,
   ⟨areaIndex (2,3,8),true,(164149/500000)⟩, ⟨areaIndex (0,2,3),true,(489829/1000000)⟩, ⟨areaIndex (3,4,8),false,(250733/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(245011/1000000)⟩, ⟨areaIndex (4,5,7),false,(39507/62500)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(237781/1000000)⟩, ⟨areaIndex (0,3,9),true,(243473/1000000)⟩, ⟨areaIndex (2,4,8),true,(156387/500000)⟩]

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
  have hsub : exported.all (state28.contains) = true := by decide +kernel
  intro e he
  exact hb29 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmppppStage1
