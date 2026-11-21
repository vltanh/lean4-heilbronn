module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(85193/125000)), ((21139/200000),(201211/500000)), ((206651/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((158663/500000),(175403/200000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((110183/250000),(881851/1000000)), ((119863/1000000),(683183/1000000)), ((21199/200000),(16967/25000)), ((83069/250000),(907/1000)), ((71/100),(1)), ((119863/1000000),(92589/125000))]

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
   Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(55802234439/62500000000)⟩, ⟨areaIndex (2,4,9),false,(10277946483/15625000000)⟩, ⟨areaIndex (2,4,5),false,(439406074859/500000000000)⟩,
   ⟨areaIndex (2,3,4),false,(84218529/125000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,4,5),false,(154378670211/200000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(55018801507/62500000000)⟩,
   ⟨areaIndex (0,1,3),false,(24133514201/31250000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(158663/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(5435783329/15625000000)⟩, ⟨areaIndex (0,2,3),true,(80202401449/250000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (55802234439/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (10277946483/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (439406074859/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (84218529/125000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (154378670211/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (55018801507/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (24133514201/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (158663/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (5435783329/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 0 8 1 2 3 5

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 2 4 0 3 7 9

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 3 5 0 2 4 8

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .affine (2,5,7,9)

def clause7 : Clause := [(relation7.index facts true).getD []]

def terms8 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause8 : Clause := [(terms8.index facts).getD []]

theorem clause8_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause8).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms9 : SignedPoly := [((1),[(4,5,7),(5,7,9)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(4,5,9)])]

def clause9 : Clause := [(terms9.index facts).getD []]

theorem clause9_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause9).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 4) (c := 3) (d := 9) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms10 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms11 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation13 : Relation := .fan (2,3,4) 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .fan (2,4,5) 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (3,5,7) 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (4,5,7) 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 5 0 3 4 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 5 0 3 7 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 4 8 0 2 3 5

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,4,5) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨5,0,4,7,8⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,4,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def terms27 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   clause8_holds S hbox hs,
   clause9_holds S hs,
   clause10_holds S hs,
   clause11_holds S hs,
   clause12_holds S hs,
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   clause27_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[41, 28, 40, 29, 9],⟨areaIndex (1,2,5),true,(53291/500000)⟩⟩, .regular ⟨.polynomial 1,[27, 23, 26, 24, 4],⟨areaIndex (2,5,7),true,(139597/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[28, 19, 26, 21, 5],⟨areaIndex (3,5,9),true,(13579/125000)⟩⟩, .regular ⟨.polynomial 3,[40, 22, 36, 30, 5],⟨areaIndex (0,3,4),true,(12539/100000)⟩⟩,
   .regular ⟨.polynomial 4,[33, 35, 30, 43, 3, 39, 8],⟨areaIndex (0,2,8),true,(101397/1000000)⟩⟩, .regular ⟨.polynomial 5,[19, 42, 35, 32, 39, 27, 6],⟨areaIndex (0,3,7),true,(5089/50000)⟩⟩,
   .regular ⟨.polynomial 6,[43, 21, 38, 32, 1, 25, 12],⟨areaIndex (2,4,8),true,(24161/200000)⟩⟩, .regular ⟨.polynomial 7,[5, 7, 27],⟨areaIndex (5,7,9),false,(660239/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[29],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .support 9 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [22, 1] ⟨areaIndex (4,5,9),true,(49467/500000)⟩,
   .regular ⟨.polynomial 10,[43],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 11,[30],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (4,5,9),true,(49467/500000)⟩,
   ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (5,7,9),false,(660239/1000000)⟩, ⟨areaIndex (2,4,8),true,(24161/200000)⟩,
   ⟨areaIndex (0,3,7),true,(5089/50000)⟩, ⟨areaIndex (0,2,8),true,(101397/1000000)⟩, ⟨areaIndex (0,3,4),true,(12539/100000)⟩,
   ⟨areaIndex (3,5,9),true,(13579/125000)⟩, ⟨areaIndex (2,5,7),true,(139597/1000000)⟩, ⟨areaIndex (1,2,5),true,(53291/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[19, 32, 42, 48, 8, 39, 29],⟨areaIndex (3,4,7),true,(24453/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[20, 33, 43, 49, 45, 6, 24],⟨areaIndex (4,7,8),true,(48363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[19, 26, 45, 46, 50, 36, 12],⟨areaIndex (2,7,8),true,(49307/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[20, 27, 46, 47, 9, 2, 31],⟨areaIndex (3,7,8),true,(157/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[19, 3, 38, 41, 4, 35],⟨areaIndex (3,5,7),false,(64377/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[20, 4, 39, 42, 17, 14, 7],⟨areaIndex (5,7,9),false,(308851/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 28, 2, 33, 44, 16],⟨areaIndex (2,5,8),true,(60211/500000)⟩⟩, .regular ⟨.polynomial 12,[4, 29],⟨areaIndex (2,3,5),true,(21827/31250)⟩⟩,
   .regular ⟨.polynomial 13,[45, 42, 7],⟨areaIndex (2,3,4),true,(61653/200000)⟩⟩, .regular ⟨.polynomial 14,[14, 2, 33],⟨areaIndex (2,4,5),true,(334227/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[37, 6, 32],⟨areaIndex (3,5,7),true,(779/2500)⟩⟩, .regular ⟨.polynomial 16,[35, 9, 33],⟨areaIndex (4,5,7),true,(141363/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(141363/500000)⟩, ⟨areaIndex (3,5,7),true,(779/2500)⟩, ⟨areaIndex (2,4,5),true,(334227/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(61653/200000)⟩, ⟨areaIndex (2,3,5),true,(21827/31250)⟩, ⟨areaIndex (2,5,8),true,(60211/500000)⟩,
   ⟨areaIndex (5,7,9),false,(308851/500000)⟩, ⟨areaIndex (3,5,7),false,(64377/100000)⟩, ⟨areaIndex (3,7,8),true,(157/1250)⟩,
   ⟨areaIndex (2,7,8),true,(49307/500000)⟩, ⟨areaIndex (4,7,8),true,(48363/500000)⟩, ⟨areaIndex (3,4,7),true,(24453/200000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 1,[4, 46, 49, 2, 27],⟨areaIndex (2,5,7),true,(71273/500000)⟩⟩, .regular ⟨.polynomial 2,[5, 42, 49, 44, 28],⟨areaIndex (3,5,9),true,(1707/15625)⟩⟩,
   .regular ⟨.polynomial 3,[63, 45, 59, 5, 17],⟨areaIndex (0,3,4),true,(513/3125)⟩⟩, .regular ⟨.polynomial 17,[7, 37, 2, 42, 10],⟨areaIndex (2,5,8),true,(121493/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[1, 0, 46, 17, 60, 8, 19],⟨areaIndex (0,3,8),true,(76871/500000)⟩⟩, .regular ⟨.polynomial 19,[43, 18, 59, 9, 63, 4, 29],⟨areaIndex (0,3,7),true,(116663/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[68, 42, 10, 62, 19, 48, 36],⟨areaIndex (2,4,8),true,(68591/500000)⟩⟩, .regular ⟨.polynomial 21,[2, 62, 46],⟨areaIndex (0,3,5),true,(169871/500000)⟩⟩,
   .regular ⟨.polynomial 22,[1, 4, 44],⟨areaIndex (2,4,5),true,(14067/40000)⟩⟩, .support 9 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [9, 15] ⟨areaIndex (4,5,9),true,(28003/250000)⟩,
   .regular ⟨.polynomial 11,[14],⟨areaIndex (3,4,5),false,(9423/31250)⟩⟩, .regular ⟨.polynomial 23,[14],⟨areaIndex (2,4,5),false,(138347/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(138347/200000)⟩, ⟨areaIndex (3,4,5),false,(9423/31250)⟩, ⟨areaIndex (4,5,9),true,(28003/250000)⟩,
   ⟨areaIndex (2,4,5),true,(14067/40000)⟩, ⟨areaIndex (0,3,5),true,(169871/500000)⟩, ⟨areaIndex (2,4,8),true,(68591/500000)⟩,
   ⟨areaIndex (0,3,7),true,(116663/1000000)⟩, ⟨areaIndex (0,3,8),true,(76871/500000)⟩, ⟨areaIndex (2,5,8),true,(121493/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(513/3125)⟩, ⟨areaIndex (3,5,9),true,(1707/15625)⟩, ⟨areaIndex (2,5,7),true,(71273/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 23,[3],⟨areaIndex (2,3,4),false,(25933/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[44, 57, 67, 73, 10, 16, 54],⟨areaIndex (3,4,7),true,(65691/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[45, 58, 68, 74, 70, 7, 49],⟨areaIndex (4,7,8),true,(2473/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[44, 51, 70, 71, 75, 61, 14],⟨areaIndex (2,7,8),true,(98969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[45, 52, 71, 72, 10, 2, 17],⟨areaIndex (3,7,8),true,(70961/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 3, 63, 66, 79, 78],⟨areaIndex (0,2,7),true,(47961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 4, 64, 67, 31, 10, 75],⟨areaIndex (0,5,7),true,(287713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 5, 65, 68, 23, 10],⟨areaIndex (2,5,7),true,(75319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 6, 66, 69, 32, 63],⟨areaIndex (3,5,7),false,(79181/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 7, 67, 70, 9, 10],⟨areaIndex (4,5,7),false,(67067/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[9, 8, 68, 71, 46, 20, 12],⟨areaIndex (5,7,9),false,(604949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 57, 6, 62, 27, 3],⟨areaIndex (2,5,8),true,(124661/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(124661/1000000)⟩, ⟨areaIndex (5,7,9),false,(604949/1000000)⟩, ⟨areaIndex (4,5,7),false,(67067/125000)⟩,
   ⟨areaIndex (3,5,7),false,(79181/125000)⟩, ⟨areaIndex (2,5,7),true,(75319/500000)⟩, ⟨areaIndex (0,5,7),true,(287713/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(47961/500000)⟩, ⟨areaIndex (3,7,8),true,(70961/500000)⟩, ⟨areaIndex (2,7,8),true,(98969/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(2473/25000)⟩, ⟨areaIndex (3,4,7),true,(65691/500000)⟩, ⟨areaIndex (2,3,4),false,(25933/40000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[2, 58, 9, 60, 81, 5],⟨areaIndex (0,5,8),true,(9823/100000)⟩⟩, .regular ⟨.polynomial 12,[9, 59],⟨areaIndex (2,3,5),true,(698819/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[82, 1, 62],⟨areaIndex (0,4,5),true,(28423/100000)⟩⟩, .regular ⟨.polynomial 13,[76, 73, 13],⟨areaIndex (2,3,4),true,(158691/500000)⟩⟩,
   .regular ⟨.polynomial 14,[21, 4, 64],⟨areaIndex (2,4,5),true,(354843/1000000)⟩⟩, .regular ⟨.polynomial 15,[68, 12, 63],⟨areaIndex (3,5,7),true,(163961/500000)⟩⟩,
   .regular ⟨.polynomial 16,[66, 15, 64],⟨areaIndex (4,5,7),true,(7123/25000)⟩⟩, .regular ⟨.polynomial 1,[5, 77, 80, 2, 18],⟨areaIndex (2,5,7),true,(18893/125000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 73, 80, 75, 19],⟨areaIndex (3,5,9),true,(113583/1000000)⟩⟩, .regular ⟨.polynomial 3,[94, 76, 6, 5, 21],⟨areaIndex (0,3,4),true,(88591/500000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 68, 15, 70, 12],⟨areaIndex (0,5,8),true,(99137/1000000)⟩⟩, .regular ⟨.polynomial 17,[9, 69, 3, 74, 14],⟨areaIndex (2,5,8),true,(124787/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(124787/1000000)⟩, ⟨areaIndex (0,5,8),true,(99137/1000000)⟩, ⟨areaIndex (0,3,4),true,(88591/500000)⟩,
   ⟨areaIndex (3,5,9),true,(113583/1000000)⟩, ⟨areaIndex (2,5,7),true,(18893/125000)⟩, ⟨areaIndex (4,5,7),true,(7123/25000)⟩,
   ⟨areaIndex (3,5,7),true,(163961/500000)⟩, ⟨areaIndex (2,4,5),true,(354843/1000000)⟩, ⟨areaIndex (2,3,4),true,(158691/500000)⟩,
   ⟨areaIndex (0,4,5),true,(28423/100000)⟩, ⟨areaIndex (2,3,5),true,(698819/1000000)⟩, ⟨areaIndex (0,5,8),true,(9823/100000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 18,[2, 0, 78, 49, 92, 10, 24],⟨areaIndex (0,3,8),true,(6537/40000)⟩⟩, .regular ⟨.polynomial 19,[75, 50, 91, 11, 95, 5, 61],⟨areaIndex (0,3,7),true,(23519/200000)⟩⟩,
   .regular ⟨.polynomial 20,[100, 74, 12, 94, 51, 80, 68],⟨areaIndex (2,4,8),true,(6861/50000)⟩⟩, .regular ⟨.polynomial 21,[2, 4, 78],⟨areaIndex (0,3,5),true,(177781/500000)⟩⟩,
   .regular ⟨.polynomial 26,[96, 5, 76],⟨areaIndex (0,4,5),true,(285137/1000000)⟩⟩, .regular ⟨.polynomial 22,[2, 5, 77],⟨areaIndex (2,4,5),true,(355007/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[32],⟨areaIndex (2,5,9),false,(221997/250000)⟩⟩, .support 9 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [12, 20] ⟨areaIndex (4,5,9),true,(116433/1000000)⟩,
   .regular ⟨.polynomial 10,[3],⟨areaIndex (0,2,5),true,(285137/1000000)⟩⟩, .regular ⟨.polynomial 11,[19],⟨areaIndex (3,4,5),false,(301181/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[18],⟨areaIndex (2,4,5),false,(341309/500000)⟩⟩, .regular ⟨.polynomial 23,[5],⟨areaIndex (2,3,4),false,(644993/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(644993/1000000)⟩, ⟨areaIndex (2,4,5),false,(341309/500000)⟩, ⟨areaIndex (3,4,5),false,(301181/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(285137/1000000)⟩, ⟨areaIndex (4,5,9),true,(116433/1000000)⟩, ⟨areaIndex (2,5,9),false,(221997/250000)⟩,
   ⟨areaIndex (2,4,5),true,(355007/1000000)⟩, ⟨areaIndex (0,4,5),true,(285137/1000000)⟩, ⟨areaIndex (0,3,5),true,(177781/500000)⟩,
   ⟨areaIndex (2,4,8),true,(6861/50000)⟩, ⟨areaIndex (0,3,7),true,(23519/200000)⟩, ⟨areaIndex (0,3,8),true,(6537/40000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[79, 92, 102, 30, 14, 20, 89],⟨areaIndex (3,4,7),true,(134349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[80, 93, 103, 31, 105, 10, 84],⟨areaIndex (4,7,8),true,(3957/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[79, 86, 15, 106, 32, 96, 18],⟨areaIndex (2,7,8),true,(100357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[80, 87, 16, 107, 13, 2, 21],⟨areaIndex (3,7,8),true,(145087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 3, 98, 101, 114, 113],⟨areaIndex (0,2,7),true,(48209/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 4, 99, 102, 8, 13, 12],⟨areaIndex (0,5,7),true,(295291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 5, 100, 103, 28, 12],⟨areaIndex (2,5,7),true,(37987/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 6, 101, 104, 67, 98],⟨areaIndex (3,5,7),false,(126407/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 7, 102, 105, 9, 10],⟨areaIndex (4,5,7),false,(105839/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[9, 8, 103, 106, 14, 24, 13],⟨areaIndex (5,7,9),false,(598749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 92, 6, 97, 32, 3],⟨areaIndex (2,5,8),true,(25037/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[2, 93, 9, 95, 18, 5],⟨areaIndex (0,5,8),true,(102003/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(102003/1000000)⟩, ⟨areaIndex (2,5,8),true,(25037/200000)⟩, ⟨areaIndex (5,7,9),false,(598749/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(105839/200000)⟩, ⟨areaIndex (3,5,7),false,(126407/200000)⟩, ⟨areaIndex (2,5,7),true,(37987/250000)⟩,
   ⟨areaIndex (0,5,7),true,(295291/1000000)⟩, ⟨areaIndex (0,2,7),true,(48209/500000)⟩, ⟨areaIndex (3,7,8),true,(145087/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(100357/1000000)⟩, ⟨areaIndex (4,7,8),true,(3957/40000)⟩, ⟨areaIndex (3,4,7),true,(134349/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 12,[9, 94],⟨areaIndex (2,3,5),true,(700207/1000000)⟩⟩, .regular ⟨.polynomial 24,[117, 1, 97],⟨areaIndex (0,4,5),true,(288003/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[111, 108, 13],⟨areaIndex (2,3,4),true,(320349/1000000)⟩⟩, .regular ⟨.polynomial 14,[24, 4, 99],⟨areaIndex (2,4,5),true,(71081/200000)⟩⟩,
   .regular ⟨.polynomial 15,[103, 12, 98],⟨areaIndex (3,5,7),true,(331087/1000000)⟩⟩, .regular ⟨.polynomial 16,[101, 15, 99],⟨areaIndex (4,5,7),true,(11397/40000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 112, 115, 2, 18],⟨areaIndex (2,5,7),true,(76103/500000)⟩⟩, .regular ⟨.polynomial 2,[6, 108, 115, 110, 19],⟨areaIndex (3,5,9),true,(11437/100000)⟩⟩,
   .regular ⟨.polynomial 3,[129, 111, 6, 5, 21],⟨areaIndex (0,3,4),true,(91277/500000)⟩⟩, .regular ⟨.polynomial 25,[7, 103, 15, 105, 12],⟨areaIndex (0,5,8),true,(102507/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 104, 3, 109, 14],⟨areaIndex (2,5,8),true,(125427/1000000)⟩⟩, .regular ⟨.polynomial 18,[2, 0, 113, 26, 127, 10, 24],⟨areaIndex (0,3,8),true,(83893/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(83893/500000)⟩, ⟨areaIndex (2,5,8),true,(125427/1000000)⟩, ⟨areaIndex (0,5,8),true,(102507/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(91277/500000)⟩, ⟨areaIndex (3,5,9),true,(11437/100000)⟩, ⟨areaIndex (2,5,7),true,(76103/500000)⟩,
   ⟨areaIndex (4,5,7),true,(11397/40000)⟩, ⟨areaIndex (3,5,7),true,(331087/1000000)⟩, ⟨areaIndex (2,4,5),true,(71081/200000)⟩,
   ⟨areaIndex (2,3,4),true,(320349/1000000)⟩, ⟨areaIndex (0,4,5),true,(288003/1000000)⟩, ⟨areaIndex (2,3,5),true,(700207/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 19,[110, 27, 126, 11, 130, 5, 29],⟨areaIndex (0,3,7),true,(3723/31250)⟩⟩, .regular ⟨.polynomial 20,[135, 109, 12, 129, 28, 115, 103],⟨areaIndex (2,4,8),true,(27603/200000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 4, 113],⟨areaIndex (0,3,5),true,(363293/1000000)⟩⟩, .regular ⟨.polynomial 26,[131, 5, 111],⟨areaIndex (0,4,5),true,(288507/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 5, 112],⟨areaIndex (2,4,5),true,(178221/500000)⟩⟩, .regular ⟨.polynomial 27,[33],⟨areaIndex (2,5,9),false,(883567/1000000)⟩⟩,
   .support 9 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [12, 20] ⟨areaIndex (4,5,9),true,(118161/1000000)⟩, .regular ⟨.polynomial 10,[3],⟨areaIndex (0,2,5),true,(288507/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[19],⟨areaIndex (3,4,5),false,(299793/1000000)⟩⟩, .regular ⟨.polynomial 23,[18],⟨areaIndex (2,4,5),false,(679651/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[5],⟨areaIndex (2,3,4),false,(321779/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[115, 132, 10, 30, 139, 9, 125],⟨areaIndex (4,7,8),true,(24773/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(24773/250000)⟩, ⟨areaIndex (2,3,4),false,(321779/500000)⟩, ⟨areaIndex (2,4,5),false,(679651/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(299793/1000000)⟩, ⟨areaIndex (0,2,5),true,(288507/1000000)⟩, ⟨areaIndex (4,5,9),true,(118161/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(883567/1000000)⟩, ⟨areaIndex (2,4,5),true,(178221/500000)⟩, ⟨areaIndex (0,4,5),true,(288507/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(363293/1000000)⟩, ⟨areaIndex (2,4,8),true,(27603/200000)⟩, ⟨areaIndex (0,3,7),true,(3723/31250)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[115, 128, 138, 31, 15, 21, 125],⟨areaIndex (3,4,7),true,(67733/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[114, 121, 15, 141, 32, 131, 18],⟨areaIndex (2,7,8),true,(20109/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[115, 122, 16, 142, 13, 1, 21],⟨areaIndex (3,7,8),true,(146841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 2, 133, 136, 149, 148],⟨areaIndex (0,2,7),true,(96633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 3, 134, 137, 8, 13, 12],⟨areaIndex (0,5,7),true,(149657/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 4, 135, 138, 28, 12],⟨areaIndex (2,5,7),true,(30539/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 5, 136, 139, 102, 133],⟨areaIndex (3,5,7),false,(315711/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 6, 137, 140, 9, 10],⟨areaIndex (4,5,7),false,(526543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[9, 7, 138, 141, 14, 24, 13],⟨areaIndex (5,7,9),false,(297299/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 127, 6, 132, 32, 3],⟨areaIndex (2,5,8),true,(125621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[2, 128, 10, 130, 18, 5],⟨areaIndex (0,5,8),true,(103823/1000000)⟩⟩, .regular ⟨.polynomial 12,[9, 129],⟨areaIndex (2,3,5),true,(140079/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(140079/200000)⟩, ⟨areaIndex (0,5,8),true,(103823/1000000)⟩, ⟨areaIndex (2,5,8),true,(125621/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(297299/500000)⟩, ⟨areaIndex (4,5,7),false,(526543/1000000)⟩, ⟨areaIndex (3,5,7),false,(315711/500000)⟩,
   ⟨areaIndex (2,5,7),true,(30539/200000)⟩, ⟨areaIndex (0,5,7),true,(149657/500000)⟩, ⟨areaIndex (0,2,7),true,(96633/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(146841/1000000)⟩, ⟨areaIndex (2,7,8),true,(20109/200000)⟩, ⟨areaIndex (3,4,7),true,(67733/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 24,[152, 1, 132],⟨areaIndex (0,4,5),true,(289823/1000000)⟩⟩, .regular ⟨.polynomial 13,[146, 143, 12],⟨areaIndex (2,3,4),true,(160733/500000)⟩⟩,
   .regular ⟨.polynomial 14,[24, 4, 134],⟨areaIndex (2,4,5),true,(89159/250000)⟩⟩, .regular ⟨.polynomial 15,[138, 12, 133],⟨areaIndex (3,5,7),true,(332841/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[136, 16, 134],⟨areaIndex (4,5,7),true,(71273/250000)⟩⟩, .regular ⟨.polynomial 1,[5, 147, 150, 2, 18],⟨areaIndex (2,5,7),true,(611/4000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 143, 150, 145, 19],⟨areaIndex (3,5,9),true,(28663/250000)⟩⟩, .regular ⟨.polynomial 3,[164, 146, 6, 5, 21],⟨areaIndex (0,3,4),true,(36937/200000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 138, 15, 140, 12],⟨areaIndex (0,5,8),true,(20811/200000)⟩⟩, .regular ⟨.polynomial 17,[9, 139, 3, 144, 14],⟨areaIndex (2,5,8),true,(15707/125000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 0, 148, 26, 162, 10, 24],⟨areaIndex (0,3,8),true,(169461/1000000)⟩⟩, .regular ⟨.polynomial 19,[145, 27, 161, 11, 165, 5, 29],⟨areaIndex (0,3,7),true,(30041/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(30041/250000)⟩, ⟨areaIndex (0,3,8),true,(169461/1000000)⟩, ⟨areaIndex (2,5,8),true,(15707/125000)⟩,
   ⟨areaIndex (0,5,8),true,(20811/200000)⟩, ⟨areaIndex (0,3,4),true,(36937/200000)⟩, ⟨areaIndex (3,5,9),true,(28663/250000)⟩,
   ⟨areaIndex (2,5,7),true,(611/4000)⟩, ⟨areaIndex (4,5,7),true,(71273/250000)⟩, ⟨areaIndex (3,5,7),true,(332841/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(89159/250000)⟩, ⟨areaIndex (2,3,4),true,(160733/500000)⟩, ⟨areaIndex (0,4,5),true,(289823/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 20,[170, 144, 12, 164, 28, 150, 138],⟨areaIndex (2,4,8),true,(138391/1000000)⟩⟩, .regular ⟨.polynomial 21,[2, 4, 148],⟨areaIndex (0,3,5),true,(91629/250000)⟩⟩,
   .regular ⟨.polynomial 26,[166, 5, 146],⟨areaIndex (0,4,5),true,(58011/200000)⟩⟩, .regular ⟨.polynomial 22,[2, 5, 147],⟨areaIndex (2,4,5),true,(357047/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[33],⟨areaIndex (2,5,9),false,(881839/1000000)⟩⟩, .support 9 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [12, 20] ⟨areaIndex (4,5,9),true,(29847/250000)⟩,
   .regular ⟨.polynomial 10,[3],⟨areaIndex (0,2,5),true,(58011/200000)⟩⟩, .regular ⟨.polynomial 11,[19],⟨areaIndex (3,4,5),false,(59921/200000)⟩⟩,
   .regular ⟨.polynomial 23,[18],⟨areaIndex (2,4,5),false,(339267/500000)⟩⟩, .regular ⟨.polynomial 23,[5],⟨areaIndex (2,3,4),false,(642953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[150, 167, 10, 30, 174, 9, 160],⟨areaIndex (4,7,8),true,(24799/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[150, 163, 173, 31, 15, 21, 160],⟨areaIndex (3,4,7),true,(67951/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(67951/500000)⟩, ⟨areaIndex (4,7,8),true,(24799/250000)⟩, ⟨areaIndex (2,3,4),false,(642953/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(339267/500000)⟩, ⟨areaIndex (3,4,5),false,(59921/200000)⟩, ⟨areaIndex (0,2,5),true,(58011/200000)⟩,
   ⟨areaIndex (4,5,9),true,(29847/250000)⟩, ⟨areaIndex (2,5,9),false,(881839/1000000)⟩, ⟨areaIndex (2,4,5),true,(357047/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(58011/200000)⟩, ⟨areaIndex (0,3,5),true,(91629/250000)⟩, ⟨areaIndex (2,4,8),true,(138391/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[149, 156, 15, 176, 32, 166, 18],⟨areaIndex (2,7,8),true,(25159/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[150, 157, 16, 177, 13, 1, 21],⟨areaIndex (3,7,8),true,(147909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 2, 168, 171, 184, 183],⟨areaIndex (0,2,7),true,(24181/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 3, 169, 172, 8, 13, 12],⟨areaIndex (0,5,7),true,(150557/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 4, 170, 173, 28, 12],⟨areaIndex (2,5,7),true,(152953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 5, 171, 174, 137, 168],⟨areaIndex (3,5,7),false,(315581/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 6, 172, 175, 9, 10],⟨areaIndex (4,5,7),false,(262789/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[9, 7, 173, 176, 14, 24, 13],⟨areaIndex (5,7,9),false,(592879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 162, 6, 167, 32, 3],⟨areaIndex (2,5,8),true,(62869/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[2, 163, 10, 165, 18, 5],⟨areaIndex (0,5,8),true,(52303/500000)⟩⟩,
   .regular ⟨.polynomial 12,[9, 164],⟨areaIndex (2,3,5),true,(350243/500000)⟩⟩, .regular ⟨.polynomial 24,[187, 1, 167],⟨areaIndex (0,4,5),true,(145303/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(145303/500000)⟩, ⟨areaIndex (2,3,5),true,(350243/500000)⟩, ⟨areaIndex (0,5,8),true,(52303/500000)⟩,
   ⟨areaIndex (2,5,8),true,(62869/500000)⟩, ⟨areaIndex (5,7,9),false,(592879/1000000)⟩, ⟨areaIndex (4,5,7),false,(262789/500000)⟩,
   ⟨areaIndex (3,5,7),false,(315581/500000)⟩, ⟨areaIndex (2,5,7),true,(152953/1000000)⟩, ⟨areaIndex (0,5,7),true,(150557/500000)⟩,
   ⟨areaIndex (0,2,7),true,(24181/250000)⟩, ⟨areaIndex (3,7,8),true,(147909/1000000)⟩, ⟨areaIndex (2,7,8),true,(25159/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 13,[181, 178, 12],⟨areaIndex (2,3,4),true,(160951/500000)⟩⟩, .regular ⟨.polynomial 14,[24, 4, 169],⟨areaIndex (2,4,5),true,(357129/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[173, 12, 168],⟨areaIndex (3,5,7),true,(333909/1000000)⟩⟩, .regular ⟨.polynomial 16,[171, 16, 169],⟨areaIndex (4,5,7),true,(71299/250000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 182, 185, 2, 18],⟨areaIndex (2,5,7),true,(76489/500000)⟩⟩, .regular ⟨.polynomial 2,[6, 178, 185, 180, 19],⟨areaIndex (3,5,9),true,(114773/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[199, 181, 6, 5, 21],⟨areaIndex (0,3,4),true,(185547/1000000)⟩⟩, .regular ⟨.polynomial 25,[7, 173, 15, 175, 12],⟨areaIndex (0,5,8),true,(104703/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 174, 3, 179, 14],⟨areaIndex (2,5,8),true,(25151/200000)⟩⟩, .regular ⟨.polynomial 18,[2, 0, 183, 26, 197, 10, 24],⟨areaIndex (0,3,8),true,(170151/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[180, 27, 196, 11, 200, 5, 29],⟨areaIndex (0,3,7),true,(120597/1000000)⟩⟩, .regular ⟨.polynomial 20,[205, 179, 12, 199, 28, 185, 173],⟨areaIndex (2,4,8),true,(34641/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(34641/250000)⟩, ⟨areaIndex (0,3,7),true,(120597/1000000)⟩, ⟨areaIndex (0,3,8),true,(170151/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(25151/200000)⟩, ⟨areaIndex (0,5,8),true,(104703/1000000)⟩, ⟨areaIndex (0,3,4),true,(185547/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(114773/1000000)⟩, ⟨areaIndex (2,5,7),true,(76489/500000)⟩, ⟨areaIndex (4,5,7),true,(71299/250000)⟩,
   ⟨areaIndex (3,5,7),true,(333909/1000000)⟩, ⟨areaIndex (2,4,5),true,(357129/1000000)⟩, ⟨areaIndex (2,3,4),true,(160951/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 21,[2, 4, 183],⟨areaIndex (0,3,5),true,(183927/500000)⟩⟩, .regular ⟨.polynomial 26,[201, 5, 181],⟨areaIndex (0,4,5),true,(290703/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 5, 182],⟨areaIndex (2,4,5),true,(357319/1000000)⟩⟩, .regular ⟨.polynomial 27,[33],⟨areaIndex (2,5,9),false,(220153/250000)⟩⟩,
   .support 9 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [12, 20] ⟨areaIndex (4,5,9),true,(11991/100000)⟩, .regular ⟨.polynomial 10,[3],⟨areaIndex (0,2,5),true,(290703/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[19],⟨areaIndex (3,4,5),false,(149757/500000)⟩⟩, .regular ⟨.polynomial 23,[18],⟨areaIndex (2,4,5),false,(339049/500000)⟩⟩,
   .regular ⟨.polynomial 23,[5],⟨areaIndex (2,3,4),false,(642681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[185, 202, 10, 30, 209, 9, 195],⟨areaIndex (4,7,8),true,(49621/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[185, 198, 208, 31, 15, 21, 195],⟨areaIndex (3,4,7),true,(34019/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[184, 191, 15, 211, 32, 201, 18],⟨areaIndex (2,7,8),true,(4027/40000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(4027/40000)⟩, ⟨areaIndex (3,4,7),true,(34019/250000)⟩, ⟨areaIndex (4,7,8),true,(49621/500000)⟩,
   ⟨areaIndex (2,3,4),false,(642681/1000000)⟩, ⟨areaIndex (2,4,5),false,(339049/500000)⟩, ⟨areaIndex (3,4,5),false,(149757/500000)⟩,
   ⟨areaIndex (0,2,5),true,(290703/1000000)⟩, ⟨areaIndex (4,5,9),true,(11991/100000)⟩, ⟨areaIndex (2,5,9),false,(220153/250000)⟩,
   ⟨areaIndex (2,4,5),true,(357319/1000000)⟩, ⟨areaIndex (0,4,5),true,(290703/1000000)⟩, ⟨areaIndex (0,3,5),true,(183927/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[185, 192, 16, 212, 13, 1, 21],⟨areaIndex (3,7,8),true,(148397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 2, 203, 206, 219, 218],⟨areaIndex (0,2,7),true,(19353/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 3, 204, 207, 8, 13, 12],⟨areaIndex (0,5,7),true,(301867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 4, 205, 208, 28, 12],⟨areaIndex (2,5,7),true,(153071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 5, 206, 209, 172, 203],⟨areaIndex (3,5,7),false,(315523/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 6, 207, 210, 9, 10],⟨areaIndex (4,5,7),false,(52519/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[9, 7, 208, 211, 14, 24, 13],⟨areaIndex (5,7,9),false,(36987/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 197, 6, 202, 32, 3],⟨areaIndex (2,5,8),true,(3931/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[2, 198, 10, 200, 18, 5],⟨areaIndex (0,5,8),true,(104931/1000000)⟩⟩, .regular ⟨.polynomial 12,[9, 199],⟨areaIndex (2,3,5),true,(28021/40000)⟩⟩,
   .regular ⟨.polynomial 24,[222, 1, 202],⟨areaIndex (0,4,5),true,(290931/1000000)⟩⟩, .regular ⟨.polynomial 13,[216, 213, 12],⟨areaIndex (2,3,4),true,(80519/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(80519/250000)⟩, ⟨areaIndex (0,4,5),true,(290931/1000000)⟩, ⟨areaIndex (2,3,5),true,(28021/40000)⟩,
   ⟨areaIndex (0,5,8),true,(104931/1000000)⟩, ⟨areaIndex (2,5,8),true,(3931/31250)⟩, ⟨areaIndex (5,7,9),false,(36987/62500)⟩,
   ⟨areaIndex (4,5,7),false,(52519/100000)⟩, ⟨areaIndex (3,5,7),false,(315523/500000)⟩, ⟨areaIndex (2,5,7),true,(153071/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(301867/1000000)⟩, ⟨areaIndex (0,2,7),true,(19353/200000)⟩, ⟨areaIndex (3,7,8),true,(148397/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 14,[24, 4, 204],⟨areaIndex (2,4,5),true,(89339/250000)⟩⟩, .regular ⟨.polynomial 15,[208, 12, 203],⟨areaIndex (3,5,7),true,(334397/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[206, 16, 204],⟨areaIndex (4,5,7),true,(142621/500000)⟩⟩, .regular ⟨.polynomial 1,[5, 217, 220, 2, 18],⟨areaIndex (2,5,7),true,(76541/500000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 213, 220, 215, 19],⟨areaIndex (3,5,9),true,(28707/250000)⟩⟩, .regular ⟨.polynomial 3,[234, 216, 6, 5, 21],⟨areaIndex (0,3,4),true,(37179/200000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 208, 15, 210, 12],⟨areaIndex (0,5,8),true,(104971/1000000)⟩⟩, .regular ⟨.polynomial 17,[9, 209, 3, 214, 14],⟨areaIndex (2,5,8),true,(125799/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 0, 218, 26, 232, 10, 24],⟨areaIndex (0,3,8),true,(2663/15625)⟩⟩, .regular ⟨.polynomial 19,[215, 27, 231, 11, 235, 5, 29],⟨areaIndex (0,3,7),true,(7553/62500)⟩⟩,
   .regular ⟨.polynomial 20,[240, 214, 12, 234, 28, 220, 208],⟨areaIndex (2,4,8),true,(34659/250000)⟩⟩, .regular ⟨.polynomial 21,[2, 4, 218],⟨areaIndex (0,3,5),true,(368403/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(368403/1000000)⟩, ⟨areaIndex (2,4,8),true,(34659/250000)⟩, ⟨areaIndex (0,3,7),true,(7553/62500)⟩,
   ⟨areaIndex (0,3,8),true,(2663/15625)⟩, ⟨areaIndex (2,5,8),true,(125799/1000000)⟩, ⟨areaIndex (0,5,8),true,(104971/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(37179/200000)⟩, ⟨areaIndex (3,5,9),true,(28707/250000)⟩, ⟨areaIndex (2,5,7),true,(76541/500000)⟩,
   ⟨areaIndex (4,5,7),true,(142621/500000)⟩, ⟨areaIndex (3,5,7),true,(334397/1000000)⟩, ⟨areaIndex (2,4,5),true,(89339/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 26,[236, 5, 216],⟨areaIndex (0,4,5),true,(290971/1000000)⟩⟩, .regular ⟨.polynomial 22,[2, 5, 217],⟨areaIndex (2,4,5),true,(71487/200000)⟩⟩,
   .regular ⟨.polynomial 27,[33],⟨areaIndex (2,5,9),false,(88009/100000)⟩⟩, .support 9 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [12, 20] ⟨areaIndex (4,5,9),true,(120233/1000000)⟩,
   .regular ⟨.polynomial 10,[3],⟨areaIndex (0,2,5),true,(290971/1000000)⟩⟩, .regular ⟨.polynomial 11,[19],⟨areaIndex (3,4,5),false,(11979/40000)⟩⟩,
   .regular ⟨.polynomial 23,[18],⟨areaIndex (2,4,5),false,(169481/250000)⟩⟩, .regular ⟨.polynomial 23,[5],⟨areaIndex (2,3,4),false,(128513/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[220, 237, 10, 30, 244, 9, 230],⟨areaIndex (4,7,8),true,(1551/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[220, 233, 243, 31, 15, 21, 230],⟨areaIndex (3,4,7),true,(27229/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[219, 226, 15, 246, 32, 236, 18],⟨areaIndex (2,7,8),true,(25173/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[220, 227, 16, 247, 13, 1, 21],⟨areaIndex (3,7,8),true,(148657/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(148657/1000000)⟩, ⟨areaIndex (2,7,8),true,(25173/250000)⟩, ⟨areaIndex (3,4,7),true,(27229/200000)⟩,
   ⟨areaIndex (4,7,8),true,(1551/15625)⟩, ⟨areaIndex (2,3,4),false,(128513/200000)⟩, ⟨areaIndex (2,4,5),false,(169481/250000)⟩,
   ⟨areaIndex (3,4,5),false,(11979/40000)⟩, ⟨areaIndex (0,2,5),true,(290971/1000000)⟩, ⟨areaIndex (4,5,9),true,(120233/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(88009/100000)⟩, ⟨areaIndex (2,4,5),true,(71487/200000)⟩, ⟨areaIndex (0,4,5),true,(290971/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 2, 238, 241, 254, 253],⟨areaIndex (0,2,7),true,(48391/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 3, 239, 242, 8, 13, 12],⟨areaIndex (0,5,7),true,(302177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 4, 240, 243, 28, 12],⟨areaIndex (2,5,7),true,(153121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 5, 241, 244, 207, 238],⟨areaIndex (3,5,7),false,(157749/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 6, 242, 245, 9, 10],⟨areaIndex (4,5,7),false,(525033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[9, 7, 243, 246, 14, 24, 13],⟨areaIndex (5,7,9),false,(295657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 232, 6, 237, 32, 3],⟨areaIndex (2,5,8),true,(25163/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[2, 233, 10, 235, 18, 5],⟨areaIndex (0,5,8),true,(21013/200000)⟩⟩,
   .regular ⟨.polynomial 12,[9, 234],⟨areaIndex (2,3,5),true,(350271/500000)⟩⟩, .regular ⟨.polynomial 24,[257, 1, 237],⟨areaIndex (0,4,5),true,(58213/200000)⟩⟩,
   .regular ⟨.polynomial 13,[251, 248, 12],⟨areaIndex (2,3,4),true,(64429/200000)⟩⟩, .regular ⟨.polynomial 14,[24, 4, 239],⟨areaIndex (2,4,5),true,(357451/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(357451/1000000)⟩, ⟨areaIndex (2,3,4),true,(64429/200000)⟩, ⟨areaIndex (0,4,5),true,(58213/200000)⟩,
   ⟨areaIndex (2,3,5),true,(350271/500000)⟩, ⟨areaIndex (0,5,8),true,(21013/200000)⟩, ⟨areaIndex (2,5,8),true,(25163/200000)⟩,
   ⟨areaIndex (5,7,9),false,(295657/500000)⟩, ⟨areaIndex (4,5,7),false,(525033/1000000)⟩, ⟨areaIndex (3,5,7),false,(157749/250000)⟩,
   ⟨areaIndex (2,5,7),true,(153121/1000000)⟩, ⟨areaIndex (0,5,7),true,(302177/1000000)⟩, ⟨areaIndex (0,2,7),true,(48391/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 15,[243, 12, 238],⟨areaIndex (3,5,7),true,(334657/1000000)⟩⟩, .regular ⟨.polynomial 16,[241, 16, 239],⟨areaIndex (4,5,7),true,(17829/62500)⟩⟩,
   .regular ⟨.polynomial 1,[5, 252, 255, 2, 18],⟨areaIndex (2,5,7),true,(49/320)⟩⟩, .regular ⟨.polynomial 3,[268, 250, 5, 4, 20],⟨areaIndex (0,3,4),true,(46509/250000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 242, 14, 244, 11],⟨areaIndex (0,5,8),true,(105081/1000000)⟩⟩, .regular ⟨.polynomial 17,[8, 243, 2, 248, 13],⟨areaIndex (2,5,8),true,(62909/500000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 0, 252, 25, 266, 9, 23],⟨areaIndex (0,3,8),true,(85273/500000)⟩⟩, .regular ⟨.polynomial 19,[249, 26, 265, 10, 269, 4, 28],⟨areaIndex (0,3,7),true,(24191/200000)⟩⟩,
   .regular ⟨.polynomial 20,[274, 248, 11, 268, 27, 254, 242],⟨areaIndex (2,4,8),true,(138667/1000000)⟩⟩, .regular ⟨.polynomial 21,[2, 4, 252],⟨areaIndex (0,3,5),true,(368627/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[270, 5, 250],⟨areaIndex (0,4,5),true,(291081/1000000)⟩⟩, .regular ⟨.polynomial 22,[2, 5, 251],⟨areaIndex (2,4,5),true,(71497/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(71497/200000)⟩, ⟨areaIndex (0,4,5),true,(291081/1000000)⟩, ⟨areaIndex (0,3,5),true,(368627/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(138667/1000000)⟩, ⟨areaIndex (0,3,7),true,(24191/200000)⟩, ⟨areaIndex (0,3,8),true,(85273/500000)⟩,
   ⟨areaIndex (2,5,8),true,(62909/500000)⟩, ⟨areaIndex (0,5,8),true,(105081/1000000)⟩, ⟨areaIndex (0,3,4),true,(46509/250000)⟩,
   ⟨areaIndex (2,5,7),true,(49/320)⟩, ⟨areaIndex (4,5,7),true,(17829/62500)⟩, ⟨areaIndex (3,5,7),true,(334657/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 27,[32],⟨areaIndex (2,5,9),false,(879767/1000000)⟩⟩, .support 9 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [11, 19] ⟨areaIndex (4,5,9),true,(963/8000)⟩,
   .regular ⟨.polynomial 10,[3],⟨areaIndex (0,2,5),true,(291081/1000000)⟩⟩, .regular ⟨.polynomial 11,[18],⟨areaIndex (3,4,5),false,(149729/500000)⟩⟩,
   .regular ⟨.polynomial 23,[17],⟨areaIndex (2,4,5),false,(135571/200000)⟩⟩, .regular ⟨.polynomial 23,[5],⟨areaIndex (2,3,4),false,(128503/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[254, 271, 10, 29, 278, 9, 264],⟨areaIndex (4,7,8),true,(49637/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[254, 267, 277, 30, 15, 20, 264],⟨areaIndex (3,4,7),true,(68087/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[253, 260, 15, 280, 31, 270, 17],⟨areaIndex (2,7,8),true,(100699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[254, 261, 16, 281, 13, 1, 20],⟨areaIndex (3,7,8),true,(74387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 2, 272, 275, 288, 287],⟨areaIndex (0,2,7),true,(9679/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 3, 273, 276, 8, 13, 12],⟨areaIndex (0,5,7),true,(60461/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(60461/200000)⟩, ⟨areaIndex (0,2,7),true,(9679/100000)⟩, ⟨areaIndex (3,7,8),true,(74387/500000)⟩,
   ⟨areaIndex (2,7,8),true,(100699/1000000)⟩, ⟨areaIndex (3,4,7),true,(68087/500000)⟩, ⟨areaIndex (4,7,8),true,(49637/500000)⟩,
   ⟨areaIndex (2,3,4),false,(128503/200000)⟩, ⟨areaIndex (2,4,5),false,(135571/200000)⟩, ⟨areaIndex (3,4,5),false,(149729/500000)⟩,
   ⟨areaIndex (0,2,5),true,(291081/1000000)⟩, ⟨areaIndex (4,5,9),true,(963/8000)⟩, ⟨areaIndex (2,5,9),false,(879767/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 4, 274, 277, 27, 12],⟨areaIndex (2,5,7),true,(76571/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 5, 275, 278, 241, 272],⟨areaIndex (3,5,7),false,(315487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 6, 276, 279, 9, 10],⟨areaIndex (4,5,7),false,(52497/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 265, 5, 270, 30, 2],⟨areaIndex (2,5,8),true,(5033/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[1, 266, 9, 268, 17, 4],⟨areaIndex (0,5,8),true,(657/6250)⟩⟩, .regular ⟨.polynomial 12,[8, 267],⟨areaIndex (2,3,5),true,(700549/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[290, 1, 270],⟨areaIndex (0,4,5),true,(3639/12500)⟩⟩, .regular ⟨.polynomial 13,[284, 281, 11],⟨areaIndex (2,3,4),true,(161087/500000)⟩⟩,
   .regular ⟨.polynomial 14,[23, 4, 272],⟨areaIndex (2,4,5),true,(89373/250000)⟩⟩, .regular ⟨.polynomial 15,[276, 11, 271],⟨areaIndex (3,5,7),true,(167387/500000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 284, 287, 1, 16],⟨areaIndex (2,5,7),true,(19143/125000)⟩⟩, .regular ⟨.polynomial 3,[300, 282, 4, 3, 18],⟨areaIndex (0,3,4),true,(93047/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(93047/500000)⟩, ⟨areaIndex (2,5,7),true,(19143/125000)⟩, ⟨areaIndex (3,5,7),true,(167387/500000)⟩,
   ⟨areaIndex (2,4,5),true,(89373/250000)⟩, ⟨areaIndex (2,3,4),true,(161087/500000)⟩, ⟨areaIndex (0,4,5),true,(3639/12500)⟩,
   ⟨areaIndex (2,3,5),true,(700549/1000000)⟩, ⟨areaIndex (0,5,8),true,(657/6250)⟩, ⟨areaIndex (2,5,8),true,(5033/40000)⟩,
   ⟨areaIndex (4,5,7),false,(52497/100000)⟩, ⟨areaIndex (3,5,7),false,(315487/500000)⟩, ⟨areaIndex (2,5,7),true,(76571/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 25,[5, 274, 12, 276, 9],⟨areaIndex (0,5,8),true,(105127/1000000)⟩⟩, .regular ⟨.polynomial 17,[7, 275, 2, 280, 11],⟨areaIndex (2,5,8),true,(62913/500000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 0, 284, 23, 298, 8, 21],⟨areaIndex (0,3,8),true,(5331/31250)⟩⟩, .regular ⟨.polynomial 19,[281, 24, 297, 9, 301, 4, 26],⟨areaIndex (0,3,7),true,(121013/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[306, 280, 10, 300, 25, 286, 274],⟨areaIndex (2,4,8),true,(138679/1000000)⟩⟩, .regular ⟨.polynomial 21,[2, 4, 284],⟨areaIndex (0,3,5),true,(368719/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[302, 5, 282],⟨areaIndex (0,4,5),true,(291127/1000000)⟩⟩, .regular ⟨.polynomial 22,[2, 5, 283],⟨areaIndex (2,4,5),true,(71501/200000)⟩⟩,
   .regular ⟨.polynomial 27,[30],⟨areaIndex (2,5,9),false,(7037/8000)⟩⟩, .regular ⟨.polynomial 10,[2],⟨areaIndex (0,2,5),true,(291127/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[16],⟨areaIndex (3,4,5),false,(299451/1000000)⟩⟩, .regular ⟨.polynomial 23,[15],⟨areaIndex (2,4,5),false,(338913/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(338913/500000)⟩, ⟨areaIndex (3,4,5),false,(299451/1000000)⟩, ⟨areaIndex (0,2,5),true,(291127/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(7037/8000)⟩, ⟨areaIndex (2,4,5),true,(71501/200000)⟩, ⟨areaIndex (0,4,5),true,(291127/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(368719/1000000)⟩, ⟨areaIndex (2,4,8),true,(138679/1000000)⟩, ⟨areaIndex (0,3,7),true,(121013/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(5331/31250)⟩, ⟨areaIndex (2,5,8),true,(62913/500000)⟩, ⟨areaIndex (0,5,8),true,(105127/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 23,[4],⟨areaIndex (2,3,4),false,(128499/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[285, 302, 9, 26, 309, 8, 295],⟨areaIndex (4,7,8),true,(99279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[285, 298, 308, 27, 14, 18, 295],⟨areaIndex (3,4,7),true,(27237/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[284, 291, 14, 311, 28, 301, 16],⟨areaIndex (2,7,8),true,(50351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[285, 292, 15, 312, 12, 1, 18],⟨areaIndex (3,7,8),true,(148833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 2, 303, 306, 319, 318],⟨areaIndex (0,2,7),true,(96793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 3, 304, 307, 8, 12, 11],⟨areaIndex (0,5,7),true,(151179/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 4, 305, 308, 25, 11],⟨areaIndex (2,5,7),true,(153151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 5, 306, 309, 272, 303],⟨areaIndex (3,5,7),false,(315483/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 6, 307, 310, 9, 10],⟨areaIndex (4,5,7),false,(524943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 296, 5, 301, 28, 2],⟨areaIndex (2,5,8),true,(125829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[1, 297, 9, 299, 16, 4],⟨areaIndex (0,5,8),true,(105143/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(105143/1000000)⟩, ⟨areaIndex (2,5,8),true,(125829/1000000)⟩, ⟨areaIndex (4,5,7),false,(524943/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(315483/500000)⟩, ⟨areaIndex (2,5,7),true,(153151/1000000)⟩, ⟨areaIndex (0,5,7),true,(151179/500000)⟩,
   ⟨areaIndex (0,2,7),true,(96793/1000000)⟩, ⟨areaIndex (3,7,8),true,(148833/1000000)⟩, ⟨areaIndex (2,7,8),true,(50351/500000)⟩,
   ⟨areaIndex (3,4,7),true,(27237/200000)⟩, ⟨areaIndex (4,7,8),true,(99279/1000000)⟩, ⟨areaIndex (2,3,4),false,(128499/200000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 12,[8, 298],⟨areaIndex (2,3,5),true,(87569/125000)⟩⟩, .regular ⟨.polynomial 24,[321, 1, 301],⟨areaIndex (0,4,5),true,(291143/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[315, 312, 11],⟨areaIndex (2,3,4),true,(64437/200000)⟩⟩, .regular ⟨.polynomial 14,[22, 4, 303],⟨areaIndex (2,4,5),true,(89377/250000)⟩⟩,
   .regular ⟨.polynomial 15,[307, 11, 302],⟨areaIndex (3,5,7),true,(334833/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 315, 318, 1, 16],⟨areaIndex (2,5,7),true,(2393/15625)⟩⟩,
   .regular ⟨.polynomial 3,[331, 313, 4, 3, 18],⟨areaIndex (0,3,4),true,(93059/500000)⟩⟩, .regular ⟨.polynomial 25,[5, 305, 12, 307, 9],⟨areaIndex (0,5,8),true,(21029/200000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 306, 2, 311, 11],⟨areaIndex (2,5,8),true,(12583/100000)⟩⟩, .regular ⟨.polynomial 18,[2, 0, 315, 23, 329, 8, 21],⟨areaIndex (0,3,8),true,(42653/250000)⟩⟩,
   .regular ⟨.polynomial 19,[312, 24, 328, 9, 332, 4, 25],⟨areaIndex (0,3,7),true,(121039/1000000)⟩⟩, .regular ⟨.polynomial 20,[337, 311, 10, 331, 25, 317, 305],⟨areaIndex (2,4,8),true,(34671/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(34671/250000)⟩, ⟨areaIndex (0,3,7),true,(121039/1000000)⟩, ⟨areaIndex (0,3,8),true,(42653/250000)⟩,
   ⟨areaIndex (2,5,8),true,(12583/100000)⟩, ⟨areaIndex (0,5,8),true,(21029/200000)⟩, ⟨areaIndex (0,3,4),true,(93059/500000)⟩,
   ⟨areaIndex (2,5,7),true,(2393/15625)⟩, ⟨areaIndex (3,5,7),true,(334833/1000000)⟩, ⟨areaIndex (2,4,5),true,(89377/250000)⟩,
   ⟨areaIndex (2,3,4),true,(64437/200000)⟩, ⟨areaIndex (0,4,5),true,(291143/1000000)⟩, ⟨areaIndex (2,3,5),true,(87569/125000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 21,[2, 4, 315],⟨areaIndex (0,3,5),true,(368757/1000000)⟩⟩, .regular ⟨.polynomial 26,[333, 5, 313],⟨areaIndex (0,4,5),true,(58229/200000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 5, 314],⟨areaIndex (2,4,5),true,(178757/500000)⟩⟩, .regular ⟨.polynomial 10,[1],⟨areaIndex (0,2,5),true,(58229/200000)⟩⟩,
   .regular ⟨.polynomial 11,[15],⟨areaIndex (3,4,5),false,(37431/125000)⟩⟩, .regular ⟨.polynomial 23,[14],⟨areaIndex (2,4,5),false,(135563/200000)⟩⟩,
   .regular ⟨.polynomial 23,[3],⟨areaIndex (2,3,4),false,(321243/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[315, 332, 8, 25, 339, 7, 325],⟨areaIndex (4,7,8),true,(99281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[315, 328, 338, 26, 13, 17, 325],⟨areaIndex (3,4,7),true,(13619/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[2, 0, 331, 334, 5, 8, 7],⟨areaIndex (0,5,7),true,(302379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[3, 1, 332, 335, 4, 5],⟨areaIndex (4,5,7),false,(524933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[0, 321, 3, 323, 9, 1],⟨areaIndex (0,5,8),true,(105151/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(105151/1000000)⟩, ⟨areaIndex (4,5,7),false,(524933/1000000)⟩, ⟨areaIndex (0,5,7),true,(302379/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(13619/100000)⟩, ⟨areaIndex (4,7,8),true,(99281/1000000)⟩, ⟨areaIndex (2,3,4),false,(321243/500000)⟩,
   ⟨areaIndex (2,4,5),false,(135563/200000)⟩, ⟨areaIndex (3,4,5),false,(37431/125000)⟩, ⟨areaIndex (0,2,5),true,(58229/200000)⟩,
   ⟨areaIndex (2,4,5),true,(178757/500000)⟩, ⟨areaIndex (0,4,5),true,(58229/200000)⟩, ⟨areaIndex (0,3,5),true,(368757/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(58229/200000)⟩, ⟨areaIndex (0,3,5),true,(368757/1000000)⟩, ⟨areaIndex (0,3,8),true,(42653/250000)⟩,
   ⟨areaIndex (0,4,5),true,(58229/200000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(105151/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(64437/200000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(334833/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state25.contains) = true := by decide +kernel
  intro e he
  exact hb26 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmppStage0
