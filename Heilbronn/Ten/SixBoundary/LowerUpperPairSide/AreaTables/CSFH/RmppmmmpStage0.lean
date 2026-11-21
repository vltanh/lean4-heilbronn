module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmmpStage0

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) false,
   Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(393939/1000000)⟩, ⟨areaIndex (2,4,5),false,(439406074859/500000000000)⟩, ⟨areaIndex (2,3,4),false,(84218529/125000000)⟩,
   ⟨areaIndex (1,4,5),false,(175403/200000)⟩, ⟨areaIndex (1,3,4),false,(766043704509/1000000000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(154378670211/200000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(181463433363/250000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(440515092497/500000000000)⟩, ⟨areaIndex (0,2,3),false,(55018801507/62500000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(158663/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(606061/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(5435783329/15625000000)⟩,
   ⟨areaIndex (0,2,3),true,(80202401449/250000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (393939/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (175403/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (766043704509/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (181463433363/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (440515092497/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (55018801507/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 2 7 1 3 4 5

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 4 8 0 2 3 5

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 7 9 0 2 3 5

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,4,5,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (2,4,5,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (4,5,8,9)

def clause11 : Clause := [(relation11.index facts false).getD []]

def terms12 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation17 : Relation := .fan (0,2,9) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (0,4,5) 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (2,3,4) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (2,4,5) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (2,5,9) 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .fan (4,5,9) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨2,0,3,7,8⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨9,0,2,3,5⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 2 5 0 3 7 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 7 9 2 3 4 5

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,2,3,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,4,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,2,3) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (3,4,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨4,2,5,8,9⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨9,0,3,4,7⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 5 8 2 3 4 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (2,5,7,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (3,4,5,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨3,0,5,7,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 0 8 2 3 4 5

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 2 3 0 5 7 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 2 3 4 5 7 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 2 4 0 3 7 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 3 7 0 2 4 5

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 7 9 0 2 4 5

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,2,3,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (0,2,7,9)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (0,4,8,9)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (2,4,9) 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨3,4,5,7,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨9,0,3,5,7⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 0 7 2 3 4 5

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 0 9 2 3 4 5

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 2 3 0 4 5 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 2 3 0 4 7 9

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 2 7 0 3 4 5

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 2 8 3 4 5 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 3 4 2 5 7 9

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 4 9 0 2 3 5

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 5 8 0 2 3 4

def clause71 : Clause := [(relation71.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   clause12_holds S hbox hs,
   clause13_holds S hbox hs,
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[28, 19, 26, 21, 2],⟨areaIndex (3,5,9),true,(15271/125000)⟩⟩, .regular ⟨.polynomial 1,[39, 22, 36, 30, 2],⟨areaIndex (0,3,4),true,(199021/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[42, 23, 37, 33, 5],⟨areaIndex (0,3,5),true,(55597/250000)⟩⟩, .regular ⟨.polynomial 3,[0, 19, 38, 21, 3],⟨areaIndex (0,5,8),true,(59183/500000)⟩⟩,
   .regular ⟨.polynomial 4,[32, 20, 29, 22, 4],⟨areaIndex (2,5,8),true,(21799/100000)⟩⟩, .regular ⟨.polynomial 5,[23, 20, 4, 21, 5],⟨areaIndex (5,8,9),true,(47353/500000)⟩⟩,
   .regular ⟨.polynomial 6,[27, 38, 36, 33, 37, 30, 10],⟨areaIndex (2,5,7),true,(3533/25000)⟩⟩, .regular ⟨.polynomial 7,[46, 23, 35, 41, 44, 27, 15],⟨areaIndex (2,4,8),true,(21553/200000)⟩⟩,
   .regular ⟨.polynomial 8,[36, 41, 5, 30, 45, 25, 21],⟨areaIndex (5,7,9),true,(97347/1000000)⟩⟩, .regular ⟨.polynomial 9,[43, 5, 25],⟨areaIndex (0,4,5),true,(152183/500000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 5, 26],⟨areaIndex (2,4,5),true,(83751/200000)⟩⟩, .regular ⟨.polynomial 11,[27, 25, 5],⟨areaIndex (4,5,9),true,(140353/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(140353/500000)⟩, ⟨areaIndex (2,4,5),true,(83751/200000)⟩, ⟨areaIndex (0,4,5),true,(152183/500000)⟩,
   ⟨areaIndex (5,7,9),true,(97347/1000000)⟩, ⟨areaIndex (2,4,8),true,(21553/200000)⟩, ⟨areaIndex (2,5,7),true,(3533/25000)⟩,
   ⟨areaIndex (5,8,9),true,(47353/500000)⟩, ⟨areaIndex (2,5,8),true,(21799/100000)⟩, ⟨areaIndex (0,5,8),true,(59183/500000)⟩,
   ⟨areaIndex (0,3,5),true,(55597/250000)⟩, ⟨areaIndex (0,3,4),true,(199021/1000000)⟩, ⟨areaIndex (3,5,9),true,(15271/125000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[35],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 13,[1],⟨areaIndex (2,5,9),false,(359647/500000)⟩⟩,
   .regular ⟨.polynomial 14,[4],⟨areaIndex (0,2,5),true,(152183/500000)⟩⟩, .regular ⟨.polynomial 15,[36],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 16,[5],⟨areaIndex (2,3,4),false,(116249/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[27, 39, 50, 53, 15, 46, 36],⟨areaIndex (3,4,7),true,(33033/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[28, 40, 51, 54, 15, 46, 17],⟨areaIndex (3,5,7),true,(100221/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[26, 35, 15, 53, 55, 43, 12],⟨areaIndex (2,7,8),true,(98821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[3, 2, 44, 47, 48, 9],⟨areaIndex (2,5,7),true,(163971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[5, 2, 0, 48, 60, 6],⟨areaIndex (0,2,7),true,(56109/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[9, 38, 17, 14, 7, 12],⟨areaIndex (0,5,8),true,(65641/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[9, 14, 45, 2, 52, 44, 42],⟨areaIndex (3,4,7),true,(142221/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(142221/1000000)⟩, ⟨areaIndex (0,5,8),true,(65641/500000)⟩, ⟨areaIndex (0,2,7),true,(56109/500000)⟩,
   ⟨areaIndex (2,5,7),true,(163971/1000000)⟩, ⟨areaIndex (2,7,8),true,(98821/1000000)⟩, ⟨areaIndex (3,5,7),true,(100221/500000)⟩,
   ⟨areaIndex (3,4,7),true,(33033/250000)⟩, ⟨areaIndex (2,3,4),false,(116249/200000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (0,2,5),true,(152183/500000)⟩, ⟨areaIndex (2,5,9),false,(359647/500000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[24, 40, 42, 44, 63, 62, 9],⟨areaIndex (0,2,8),true,(318523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[25, 41, 43, 45, 8, 9],⟨areaIndex (2,3,8),false,(129449/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[26, 42, 44, 46, 55, 13],⟨areaIndex (2,4,8),false,(39339/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[27, 43, 45, 47, 55, 16],⟨areaIndex (2,5,8),true,(48387/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[28, 44, 46, 48, 27, 16],⟨areaIndex (5,8,9),true,(95109/1000000)⟩⟩, .regular ⟨.polynomial 17,[7, 62, 51],⟨areaIndex (0,2,9),true,(149109/500000)⟩⟩,
   .regular ⟨.polynomial 18,[64, 7, 46],⟨areaIndex (0,4,5),true,(158641/500000)⟩⟩, .regular ⟨.polynomial 19,[58, 55, 7],⟨areaIndex (2,3,4),true,(328221/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[24, 4, 48],⟨areaIndex (2,4,5),true,(4427/10000)⟩⟩, .regular ⟨.polynomial 21,[12, 55, 24],⟨areaIndex (2,5,9),true,(177159/500000)⟩⟩,
   .regular ⟨.polynomial 22,[50, 48, 5],⟨areaIndex (4,5,9),true,(281109/1000000)⟩⟩, .regular ⟨.polynomial 23,[74, 15, 10, 62, 9],⟨areaIndex (0,2,7),true,(23687/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(23687/200000)⟩, ⟨areaIndex (4,5,9),true,(281109/1000000)⟩, ⟨areaIndex (2,5,9),true,(177159/500000)⟩,
   ⟨areaIndex (2,4,5),true,(4427/10000)⟩, ⟨areaIndex (2,3,4),true,(328221/1000000)⟩, ⟨areaIndex (0,4,5),true,(158641/500000)⟩,
   ⟨areaIndex (0,2,9),true,(149109/500000)⟩, ⟨areaIndex (5,8,9),true,(95109/1000000)⟩, ⟨areaIndex (2,5,8),true,(48387/200000)⟩,
   ⟨areaIndex (2,4,8),false,(39339/125000)⟩, ⟨areaIndex (2,3,8),false,(129449/250000)⟩, ⟨areaIndex (0,2,8),true,(318523/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 24,[64, 60, 63, 3, 19],⟨areaIndex (2,5,7),true,(167803/1000000)⟩⟩, .regular ⟨.polynomial 0,[65, 56, 63, 58, 20],⟨areaIndex (3,5,9),true,(14161/100000)⟩⟩,
   .regular ⟨.polynomial 1,[76, 59, 7, 6, 25],⟨areaIndex (0,3,4),true,(17441/62500)⟩⟩, .regular ⟨.polynomial 25,[24, 60, 8, 67, 26],⟨areaIndex (0,3,5),true,(2403/6250)⟩⟩,
   .regular ⟨.polynomial 26,[25, 5, 9, 6, 27],⟨areaIndex (0,5,9),true,(274589/1000000)⟩⟩, .regular ⟨.polynomial 4,[69, 57, 8, 59, 41],⟨areaIndex (2,5,8),true,(61897/250000)⟩⟩,
   .regular ⟨.polynomial 5,[60, 7, 4, 58, 42],⟨areaIndex (5,8,9),true,(49897/500000)⟩⟩, .regular ⟨.polynomial 27,[18, 59, 77, 1, 16],⟨areaIndex (0,5,8),true,(16729/100000)⟩⟩,
   .regular ⟨.polynomial 28,[14, 6, 3, 70, 30],⟨areaIndex (0,3,9),true,(94213/1000000)⟩⟩, .regular ⟨.polynomial 29,[62, 30, 78, 73, 0, 8, 31],⟨areaIndex (0,3,7),true,(139691/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[85, 62, 74, 80, 31, 66, 54],⟨areaIndex (2,4,8),true,(130099/1000000)⟩⟩, .regular ⟨.polynomial 8,[75, 80, 7, 69, 32, 64, 60],⟨areaIndex (5,7,9),true,(136801/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(136801/1000000)⟩, ⟨areaIndex (2,4,8),true,(130099/1000000)⟩, ⟨areaIndex (0,3,7),true,(139691/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(94213/1000000)⟩, ⟨areaIndex (0,5,8),true,(16729/100000)⟩, ⟨areaIndex (5,8,9),true,(49897/500000)⟩,
   ⟨areaIndex (2,5,8),true,(61897/250000)⟩, ⟨areaIndex (0,5,9),true,(274589/1000000)⟩, ⟨areaIndex (0,3,5),true,(2403/6250)⟩,
   ⟨areaIndex (0,3,4),true,(17441/62500)⟩, ⟨areaIndex (3,5,9),true,(14161/100000)⟩, ⟨areaIndex (2,5,7),true,(167803/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[16, 0, 69, 70, 15, 65, 32],⟨areaIndex (4,7,9),true,(77683/500000)⟩⟩, .regular ⟨.polynomial 31,[13, 3, 76],⟨areaIndex (0,2,3),true,(175563/500000)⟩⟩,
   .regular ⟨.polynomial 9,[84, 6, 66],⟨areaIndex (0,4,5),true,(35329/100000)⟩⟩, .regular ⟨.polynomial 10,[4, 9, 67],⟨areaIndex (2,4,5),true,(470687/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[76, 74, 3],⟨areaIndex (2,4,9),true,(170683/500000)⟩⟩, .regular ⟨.polynomial 11,[69, 67, 10],⟨areaIndex (4,5,9),true,(142897/500000)⟩⟩,
   .regular ⟨.polynomial 12,[2],⟨areaIndex (2,4,9),false,(529313/1000000)⟩⟩, .regular ⟨.polynomial 12,[2],⟨areaIndex (2,4,5),false,(329317/500000)⟩⟩,
   .regular ⟨.polynomial 13,[2],⟨areaIndex (2,5,9),false,(357103/500000)⟩⟩, .regular ⟨.polynomial 14,[6],⟨areaIndex (0,2,5),true,(35329/100000)⟩⟩,
   .regular ⟨.polynomial 16,[6],⟨areaIndex (2,3,4),false,(529313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[69, 81, 92, 23, 20, 27, 78],⟨areaIndex (3,4,7),true,(149453/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(149453/1000000)⟩, ⟨areaIndex (2,3,4),false,(529313/1000000)⟩, ⟨areaIndex (0,2,5),true,(35329/100000)⟩,
   ⟨areaIndex (2,5,9),false,(357103/500000)⟩, ⟨areaIndex (2,4,5),false,(329317/500000)⟩, ⟨areaIndex (2,4,9),false,(529313/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(142897/500000)⟩, ⟨areaIndex (2,4,9),true,(170683/500000)⟩, ⟨areaIndex (2,4,5),true,(470687/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(35329/100000)⟩, ⟨areaIndex (0,2,3),true,(175563/500000)⟩, ⟨areaIndex (4,7,9),true,(77683/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[70, 82, 93, 24, 20, 88, 22],⟨areaIndex (3,5,7),true,(47279/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[2, 1, 85, 88, 3, 21, 10],⟨areaIndex (0,5,7),true,(35877/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[3, 2, 86, 89, 90, 10],⟨areaIndex (2,5,7),true,(2956/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[4, 3, 87, 90, 47, 84],⟨areaIndex (3,5,7),false,(209311/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[5, 4, 88, 91, 9, 83],⟨areaIndex (4,7,9),false,(326973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[49, 4, 2, 92, 15, 7],⟨areaIndex (0,2,7),true,(68851/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[10, 82, 24, 19, 8, 15],⟨areaIndex (0,5,8),true,(18269/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[11, 83, 25, 20, 35, 88],⟨areaIndex (3,4,8),true,(20291/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[12, 84, 26, 21, 15, 14],⟨areaIndex (4,8,9),true,(104653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[12, 21, 91, 6, 37, 90, 88],⟨areaIndex (3,4,7),true,(81137/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[70, 86, 88, 2, 20, 108, 12],⟨areaIndex (0,2,8),true,(87511/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[71, 87, 89, 3, 39, 15],⟨areaIndex (2,4,8),false,(67543/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(67543/250000)⟩, ⟨areaIndex (0,2,8),true,(87511/250000)⟩, ⟨areaIndex (3,4,7),true,(81137/500000)⟩,
   ⟨areaIndex (4,8,9),true,(104653/1000000)⟩, ⟨areaIndex (3,4,8),true,(20291/200000)⟩, ⟨areaIndex (0,5,8),true,(18269/100000)⟩,
   ⟨areaIndex (0,2,7),true,(68851/500000)⟩, ⟨areaIndex (4,7,9),false,(326973/1000000)⟩, ⟨areaIndex (3,5,7),false,(209311/500000)⟩,
   ⟨areaIndex (2,5,7),true,(2956/15625)⟩, ⟨areaIndex (0,5,7),true,(35877/100000)⟩, ⟨areaIndex (3,5,7),true,(47279/200000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[72, 88, 90, 4, 100, 20],⟨areaIndex (2,5,8),true,(50839/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[73, 89, 91, 5, 35, 19],⟨areaIndex (5,8,9),true,(1009/10000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 28, 101],⟨areaIndex (0,2,3),true,(370393/1000000)⟩⟩, .regular ⟨.polynomial 18,[109, 8, 91],⟨areaIndex (0,4,5),true,(36869/100000)⟩⟩,
   .regular ⟨.polynomial 19,[103, 100, 6],⟨areaIndex (2,3,4),true,(174137/500000)⟩⟩, .regular ⟨.polynomial 20,[30, 4, 93],⟨areaIndex (2,4,5),true,(238647/500000)⟩⟩,
   .regular ⟨.polynomial 34,[10, 96, 94],⟨areaIndex (3,4,5),true,(57491/200000)⟩⟩, .regular ⟨.polynomial 22,[95, 10, 5],⟨areaIndex (4,5,9),true,(298553/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 2, 22, 3, 64],⟨areaIndex (0,2,4),true,(8317/20000)⟩⟩, .regular ⟨.polynomial 24,[109, 105, 108, 3, 22],⟨areaIndex (2,5,7),true,(23793/125000)⟩⟩,
   .regular ⟨.polynomial 0,[110, 101, 108, 3, 23],⟨areaIndex (3,5,9),true,(15699/100000)⟩⟩, .regular ⟨.polynomial 1,[2, 4, 7, 6, 27],⟨areaIndex (0,3,4),true,(7529/20000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(7529/20000)⟩, ⟨areaIndex (3,5,9),true,(15699/100000)⟩, ⟨areaIndex (2,5,7),true,(23793/125000)⟩,
   ⟨areaIndex (0,2,4),true,(8317/20000)⟩, ⟨areaIndex (4,5,9),true,(298553/1000000)⟩, ⟨areaIndex (3,4,5),true,(57491/200000)⟩,
   ⟨areaIndex (2,4,5),true,(238647/500000)⟩, ⟨areaIndex (2,3,4),true,(174137/500000)⟩, ⟨areaIndex (0,4,5),true,(36869/100000)⟩,
   ⟨areaIndex (0,2,3),true,(370393/1000000)⟩, ⟨areaIndex (5,8,9),true,(1009/10000)⟩, ⟨areaIndex (2,5,8),true,(50839/200000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 36,[3, 4, 8, 31, 28],⟨areaIndex (0,4,9),true,(37959/100000)⟩⟩, .regular ⟨.polynomial 37,[8, 101, 38, 6, 29],⟨areaIndex (3,4,8),true,(105957/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[39, 6, 33, 102, 30],⟨areaIndex (4,8,9),true,(53587/500000)⟩⟩, .regular ⟨.polynomial 25,[29, 8, 11, 115, 31],⟨areaIndex (0,3,5),true,(493451/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[116, 104, 10, 106, 88],⟨areaIndex (2,5,8),true,(51151/200000)⟩⟩, .regular ⟨.polynomial 39,[43, 7, 27, 116, 25],⟨areaIndex (0,2,7),true,(143219/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[19, 106, 124, 1, 18],⟨areaIndex (0,5,8),true,(208531/1000000)⟩⟩, .regular ⟨.polynomial 40,[6, 108, 124, 110, 26],⟨areaIndex (0,3,9),true,(134417/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[109, 34, 125, 120, 0, 10, 35],⟨areaIndex (0,3,7),true,(32149/200000)⟩⟩, .regular ⟨.polynomial 7,[18, 109, 121, 127, 35, 7, 101],⟨areaIndex (2,4,8),true,(36427/250000)⟩⟩,
   .regular ⟨.polynomial 41,[113, 5, 41, 112, 120, 110, 35],⟨areaIndex (5,8,9),true,(121253/1000000)⟩⟩, .regular ⟨.polynomial 8,[123, 128, 7, 117, 37, 112, 108],⟨areaIndex (5,7,9),true,(76741/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(76741/500000)⟩, ⟨areaIndex (5,8,9),true,(121253/1000000)⟩, ⟨areaIndex (2,4,8),true,(36427/250000)⟩,
   ⟨areaIndex (0,3,7),true,(32149/200000)⟩, ⟨areaIndex (0,3,9),true,(134417/1000000)⟩, ⟨areaIndex (0,5,8),true,(208531/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(143219/1000000)⟩, ⟨areaIndex (2,5,8),true,(51151/200000)⟩, ⟨areaIndex (0,3,5),true,(493451/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(53587/500000)⟩, ⟨areaIndex (3,4,8),true,(105957/1000000)⟩, ⟨areaIndex (0,4,9),true,(37959/100000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 30,[19, 0, 17, 118, 18, 113, 80],⟨areaIndex (4,7,9),true,(172781/1000000)⟩⟩, .regular ⟨.polynomial 31,[7, 4, 124],⟨areaIndex (0,2,3),true,(99241/250000)⟩⟩,
   .regular ⟨.polynomial 9,[132, 7, 114],⟨areaIndex (0,4,5),true,(394531/1000000)⟩⟩, .regular ⟨.polynomial 10,[5, 10, 115],⟨areaIndex (2,4,5),true,(494463/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[124, 122, 3],⟨areaIndex (2,4,9),true,(358781/1000000)⟩⟩, .regular ⟨.polynomial 42,[19, 123, 5],⟨areaIndex (2,5,9),true,(218413/500000)⟩⟩,
   .regular ⟨.polynomial 43,[16, 120, 118],⟨areaIndex (3,4,5),true,(291957/1000000)⟩⟩, .regular ⟨.polynomial 11,[119, 16, 8],⟨areaIndex (4,5,9),true,(321427/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[4],⟨areaIndex (2,4,9),false,(505537/1000000)⟩⟩, .regular ⟨.polynomial 12,[4],⟨areaIndex (2,4,5),false,(641219/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[2],⟨areaIndex (2,5,9),false,(678573/1000000)⟩⟩, .regular ⟨.polynomial 13,[5],⟨areaIndex (4,5,9),false,(281587/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(281587/500000)⟩, ⟨areaIndex (2,5,9),false,(678573/1000000)⟩, ⟨areaIndex (2,4,5),false,(641219/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(505537/1000000)⟩, ⟨areaIndex (4,5,9),true,(321427/1000000)⟩, ⟨areaIndex (3,4,5),true,(291957/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(218413/500000)⟩, ⟨areaIndex (2,4,9),true,(358781/1000000)⟩, ⟨areaIndex (2,4,5),true,(494463/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(394531/1000000)⟩, ⟨areaIndex (0,2,3),true,(99241/250000)⟩, ⟨areaIndex (4,7,9),true,(172781/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 14,[9],⟨areaIndex (0,2,5),true,(394531/1000000)⟩⟩, .regular ⟨.polynomial 15,[6],⟨areaIndex (2,3,5),false,(708043/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[10],⟨areaIndex (2,3,4),false,(505537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[124, 138, 18, 21, 145, 17, 25],⟨areaIndex (4,7,8),true,(26183/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[122, 134, 145, 22, 28, 35, 131],⟨areaIndex (3,4,7),true,(20649/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[123, 135, 146, 23, 25, 141, 30],⟨areaIndex (3,5,7),true,(52451/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[124, 136, 147, 24, 15, 14, 10],⟨areaIndex (4,5,7),true,(354411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[125, 137, 148, 25, 24, 26, 20],⟨areaIndex (5,7,8),true,(37743/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[123, 132, 25, 150, 18, 39, 144],⟨areaIndex (2,3,8),true,(385199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[6, 4, 141, 144, 8, 29, 18],⟨areaIndex (0,5,7),true,(51591/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 5, 142, 145, 146, 18],⟨areaIndex (2,5,7),true,(40491/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 6, 143, 146, 9, 16],⟨areaIndex (3,5,7),false,(393827/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(393827/1000000)⟩, ⟨areaIndex (2,5,7),true,(40491/200000)⟩, ⟨areaIndex (0,5,7),true,(51591/125000)⟩,
   ⟨areaIndex (2,3,8),true,(385199/1000000)⟩, ⟨areaIndex (5,7,8),true,(37743/250000)⟩, ⟨areaIndex (4,5,7),true,(354411/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(52451/200000)⟩, ⟨areaIndex (3,4,7),true,(20649/125000)⟩, ⟨areaIndex (4,7,8),true,(26183/250000)⟩,
   ⟨areaIndex (2,3,4),false,(505537/1000000)⟩, ⟨areaIndex (2,3,5),false,(708043/1000000)⟩, ⟨areaIndex (0,2,5),true,(394531/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 7, 144, 147, 14, 120],⟨areaIndex (4,5,7),false,(477769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[11, 7, 2, 148, 23, 12],⟨areaIndex (0,2,7),true,(165327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,2, true⟩,[16, 138, 33, 28, 134, 133],⟨areaIndex (0,2,8),false,(364681/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[17, 139, 34, 29, 14, 24],⟨areaIndex (0,5,8),true,(107291/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[18, 140, 35, 30, 18],⟨areaIndex (2,5,8),false,(402511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[19, 141, 36, 31, 48, 22],⟨areaIndex (3,4,8),true,(23371/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[20, 142, 37, 32, 25, 22],⟨areaIndex (4,8,9),true,(31269/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[20, 31, 149, 8, 50, 24, 146],⟨areaIndex (3,4,7),true,(89003/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[128, 144, 146, 2, 30, 47, 19],⟨areaIndex (0,2,8),true,(200069/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[129, 145, 147, 3, 18, 19],⟨areaIndex (2,3,8),false,(123271/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[130, 146, 148, 4, 53, 24],⟨areaIndex (2,4,8),false,(128123/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[131, 147, 149, 5, 159, 31],⟨areaIndex (2,5,8),true,(8119/31250)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(8119/31250)⟩, ⟨areaIndex (2,4,8),false,(128123/500000)⟩, ⟨areaIndex (2,3,8),false,(123271/250000)⟩,
   ⟨areaIndex (0,2,8),true,(200069/500000)⟩, ⟨areaIndex (3,4,7),true,(89003/500000)⟩, ⟨areaIndex (4,8,9),true,(31269/250000)⟩,
   ⟨areaIndex (3,4,8),true,(23371/200000)⟩, ⟨areaIndex (2,5,8),false,(402511/1000000)⟩, ⟨areaIndex (0,5,8),true,(107291/500000)⟩,
   ⟨areaIndex (0,2,8),false,(364681/500000)⟩, ⟨areaIndex (0,2,7),true,(165327/1000000)⟩, ⟨areaIndex (4,5,7),false,(477769/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[132, 148, 150, 6, 151, 24],⟨areaIndex (4,8,9),false,(137657/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, true⟩,[12, 17, 21, 149, 139, 138, 166],⟨areaIndex (0,8,9),false,(86339/125000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 41, 161],⟨areaIndex (0,2,3),true,(6548/15625)⟩⟩, .regular ⟨.polynomial 18,[169, 11, 151],⟨areaIndex (0,4,5),true,(200291/500000)⟩⟩,
   .regular ⟨.polynomial 19,[163, 160, 8],⟨areaIndex (2,3,4),true,(182003/500000)⟩⟩, .regular ⟨.polynomial 20,[43, 5, 153],⟨areaIndex (2,4,5),true,(124629/250000)⟩⟩,
   .regular ⟨.polynomial 21,[19, 160, 42],⟨areaIndex (2,5,9),true,(448937/1000000)⟩⟩, .regular ⟨.polynomial 34,[13, 157, 155],⟨areaIndex (3,4,5),true,(60571/200000)⟩⟩,
   .regular ⟨.polynomial 22,[156, 13, 45],⟨areaIndex (4,5,9),true,(339329/1000000)⟩⟩, .regular ⟨.polynomial 35,[6, 3, 32, 4, 31],⟨areaIndex (0,2,4),true,(497887/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[170, 166, 169, 4, 31],⟨areaIndex (2,5,7),true,(203201/1000000)⟩⟩, .regular ⟨.polynomial 44,[55, 160, 50, 60, 23],⟨areaIndex (0,3,9),true,(90301/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(90301/500000)⟩, ⟨areaIndex (2,5,7),true,(203201/1000000)⟩, ⟨areaIndex (0,2,4),true,(497887/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(339329/1000000)⟩, ⟨areaIndex (3,4,5),true,(60571/200000)⟩, ⟨areaIndex (2,5,9),true,(448937/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(124629/250000)⟩, ⟨areaIndex (2,3,4),true,(182003/500000)⟩, ⟨areaIndex (0,4,5),true,(200291/500000)⟩,
   ⟨areaIndex (0,2,3),true,(6548/15625)⟩, ⟨areaIndex (0,8,9),false,(86339/125000)⟩, ⟨areaIndex (4,8,9),false,(137657/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 0,[172, 163, 170, 4, 33],⟨areaIndex (3,5,9),true,(83603/500000)⟩⟩, .regular ⟨.polynomial 1,[3, 5, 9, 8, 39],⟨areaIndex (0,3,4),true,(462559/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[52, 5, 45, 162, 40],⟨areaIndex (4,8,9),true,(129143/1000000)⟩⟩, .regular ⟨.polynomial 25,[38, 7, 11, 175, 41],⟨areaIndex (0,3,5),true,(564959/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[156, 42, 39, 8, 176],⟨areaIndex (0,4,5),false,(183511/250000)⟩⟩, .regular ⟨.polynomial 26,[40, 8, 13, 10, 43],⟨areaIndex (0,5,9),true,(244621/500000)⟩⟩,
   .regular ⟨.polynomial 4,[178, 166, 12, 168, 150],⟨areaIndex (2,5,8),true,(52153/200000)⟩⟩, .regular ⟨.polynomial 39,[58, 8, 33, 178, 31],⟨areaIndex (0,2,7),true,(90201/500000)⟩⟩,
   .regular ⟨.polynomial 27,[23, 168, 186, 1, 21],⟨areaIndex (0,5,8),true,(239863/1000000)⟩⟩, .regular ⟨.polynomial 45,[36, 169, 59, 171, 28],⟨areaIndex (3,4,8),true,(24533/200000)⟩⟩,
   .regular ⟨.polynomial 46,[17, 1, 14, 25, 182, 188, 48],⟨areaIndex (0,3,8),true,(82611/200000)⟩⟩, .regular ⟨.polynomial 47,[37, 181, 188, 183, 5, 182, 168],⟨areaIndex (5,7,9),true,(39829/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(39829/250000)⟩, ⟨areaIndex (0,3,8),true,(82611/200000)⟩, ⟨areaIndex (3,4,8),true,(24533/200000)⟩,
   ⟨areaIndex (0,5,8),true,(239863/1000000)⟩, ⟨areaIndex (0,2,7),true,(90201/500000)⟩, ⟨areaIndex (2,5,8),true,(52153/200000)⟩,
   ⟨areaIndex (0,5,9),true,(244621/500000)⟩, ⟨areaIndex (0,4,5),false,(183511/250000)⟩, ⟨areaIndex (0,3,5),true,(564959/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(129143/1000000)⟩, ⟨areaIndex (0,3,4),true,(462559/1000000)⟩, ⟨areaIndex (3,5,9),true,(83603/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 48,[41, 182, 0, 19, 15, 183, 46],⟨areaIndex (4,7,9),true,(6921/40000)⟩⟩, .regular ⟨.polynomial 49,[174, 15, 190, 20, 13, 181, 52],⟨areaIndex (0,3,7),true,(9589/50000)⟩⟩,
   .regular ⟨.polynomial 50,[20, 0, 22, 185, 49, 30, 38],⟨areaIndex (0,2,4),true,(515679/1000000)⟩⟩, .regular ⟨.polynomial 7,[24, 175, 187, 193, 50, 5, 167],⟨areaIndex (2,4,8),true,(81653/500000)⟩⟩,
   .regular ⟨.polynomial 41,[179, 9, 59, 178, 186, 176, 49],⟨areaIndex (5,8,9),true,(131081/1000000)⟩⟩, .regular ⟨.polynomial 51,[23, 194, 25, 183, 52, 4, 173],⟨areaIndex (5,7,9),true,(43097/250000)⟩⟩,
   .regular ⟨.polynomial 30,[25, 0, 22, 184, 24, 179, 52],⟨areaIndex (4,7,9),true,(193883/1000000)⟩⟩, .regular ⟨.polynomial 31,[11, 5, 190],⟨areaIndex (0,2,3),true,(232591/500000)⟩⟩,
   .regular ⟨.polynomial 52,[41, 9, 34],⟨areaIndex (0,2,3),false,(809391/1000000)⟩⟩, .regular ⟨.polynomial 53,[13, 198, 187],⟨areaIndex (0,2,9),true,(183201/500000)⟩⟩,
   .regular ⟨.polynomial 9,[200, 13, 182],⟨areaIndex (0,4,5),true,(425863/1000000)⟩⟩, .regular ⟨.polynomial 54,[201, 33, 34],⟨areaIndex (0,4,9),false,(436513/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,9),false,(436513/500000)⟩, ⟨areaIndex (0,4,5),true,(425863/1000000)⟩, ⟨areaIndex (0,2,9),true,(183201/500000)⟩,
   ⟨areaIndex (0,2,3),false,(809391/1000000)⟩, ⟨areaIndex (0,2,3),true,(232591/500000)⟩, ⟨areaIndex (4,7,9),true,(193883/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(43097/250000)⟩, ⟨areaIndex (5,8,9),true,(131081/1000000)⟩, ⟨areaIndex (2,4,8),true,(81653/500000)⟩,
   ⟨areaIndex (0,2,4),true,(515679/1000000)⟩, ⟨areaIndex (0,3,7),true,(9589/50000)⟩, ⟨areaIndex (4,7,9),true,(6921/40000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 10,[8, 17, 184],⟨areaIndex (2,4,5),true,(517071/1000000)⟩⟩, .regular ⟨.polynomial 32,[193, 191, 6],⟨areaIndex (2,4,9),true,(379883/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[27, 192, 8],⟨areaIndex (2,5,9),true,(468589/1000000)⟩⟩, .regular ⟨.polynomial 43,[17, 189, 187],⟨areaIndex (3,4,5),true,(61733/200000)⟩⟩,
   .regular ⟨.polynomial 11,[188, 25, 11],⟨areaIndex (4,5,9),true,(44153/125000)⟩⟩, .regular ⟨.polynomial 12,[4],⟨areaIndex (2,4,9),false,(482929/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[4],⟨areaIndex (2,4,5),false,(620117/1000000)⟩⟩, .regular ⟨.polynomial 13,[2],⟨areaIndex (2,5,9),false,(80847/125000)⟩⟩,
   .regular ⟨.polynomial 14,[9],⟨areaIndex (0,2,5),true,(425863/1000000)⟩⟩, .regular ⟨.polynomial 15,[5],⟨areaIndex (2,3,5),false,(138267/200000)⟩⟩,
   .regular ⟨.polynomial 16,[9],⟨areaIndex (2,3,4),false,(482929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[14, 206, 21, 27, 213, 19, 25],⟨areaIndex (4,7,8),true,(11627/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(11627/100000)⟩, ⟨areaIndex (2,3,4),false,(482929/1000000)⟩, ⟨areaIndex (2,3,5),false,(138267/200000)⟩,
   ⟨areaIndex (0,2,5),true,(425863/1000000)⟩, ⟨areaIndex (2,5,9),false,(80847/125000)⟩, ⟨areaIndex (2,4,5),false,(620117/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(482929/1000000)⟩, ⟨areaIndex (4,5,9),true,(44153/125000)⟩, ⟨areaIndex (3,4,5),true,(61733/200000)⟩,
   ⟨areaIndex (2,5,9),true,(468589/1000000)⟩, ⟨areaIndex (2,4,9),true,(379883/1000000)⟩, ⟨areaIndex (2,4,5),true,(517071/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[190, 202, 213, 28, 34, 43, 199],⟨areaIndex (3,4,7),true,(178839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[191, 203, 214, 29, 33, 209, 36],⟨areaIndex (3,5,7),true,(69829/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[192, 204, 215, 30, 15, 13, 9],⟨areaIndex (4,5,7),true,(192457/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[193, 205, 216, 31, 30, 32, 22],⟨areaIndex (5,7,8),true,(40759/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[35, 200, 31, 218, 20, 47, 212],⟨areaIndex (2,3,8),true,(407491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[36, 201, 32, 219, 33, 209, 42],⟨areaIndex (2,7,8),true,(23607/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[37, 202, 33, 220, 20, 16, 15],⟨areaIndex (2,8,9),true,(383753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[38, 203, 34, 221, 29, 6, 5],⟨areaIndex (3,7,8),true,(24151/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[9, 7, 212, 215, 11, 40, 21],⟨areaIndex (0,5,7),true,(452649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[10, 8, 213, 216, 217, 20],⟨areaIndex (2,5,7),true,(216287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[11, 9, 214, 217, 11],⟨areaIndex (3,4,7),false,(296929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 10, 215, 218, 13, 19],⟨areaIndex (3,5,7),false,(365627/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(365627/1000000)⟩, ⟨areaIndex (3,4,7),false,(296929/1000000)⟩, ⟨areaIndex (2,5,7),true,(216287/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(452649/1000000)⟩, ⟨areaIndex (3,7,8),true,(24151/125000)⟩, ⟨areaIndex (2,8,9),true,(383753/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(23607/200000)⟩, ⟨areaIndex (2,3,8),true,(407491/1000000)⟩, ⟨areaIndex (5,7,8),true,(40759/250000)⟩,
   ⟨areaIndex (4,5,7),true,(192457/500000)⟩, ⟨areaIndex (3,5,7),true,(69829/250000)⟩, ⟨areaIndex (3,4,7),true,(178839/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 11, 216, 219, 17, 192],⟨areaIndex (4,5,7),false,(228571/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[14, 12, 217, 220, 19, 212],⟨areaIndex (4,7,9),false,(13951/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[15, 13, 218, 221, 18, 49, 21],⟨areaIndex (5,7,9),false,(297449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[17, 13, 5, 222, 31, 18],⟨areaIndex (0,2,7),true,(101411/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,4, false⟩,[18, 14, 6, 223, 208, 205, 29],⟨areaIndex (0,4,7),false,(656677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,9, false⟩,[67, 9, 11, 224, 223, 10],⟨areaIndex (2,7,9),true,(94641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[23, 214, 47, 38, 23],⟨areaIndex (2,5,8),false,(363811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[24, 215, 48, 39, 62, 27],⟨areaIndex (3,4,8),true,(33969/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[25, 216, 49, 40, 30, 27],⟨areaIndex (4,8,9),true,(18749/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[25, 39, 3, 11, 64, 29, 220],⟨areaIndex (3,4,7),true,(19679/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[202, 218, 220, 2, 38, 43, 25],⟨areaIndex (0,2,8),true,(114087/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[203, 219, 221, 3, 24, 25],⟨areaIndex (2,3,8),false,(478927/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(478927/1000000)⟩, ⟨areaIndex (0,2,8),true,(114087/250000)⟩, ⟨areaIndex (3,4,7),true,(19679/100000)⟩,
   ⟨areaIndex (4,8,9),true,(18749/125000)⟩, ⟨areaIndex (3,4,8),true,(33969/250000)⟩, ⟨areaIndex (2,5,8),false,(363811/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(94641/1000000)⟩, ⟨areaIndex (0,4,7),false,(656677/1000000)⟩, ⟨areaIndex (0,2,7),true,(101411/500000)⟩,
   ⟨areaIndex (5,7,9),false,(297449/1000000)⟩, ⟨areaIndex (4,7,9),false,(13951/50000)⟩, ⟨areaIndex (4,5,7),false,(228571/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[204, 220, 222, 4, 67, 29],⟨areaIndex (2,4,8),false,(241393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[205, 221, 223, 5, 233, 36],⟨areaIndex (2,5,8),true,(53029/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,3, true⟩,[13, 22, 26, 222, 215, 214, 48],⟨areaIndex (0,3,8),false,(121409/200000)⟩⟩, .regular ⟨.polynomial 33,[11, 49, 234],⟨areaIndex (0,2,3),true,(243801/500000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 241, 10],⟨areaIndex (0,2,9),true,(390463/1000000)⟩⟩, .regular ⟨.polynomial 19,[236, 233, 7],⟨areaIndex (2,3,4),true,(38279/100000)⟩⟩,
   .regular ⟨.polynomial 20,[50, 4, 226],⟨areaIndex (2,4,5),true,(521451/1000000)⟩⟩, .regular ⟨.polynomial 55,[235, 13, 48],⟨areaIndex (2,4,9),true,(95381/250000)⟩⟩,
   .regular ⟨.polynomial 21,[22, 14, 50],⟨areaIndex (2,5,9),true,(120829/250000)⟩⟩, .regular ⟨.polynomial 34,[13, 231, 229],⟨areaIndex (3,4,5),true,(80469/250000)⟩⟩,
   .regular ⟨.polynomial 22,[230, 13, 53],⟨areaIndex (4,5,9),true,(374073/1000000)⟩⟩, .regular ⟨.polynomial 35,[7, 4, 38, 5, 37],⟨areaIndex (0,2,4),true,(30179/50000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(30179/50000)⟩, ⟨areaIndex (4,5,9),true,(374073/1000000)⟩, ⟨areaIndex (3,4,5),true,(80469/250000)⟩,
   ⟨areaIndex (2,5,9),true,(120829/250000)⟩, ⟨areaIndex (2,4,9),true,(95381/250000)⟩, ⟨areaIndex (2,4,5),true,(521451/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(38279/100000)⟩, ⟨areaIndex (0,2,9),true,(390463/1000000)⟩, ⟨areaIndex (0,2,3),true,(243801/500000)⟩,
   ⟨areaIndex (0,3,8),false,(121409/200000)⟩, ⟨areaIndex (2,5,8),true,(53029/200000)⟩, ⟨areaIndex (2,4,8),false,(241393/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 24,[244, 240, 243, 5, 37],⟨areaIndex (2,5,7),true,(21713/100000)⟩⟩, .regular ⟨.polynomial 56,[3, 234, 236, 35, 26],⟨areaIndex (3,5,9),true,(188297/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[2, 234, 252, 7, 13],⟨areaIndex (0,4,5),true,(433433/1000000)⟩⟩, .regular ⟨.polynomial 37,[9, 235, 59, 5, 44],⟨areaIndex (3,4,8),true,(35543/250000)⟩⟩,
   .regular ⟨.polynomial 25,[43, 6, 1, 248, 45],⟨areaIndex (0,3,5),true,(128931/200000)⟩⟩, .regular ⟨.polynomial 26,[44, 6, 2, 8, 46],⟨areaIndex (0,5,9),true,(148677/250000)⟩⟩,
   .regular ⟨.polynomial 4,[250, 238, 11, 240, 222],⟨areaIndex (2,5,8),true,(266179/1000000)⟩⟩, .regular ⟨.polynomial 39,[65, 6, 34, 250, 31],⟨areaIndex (0,2,7),true,(7157/31250)⟩⟩,
   .regular ⟨.polynomial 58,[35, 241, 257, 42, 29],⟨areaIndex (0,3,7),true,(45771/200000)⟩⟩, .regular ⟨.polynomial 59,[36, 62, 258, 42, 28],⟨areaIndex (5,7,9),true,(47039/250000)⟩⟩,
   .regular ⟨.polynomial 60,[253, 0, 9, 243, 34],⟨areaIndex (2,7,9),true,(103087/1000000)⟩⟩, .regular ⟨.polynomial 61,[24, 7, 261, 42, 20],⟨areaIndex (2,4,8),true,(84653/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(84653/500000)⟩, ⟨areaIndex (2,7,9),true,(103087/1000000)⟩, ⟨areaIndex (5,7,9),true,(47039/250000)⟩,
   ⟨areaIndex (0,3,7),true,(45771/200000)⟩, ⟨areaIndex (0,2,7),true,(7157/31250)⟩, ⟨areaIndex (2,5,8),true,(266179/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(148677/250000)⟩, ⟨areaIndex (0,3,5),true,(128931/200000)⟩, ⟨areaIndex (3,4,8),true,(35543/250000)⟩,
   ⟨areaIndex (0,4,5),true,(433433/1000000)⟩, ⟨areaIndex (3,5,9),true,(188297/1000000)⟩, ⟨areaIndex (2,5,7),true,(21713/100000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 27,[25, 244, 262, 5, 23],⟨areaIndex (0,5,8),true,(278363/1000000)⟩⟩, .regular ⟨.polynomial 45,[44, 245, 1, 247, 30],⟨areaIndex (3,4,8),true,(29489/200000)⟩⟩,
   .regular ⟨.polynomial 62,[8, 247, 263, 12, 35],⟨areaIndex (0,3,9),true,(244813/1000000)⟩⟩, .regular ⟨.polynomial 63,[21, 42, 17, 7, 20, 6, 53],⟨areaIndex (0,4,7),true,(264939/500000)⟩⟩,
   .regular ⟨.polynomial 64,[22, 10, 18, 23, 21, 1, 54],⟨areaIndex (0,4,9),true,(86967/125000)⟩⟩, .regular ⟨.polynomial 65,[249, 25, 4, 23, 267, 261, 29],⟨areaIndex (0,4,5),true,(434857/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[2, 260, 267, 24, 1, 261, 40],⟨areaIndex (0,2,3),true,(16753/31250)⟩⟩, .regular ⟨.polynomial 47,[46, 261, 268, 263, 13, 262, 70],⟨areaIndex (5,7,9),true,(189979/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[253, 20, 269, 26, 5, 260, 62],⟨areaIndex (0,3,7),true,(118547/500000)⟩⟩, .regular ⟨.polynomial 67,[23, 13, 3, 264, 16, 261, 246],⟨areaIndex (2,5,7),true,(239871/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[24, 51, 20, 10, 257, 15, 34],⟨areaIndex (4,5,9),true,(94041/250000)⟩⟩, .regular ⟨.polynomial 69,[1, 258, 3, 29, 12, 25, 63],⟨areaIndex (3,4,7),true,(198231/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(198231/1000000)⟩, ⟨areaIndex (4,5,9),true,(94041/250000)⟩, ⟨areaIndex (2,5,7),true,(239871/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(118547/500000)⟩, ⟨areaIndex (5,7,9),true,(189979/1000000)⟩, ⟨areaIndex (0,2,3),true,(16753/31250)⟩,
   ⟨areaIndex (0,4,5),true,(434857/1000000)⟩, ⟨areaIndex (0,4,9),true,(86967/125000)⟩, ⟨areaIndex (0,4,7),true,(264939/500000)⟩,
   ⟨areaIndex (0,3,9),true,(244813/1000000)⟩, ⟨areaIndex (3,4,8),true,(29489/200000)⟩, ⟨areaIndex (0,5,8),true,(278363/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 50,[29, 3, 6, 267, 63, 0, 48],⟨areaIndex (0,2,4),true,(679637/1000000)⟩⟩, .regular ⟨.polynomial 7,[6, 257, 269, 275, 64, 11, 36],⟨areaIndex (0,3,5),true,(87519/125000)⟩⟩,
   .regular ⟨.polynomial 7,[7, 258, 270, 276, 65, 12, 250],⟨areaIndex (2,4,8),true,(192029/1000000)⟩⟩, .regular ⟨.polynomial 70,[65, 75, 1, 31, 66, 262, 4],⟨areaIndex (0,2,3),false,(19727/25000)⟩⟩,
   .regular ⟨.polynomial 71,[9, 260, 34, 15, 3, 262, 253],⟨areaIndex (2,5,8),true,(75641/250000)⟩⟩, .regular ⟨.polynomial 8,[273, 278, 3, 18, 68, 262, 1],⟨areaIndex (5,7,9),true,(21309/100000)⟩⟩,
   .regular ⟨.polynomial 30,[36, 0, 32, 19, 35, 263, 68],⟨areaIndex (4,7,9),true,(236129/1000000)⟩⟩, .regular ⟨.polynomial 10,[4, 2, 263],⟨areaIndex (2,4,5),true,(587593/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[272, 21, 1],⟨areaIndex (2,4,9),true,(54027/125000)⟩⟩, .regular ⟨.polynomial 12,[1],⟨areaIndex (2,4,9),false,(412407/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(412407/1000000)⟩, ⟨areaIndex (2,4,9),true,(54027/125000)⟩, ⟨areaIndex (2,4,5),true,(587593/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(236129/1000000)⟩, ⟨areaIndex (5,7,9),true,(21309/100000)⟩, ⟨areaIndex (2,5,8),true,(75641/250000)⟩,
   ⟨areaIndex (0,2,3),false,(19727/25000)⟩, ⟨areaIndex (2,4,8),true,(192029/1000000)⟩, ⟨areaIndex (0,3,5),true,(87519/125000)⟩,
   ⟨areaIndex (0,2,4),true,(679637/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 1) (u := 0)
    (index := areaIndex (2,4,9)) (low := (54027/125000))
    (high := (412407/1000000)) hb21
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmmpStage0
