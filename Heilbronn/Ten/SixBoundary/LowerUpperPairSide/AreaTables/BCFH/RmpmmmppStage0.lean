module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((122793/1000000),(178449/250000)), ((53009/500000),(64979/200000)), ((292037/500000),(863257/1000000)), ((15157/25000),(802843/1000000)), ((292037/500000),(863257/1000000)), ((606259/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((89653/250000),(2327/3125)), ((61407/500000),(29343/62500)), ((280493/1000000),(744771/1000000)), ((699123/1000000),(907/1000)), ((190847/250000),(1)), ((61399/500000),(578489/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(9843/25000)⟩, ⟨areaIndex (2,4,5),false,(863257/1000000)⟩, ⟨areaIndex (1,4,5),false,(863257/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(607944030477/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(863257/1000000)⟩, ⟨areaIndex (0,2,3),false,(790666446079/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(88646955269/125000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(161768971327/1000000000000)⟩, ⟨areaIndex (2,3,5),true,(303135632777/500000000000)⟩, ⟨areaIndex (2,3,4),true,(136743/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(49480469063/125000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(303130613189/500000000000)⟩, ⟨areaIndex (1,3,4),true,(121442418417/500000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(95543930889/1000000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,5) true (9843/25000) (by decide) (by decide +kernel) (by
        have hc := S.contact_caps.2.2.2.2.1
        have hb := (hbox 3).1
        norm_num [Box.lower,Box.upper,box,physical,pointAt,cloud,Bracket.eval,sgArea] at hb hc ⊢
        linarith only [hb,hc]),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (863257/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (863257/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (607944030477/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (863257/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (790666446079/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (88646955269/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (161768971327/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (303135632777/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (136743/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (49480469063/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (303130613189/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (121442418417/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (95543930889/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (3,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 3 2 5 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 7 0 2 3 4

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 5 0 1 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 5 0 4 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 8 2 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,1,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,2,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,2,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,4,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,5,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (1,2,3) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,2,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 2 5 1 3 4 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 2 5 1 3 7 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (1,2,7,8)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (1,3,5,7)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 0 4 1 2 5 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 1 8 2 3 4 5

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[35, 29, 21],⟨areaIndex (0,1,4),true,(281543/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 30, 16],⟨areaIndex (0,2,8),false,(677257/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 17, 10],⟨areaIndex (2,5,8),false,(677257/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 14, 12],⟨areaIndex (4,5,8),false,(5193/25000)⟩⟩,
   .regular ⟨.polynomial 4,[42, 35, 41, 38, 10],⟨areaIndex (0,2,5),true,(20641/200000)⟩⟩, .regular ⟨.polynomial 5,[39, 18, 38, 20, 3],⟨areaIndex (2,4,7),true,(108069/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[25, 19, 24, 20, 3],⟨areaIndex (2,3,7),true,(52733/500000)⟩⟩, .regular ⟨.polynomial 7,[31, 0, 30, 26, 10],⟨areaIndex (3,5,7),true,(98959/500000)⟩⟩,
   .regular ⟨.polynomial 8,[33, 17, 32, 19, 8],⟨areaIndex (1,3,8),true,(8023/40000)⟩⟩, .regular ⟨.polynomial 9,[4, 21, 40, 28, 10],⟨areaIndex (0,3,5),true,(98669/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[34, 18, 32, 19, 10],⟨areaIndex (1,5,8),true,(47341/200000)⟩⟩, .regular ⟨.polynomial 11,[30, 19, 27, 20, 11],⟨areaIndex (2,5,8),true,(61427/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(61427/200000)⟩, ⟨areaIndex (1,5,8),true,(47341/200000)⟩, ⟨areaIndex (0,3,5),true,(98669/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(8023/40000)⟩, ⟨areaIndex (3,5,7),true,(98959/500000)⟩, ⟨areaIndex (2,3,7),true,(52733/500000)⟩,
   ⟨areaIndex (2,4,7),true,(108069/1000000)⟩, ⟨areaIndex (0,2,5),true,(20641/200000)⟩, ⟨areaIndex (4,5,8),false,(5193/25000)⟩,
   ⟨areaIndex (2,5,8),false,(677257/1000000)⟩, ⟨areaIndex (0,2,8),false,(677257/1000000)⟩, ⟨areaIndex (0,1,4),true,(281543/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[26, 3, 25, 36, 0, 35, 15],⟨areaIndex (5,7,8),true,(170409/1000000)⟩⟩, .regular ⟨.polynomial 13,[33, 49, 45, 40, 47, 36, 18],⟨areaIndex (1,4,7),true,(13053/100000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 23, 35, 4, 43, 38, 14],⟨areaIndex (0,1,8),true,(233013/1000000)⟩⟩, .regular ⟨.polynomial 15,[45, 24, 22, 5, 44, 7, 15],⟨areaIndex (0,7,8),true,(67979/500000)⟩⟩,
   .regular ⟨.polynomial 16,[36, 3, 28, 29, 35, 23, 17],⟨areaIndex (3,7,8),true,(24473/200000)⟩⟩, .regular ⟨.polynomial 17,[2, 46, 38],⟨areaIndex (0,1,4),true,(419013/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[45, 41, 11],⟨areaIndex (1,2,3),true,(145733/500000)⟩⟩, .regular ⟨.polynomial 19,[46, 5, 13],⟨areaIndex (1,2,4),true,(331599/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[41, 9, 28],⟨areaIndex (1,4,5),true,(84541/200000)⟩⟩, .regular ⟨.polynomial 21,[35, 34, 8],⟨areaIndex (2,5,8),true,(356409/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (1,2,5),true,(145733/500000)⟩⟩, .regular ⟨.polynomial 23,[35],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (1,2,5),true,(145733/500000)⟩, ⟨areaIndex (2,5,8),true,(356409/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(84541/200000)⟩, ⟨areaIndex (1,2,4),true,(331599/1000000)⟩, ⟨areaIndex (1,2,3),true,(145733/500000)⟩,
   ⟨areaIndex (0,1,4),true,(419013/1000000)⟩, ⟨areaIndex (3,7,8),true,(24473/200000)⟩, ⟨areaIndex (0,7,8),true,(67979/500000)⟩,
   ⟨areaIndex (0,1,8),true,(233013/1000000)⟩, ⟨areaIndex (1,4,7),true,(13053/100000)⟩, ⟨areaIndex (5,7,8),true,(170409/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[40],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[31, 46, 54, 10, 63, 29],⟨areaIndex (0,2,8),false,(12493/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[32, 47, 55, 11, 60, 6],⟨areaIndex (2,4,8),true,(26899/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[33, 48, 56, 12, 22, 4, 28],⟨areaIndex (2,5,8),false,(585089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[2, 41, 12, 61, 62, 1],⟨areaIndex (2,4,7),true,(123349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[32, 22, 52, 56, 8, 45, 41],⟨areaIndex (4,5,7),true,(183707/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[33, 23, 53, 57, 51, 3, 41],⟨areaIndex (4,7,8),true,(99347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[33, 39, 20, 52, 12, 51, 50],⟨areaIndex (2,3,8),true,(101997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,5, true⟩,[33, 2, 46, 3, 9, 11],⟨areaIndex (1,5,7),true,(16959/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[5, 20, 46, 47, 52, 1],⟨areaIndex (2,3,7),true,(128791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[6, 21, 47, 48, 54, 46, 45],⟨areaIndex (3,4,7),true,(27061/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[7, 22, 48, 49, 11, 44],⟨areaIndex (3,5,7),false,(119253/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(119253/250000)⟩, ⟨areaIndex (3,4,7),true,(27061/200000)⟩, ⟨areaIndex (2,3,7),true,(128791/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(16959/100000)⟩, ⟨areaIndex (2,3,8),true,(101997/500000)⟩, ⟨areaIndex (4,7,8),true,(99347/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(183707/500000)⟩, ⟨areaIndex (2,4,7),true,(123349/1000000)⟩, ⟨areaIndex (2,5,8),false,(585089/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(26899/200000)⟩, ⟨areaIndex (0,2,8),false,(12493/20000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[8, 23, 49, 50, 37, 32],⟨areaIndex (4,5,7),false,(124369/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[37, 45, 46, 48, 60, 23, 4],⟨areaIndex (1,7,8),true,(29989/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 25, 7, 46, 58, 57, 4],⟨areaIndex (2,3,8),true,(207253/1000000)⟩⟩, .regular ⟨.polynomial 25,[52, 8],⟨areaIndex (0,2,4),true,(699197/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[53, 9],⟨areaIndex (2,4,5),true,(699197/1000000)⟩⟩, .regular ⟨.polynomial 27,[68, 64, 7],⟨areaIndex (1,2,3),true,(314791/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[69, 4, 55],⟨areaIndex (1,2,8),true,(76489/250000)⟩⟩, .regular ⟨.polynomial 29,[20, 56, 0, 57, 15],⟨areaIndex (1,2,7),true,(1187/12500)⟩⟩,
   .regular ⟨.polynomial 6,[63, 57, 5, 58, 16],⟨areaIndex (2,3,7),true,(129309/1000000)⟩⟩, .regular ⟨.polynomial 30,[4, 58, 18, 59, 17],⟨areaIndex (2,4,7),true,(26503/200000)⟩⟩,
   .regular ⟨.polynomial 31,[4, 55, 70, 7, 22],⟨areaIndex (1,3,8),true,(1719/8000)⟩⟩, .regular ⟨.polynomial 32,[66, 57, 64, 59, 22],⟨areaIndex (3,5,9),true,(269053/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(269053/1000000)⟩, ⟨areaIndex (1,3,8),true,(1719/8000)⟩, ⟨areaIndex (2,4,7),true,(26503/200000)⟩,
   ⟨areaIndex (2,3,7),true,(129309/1000000)⟩, ⟨areaIndex (1,2,7),true,(1187/12500)⟩, ⟨areaIndex (1,2,8),true,(76489/250000)⟩,
   ⟨areaIndex (1,2,3),true,(314791/1000000)⟩, ⟨areaIndex (2,4,5),true,(699197/1000000)⟩, ⟨areaIndex (0,2,4),true,(699197/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(207253/1000000)⟩, ⟨areaIndex (1,7,8),true,(29989/250000)⟩, ⟨areaIndex (4,5,7),false,(124369/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 33,[85, 7, 79, 25, 50],⟨areaIndex (0,2,5),true,(4269/40000)⟩⟩, .regular ⟨.polynomial 34,[0, 58, 77, 68, 21],⟨areaIndex (0,3,5),true,(11333/100000)⟩⟩,
   .regular ⟨.polynomial 12,[64, 3, 63, 74, 28, 73, 53],⟨areaIndex (5,7,8),true,(90067/500000)⟩⟩, .regular ⟨.polynomial 35,[76, 65, 16, 28, 74, 10, 27],⟨areaIndex (1,4,7),true,(88107/500000)⟩⟩,
   .regular ⟨.polynomial 36,[75, 30, 35, 29, 5, 66, 28],⟨areaIndex (1,7,8),true,(61577/500000)⟩⟩, .regular ⟨.polynomial 14,[35, 62, 74, 3, 82, 77, 53],⟨areaIndex (0,1,8),true,(268947/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[0, 83, 75],⟨areaIndex (0,1,4),true,(454947/1000000)⟩⟩, .regular ⟨.polynomial 18,[11, 78, 10],⟨areaIndex (1,2,3),true,(317269/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[12, 4, 10],⟨areaIndex (1,2,4),true,(403689/1000000)⟩⟩, .regular ⟨.polynomial 37,[13, 4, 70],⟨areaIndex (1,2,8),true,(155557/500000)⟩⟩,
   .regular ⟨.polynomial 38,[82, 81, 22],⟨areaIndex (1,5,7),true,(222249/1000000)⟩⟩, .regular ⟨.polynomial 21,[73, 72, 8],⟨areaIndex (2,5,8),true,(183067/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(183067/500000)⟩, ⟨areaIndex (1,5,7),true,(222249/1000000)⟩, ⟨areaIndex (1,2,8),true,(155557/500000)⟩,
   ⟨areaIndex (1,2,4),true,(403689/1000000)⟩, ⟨areaIndex (1,2,3),true,(317269/1000000)⟩, ⟨areaIndex (0,1,4),true,(454947/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(268947/1000000)⟩, ⟨areaIndex (1,7,8),true,(61577/500000)⟩, ⟨areaIndex (1,4,7),true,(88107/500000)⟩,
   ⟨areaIndex (5,7,8),true,(90067/500000)⟩, ⟨areaIndex (0,3,5),true,(11333/100000)⟩, ⟨areaIndex (0,2,5),true,(4269/40000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 22,[4],⟨areaIndex (1,2,5),true,(317269/1000000)⟩⟩, .regular ⟨.polynomial 24,[20],⟨areaIndex (2,3,4),false,(300803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[68, 83, 91, 8, 22, 5],⟨areaIndex (2,4,8),true,(14463/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[69, 84, 92, 9, 14, 2, 64],⟨areaIndex (2,5,8),false,(145311/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[67, 19, 87, 20, 85, 1, 75],⟨areaIndex (4,7,8),true,(50449/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[66, 73, 5, 2, 82, 75, 17],⟨areaIndex (3,8,9),true,(24499/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[2, 15, 79, 80, 5, 8],⟨areaIndex (1,2,7),true,(50271/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[3, 16, 80, 81, 86, 28],⟨areaIndex (2,3,7),true,(26033/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[4, 17, 81, 82, 88, 80, 79],⟨areaIndex (3,4,7),true,(34079/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[5, 18, 82, 83, 86, 21, 3],⟨areaIndex (3,7,9),true,(1967/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[6, 19, 83, 84, 71, 66],⟨areaIndex (4,5,7),false,(77531/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[71, 79, 80, 82, 15, 14, 10],⟨areaIndex (1,2,8),true,(168841/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(168841/500000)⟩, ⟨areaIndex (4,5,7),false,(77531/125000)⟩, ⟨areaIndex (3,7,9),true,(1967/15625)⟩,
   ⟨areaIndex (3,4,7),true,(34079/250000)⟩, ⟨areaIndex (2,3,7),true,(26033/200000)⟩, ⟨areaIndex (1,2,7),true,(50271/500000)⟩,
   ⟨areaIndex (3,8,9),true,(24499/200000)⟩, ⟨areaIndex (4,7,8),true,(50449/500000)⟩, ⟨areaIndex (2,5,8),false,(145311/250000)⟩,
   ⟨areaIndex (2,4,8),true,(14463/100000)⟩, ⟨areaIndex (2,3,4),false,(300803/1000000)⟩, ⟨areaIndex (1,2,5),true,(317269/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[72, 80, 81, 83, 95, 20, 13],⟨areaIndex (1,7,8),true,(28637/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 22, 8, 81, 93, 92, 5],⟨areaIndex (2,3,8),true,(8381/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 23, 9, 82, 84, 26, 4],⟨areaIndex (3,8,9),true,(12657/100000)⟩⟩, .regular ⟨.polynomial 25,[88, 10],⟨areaIndex (0,2,4),true,(175187/250000)⟩⟩,
   .regular ⟨.polynomial 26,[89, 11],⟨areaIndex (2,4,5),true,(175187/250000)⟩⟩, .regular ⟨.polynomial 27,[10, 100, 9],⟨areaIndex (1,2,3),true,(323707/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[17, 91, 6, 92, 14],⟨areaIndex (1,2,7),true,(104793/1000000)⟩⟩, .regular ⟨.polynomial 6,[98, 92, 5, 93, 15],⟨areaIndex (2,3,7),true,(4079/31250)⟩⟩,
   .regular ⟨.polynomial 30,[3, 93, 17, 94, 16],⟨areaIndex (2,4,7),true,(135261/1000000)⟩⟩, .regular ⟨.polynomial 31,[3, 90, 105, 7, 57],⟨areaIndex (1,3,8),true,(43587/200000)⟩⟩,
   .regular ⟨.polynomial 32,[101, 92, 99, 94, 20],⟨areaIndex (3,5,9),true,(273701/1000000)⟩⟩, .regular ⟨.polynomial 33,[120, 6, 114, 22, 85],⟨areaIndex (0,2,5),true,(13709/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(13709/125000)⟩, ⟨areaIndex (3,5,9),true,(273701/1000000)⟩, ⟨areaIndex (1,3,8),true,(43587/200000)⟩,
   ⟨areaIndex (2,4,7),true,(135261/1000000)⟩, ⟨areaIndex (2,3,7),true,(4079/31250)⟩, ⟨areaIndex (1,2,7),true,(104793/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(323707/1000000)⟩, ⟨areaIndex (2,4,5),true,(175187/250000)⟩, ⟨areaIndex (0,2,4),true,(175187/250000)⟩,
   ⟨areaIndex (3,8,9),true,(12657/100000)⟩, ⟨areaIndex (2,3,8),true,(8381/40000)⟩, ⟨areaIndex (1,7,8),true,(28637/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 34,[0, 93, 112, 103, 20],⟨areaIndex (0,3,5),true,(14319/125000)⟩⟩, .regular ⟨.polynomial 12,[99, 3, 98, 109, 25, 108, 88],⟨areaIndex (5,7,8),true,(18209/100000)⟩⟩,
   .regular ⟨.polynomial 35,[111, 100, 17, 25, 109, 9, 62],⟨areaIndex (1,4,7),true,(181701/1000000)⟩⟩, .regular ⟨.polynomial 14,[32, 96, 108, 2, 116, 111, 87],⟨areaIndex (0,1,8),true,(69431/250000)⟩⟩,
   .regular ⟨.polynomial 17,[0, 117, 109],⟨areaIndex (0,1,4),true,(115931/250000)⟩⟩, .regular ⟨.polynomial 18,[10, 112, 9],⟨areaIndex (1,2,3),true,(328321/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[11, 3, 9],⟨areaIndex (1,2,4),true,(84351/200000)⟩⟩, .regular ⟨.polynomial 37,[12, 18, 104],⟨areaIndex (1,2,8),true,(170489/500000)⟩⟩,
   .regular ⟨.polynomial 21,[106, 105, 6],⟨areaIndex (2,5,8),true,(36809/100000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (1,2,5),true,(328321/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[17],⟨areaIndex (2,3,4),false,(74813/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[101, 116, 124, 7, 19, 4],⟨areaIndex (2,4,8),true,(73601/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(73601/500000)⟩, ⟨areaIndex (2,3,4),false,(74813/250000)⟩, ⟨areaIndex (1,2,5),true,(328321/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(36809/100000)⟩, ⟨areaIndex (1,2,8),true,(170489/500000)⟩, ⟨areaIndex (1,2,4),true,(84351/200000)⟩,
   ⟨areaIndex (1,2,3),true,(328321/1000000)⟩, ⟨areaIndex (0,1,4),true,(115931/250000)⟩, ⟨areaIndex (0,1,8),true,(69431/250000)⟩,
   ⟨areaIndex (1,4,7),true,(181701/1000000)⟩, ⟨areaIndex (5,7,8),true,(18209/100000)⟩, ⟨areaIndex (0,3,5),true,(14319/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[102, 117, 125, 8, 12, 2, 97],⟨areaIndex (2,5,8),false,(36213/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[100, 17, 120, 18, 118, 1, 108],⟨areaIndex (4,7,8),true,(101291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 12, 111, 112, 4, 6],⟨areaIndex (1,2,7),true,(26857/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 13, 112, 113, 118, 25],⟨areaIndex (2,3,7),true,(65471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[3, 14, 113, 114, 120, 112, 111],⟨areaIndex (3,4,7),true,(136601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[4, 15, 114, 115, 118, 18, 26],⟨areaIndex (3,7,9),true,(3981/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[5, 16, 115, 116, 103, 98],⟨areaIndex (4,5,7),false,(309739/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[103, 111, 112, 114, 13, 12, 9],⟨areaIndex (1,2,8),true,(35039/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 18, 6, 112, 124, 123, 4],⟨areaIndex (2,3,8),true,(3287/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 19, 7, 113, 115, 22, 3],⟨areaIndex (3,8,9),true,(127709/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[119, 8],⟨areaIndex (0,2,4),true,(701141/1000000)⟩⟩, .regular ⟨.polynomial 26,[120, 9],⟨areaIndex (2,4,5),true,(701141/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(701141/1000000)⟩, ⟨areaIndex (0,2,4),true,(701141/1000000)⟩, ⟨areaIndex (3,8,9),true,(127709/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(3287/15625)⟩, ⟨areaIndex (1,2,8),true,(35039/100000)⟩, ⟨areaIndex (4,5,7),false,(309739/500000)⟩,
   ⟨areaIndex (3,7,9),true,(3981/31250)⟩, ⟨areaIndex (3,4,7),true,(136601/1000000)⟩, ⟨areaIndex (2,3,7),true,(65471/500000)⟩,
   ⟨areaIndex (1,2,7),true,(26857/250000)⟩, ⟨areaIndex (4,7,8),true,(101291/1000000)⟩, ⟨areaIndex (2,5,8),false,(36213/62500)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 27,[9, 131, 8],⟨areaIndex (1,2,3),true,(33137/100000)⟩⟩, .regular ⟨.polynomial 29,[15, 122, 5, 123, 12],⟨areaIndex (1,2,7),true,(54469/500000)⟩⟩,
   .regular ⟨.polynomial 6,[129, 123, 5, 124, 13],⟨areaIndex (2,3,7),true,(131077/1000000)⟩⟩, .regular ⟨.polynomial 30,[3, 124, 15, 125, 14],⟨areaIndex (2,4,7),true,(68083/500000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 124, 136, 132, 88],⟨areaIndex (1,3,4),true,(243209/1000000)⟩⟩, .regular ⟨.polynomial 31,[4, 122, 137, 8, 89],⟨areaIndex (1,3,8),true,(13727/62500)⟩⟩,
   .regular ⟨.polynomial 32,[133, 124, 131, 126, 19],⟨areaIndex (3,5,9),true,(3439/12500)⟩⟩, .regular ⟨.polynomial 33,[152, 7, 146, 21, 117],⟨areaIndex (0,2,5),true,(22181/200000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 125, 144, 135, 19],⟨areaIndex (0,3,5),true,(14389/125000)⟩⟩, .regular ⟨.polynomial 40,[23, 146, 24, 28, 13, 148, 121],⟨areaIndex (1,5,8),true,(4232/15625)⟩⟩,
   .regular ⟨.polynomial 12,[132, 4, 131, 142, 25, 141, 121],⟨areaIndex (5,7,8),true,(182649/1000000)⟩⟩, .regular ⟨.polynomial 41,[139, 1, 131, 15, 138, 140, 120],⟨areaIndex (1,3,8),true,(221461/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(221461/1000000)⟩, ⟨areaIndex (5,7,8),true,(182649/1000000)⟩, ⟨areaIndex (1,5,8),true,(4232/15625)⟩,
   ⟨areaIndex (0,3,5),true,(14389/125000)⟩, ⟨areaIndex (0,2,5),true,(22181/200000)⟩, ⟨areaIndex (3,5,9),true,(3439/12500)⟩,
   ⟨areaIndex (1,3,8),true,(13727/62500)⟩, ⟨areaIndex (1,3,4),true,(243209/1000000)⟩, ⟨areaIndex (2,4,7),true,(68083/500000)⟩,
   ⟨areaIndex (2,3,7),true,(131077/1000000)⟩, ⟨areaIndex (1,2,7),true,(54469/500000)⟩, ⟨areaIndex (1,2,3),true,(33137/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 35,[7, 134, 19, 26, 143, 12, 96],⟨areaIndex (1,4,7),true,(184013/1000000)⟩⟩, .regular ⟨.polynomial 14,[32, 130, 142, 4, 150, 145, 121],⟨areaIndex (0,1,8),true,(27993/100000)⟩⟩,
   .regular ⟨.polynomial 17,[0, 151, 143],⟨areaIndex (0,1,4),true,(46593/100000)⟩⟩, .regular ⟨.polynomial 18,[13, 146, 12],⟨areaIndex (1,2,3),true,(66603/200000)⟩⟩,
   .regular ⟨.polynomial 19,[14, 3, 12],⟨areaIndex (1,2,4),true,(429117/1000000)⟩⟩, .regular ⟨.polynomial 21,[139, 138, 6],⟨areaIndex (2,5,8),true,(368649/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (1,2,5),true,(66603/200000)⟩⟩, .regular ⟨.polynomial 24,[19],⟨areaIndex (2,3,4),false,(298859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[134, 149, 157, 6, 21, 3],⟨areaIndex (2,4,8),true,(148219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[135, 150, 158, 7, 13, 2, 130],⟨areaIndex (2,5,8),false,(578631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[133, 19, 153, 20, 151, 1, 141],⟨areaIndex (4,7,8),true,(101447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 12, 144, 145, 4, 27],⟨areaIndex (1,2,7),true,(109839/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(109839/1000000)⟩, ⟨areaIndex (4,7,8),true,(101447/1000000)⟩, ⟨areaIndex (2,5,8),false,(578631/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(148219/1000000)⟩, ⟨areaIndex (2,3,4),false,(298859/1000000)⟩, ⟨areaIndex (1,2,5),true,(66603/200000)⟩,
   ⟨areaIndex (2,5,8),true,(368649/1000000)⟩, ⟨areaIndex (1,2,4),true,(429117/1000000)⟩, ⟨areaIndex (1,2,3),true,(66603/200000)⟩,
   ⟨areaIndex (0,1,4),true,(46593/100000)⟩, ⟨areaIndex (0,1,8),true,(27993/100000)⟩, ⟨areaIndex (1,4,7),true,(184013/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 13, 145, 146, 151, 27],⟨areaIndex (2,3,7),true,(131253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[3, 14, 146, 147, 153, 145, 144],⟨areaIndex (3,4,7),true,(68351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[4, 15, 147, 148, 151, 19, 28],⟨areaIndex (3,7,9),true,(127849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[5, 16, 148, 149, 136, 131],⟨areaIndex (4,5,7),false,(619151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[136, 144, 145, 147, 12, 11, 9],⟨areaIndex (1,2,8),true,(71143/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 18, 6, 145, 157, 156, 4],⟨areaIndex (2,3,8),true,(210703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 19, 7, 146, 148, 23, 3],⟨areaIndex (3,8,9),true,(64037/500000)⟩⟩, .regular ⟨.polynomial 25,[152, 8],⟨areaIndex (0,2,4),true,(701297/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[153, 9],⟨areaIndex (2,4,5),true,(701297/1000000)⟩⟩, .regular ⟨.polynomial 27,[9, 164, 8],⟨areaIndex (1,2,3),true,(83523/250000)⟩⟩,
   .regular ⟨.polynomial 29,[15, 155, 5, 156, 12],⟨areaIndex (1,2,7),true,(22139/200000)⟩⟩, .regular ⟨.polynomial 6,[162, 156, 5, 157, 13],⟨areaIndex (2,3,7),true,(131307/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(131307/1000000)⟩, ⟨areaIndex (1,2,7),true,(22139/200000)⟩, ⟨areaIndex (1,2,3),true,(83523/250000)⟩,
   ⟨areaIndex (2,4,5),true,(701297/1000000)⟩, ⟨areaIndex (0,2,4),true,(701297/1000000)⟩, ⟨areaIndex (3,8,9),true,(64037/500000)⟩,
   ⟨areaIndex (2,3,8),true,(210703/1000000)⟩, ⟨areaIndex (1,2,8),true,(71143/200000)⟩, ⟨areaIndex (4,5,7),false,(619151/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(127849/1000000)⟩, ⟨areaIndex (3,4,7),true,(68351/500000)⟩, ⟨areaIndex (2,3,7),true,(131253/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 30,[3, 157, 15, 158, 14],⟨areaIndex (2,4,7),true,(136537/1000000)⟩⟩, .regular ⟨.polynomial 39,[3, 157, 169, 165, 121],⟨areaIndex (1,3,4),true,(244263/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[165, 156, 163, 158, 18],⟨areaIndex (3,5,9),true,(275481/1000000)⟩⟩, .regular ⟨.polynomial 33,[184, 6, 178, 20, 149],⟨areaIndex (0,2,5),true,(27857/250000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 157, 176, 167, 18],⟨areaIndex (0,3,5),true,(115351/1000000)⟩⟩, .regular ⟨.polynomial 40,[22, 178, 23, 26, 12, 180, 153],⟨areaIndex (1,5,8),true,(27317/100000)⟩⟩,
   .regular ⟨.polynomial 12,[164, 30, 163, 174, 24, 173, 153],⟨areaIndex (5,7,8),true,(91507/500000)⟩⟩, .regular ⟨.polynomial 41,[171, 1, 163, 14, 170, 172, 152],⟨areaIndex (1,3,8),true,(4471/20000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 166, 18, 25, 175, 11, 128],⟨areaIndex (1,4,7),true,(37021/200000)⟩⟩, .regular ⟨.polynomial 14,[30, 162, 174, 4, 182, 177, 153],⟨areaIndex (0,1,8),true,(280507/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[0, 183, 175],⟨areaIndex (0,1,4),true,(466507/1000000)⟩⟩, .regular ⟨.polynomial 18,[12, 178, 11],⟨areaIndex (1,2,3),true,(167501/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(167501/500000)⟩, ⟨areaIndex (0,1,4),true,(466507/1000000)⟩, ⟨areaIndex (0,1,8),true,(280507/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(37021/200000)⟩, ⟨areaIndex (1,3,8),true,(4471/20000)⟩, ⟨areaIndex (5,7,8),true,(91507/500000)⟩,
   ⟨areaIndex (1,5,8),true,(27317/100000)⟩, ⟨areaIndex (0,3,5),true,(115351/1000000)⟩, ⟨areaIndex (0,2,5),true,(27857/250000)⟩,
   ⟨areaIndex (3,5,9),true,(275481/1000000)⟩, ⟨areaIndex (1,3,4),true,(244263/1000000)⟩, ⟨areaIndex (2,4,7),true,(136537/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 19,[13, 3, 11],⟨areaIndex (1,2,4),true,(432337/1000000)⟩⟩, .regular ⟨.polynomial 21,[171, 170, 6],⟨areaIndex (2,5,8),true,(184507/500000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (1,2,5),true,(167501/500000)⟩⟩, .regular ⟨.polynomial 24,[18],⟨areaIndex (2,3,4),false,(298703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[166, 181, 189, 6, 20, 3],⟨areaIndex (2,4,8),true,(74331/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[167, 182, 190, 7, 13, 2, 162],⟨areaIndex (2,5,8),false,(289151/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[165, 18, 185, 19, 183, 1, 173],⟨areaIndex (4,7,8),true,(50757/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 12, 176, 177, 4, 26],⟨areaIndex (1,2,7),true,(55539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 13, 177, 178, 183, 26],⟨areaIndex (2,3,7),true,(65691/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[3, 14, 178, 179, 185, 177, 176],⟨areaIndex (3,4,7),true,(68377/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[4, 15, 179, 180, 183, 19, 27],⟨areaIndex (3,7,9),true,(63993/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[5, 16, 180, 181, 168, 163],⟨areaIndex (4,5,7),false,(154753/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(154753/250000)⟩, ⟨areaIndex (3,7,9),true,(63993/500000)⟩, ⟨areaIndex (3,4,7),true,(68377/500000)⟩,
   ⟨areaIndex (2,3,7),true,(65691/500000)⟩, ⟨areaIndex (1,2,7),true,(55539/500000)⟩, ⟨areaIndex (4,7,8),true,(50757/500000)⟩,
   ⟨areaIndex (2,5,8),false,(289151/500000)⟩, ⟨areaIndex (2,4,8),true,(74331/500000)⟩, ⟨areaIndex (2,3,4),false,(298703/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(167501/500000)⟩, ⟨areaIndex (2,5,8),true,(184507/500000)⟩, ⟨areaIndex (1,2,4),true,(432337/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[168, 176, 177, 179, 12, 11, 9],⟨areaIndex (1,2,8),true,(357993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 18, 6, 177, 189, 188, 4],⟨areaIndex (2,3,8),true,(42169/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 19, 7, 178, 180, 23, 3],⟨areaIndex (3,8,9),true,(128181/1000000)⟩⟩, .regular ⟨.polynomial 25,[184, 8],⟨areaIndex (0,2,4),true,(175341/250000)⟩⟩,
   .regular ⟨.polynomial 26,[185, 9],⟨areaIndex (2,4,5),true,(175341/250000)⟩⟩, .regular ⟨.polynomial 27,[9, 196, 8],⟨areaIndex (1,2,3),true,(16773/50000)⟩⟩,
   .regular ⟨.polynomial 29,[15, 187, 5, 188, 12],⟨areaIndex (1,2,7),true,(27861/250000)⟩⟩, .regular ⟨.polynomial 6,[194, 188, 5, 189, 13],⟨areaIndex (2,3,7),true,(26281/200000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 189, 15, 190, 14],⟨areaIndex (2,4,7),true,(136697/1000000)⟩⟩, .regular ⟨.polynomial 39,[3, 189, 201, 197, 153],⟨areaIndex (1,3,4),true,(30599/125000)⟩⟩,
   .regular ⟨.polynomial 32,[197, 188, 195, 190, 18],⟨areaIndex (3,5,9),true,(441/1600)⟩⟩, .regular ⟨.polynomial 33,[216, 6, 210, 20, 181],⟨areaIndex (0,2,5),true,(111649/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(111649/1000000)⟩, ⟨areaIndex (3,5,9),true,(441/1600)⟩, ⟨areaIndex (1,3,4),true,(30599/125000)⟩,
   ⟨areaIndex (2,4,7),true,(136697/1000000)⟩, ⟨areaIndex (2,3,7),true,(26281/200000)⟩, ⟨areaIndex (1,2,7),true,(27861/250000)⟩,
   ⟨areaIndex (1,2,3),true,(16773/50000)⟩, ⟨areaIndex (2,4,5),true,(175341/250000)⟩, ⟨areaIndex (0,2,4),true,(175341/250000)⟩,
   ⟨areaIndex (3,8,9),true,(128181/1000000)⟩, ⟨areaIndex (2,3,8),true,(42169/200000)⟩, ⟨areaIndex (1,2,8),true,(357993/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 34,[0, 189, 208, 199, 18],⟨areaIndex (0,3,5),true,(28863/250000)⟩⟩, .regular ⟨.polynomial 40,[22, 210, 23, 26, 12, 212, 185],⟨areaIndex (1,5,8),true,(274073/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[196, 30, 195, 206, 24, 205, 185],⟨areaIndex (5,7,8),true,(183389/1000000)⟩⟩, .regular ⟨.polynomial 41,[203, 1, 195, 14, 202, 204, 184],⟨areaIndex (1,3,8),true,(22443/100000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 198, 18, 25, 207, 11, 160],⟨areaIndex (1,4,7),true,(185583/1000000)⟩⟩, .regular ⟨.polynomial 14,[30, 194, 206, 4, 214, 209, 185],⟨areaIndex (0,1,8),true,(280667/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[0, 215, 207],⟨areaIndex (0,1,4),true,(466667/1000000)⟩⟩, .regular ⟨.polynomial 18,[12, 210, 11],⟨areaIndex (1,2,3),true,(335849/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[13, 3, 11],⟨areaIndex (1,2,4),true,(108431/250000)⟩⟩, .regular ⟨.polynomial 21,[203, 202, 6],⟨areaIndex (2,5,8),true,(369389/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (1,2,5),true,(335849/1000000)⟩⟩, .regular ⟨.polynomial 24,[18],⟨areaIndex (2,3,4),false,(74659/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(74659/250000)⟩, ⟨areaIndex (1,2,5),true,(335849/1000000)⟩, ⟨areaIndex (2,5,8),true,(369389/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(108431/250000)⟩, ⟨areaIndex (1,2,3),true,(335849/1000000)⟩, ⟨areaIndex (0,1,4),true,(466667/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(280667/1000000)⟩, ⟨areaIndex (1,4,7),true,(185583/1000000)⟩, ⟨areaIndex (1,3,8),true,(22443/100000)⟩,
   ⟨areaIndex (5,7,8),true,(183389/1000000)⟩, ⟨areaIndex (1,5,8),true,(274073/1000000)⟩, ⟨areaIndex (0,3,5),true,(28863/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[198, 213, 221, 6, 20, 3],⟨areaIndex (2,4,8),true,(148853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[199, 214, 222, 7, 13, 2, 194],⟨areaIndex (2,5,8),false,(289081/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[197, 18, 217, 19, 215, 1, 205],⟨areaIndex (4,7,8),true,(12693/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 12, 208, 209, 4, 26],⟨areaIndex (1,2,7),true,(111607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 13, 209, 210, 215, 26],⟨areaIndex (2,3,7),true,(32859/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[3, 14, 210, 211, 217, 209, 208],⟨areaIndex (3,4,7),true,(136793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[4, 15, 211, 212, 215, 19, 27],⟨areaIndex (3,7,9),true,(25607/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[5, 16, 212, 213, 200, 195],⟨areaIndex (4,5,7),false,(618953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[200, 208, 209, 211, 12, 11, 9],⟨areaIndex (1,2,8),true,(358967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 18, 6, 209, 221, 220, 4],⟨areaIndex (2,3,8),true,(52727/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 19, 7, 210, 212, 23, 3],⟨areaIndex (3,8,9),true,(5129/40000)⟩⟩, .regular ⟨.polynomial 25,[216, 8],⟨areaIndex (0,2,4),true,(350697/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(350697/500000)⟩, ⟨areaIndex (3,8,9),true,(5129/40000)⟩, ⟨areaIndex (2,3,8),true,(52727/250000)⟩,
   ⟨areaIndex (1,2,8),true,(358967/1000000)⟩, ⟨areaIndex (4,5,7),false,(618953/1000000)⟩, ⟨areaIndex (3,7,9),true,(25607/200000)⟩,
   ⟨areaIndex (3,4,7),true,(136793/1000000)⟩, ⟨areaIndex (2,3,7),true,(32859/250000)⟩, ⟨areaIndex (1,2,7),true,(111607/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(12693/125000)⟩, ⟨areaIndex (2,5,8),false,(289081/500000)⟩, ⟨areaIndex (2,4,8),true,(148853/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 26,[217, 9],⟨areaIndex (2,4,5),true,(350697/500000)⟩⟩, .regular ⟨.polynomial 27,[9, 228, 8],⟨areaIndex (1,2,3),true,(336043/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[15, 219, 5, 220, 12],⟨areaIndex (1,2,7),true,(27941/250000)⟩⟩, .regular ⟨.polynomial 6,[226, 220, 5, 221, 13],⟨areaIndex (2,3,7),true,(131447/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 221, 15, 222, 14],⟨areaIndex (2,4,7),true,(68383/500000)⟩⟩, .regular ⟨.polynomial 39,[3, 221, 233, 229, 185],⟨areaIndex (1,3,4),true,(245017/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[229, 220, 227, 222, 18],⟨areaIndex (3,5,9),true,(275687/1000000)⟩⟩, .regular ⟨.polynomial 33,[248, 6, 242, 20, 213],⟨areaIndex (0,2,5),true,(111743/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 221, 240, 231, 18],⟨areaIndex (0,3,5),true,(23099/200000)⟩⟩, .regular ⟨.polynomial 40,[22, 242, 23, 26, 12, 244, 217],⟨areaIndex (1,5,8),true,(274541/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[228, 30, 227, 238, 24, 237, 217],⟨areaIndex (5,7,8),true,(183581/1000000)⟩⟩, .regular ⟨.polynomial 41,[235, 1, 227, 14, 234, 236, 216],⟨areaIndex (1,3,8),true,(224819/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(224819/1000000)⟩, ⟨areaIndex (5,7,8),true,(183581/1000000)⟩, ⟨areaIndex (1,5,8),true,(274541/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(23099/200000)⟩, ⟨areaIndex (0,2,5),true,(111743/1000000)⟩, ⟨areaIndex (3,5,9),true,(275687/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(245017/1000000)⟩, ⟨areaIndex (2,4,7),true,(68383/500000)⟩, ⟨areaIndex (2,3,7),true,(131447/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(27941/250000)⟩, ⟨areaIndex (1,2,3),true,(336043/1000000)⟩, ⟨areaIndex (2,4,5),true,(350697/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 35,[6, 230, 18, 25, 239, 11, 192],⟨areaIndex (1,4,7),true,(92897/500000)⟩⟩, .regular ⟨.polynomial 14,[30, 226, 238, 4, 246, 241, 217],⟨areaIndex (0,1,8),true,(56143/200000)⟩⟩,
   .regular ⟨.polynomial 17,[0, 247, 239],⟨areaIndex (0,1,4),true,(93343/200000)⟩⟩, .regular ⟨.polynomial 18,[12, 242, 11],⟨areaIndex (1,2,3),true,(336211/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[13, 3, 11],⟨areaIndex (1,2,4),true,(108581/250000)⟩⟩, .regular ⟨.polynomial 21,[235, 234, 6],⟨areaIndex (2,5,8),true,(369581/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (1,2,5),true,(336211/1000000)⟩⟩, .regular ⟨.polynomial 24,[18],⟨areaIndex (2,3,4),false,(149303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[230, 245, 253, 6, 20, 3],⟨areaIndex (2,4,8),true,(29787/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[231, 246, 254, 7, 13, 2, 226],⟨areaIndex (2,5,8),false,(289051/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[229, 18, 249, 19, 247, 1, 237],⟨areaIndex (4,7,8),true,(25389/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 12, 240, 241, 4, 26],⟨areaIndex (1,2,7),true,(55917/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(55917/500000)⟩, ⟨areaIndex (4,7,8),true,(25389/250000)⟩, ⟨areaIndex (2,5,8),false,(289051/500000)⟩,
   ⟨areaIndex (2,4,8),true,(29787/200000)⟩, ⟨areaIndex (2,3,4),false,(149303/500000)⟩, ⟨areaIndex (1,2,5),true,(336211/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(369581/1000000)⟩, ⟨areaIndex (1,2,4),true,(108581/250000)⟩, ⟨areaIndex (1,2,3),true,(336211/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(93343/200000)⟩, ⟨areaIndex (0,1,8),true,(56143/200000)⟩, ⟨areaIndex (1,4,7),true,(92897/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 13, 241, 242, 247, 26],⟨areaIndex (2,3,7),true,(6573/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[3, 14, 242, 243, 249, 241, 240],⟨areaIndex (3,4,7),true,(136813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[4, 15, 243, 244, 247, 19, 27],⟨areaIndex (3,7,9),true,(25611/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[5, 16, 244, 245, 232, 227],⟨areaIndex (4,5,7),false,(618927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[232, 240, 241, 243, 12, 11, 9],⟨areaIndex (1,2,8),true,(179693/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 18, 6, 241, 253, 252, 4],⟨areaIndex (2,3,8),true,(42187/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 19, 7, 242, 244, 23, 3],⟨areaIndex (3,8,9),true,(128243/1000000)⟩⟩, .regular ⟨.polynomial 25,[248, 8],⟨areaIndex (0,2,4),true,(350703/500000)⟩⟩,
   .regular ⟨.polynomial 26,[249, 9],⟨areaIndex (2,4,5),true,(350703/500000)⟩⟩, .regular ⟨.polynomial 27,[9, 260, 8],⟨areaIndex (1,2,3),true,(168147/500000)⟩⟩,
   .regular ⟨.polynomial 29,[15, 251, 5, 252, 12],⟨areaIndex (1,2,7),true,(111901/1000000)⟩⟩, .regular ⟨.polynomial 6,[258, 252, 5, 253, 13],⟨areaIndex (2,3,7),true,(26293/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(26293/200000)⟩, ⟨areaIndex (1,2,7),true,(111901/1000000)⟩, ⟨areaIndex (1,2,3),true,(168147/500000)⟩,
   ⟨areaIndex (2,4,5),true,(350703/500000)⟩, ⟨areaIndex (0,2,4),true,(350703/500000)⟩, ⟨areaIndex (3,8,9),true,(128243/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(42187/200000)⟩, ⟨areaIndex (1,2,8),true,(179693/500000)⟩, ⟨areaIndex (4,5,7),false,(618927/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(25611/200000)⟩, ⟨areaIndex (3,4,7),true,(136813/1000000)⟩, ⟨areaIndex (2,3,7),true,(6573/50000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 30,[3, 253, 15, 254, 14],⟨areaIndex (2,4,7),true,(27359/200000)⟩⟩, .regular ⟨.polynomial 39,[3, 253, 265, 261, 217],⟨areaIndex (1,3,4),true,(49023/200000)⟩⟩,
   .regular ⟨.polynomial 32,[261, 252, 259, 254, 18],⟨areaIndex (3,5,9),true,(55143/200000)⟩⟩, .regular ⟨.polynomial 33,[280, 6, 274, 20, 245],⟨areaIndex (0,2,5),true,(13973/125000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 253, 272, 263, 18],⟨areaIndex (0,3,5),true,(57757/500000)⟩⟩, .regular ⟨.polynomial 40,[22, 274, 23, 26, 12, 276, 249],⟨areaIndex (1,5,8),true,(274749/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[260, 30, 259, 270, 24, 269, 249],⟨areaIndex (5,7,8),true,(18367/100000)⟩⟩, .regular ⟨.polynomial 41,[267, 1, 259, 14, 266, 268, 248],⟨areaIndex (1,3,8),true,(224987/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 262, 18, 25, 271, 11, 224],⟨areaIndex (1,4,7),true,(92943/500000)⟩⟩, .regular ⟨.polynomial 14,[30, 258, 270, 4, 278, 273, 249],⟨areaIndex (0,1,8),true,(280731/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[0, 279, 271],⟨areaIndex (0,1,4),true,(466731/1000000)⟩⟩, .regular ⟨.polynomial 18,[12, 274, 11],⟨areaIndex (1,2,3),true,(168183/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(168183/500000)⟩, ⟨areaIndex (0,1,4),true,(466731/1000000)⟩, ⟨areaIndex (0,1,8),true,(280731/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(92943/500000)⟩, ⟨areaIndex (1,3,8),true,(224987/1000000)⟩, ⟨areaIndex (5,7,8),true,(18367/100000)⟩,
   ⟨areaIndex (1,5,8),true,(274749/1000000)⟩, ⟨areaIndex (0,3,5),true,(57757/500000)⟩, ⟨areaIndex (0,2,5),true,(13973/125000)⟩,
   ⟨areaIndex (3,5,9),true,(55143/200000)⟩, ⟨areaIndex (1,3,4),true,(49023/200000)⟩, ⟨areaIndex (2,4,7),true,(27359/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 19,[13, 3, 11],⟨areaIndex (1,2,4),true,(217291/500000)⟩⟩, .regular ⟨.polynomial 21,[267, 266, 6],⟨areaIndex (2,5,8),true,(36967/100000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (1,2,5),true,(168183/500000)⟩⟩, .regular ⟨.polynomial 24,[18],⟨areaIndex (2,3,4),false,(149297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[262, 277, 285, 6, 20, 3],⟨areaIndex (2,4,8),true,(148971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[263, 278, 286, 7, 13, 2, 258],⟨areaIndex (2,5,8),false,(144519/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[261, 18, 281, 19, 279, 1, 269],⟨areaIndex (4,7,8),true,(50781/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 12, 272, 273, 4, 26],⟨areaIndex (1,2,7),true,(111931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 13, 273, 274, 279, 26],⟨areaIndex (2,3,7),true,(13147/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[3, 14, 274, 275, 281, 273, 272],⟨areaIndex (3,4,7),true,(136821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[4, 15, 275, 276, 279, 19, 27],⟨areaIndex (3,7,9),true,(2001/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[5, 16, 276, 277, 264, 259],⟨areaIndex (4,5,7),false,(154729/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(154729/250000)⟩, ⟨areaIndex (3,7,9),true,(2001/15625)⟩, ⟨areaIndex (3,4,7),true,(136821/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(13147/100000)⟩, ⟨areaIndex (1,2,7),true,(111931/1000000)⟩, ⟨areaIndex (4,7,8),true,(50781/500000)⟩,
   ⟨areaIndex (2,5,8),false,(144519/250000)⟩, ⟨areaIndex (2,4,8),true,(148971/1000000)⟩, ⟨areaIndex (2,3,4),false,(149297/500000)⟩,
   ⟨areaIndex (1,2,5),true,(168183/500000)⟩, ⟨areaIndex (2,5,8),true,(36967/100000)⟩, ⟨areaIndex (1,2,4),true,(217291/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[264, 272, 273, 275, 12, 11, 9],⟨areaIndex (1,2,8),true,(71913/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 18, 6, 273, 285, 284, 4],⟨areaIndex (2,3,8),true,(52737/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 19, 7, 274, 276, 23, 3],⟨areaIndex (3,8,9),true,(128251/1000000)⟩⟩, .regular ⟨.polynomial 25,[280, 8],⟨areaIndex (0,2,4),true,(175353/250000)⟩⟩,
   .regular ⟨.polynomial 26,[281, 9],⟨areaIndex (2,4,5),true,(175353/250000)⟩⟩, .regular ⟨.polynomial 27,[9, 292, 8],⟨areaIndex (1,2,3),true,(336401/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[15, 283, 5, 284, 12],⟨areaIndex (1,2,7),true,(2799/25000)⟩⟩, .regular ⟨.polynomial 6,[290, 284, 5, 285, 13],⟨areaIndex (2,3,7),true,(131473/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 285, 15, 286, 14],⟨areaIndex (2,4,7),true,(17101/125000)⟩⟩, .regular ⟨.polynomial 39,[3, 285, 297, 293, 249],⟨areaIndex (1,3,4),true,(61289/250000)⟩⟩,
   .regular ⟨.polynomial 32,[293, 284, 291, 286, 18],⟨areaIndex (3,5,9),true,(137863/500000)⟩⟩, .regular ⟨.polynomial 33,[312, 6, 306, 20, 277],⟨areaIndex (0,2,5),true,(111801/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(111801/1000000)⟩, ⟨areaIndex (3,5,9),true,(137863/500000)⟩, ⟨areaIndex (1,3,4),true,(61289/250000)⟩,
   ⟨areaIndex (2,4,7),true,(17101/125000)⟩, ⟨areaIndex (2,3,7),true,(131473/1000000)⟩, ⟨areaIndex (1,2,7),true,(2799/25000)⟩,
   ⟨areaIndex (1,2,3),true,(336401/1000000)⟩, ⟨areaIndex (2,4,5),true,(175353/250000)⟩, ⟨areaIndex (0,2,4),true,(175353/250000)⟩,
   ⟨areaIndex (3,8,9),true,(128251/1000000)⟩, ⟨areaIndex (2,3,8),true,(52737/250000)⟩, ⟨areaIndex (1,2,8),true,(71913/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 34,[0, 285, 304, 295, 18],⟨areaIndex (0,3,5),true,(57761/500000)⟩⟩, .regular ⟨.polynomial 40,[22, 306, 23, 26, 12, 308, 281],⟨areaIndex (1,5,8),true,(6871/25000)⟩⟩,
   .regular ⟨.polynomial 12,[292, 30, 291, 302, 24, 301, 281],⟨areaIndex (5,7,8),true,(183709/1000000)⟩⟩, .regular ⟨.polynomial 41,[299, 1, 291, 14, 298, 300, 280],⟨areaIndex (1,3,8),true,(225059/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 294, 18, 25, 303, 11, 256],⟨areaIndex (1,4,7),true,(92963/500000)⟩⟩, .regular ⟨.polynomial 14,[30, 290, 302, 4, 310, 305, 281],⟨areaIndex (0,1,8),true,(280737/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[0, 311, 303],⟨areaIndex (0,1,4),true,(466737/1000000)⟩⟩, .regular ⟨.polynomial 18,[12, 306, 11],⟨areaIndex (1,2,3),true,(336433/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[13, 3, 11],⟨areaIndex (1,2,4),true,(217347/500000)⟩⟩, .regular ⟨.polynomial 21,[299, 298, 6],⟨areaIndex (2,5,8),true,(369709/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (1,2,5),true,(336433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[293, 308, 316, 5, 19, 2],⟨areaIndex (2,4,8),true,(74493/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(74493/500000)⟩, ⟨areaIndex (1,2,5),true,(336433/1000000)⟩, ⟨areaIndex (2,5,8),true,(369709/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(217347/500000)⟩, ⟨areaIndex (1,2,3),true,(336433/1000000)⟩, ⟨areaIndex (0,1,4),true,(466737/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(280737/1000000)⟩, ⟨areaIndex (1,4,7),true,(92963/500000)⟩, ⟨areaIndex (1,3,8),true,(225059/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(183709/1000000)⟩, ⟨areaIndex (1,5,8),true,(6871/25000)⟩, ⟨areaIndex (0,3,5),true,(57761/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[294, 309, 317, 6, 12, 1, 289],⟨areaIndex (2,5,8),false,(115613/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[292, 17, 312, 18, 310, 1, 300],⟨areaIndex (4,7,8),true,(25391/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 11, 303, 304, 3, 25],⟨areaIndex (1,2,7),true,(111973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 12, 304, 305, 310, 25],⟨areaIndex (2,3,7),true,(5259/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 13, 305, 306, 23, 4],⟨areaIndex (2,4,7),true,(136813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[4, 14, 306, 307, 313, 305, 304],⟨areaIndex (3,4,7),true,(5473/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[5, 15, 307, 308, 270, 303],⟨areaIndex (3,5,7),false,(474047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 16, 308, 309, 312, 20, 28],⟨areaIndex (3,7,9),true,(32017/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[7, 17, 309, 310, 297, 292],⟨areaIndex (4,5,7),false,(19341/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[297, 305, 306, 308, 13, 12, 10],⟨areaIndex (1,2,8),true,(359643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 19, 8, 306, 318, 317, 6],⟨areaIndex (2,3,8),true,(210953/1000000)⟩⟩, .regular ⟨.polynomial 25,[312, 9],⟨areaIndex (0,2,4),true,(350707/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(350707/500000)⟩, ⟨areaIndex (2,3,8),true,(210953/1000000)⟩, ⟨areaIndex (1,2,8),true,(359643/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(19341/31250)⟩, ⟨areaIndex (3,7,9),true,(32017/250000)⟩, ⟨areaIndex (3,5,7),false,(474047/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(5473/40000)⟩, ⟨areaIndex (2,4,7),true,(136813/1000000)⟩, ⟨areaIndex (2,3,7),true,(5259/40000)⟩,
   ⟨areaIndex (1,2,7),true,(111973/1000000)⟩, ⟨areaIndex (4,7,8),true,(25391/250000)⟩, ⟨areaIndex (2,5,8),false,(115613/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 26,[313, 10],⟨areaIndex (2,4,5),true,(350707/500000)⟩⟩, .regular ⟨.polynomial 27,[10, 324, 9],⟨areaIndex (1,2,3),true,(5257/15625)⟩⟩,
   .regular ⟨.polynomial 29,[15, 315, 4, 316, 13],⟨areaIndex (1,2,7),true,(22397/200000)⟩⟩, .regular ⟨.polynomial 6,[322, 316, 4, 317, 14],⟨areaIndex (2,3,7),true,(32869/250000)⟩⟩,
   .regular ⟨.polynomial 39,[2, 316, 328, 324, 280],⟨areaIndex (1,3,4),true,(122587/500000)⟩⟩, .regular ⟨.polynomial 42,[329, 9, 328, 30, 10],⟨areaIndex (1,3,9),true,(217879/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[343, 5, 337, 19, 308],⟨areaIndex (0,2,5),true,(1747/15625)⟩⟩, .regular ⟨.polynomial 34,[0, 316, 335, 326, 18],⟨areaIndex (0,3,5),true,(4621/40000)⟩⟩,
   .regular ⟨.polynomial 40,[21, 337, 22, 25, 10, 339, 312],⟨areaIndex (1,5,8),true,(274879/1000000)⟩⟩, .regular ⟨.polynomial 12,[323, 29, 322, 333, 23, 332, 312],⟨areaIndex (5,7,8),true,(91863/500000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 324, 16, 23, 333, 9, 286],⟨areaIndex (1,4,7),true,(185943/1000000)⟩⟩, .regular ⟨.polynomial 14,[28, 320, 332, 3, 340, 335, 311],⟨areaIndex (0,1,8),true,(280739/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(280739/1000000)⟩, ⟨areaIndex (1,4,7),true,(185943/1000000)⟩, ⟨areaIndex (5,7,8),true,(91863/500000)⟩,
   ⟨areaIndex (1,5,8),true,(274879/1000000)⟩, ⟨areaIndex (0,3,5),true,(4621/40000)⟩, ⟨areaIndex (0,2,5),true,(1747/15625)⟩,
   ⟨areaIndex (1,3,9),true,(217879/1000000)⟩, ⟨areaIndex (1,3,4),true,(122587/500000)⟩, ⟨areaIndex (2,3,7),true,(32869/250000)⟩,
   ⟨areaIndex (1,2,7),true,(22397/200000)⟩, ⟨areaIndex (1,2,3),true,(5257/15625)⟩, ⟨areaIndex (2,4,5),true,(350707/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 17,[0, 341, 333],⟨areaIndex (0,1,4),true,(466739/1000000)⟩⟩, .regular ⟨.polynomial 18,[10, 336, 9],⟨areaIndex (1,2,3),true,(336461/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[11, 3, 21],⟨areaIndex (1,2,4),true,(434741/1000000)⟩⟩, .regular ⟨.polynomial 22,[1],⟨areaIndex (1,2,5),true,(336461/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[15],⟨areaIndex (2,3,4),false,(149293/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[323, 338, 346, 5, 17, 2],⟨areaIndex (2,4,8),true,(148993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[324, 339, 347, 6, 11, 2, 319],⟨areaIndex (2,5,8),false,(28903/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[322, 15, 342, 16, 340, 1, 330],⟨areaIndex (4,7,8),true,(20313/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 10, 333, 334, 4, 22],⟨areaIndex (1,2,7),true,(111991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 11, 334, 335, 20, 3],⟨areaIndex (2,4,7),true,(27363/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[322, 330, 331, 333, 5, 298],⟨areaIndex (2,3,8),false,(112729/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(112729/250000)⟩, ⟨areaIndex (2,4,7),true,(27363/200000)⟩, ⟨areaIndex (1,2,7),true,(111991/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(20313/200000)⟩, ⟨areaIndex (2,5,8),false,(28903/50000)⟩, ⟨areaIndex (2,4,8),true,(148993/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(149293/500000)⟩, ⟨areaIndex (1,2,5),true,(336461/1000000)⟩, ⟨areaIndex (1,2,4),true,(434741/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(336461/1000000)⟩, ⟨areaIndex (0,1,4),true,(466739/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(466739/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(111991/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(217879/1000000)⟩, ⟨areaIndex (1,5,8),true,(274879/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(149293/500000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,8),false,(112729/250000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(27363/200000)⟩, ⟨areaIndex (2,4,8),true,(148993/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(20313/200000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hsub : exported.all (state26.contains) = true := by decide +kernel
  intro e he
  exact hb27 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmmppStage0
