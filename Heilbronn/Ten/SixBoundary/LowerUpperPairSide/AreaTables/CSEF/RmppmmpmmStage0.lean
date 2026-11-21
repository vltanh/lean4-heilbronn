module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmppmmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmppmmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((62761/500000),(263277/500000)), ((16199/125000),(293723/1000000)), ((93/250),(870407/1000000)), ((85477/200000),(843117/1000000)), ((16199/125000),(293723/1000000)), ((221063/500000),(843117/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((359631/1000000),(1983/2500)), ((49569/250000),(638023/1000000)), ((60259/200000),(782323/1000000)), ((65447/125000),(866677/1000000)), ((685677/1000000),(1)), ((12553/100000),(282079/500000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(134781080141/200000000000)⟩, ⟨areaIndex (3,4,5),false,(562203770743/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(47797275779/62500000000)⟩,
   ⟨areaIndex (2,3,8),false,(120777148697/200000000000)⟩, ⟨areaIndex (2,3,4),false,(104047288217/125000000000)⟩, ⟨areaIndex (1,4,5),false,(293723/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(680979307561/1000000000000)⟩, ⟨areaIndex (1,3,4),false,(108801/125000)⟩, ⟨areaIndex (0,1,4),false,(293723/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(619535834049/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(195977/500000)⟩, ⟨areaIndex (1,4,5),true,(16199/125000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(706277/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(15272443623/62500000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(16199/125000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (134781080141/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (562203770743/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (47797275779/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (120777148697/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (104047288217/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (293723/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (680979307561/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (108801/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (293723/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (619535834049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (195977/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (16199/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (706277/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (15272443623/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (16199/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 3 2 4 7 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 3 7 0 1 4 5

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 7 8 1 2 3 4

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 9 0 1 4 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,7,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,3,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (3,4,8,9)

def clause16 : Clause := [(relation16.index facts false).getD []]

def terms17 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms18 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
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

def relation20 : Relation := .fan (2,4,9) 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .fan (2,8,9) 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨7,3,4,5,9⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 7 9 0 2 4 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 7 9 1 2 4 5

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,4,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (1,3,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (3,5,7,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (2,4,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 30, 19],⟨areaIndex (1,4,7),false,(62301/125000)⟩⟩, .regular ⟨.polynomial 1,[5, 26, 19],⟨areaIndex (2,4,8),false,(460379/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[41, 36, 39, 38, 10],⟨areaIndex (0,2,5),true,(1669/15625)⟩⟩, .regular ⟨.polynomial 3,[42, 34, 41, 36, 12],⟨areaIndex (1,2,4),true,(62737/500000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 28, 36, 30, 6],⟨areaIndex (1,2,3),true,(49827/500000)⟩⟩, .regular ⟨.polynomial 5,[0, 24, 35, 31, 12],⟨areaIndex (2,3,7),true,(53047/500000)⟩⟩,
   .regular ⟨.polynomial 6,[37, 18, 34, 24, 6],⟨areaIndex (1,4,8),true,(151557/1000000)⟩⟩, .regular ⟨.polynomial 7,[33, 19, 30, 25, 7],⟨areaIndex (2,4,8),true,(5371/40000)⟩⟩,
   .regular ⟨.polynomial 8,[33, 20, 29, 26, 6],⟨areaIndex (3,8,9),true,(1409/12500)⟩⟩, .regular ⟨.polynomial 9,[23, 4, 31, 40, 1, 39, 15],⟨areaIndex (2,4,7),true,(64201/500000)⟩⟩,
   .regular ⟨.polynomial 10,[39, 45, 44, 40, 47, 29, 18],⟨areaIndex (3,5,7),true,(4963/31250)⟩⟩, .regular ⟨.polynomial 11,[6, 25, 42, 33, 7, 27, 15],⟨areaIndex (1,7,8),true,(1626/15625)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(1626/15625)⟩, ⟨areaIndex (3,5,7),true,(4963/31250)⟩, ⟨areaIndex (2,4,7),true,(64201/500000)⟩,
   ⟨areaIndex (3,8,9),true,(1409/12500)⟩, ⟨areaIndex (2,4,8),true,(5371/40000)⟩, ⟨areaIndex (1,4,8),true,(151557/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(53047/500000)⟩, ⟨areaIndex (1,2,3),true,(49827/500000)⟩, ⟨areaIndex (1,2,4),true,(62737/500000)⟩,
   ⟨areaIndex (0,2,5),true,(1669/15625)⟩, ⟨areaIndex (2,4,8),false,(460379/1000000)⟩, ⟨areaIndex (1,4,7),false,(62301/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[50, 23, 46, 39, 49, 25, 17],⟨areaIndex (0,7,9),true,(24981/250000)⟩⟩, .regular ⟨.polynomial 13,[48, 0, 28],⟨areaIndex (0,3,9),true,(71481/250000)⟩⟩,
   .regular ⟨.polynomial 14,[21, 7, 32],⟨areaIndex (1,3,8),false,(625851/1000000)⟩⟩, .regular ⟨.polynomial 15,[9, 37, 31],⟨areaIndex (2,3,8),true,(146047/500000)⟩⟩,
   .regular ⟨.polynomial 16,[34, 7, 28],⟨areaIndex (3,4,9),true,(1867/6250)⟩⟩, .support 17 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [3, 26] ⟨areaIndex (1,3,9),true,(56383/500000)⟩,
   .regular ⟨.polynomial 18,[13],⟨areaIndex (1,2,5),true,(49827/500000)⟩⟩, .regular ⟨.polynomial 19,[45],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[5, 36, 8, 50, 52, 44, 41],⟨areaIndex (2,7,9),true,(120639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[25, 40, 11, 15, 1, 22],⟨areaIndex (4,5,7),false,(404671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[26, 40, 14, 6, 26],⟨areaIndex (2,4,8),false,(89457/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, true⟩,[27, 41, 15, 7, 47, 6],⟨areaIndex (3,8,9),true,(7201/62500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(7201/62500)⟩, ⟨areaIndex (2,4,8),false,(89457/200000)⟩, ⟨areaIndex (4,5,7),false,(404671/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(120639/1000000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (1,2,5),true,(49827/500000)⟩,
   ⟨areaIndex (1,3,9),true,(56383/500000)⟩, ⟨areaIndex (3,4,9),true,(1867/6250)⟩, ⟨areaIndex (2,3,8),true,(146047/500000)⟩,
   ⟨areaIndex (1,3,8),false,(625851/1000000)⟩, ⟨areaIndex (0,3,9),true,(71481/250000)⟩, ⟨areaIndex (0,7,9),true,(24981/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[27, 40, 46, 18, 20, 55, 17],⟨areaIndex (1,4,7),true,(219501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[28, 41, 47, 19, 51, 17],⟨areaIndex (2,4,7),true,(32617/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[26, 38, 2, 44, 33, 8],⟨areaIndex (1,3,8),false,(614611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,3, true⟩,[27, 39, 3, 45, 31, 51],⟨areaIndex (2,3,8),false,(294903/500000)⟩⟩,
   .regular ⟨.polynomial 0,[35, 58, 3],⟨areaIndex (3,4,7),false,(557907/1000000)⟩⟩, .regular ⟨.polynomial 20,[3, 8, 42],⟨areaIndex (2,4,9),true,(344107/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[52, 9, 40],⟨areaIndex (2,8,9),true,(306639/1000000)⟩⟩, .regular ⟨.polynomial 3,[70, 62, 69, 26, 40],⟨areaIndex (1,2,4),true,(63433/500000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 56, 64, 58, 34],⟨areaIndex (1,2,3),true,(99823/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 52, 63, 59, 40],⟨areaIndex (2,3,7),true,(26537/250000)⟩⟩,
   .regular ⟨.polynomial 22,[65, 48, 9, 52, 5],⟨areaIndex (1,4,8),true,(77161/500000)⟩⟩, .regular ⟨.polynomial 7,[61, 47, 5, 53, 35],⟨areaIndex (2,4,8),true,(7163/50000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(7163/50000)⟩, ⟨areaIndex (1,4,8),true,(77161/500000)⟩, ⟨areaIndex (2,3,7),true,(26537/250000)⟩,
   ⟨areaIndex (1,2,3),true,(99823/1000000)⟩, ⟨areaIndex (1,2,4),true,(63433/500000)⟩, ⟨areaIndex (2,8,9),true,(306639/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(344107/1000000)⟩, ⟨areaIndex (3,4,7),false,(557907/1000000)⟩, ⟨areaIndex (2,3,8),false,(294903/500000)⟩,
   ⟨areaIndex (1,3,8),false,(614611/1000000)⟩, ⟨areaIndex (2,4,7),true,(32617/250000)⟩, ⟨areaIndex (1,4,7),true,(219501/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 23,[55, 47, 25, 49, 14],⟨areaIndex (3,7,9),true,(100617/1000000)⟩⟩, .regular ⟨.polynomial 8,[21, 49, 6, 55, 14],⟨areaIndex (3,8,9),true,(124489/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[52, 5, 60, 69, 2, 68, 11],⟨areaIndex (2,4,7),true,(35913/250000)⟩⟩, .regular ⟨.polynomial 11,[6, 53, 70, 61, 7, 55, 43],⟨areaIndex (1,7,8),true,(52119/500000)⟩⟩,
   .regular ⟨.polynomial 24,[76, 51, 74, 19, 37, 53, 20],⟨areaIndex (0,7,9),true,(71697/500000)⟩⟩, .regular ⟨.polynomial 25,[9, 52, 70, 20, 22, 54, 21],⟨areaIndex (1,7,9),true,(23987/200000)⟩⟩,
   .regular ⟨.polynomial 13,[77, 1, 5],⟨areaIndex (0,3,9),true,(337011/1000000)⟩⟩, .support 17 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [0, 52] ⟨areaIndex (1,3,9),true,(66457/500000)⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[17, 60, 4, 74, 76, 68, 13],⟨areaIndex (2,7,9),true,(62663/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[49, 64, 6, 11, 25, 46],⟨areaIndex (4,5,7),false,(80927/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[18, 62, 68, 12, 14, 77, 11],⟨areaIndex (1,4,7),true,(3487/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[47, 59, 9, 65, 54, 3],⟨areaIndex (1,3,8),false,(611831/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(611831/1000000)⟩, ⟨areaIndex (1,4,7),true,(3487/15625)⟩, ⟨areaIndex (4,5,7),false,(80927/200000)⟩,
   ⟨areaIndex (2,7,9),true,(62663/500000)⟩, ⟨areaIndex (1,3,9),true,(66457/500000)⟩, ⟨areaIndex (0,3,9),true,(337011/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(23987/200000)⟩, ⟨areaIndex (0,7,9),true,(71697/500000)⟩, ⟨areaIndex (1,7,8),true,(52119/500000)⟩,
   ⟨areaIndex (2,4,7),true,(35913/250000)⟩, ⟨areaIndex (3,8,9),true,(124489/1000000)⟩, ⟨areaIndex (3,7,9),true,(100617/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[1, 6, 61],⟨areaIndex (1,4,9),true,(436103/1000000)⟩⟩, .regular ⟨.polynomial 20,[10, 4, 62],⟨areaIndex (2,4,9),true,(180989/500000)⟩⟩,
   .regular ⟨.polynomial 21,[72, 5, 60],⟨areaIndex (2,8,9),true,(155663/500000)⟩⟩, .regular ⟨.polynomial 3,[90, 82, 89, 18, 60],⟨areaIndex (1,2,4),true,(126901/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 76, 84, 78, 54],⟨areaIndex (1,2,3),true,(99827/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 72, 83, 79, 60],⟨areaIndex (2,3,7),true,(106149/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[85, 66, 5, 72, 54],⟨areaIndex (1,4,8),true,(3153/20000)⟩⟩, .regular ⟨.polynomial 7,[81, 67, 5, 73, 55],⟨areaIndex (2,4,8),true,(72863/500000)⟩⟩,
   .regular ⟨.polynomial 23,[75, 67, 45, 69, 10],⟨areaIndex (3,7,9),true,(50313/500000)⟩⟩, .regular ⟨.polynomial 9,[71, 4, 79, 88, 1, 87, 9],⟨areaIndex (2,4,7),true,(3617/25000)⟩⟩,
   .regular ⟨.polynomial 11,[5, 72, 89, 80, 6, 74, 62],⟨areaIndex (1,7,8),true,(52121/500000)⟩⟩, .regular ⟨.polynomial 27,[89, 0, 75],⟨areaIndex (1,3,8),true,(145121/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(145121/500000)⟩, ⟨areaIndex (1,7,8),true,(52121/500000)⟩, ⟨areaIndex (2,4,7),true,(3617/25000)⟩,
   ⟨areaIndex (3,7,9),true,(50313/500000)⟩, ⟨areaIndex (2,4,8),true,(72863/500000)⟩, ⟨areaIndex (1,4,8),true,(3153/20000)⟩,
   ⟨areaIndex (2,3,7),true,(106149/1000000)⟩, ⟨areaIndex (1,2,3),true,(99827/1000000)⟩, ⟨areaIndex (1,2,4),true,(126901/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(155663/500000)⟩, ⟨areaIndex (2,4,9),true,(180989/500000)⟩, ⟨areaIndex (1,4,9),true,(436103/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 15,[6, 82, 76],⟨areaIndex (2,3,8),true,(292149/1000000)⟩⟩, .regular ⟨.polynomial 28,[50, 4, 72],⟨areaIndex (3,5,9),true,(176221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,4, false⟩,[69, 80, 7, 2, 69],⟨areaIndex (1,4,8),false,(243583/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[15, 79, 4, 93, 95, 87, 12],⟨areaIndex (2,7,9),true,(63093/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[68, 82, 8, 3, 11, 71],⟨areaIndex (1,3,8),false,(304811/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[69, 83, 9, 4, 69],⟨areaIndex (2,4,8),false,(44723/100000)⟩⟩,
   .regular ⟨.polynomial 20,[8, 2, 79],⟨areaIndex (2,4,9),true,(181933/500000)⟩⟩, .regular ⟨.polynomial 21,[89, 3, 77],⟨areaIndex (2,8,9),true,(156093/500000)⟩⟩,
   .regular ⟨.polynomial 7,[94, 80, 1, 86, 68],⟨areaIndex (2,4,8),true,(145987/1000000)⟩⟩, .regular ⟨.polynomial 9,[83, 16, 91, 100, 0, 99, 4],⟨areaIndex (2,4,7),true,(36311/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[5, 86, 11, 100, 102, 94, 2],⟨areaIndex (2,7,9),true,(126437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[75, 89, 2, 10, 18, 78],⟨areaIndex (1,3,8),false,(609349/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(609349/1000000)⟩, ⟨areaIndex (2,7,9),true,(126437/1000000)⟩, ⟨areaIndex (2,4,7),true,(36311/250000)⟩,
   ⟨areaIndex (2,4,8),true,(145987/1000000)⟩, ⟨areaIndex (2,8,9),true,(156093/500000)⟩, ⟨areaIndex (2,4,9),true,(181933/500000)⟩,
   ⟨areaIndex (2,4,8),false,(44723/100000)⟩, ⟨areaIndex (1,3,8),false,(304811/500000)⟩, ⟨areaIndex (2,7,9),true,(63093/500000)⟩,
   ⟨areaIndex (1,4,8),false,(243583/500000)⟩, ⟨areaIndex (3,5,9),true,(176221/500000)⟩, ⟨areaIndex (2,3,8),true,(292149/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 20,[2, 1, 85],⟨areaIndex (2,4,9),true,(364681/1000000)⟩⟩, .regular ⟨.polynomial 21,[95, 2, 83],⟨areaIndex (2,8,9),true,(312437/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[100, 86, 1, 92, 74],⟨areaIndex (2,4,8),true,(146099/1000000)⟩⟩, .regular ⟨.polynomial 9,[89, 22, 97, 106, 0, 105, 3],⟨areaIndex (2,4,7),true,(145327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 92, 17, 106, 108, 100, 2],⟨areaIndex (2,7,9),true,(12649/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[81, 95, 2, 16, 24, 84],⟨areaIndex (1,3,8),false,(38077/62500)⟩⟩,
   .regular ⟨.polynomial 20,[2, 1, 91],⟨areaIndex (2,4,9),true,(364817/1000000)⟩⟩, .regular ⟨.polynomial 21,[101, 2, 89],⟨areaIndex (2,8,9),true,(31249/100000)⟩⟩,
   .regular ⟨.polynomial 7,[106, 92, 1, 98, 80],⟨areaIndex (2,4,8),true,(73059/500000)⟩⟩, .regular ⟨.polynomial 9,[95, 28, 103, 112, 0, 111, 3],⟨areaIndex (2,4,7),true,(145357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 98, 23, 112, 114, 106, 2],⟨areaIndex (2,7,9),true,(25301/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[87, 101, 2, 22, 30, 90],⟨areaIndex (1,3,8),false,(152303/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(152303/250000)⟩, ⟨areaIndex (2,7,9),true,(25301/200000)⟩, ⟨areaIndex (2,4,7),true,(145357/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(73059/500000)⟩, ⟨areaIndex (2,8,9),true,(31249/100000)⟩, ⟨areaIndex (2,4,9),true,(364817/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(38077/62500)⟩, ⟨areaIndex (2,7,9),true,(12649/100000)⟩, ⟨areaIndex (2,4,7),true,(145327/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(146099/1000000)⟩, ⟨areaIndex (2,8,9),true,(312437/1000000)⟩, ⟨areaIndex (2,4,9),true,(364681/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 20,[2, 1, 97],⟨areaIndex (2,4,9),true,(182431/500000)⟩⟩, .regular ⟨.polynomial 21,[107, 2, 95],⟨areaIndex (2,8,9),true,(62501/200000)⟩⟩,
   .regular ⟨.polynomial 7,[112, 98, 1, 104, 86],⟨areaIndex (2,4,8),true,(36531/250000)⟩⟩, .regular ⟨.polynomial 8,[26, 99, 1, 105, 21],⟨areaIndex (3,8,9),true,(25147/200000)⟩⟩,
   .regular ⟨.polynomial 9,[102, 35, 110, 119, 1, 118, 4],⟨areaIndex (2,4,7),true,(145363/1000000)⟩⟩, .regular ⟨.polynomial 29,[0, 6, 102],⟨areaIndex (2,4,9),true,(91217/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[6, 106, 31, 120, 122, 114, 4],⟨areaIndex (2,7,9),true,(31627/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[95, 109, 4, 30, 38, 98],⟨areaIndex (1,3,8),false,(304603/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,4, true⟩,[92, 104, 4, 110, 118, 2],⟨areaIndex (2,4,8),true,(1169/8000)⟩⟩, .regular ⟨.polynomial 21,[115, 2, 103],⟨areaIndex (2,8,9),true,(78127/250000)⟩⟩,
   .regular ⟨.polynomial 8,[33, 106, 0, 112, 28],⟨areaIndex (3,8,9),true,(15717/125000)⟩⟩, .regular ⟨.polynomial 9,[109, 42, 117, 126, 2, 125, 3],⟨areaIndex (2,4,7),true,(29073/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(29073/200000)⟩, ⟨areaIndex (3,8,9),true,(15717/125000)⟩, ⟨areaIndex (2,8,9),true,(78127/250000)⟩,
   ⟨areaIndex (2,4,8),true,(1169/8000)⟩, ⟨areaIndex (1,3,8),false,(304603/500000)⟩, ⟨areaIndex (2,7,9),true,(31627/250000)⟩,
   ⟨areaIndex (2,4,9),true,(91217/250000)⟩, ⟨areaIndex (2,4,7),true,(145363/1000000)⟩, ⟨areaIndex (3,8,9),true,(25147/200000)⟩,
   ⟨areaIndex (2,4,8),true,(36531/250000)⟩, ⟨areaIndex (2,8,9),true,(62501/200000)⟩, ⟨areaIndex (2,4,9),true,(182431/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 24,[132, 107, 130, 5, 93, 109, 76],⟨areaIndex (0,7,9),true,(72589/500000)⟩⟩, .regular ⟨.polynomial 13,[132, 0, 40],⟨areaIndex (0,3,9),true,(84701/250000)⟩⟩,
   .regular ⟨.polynomial 29,[2, 7, 111],⟨areaIndex (2,4,9),true,(364873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 115, 40, 129, 131, 123, 5],⟨areaIndex (2,7,9),true,(126509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,4, true⟩,[100, 112, 5, 118, 126, 1],⟨areaIndex (2,4,8),true,(73063/500000)⟩⟩, .regular ⟨.polynomial 21,[123, 1, 111],⟨areaIndex (2,8,9),true,(312509/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(312509/1000000)⟩, ⟨areaIndex (2,4,8),true,(73063/500000)⟩, ⟨areaIndex (2,7,9),true,(126509/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(364873/1000000)⟩, ⟨areaIndex (0,3,9),true,(84701/250000)⟩, ⟨areaIndex (0,7,9),true,(72589/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(84701/250000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(72589/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),false,(62301/125000)⟩, ⟨areaIndex (1,4,8),false,(243583/500000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(29073/200000)⟩, ⟨areaIndex (2,4,8),true,(73063/500000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(312509/1000000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(176221/500000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state8.contains) = true := by decide +kernel
  intro e he
  exact hb9 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmppmmpmmStage0
