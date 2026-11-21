module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmpmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((31281/250000),(427697/1000000)), ((72693/500000),(243207/1000000)), ((510187/1000000),(828269/1000000)), ((634209/1000000),(47059/62500)), ((72693/500000),(243207/1000000)), ((310801/500000),(47059/62500)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((15061/31250),(827129/1000000)), ((69103/500000),(125319/250000)), ((164629/500000),(131087/200000)), ((704161/1000000),(429223/500000)), ((770931/1000000),(1)), ((128111/1000000),(143733/250000))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(188282559349/500000000000)⟩, ⟨areaIndex (2,4,9),false,(174887192133/250000000000)⟩, ⟨areaIndex (2,3,8),false,(278353707787/500000000000)⟩,
   ⟨areaIndex (2,3,4),false,(47780482759/62500000000)⟩, ⟨areaIndex (1,4,5),false,(243207/1000000)⟩, ⟨areaIndex (1,3,5),false,(47059/62500)⟩,
   ⟨areaIndex (1,3,4),false,(427307/500000)⟩, ⟨areaIndex (0,2,9),false,(109929437243/200000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(14719517241/62500000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(628033927509/1000000000000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,4,5),true,(72693/500000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(311717440651/500000000000)⟩, ⟨areaIndex (1,3,4),true,(756793/1000000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(493200652871/1000000000000)⟩,
   ⟨areaIndex (0,2,8),true,(140935498797/500000000000)⟩, ⟨areaIndex (0,2,4),true,(354162706703/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(76970509779/200000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(72693/500000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (188282559349/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (174887192133/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (278353707787/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (47780482759/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (243207/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (47059/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (427307/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (109929437243/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (14719517241/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (628033927509/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (72693/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (311717440651/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (756793/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (493200652871/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (140935498797/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (354162706703/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (76970509779/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (72693/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,3,7,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 4 0 3 7 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 3 8 0 1 4 5

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .affine (1,2,3,4)

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (2,3,4,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def terms12 : SignedPoly := [((-1),[(2,3,4),(2,4,9)]), ((-53103/62500),[(2,3,4)]), ((53103/62500),[(3,4,9)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 4) (b := 2) (c := 9) (d := 3) (sg := true) (ps := [7, 8]) (i := 1) (by decide +kernel)
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms13 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation16 : Relation := .fan (2,3,4) 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (2,3,8) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (3,4,7) 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨2,1,3,7,8⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨3,0,4,7,9⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨3,1,4,7,9⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨3,4,5,7,8⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 1 5 0 2 3 4

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 2 7 1 3 5 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 3 8 0 2 4 5

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 3 8 1 2 4 5

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 4 8 1 3 5 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,2,3,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,3,4,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,3,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (1,2,3) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 4 8 0 3 5 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,3,4,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,2,3,7)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,2,3) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 1 7 2 3 4 5

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (0,2,7,9)

def clause46 : Clause := [(relation46.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   clause12_holds S hs,
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 22, 19],⟨areaIndex (3,4,7),false,(72311/125000)⟩⟩, .regular ⟨.polynomial 1,[1, 13, 10],⟨areaIndex (3,4,8),false,(95283/500000)⟩⟩,
   .regular ⟨.polynomial 2,[37, 19, 35, 24, 4],⟨areaIndex (0,2,7),true,(55689/500000)⟩⟩, .regular ⟨.polynomial 3,[27, 20, 25, 21, 5],⟨areaIndex (2,4,7),true,(131471/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[39, 17, 36, 25, 7],⟨areaIndex (0,3,9),true,(21363/200000)⟩⟩, .regular ⟨.polynomial 5,[33, 17, 32, 19, 5],⟨areaIndex (1,3,8),true,(340873/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[30, 18, 29, 20, 6],⟨areaIndex (2,3,8),true,(326501/1000000)⟩⟩, .regular ⟨.polynomial 7,[31, 15, 3, 21, 6],⟨areaIndex (2,4,8),true,(26541/200000)⟩⟩,
   .regular ⟨.polynomial 8,[19, 42, 38, 32, 3, 4, 9],⟨areaIndex (0,3,7),true,(7971/50000)⟩⟩, .regular ⟨.polynomial 9,[46, 21, 40, 3, 45, 23, 13],⟨areaIndex (0,3,8),true,(221503/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[39, 38, 13],⟨areaIndex (1,2,4),true,(54261/200000)⟩⟩, .regular ⟨.polynomial 11,[14, 3, 25],⟨areaIndex (2,3,8),false,(538783/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(538783/1000000)⟩, ⟨areaIndex (1,2,4),true,(54261/200000)⟩, ⟨areaIndex (0,3,8),true,(221503/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(7971/50000)⟩, ⟨areaIndex (2,4,8),true,(26541/200000)⟩, ⟨areaIndex (2,3,8),true,(326501/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(340873/1000000)⟩, ⟨areaIndex (0,3,9),true,(21363/200000)⟩, ⟨areaIndex (2,4,7),true,(131471/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(55689/500000)⟩, ⟨areaIndex (3,4,8),false,(95283/500000)⟩, ⟨areaIndex (3,4,7),false,(72311/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.support 12 ⟨areaIndex (2,3,4), areaIndex (2,4,9), areaIndex (3,4,9), (53103/62500)⟩ [36, 13] ⟨areaIndex (3,4,9),true,(61301/500000)⟩, .regular ⟨.polynomial 13,[42],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 14,[29],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 14,[38],⟨areaIndex (3,4,5),false,(371967/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[40],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[24, 33, 47, 14, 7, 10, 27],⟨areaIndex (3,7,8),true,(617/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[21, 32, 10, 11, 4, 45, 43],⟨areaIndex (1,5,8),true,(244623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[7, 1, 36, 41, 5, 46, 0],⟨areaIndex (1,5,7),true,(79963/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[8, 2, 37, 42, 44, 12],⟨areaIndex (2,4,7),true,(71349/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[9, 3, 38, 43, 24, 19],⟨areaIndex (3,4,7),false,(66683/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,5, true⟩,[10, 4, 39, 44, 7, 34],⟨areaIndex (3,5,7),false,(228021/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[7, 32, 35, 37, 52, 12, 9],⟨areaIndex (1,2,8),true,(17197/62500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(17197/62500)⟩, ⟨areaIndex (3,5,7),false,(228021/500000)⟩, ⟨areaIndex (3,4,7),false,(66683/125000)⟩,
   ⟨areaIndex (2,4,7),true,(71349/500000)⟩, ⟨areaIndex (1,5,7),true,(79963/250000)⟩, ⟨areaIndex (1,5,8),true,(244623/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(617/4000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(371967/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(61301/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,3, true⟩,[2, 32, 6, 38, 30, 50],⟨areaIndex (1,3,8),false,(135107/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[3, 33, 7, 39, 52, 50, 5],⟨areaIndex (1,5,8),true,(12957/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[4, 34, 8, 40, 50, 5],⟨areaIndex (2,4,8),true,(145863/1000000)⟩⟩, .regular ⟨.polynomial 0,[30, 49, 6],⟨areaIndex (3,4,7),false,(52879/100000)⟩⟩,
   .regular ⟨.polynomial 16,[31, 1, 42],⟨areaIndex (2,3,8),false,(841/1600)⟩⟩, .regular ⟨.polynomial 17,[51, 46, 11],⟨areaIndex (2,3,8),true,(1361/4000)⟩⟩,
   .regular ⟨.polynomial 18,[44, 12, 38],⟨areaIndex (3,4,7),true,(1361/4000)⟩⟩, .regular ⟨.polynomial 2,[66, 48, 64, 53, 2],⟨areaIndex (0,2,7),true,(29491/250000)⟩⟩,
   .regular ⟨.polynomial 19,[61, 52, 18, 56, 17],⟨areaIndex (1,2,4),true,(179843/500000)⟩⟩, .regular ⟨.polynomial 20,[62, 50, 9, 55, 4],⟨areaIndex (1,2,7),true,(98047/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[58, 51, 56, 7, 5],⟨areaIndex (2,4,7),true,(74299/500000)⟩⟩, .regular ⟨.polynomial 21,[67, 46, 26, 22, 7],⟨areaIndex (0,3,9),true,(61851/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(61851/500000)⟩, ⟨areaIndex (2,4,7),true,(74299/500000)⟩, ⟨areaIndex (1,2,7),true,(98047/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(179843/500000)⟩, ⟨areaIndex (0,2,7),true,(29491/250000)⟩, ⟨areaIndex (3,4,7),true,(1361/4000)⟩,
   ⟨areaIndex (2,3,8),true,(1361/4000)⟩, ⟨areaIndex (2,3,8),false,(841/1600)⟩, ⟨areaIndex (3,4,7),false,(52879/100000)⟩,
   ⟨areaIndex (2,4,8),true,(145863/1000000)⟩, ⟨areaIndex (1,5,8),true,(12957/50000)⟩, ⟨areaIndex (1,3,8),false,(135107/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 22,[63, 5, 62, 51, 42],⟨areaIndex (3,5,7),true,(278571/1000000)⟩⟩, .regular ⟨.polynomial 23,[65, 48, 63, 24, 9],⟨areaIndex (1,3,9),true,(77331/500000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 50, 52, 1, 22],⟨areaIndex (3,7,8),true,(77359/500000)⟩⟩, .regular ⟨.polynomial 25,[73, 54, 70, 63, 22],⟨areaIndex (0,3,4),true,(266917/500000)⟩⟩,
   .regular ⟨.polynomial 26,[46, 23, 65, 64, 55],⟨areaIndex (1,2,4),false,(287839/500000)⟩⟩, .regular ⟨.polynomial 26,[47, 24, 8, 56, 65],⟨areaIndex (1,4,5),false,(232219/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[66, 50, 7, 56, 14],⟨areaIndex (2,4,8),true,(14819/100000)⟩⟩, .regular ⟨.polynomial 27,[79, 63, 74, 29, 1],⟨areaIndex (0,2,5),true,(206053/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 59, 75, 67, 27],⟨areaIndex (0,3,5),true,(47343/125000)⟩⟩, .regular ⟨.polynomial 29,[80, 70, 69, 81, 5, 31, 50],⟨areaIndex (0,2,4),true,(4473/12500)⟩⟩,
   .regular ⟨.polynomial 8,[57, 0, 76, 70, 10, 11, 47],⟨areaIndex (0,3,7),true,(166111/1000000)⟩⟩, .regular ⟨.polynomial 30,[74, 64, 59, 13, 21, 69, 22],⟨areaIndex (2,5,7),true,(168751/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(168751/1000000)⟩, ⟨areaIndex (0,3,7),true,(166111/1000000)⟩, ⟨areaIndex (0,2,4),true,(4473/12500)⟩,
   ⟨areaIndex (0,3,5),true,(47343/125000)⟩, ⟨areaIndex (0,2,5),true,(206053/1000000)⟩, ⟨areaIndex (2,4,8),true,(14819/100000)⟩,
   ⟨areaIndex (1,4,5),false,(232219/1000000)⟩, ⟨areaIndex (1,2,4),false,(287839/500000)⟩, ⟨areaIndex (0,3,4),true,(266917/500000)⟩,
   ⟨areaIndex (3,7,8),true,(77359/500000)⟩, ⟨areaIndex (1,3,9),true,(77331/500000)⟩, ⟨areaIndex (3,5,7),true,(278571/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[2, 60, 79, 18, 4, 62, 31],⟨areaIndex (0,3,8),true,(68697/250000)⟩⟩, .regular ⟨.polynomial 32,[16, 61, 74, 19, 35, 63, 32],⟨areaIndex (1,3,8),true,(355769/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[77, 58, 30, 64, 76, 59, 27],⟨areaIndex (1,4,8),true,(3302/15625)⟩⟩, .regular ⟨.polynomial 34,[17, 77, 73],⟨areaIndex (1,2,3),true,(284047/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[55, 74, 17],⟨areaIndex (3,4,7),false,(52289/100000)⟩⟩, .regular ⟨.polynomial 11,[56, 10, 67],⟨areaIndex (2,3,8),false,(261649/500000)⟩⟩,
   .regular ⟨.polynomial 36,[76, 71, 15],⟨areaIndex (2,3,8),true,(170359/500000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (1,2,5),true,(284047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[63, 72, 86, 24, 7, 1, 66],⟨areaIndex (3,7,8),true,(20709/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[63, 71, 6, 7, 93, 12, 88],⟨areaIndex (0,5,8),true,(81829/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[43, 21, 10, 80, 6, 2],⟨areaIndex (1,2,7),true,(1289/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[5, 2, 76, 81, 15, 14, 1],⟨areaIndex (0,5,7),true,(26913/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(26913/125000)⟩, ⟨areaIndex (1,2,7),true,(1289/12500)⟩, ⟨areaIndex (0,5,8),true,(81829/500000)⟩,
   ⟨areaIndex (3,7,8),true,(20709/125000)⟩, ⟨areaIndex (1,2,5),true,(284047/1000000)⟩, ⟨areaIndex (2,3,8),true,(170359/500000)⟩,
   ⟨areaIndex (2,3,8),false,(261649/500000)⟩, ⟨areaIndex (3,4,7),false,(52289/100000)⟩, ⟨areaIndex (1,2,3),true,(284047/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(3302/15625)⟩, ⟨areaIndex (1,3,8),true,(355769/1000000)⟩, ⟨areaIndex (0,3,8),true,(68697/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[6, 3, 77, 82, 4, 87, 34],⟨areaIndex (1,5,7),true,(331767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[7, 4, 78, 83, 85, 18],⟨areaIndex (2,4,7),true,(149673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,5, true⟩,[8, 5, 79, 84, 47, 74],⟨areaIndex (3,5,7),false,(224101/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[47, 72, 75, 77, 98, 17, 19],⟨areaIndex (0,2,8),true,(144353/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[48, 73, 76, 78, 12, 31, 8],⟨areaIndex (1,2,8),true,(151479/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, true⟩,[12, 73, 8, 79, 71, 91],⟨areaIndex (1,3,8),false,(267037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[13, 74, 9, 80, 93, 91, 5],⟨areaIndex (1,5,8),true,(263559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[14, 75, 10, 81, 91, 5],⟨areaIndex (2,4,8),true,(150053/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 94, 90],⟨areaIndex (1,2,3),true,(1807/6250)⟩⟩, .regular ⟨.polynomial 0,[72, 91, 7],⟨areaIndex (3,4,7),false,(104363/200000)⟩⟩,
   .regular ⟨.polynomial 16,[73, 2, 84],⟨areaIndex (2,3,8),false,(104287/200000)⟩⟩, .regular ⟨.polynomial 17,[93, 88, 14],⟨areaIndex (2,3,8),true,(43959/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(43959/125000)⟩, ⟨areaIndex (2,3,8),false,(104287/200000)⟩, ⟨areaIndex (3,4,7),false,(104363/200000)⟩,
   ⟨areaIndex (1,2,3),true,(1807/6250)⟩, ⟨areaIndex (2,4,8),true,(150053/1000000)⟩, ⟨areaIndex (1,5,8),true,(263559/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(267037/500000)⟩, ⟨areaIndex (1,2,8),true,(151479/500000)⟩, ⟨areaIndex (0,2,8),true,(144353/500000)⟩,
   ⟨areaIndex (3,5,7),false,(224101/500000)⟩, ⟨areaIndex (2,4,7),true,(149673/1000000)⟩, ⟨areaIndex (1,5,7),true,(331767/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 18,[86, 15, 80],⟨areaIndex (3,4,7),true,(43959/125000)⟩⟩, .regular ⟨.polynomial 2,[108, 90, 9, 95, 2],⟨areaIndex (0,2,7),true,(120131/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 94, 18, 98, 59],⟨areaIndex (1,2,4),true,(7357/20000)⟩⟩, .regular ⟨.polynomial 20,[6, 92, 10, 97, 4],⟨areaIndex (1,2,7),true,(105599/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[100, 93, 98, 8, 5],⟨areaIndex (2,4,7),true,(7527/50000)⟩⟩, .regular ⟨.polynomial 21,[37, 88, 30, 64, 7],⟨areaIndex (0,3,9),true,(13417/100000)⟩⟩,
   .regular ⟨.polynomial 22,[105, 5, 104, 93, 84],⟨areaIndex (3,5,7),true,(286903/1000000)⟩⟩, .regular ⟨.polynomial 38,[106, 66, 41, 94, 85],⟨areaIndex (3,5,9),true,(17491/125000)⟩⟩,
   .regular ⟨.polynomial 39,[107, 91, 106, 0, 17],⟨areaIndex (1,3,9),true,(79197/500000)⟩⟩, .regular ⟨.polynomial 25,[35, 96, 112, 105, 64],⟨areaIndex (0,3,4),true,(537187/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 97, 107, 106, 88],⟨areaIndex (2,4,5),true,(29769/125000)⟩⟩, .regular ⟨.polynomial 7,[107, 91, 6, 97, 13],⟨areaIndex (2,4,8),true,(150517/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(150517/1000000)⟩, ⟨areaIndex (2,4,5),true,(29769/125000)⟩, ⟨areaIndex (0,3,4),true,(537187/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(79197/500000)⟩, ⟨areaIndex (3,5,9),true,(17491/125000)⟩, ⟨areaIndex (3,5,7),true,(286903/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(13417/100000)⟩, ⟨areaIndex (2,4,7),true,(7527/50000)⟩, ⟨areaIndex (1,2,7),true,(105599/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(7357/20000)⟩, ⟨areaIndex (0,2,7),true,(120131/1000000)⟩, ⟨areaIndex (3,4,7),true,(43959/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 40,[120, 107, 39, 28, 89],⟨areaIndex (0,2,5),true,(55113/250000)⟩⟩, .regular ⟨.polynomial 28,[0, 100, 116, 108, 68],⟨areaIndex (0,3,5),true,(391873/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[121, 111, 110, 122, 4, 30, 91],⟨areaIndex (0,2,4),true,(362683/1000000)⟩⟩, .regular ⟨.polynomial 8,[98, 0, 117, 111, 9, 10, 88],⟨areaIndex (0,3,7),true,(169351/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[115, 105, 100, 12, 21, 110, 22],⟨areaIndex (2,5,7),true,(172843/1000000)⟩⟩, .regular ⟨.polynomial 31,[2, 101, 120, 17, 4, 103, 72],⟨areaIndex (0,3,8),true,(71027/250000)⟩⟩,
   .regular ⟨.polynomial 32,[15, 102, 115, 18, 34, 104, 73],⟨areaIndex (1,3,8),true,(365211/1000000)⟩⟩, .regular ⟨.polynomial 41,[5, 99, 31, 105, 3, 100, 28],⟨areaIndex (0,4,8),true,(80563/500000)⟩⟩,
   .regular ⟨.polynomial 33,[119, 100, 31, 106, 118, 101, 29],⟨areaIndex (1,4,8),true,(217497/1000000)⟩⟩, .regular ⟨.polynomial 42,[3, 1, 107],⟨areaIndex (0,3,4),true,(269117/500000)⟩⟩,
   .regular ⟨.polynomial 34,[18, 120, 116],⟨areaIndex (1,2,3),true,(291599/1000000)⟩⟩, .regular ⟨.polynomial 13,[0],⟨areaIndex (1,2,5),true,(291599/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(291599/1000000)⟩, ⟨areaIndex (1,2,3),true,(291599/1000000)⟩, ⟨areaIndex (0,3,4),true,(269117/500000)⟩,
   ⟨areaIndex (1,4,8),true,(217497/1000000)⟩, ⟨areaIndex (0,4,8),true,(80563/500000)⟩, ⟨areaIndex (1,3,8),true,(365211/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(71027/250000)⟩, ⟨areaIndex (2,5,7),true,(172843/1000000)⟩, ⟨areaIndex (0,3,7),true,(169351/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(362683/1000000)⟩, ⟨areaIndex (0,3,5),true,(391873/1000000)⟩, ⟨areaIndex (0,2,5),true,(55113/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 15,[13],⟨areaIndex (2,3,4),false,(95231/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[104, 113, 127, 23, 7, 25, 107],⟨areaIndex (3,7,8),true,(84551/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[104, 112, 5, 7, 134, 12, 129],⟨areaIndex (0,5,8),true,(84531/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[2, 26, 22, 121, 2],⟨areaIndex (3,4,7),false,(129577/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[3, 114, 16, 28, 3],⟨areaIndex (2,3,8),false,(518331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[86, 22, 12, 123, 6, 5],⟨areaIndex (1,2,7),true,(26879/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[1, 4, 119, 124, 17, 16, 3],⟨areaIndex (0,5,7),true,(56451/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[2, 5, 120, 125, 7, 130, 36],⟨areaIndex (1,5,7),true,(84319/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[3, 6, 121, 126, 128, 20],⟨areaIndex (2,4,7),true,(37881/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,5, true⟩,[4, 7, 122, 127, 90, 117],⟨areaIndex (3,5,7),false,(111397/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[90, 115, 118, 120, 141, 19, 21],⟨areaIndex (0,2,8),true,(74279/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[91, 116, 119, 121, 12, 32, 11],⟨areaIndex (1,2,8),true,(310663/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(310663/1000000)⟩, ⟨areaIndex (0,2,8),true,(74279/250000)⟩, ⟨areaIndex (3,5,7),false,(111397/250000)⟩,
   ⟨areaIndex (2,4,7),true,(37881/250000)⟩, ⟨areaIndex (1,5,7),true,(84319/250000)⟩, ⟨areaIndex (0,5,7),true,(56451/250000)⟩,
   ⟨areaIndex (1,2,7),true,(26879/250000)⟩, ⟨areaIndex (2,3,8),false,(518331/1000000)⟩, ⟨areaIndex (3,4,7),false,(129577/250000)⟩,
   ⟨areaIndex (0,5,8),true,(84531/500000)⟩, ⟨areaIndex (3,7,8),true,(84551/500000)⟩, ⟨areaIndex (2,3,4),false,(95231/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[8, 116, 10, 122, 135, 133, 4],⟨areaIndex (1,5,8),true,(265593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[9, 117, 11, 123, 133, 4],⟨areaIndex (2,4,8),true,(4741/31250)⟩⟩,
   .regular ⟨.polynomial 37,[8, 136, 132],⟨areaIndex (1,2,3),true,(73379/250000)⟩⟩, .regular ⟨.polynomial 0,[14, 133, 6],⟨areaIndex (3,4,7),false,(129331/250000)⟩⟩,
   .regular ⟨.polynomial 16,[15, 2, 126],⟨areaIndex (2,3,8),false,(32321/62500)⟩⟩, .regular ⟨.polynomial 17,[135, 130, 15],⟨areaIndex (2,3,8),true,(177551/500000)⟩⟩,
   .regular ⟨.polynomial 18,[128, 16, 122],⟨areaIndex (3,4,7),true,(177551/500000)⟩⟩, .regular ⟨.polynomial 2,[150, 132, 8, 137, 2],⟨areaIndex (0,2,7),true,(61321/500000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 33, 20, 140, 101],⟨areaIndex (1,2,4),true,(377629/1000000)⟩⟩, .regular ⟨.polynomial 20,[6, 134, 9, 139, 4],⟨areaIndex (1,2,7),true,(108653/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[142, 135, 140, 8, 5],⟨areaIndex (2,4,7),true,(15209/100000)⟩⟩, .regular ⟨.polynomial 21,[25, 130, 31, 106, 7],⟨areaIndex (0,3,9),true,(136893/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(136893/1000000)⟩, ⟨areaIndex (2,4,7),true,(15209/100000)⟩, ⟨areaIndex (1,2,7),true,(108653/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(377629/1000000)⟩, ⟨areaIndex (0,2,7),true,(61321/500000)⟩, ⟨areaIndex (3,4,7),true,(177551/500000)⟩,
   ⟨areaIndex (2,3,8),true,(177551/500000)⟩, ⟨areaIndex (2,3,8),false,(32321/62500)⟩, ⟨areaIndex (3,4,7),false,(129331/250000)⟩,
   ⟨areaIndex (1,2,3),true,(73379/250000)⟩, ⟨areaIndex (2,4,8),true,(4741/31250)⟩, ⟨areaIndex (1,5,8),true,(265593/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 38,[147, 107, 39, 135, 126],⟨areaIndex (3,5,9),true,(141147/1000000)⟩⟩, .regular ⟨.polynomial 39,[148, 132, 147, 0, 15],⟨areaIndex (1,3,9),true,(79789/500000)⟩⟩,
   .regular ⟨.polynomial 25,[35, 137, 153, 146, 105],⟨areaIndex (0,3,4),true,(541603/1000000)⟩⟩, .regular ⟨.polynomial 26,[6, 138, 148, 147, 129],⟨areaIndex (2,4,5),true,(3771/15625)⟩⟩,
   .regular ⟨.polynomial 7,[148, 132, 5, 138, 12],⟨areaIndex (2,4,8),true,(76051/500000)⟩⟩, .regular ⟨.polynomial 40,[161, 148, 39, 29, 130],⟨areaIndex (0,2,5),true,(45867/200000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 141, 157, 149, 109],⟨areaIndex (0,3,5),true,(99993/250000)⟩⟩, .regular ⟨.polynomial 29,[162, 152, 151, 163, 4, 31, 132],⟨areaIndex (0,2,4),true,(369781/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[139, 0, 158, 152, 8, 9, 129],⟨areaIndex (0,3,7),true,(10699/62500)⟩⟩, .regular ⟨.polynomial 31,[1, 141, 160, 15, 3, 143, 112],⟨areaIndex (0,3,8),true,(290007/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 142, 155, 16, 34, 144, 113],⟨areaIndex (1,3,8),true,(93027/250000)⟩⟩, .regular ⟨.polynomial 41,[4, 139, 28, 145, 2, 140, 25],⟨areaIndex (0,4,8),true,(33267/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(33267/200000)⟩, ⟨areaIndex (1,3,8),true,(93027/250000)⟩, ⟨areaIndex (0,3,8),true,(290007/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(10699/62500)⟩, ⟨areaIndex (0,2,4),true,(369781/1000000)⟩, ⟨areaIndex (0,3,5),true,(99993/250000)⟩,
   ⟨areaIndex (0,2,5),true,(45867/200000)⟩, ⟨areaIndex (2,4,8),true,(76051/500000)⟩, ⟨areaIndex (2,4,5),true,(3771/15625)⟩,
   ⟨areaIndex (0,3,4),true,(541603/1000000)⟩, ⟨areaIndex (1,3,9),true,(79789/500000)⟩, ⟨areaIndex (3,5,9),true,(141147/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 33,[159, 140, 28, 146, 158, 141, 26],⟨areaIndex (1,4,8),true,(219923/1000000)⟩⟩, .regular ⟨.polynomial 43,[17, 4, 155],⟨areaIndex (0,2,3),true,(193413/500000)⟩⟩,
   .regular ⟨.polynomial 42,[4, 2, 148],⟨areaIndex (0,3,4),true,(274671/500000)⟩⟩, .regular ⟨.polynomial 34,[17, 161, 157],⟨areaIndex (1,2,3),true,(294653/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[0],⟨areaIndex (1,2,5),true,(294653/1000000)⟩⟩, .regular ⟨.polynomial 15,[13],⟨areaIndex (2,3,4),false,(11854/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[145, 154, 168, 22, 8, 24, 148],⟨areaIndex (3,7,8),true,(4267/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[145, 153, 6, 8, 175, 12, 170],⟨areaIndex (0,5,8),true,(85997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[2, 25, 21, 162, 2],⟨areaIndex (3,4,7),false,(256783/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[3, 155, 16, 27, 3],⟨areaIndex (2,3,8),false,(256777/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[0, 3, 159, 164, 8, 35],⟨areaIndex (0,2,7),true,(24771/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[1, 4, 160, 165, 17, 16, 3],⟨areaIndex (0,5,7),true,(14521/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(14521/62500)⟩, ⟨areaIndex (0,2,7),true,(24771/200000)⟩, ⟨areaIndex (2,3,8),false,(256777/500000)⟩,
   ⟨areaIndex (3,4,7),false,(256783/500000)⟩, ⟨areaIndex (0,5,8),true,(85997/500000)⟩, ⟨areaIndex (3,7,8),true,(4267/25000)⟩,
   ⟨areaIndex (2,3,4),false,(11854/15625)⟩, ⟨areaIndex (1,2,5),true,(294653/1000000)⟩, ⟨areaIndex (1,2,3),true,(294653/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(274671/500000)⟩, ⟨areaIndex (0,2,3),true,(193413/500000)⟩, ⟨areaIndex (1,4,8),true,(219923/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,2, false⟩,[2, 5, 161, 166, 8, 36],⟨areaIndex (1,2,7),true,(109617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[3, 6, 162, 167, 8, 172, 36],⟨areaIndex (1,5,7),true,(340053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[4, 7, 163, 168, 170, 21],⟨areaIndex (2,4,7),true,(153221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,5, true⟩,[5, 8, 164, 169, 132, 159],⟨areaIndex (3,5,7),false,(221513/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[132, 157, 160, 162, 14, 20, 22],⟨areaIndex (0,2,8),true,(12153/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[133, 158, 161, 163, 13, 32, 12],⟨areaIndex (1,2,8),true,(157699/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[9, 158, 11, 164, 23, 181, 6],⟨areaIndex (0,5,8),true,(8691/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[10, 159, 12, 165, 178, 176, 5],⟨areaIndex (1,5,8),true,(53441/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[11, 160, 13, 166, 176, 5],⟨areaIndex (2,4,8),true,(7671/50000)⟩⟩, .regular ⟨.polynomial 44,[10, 24, 175],⟨areaIndex (0,2,3),true,(388039/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 180, 176],⟨areaIndex (1,2,3),true,(295617/1000000)⟩⟩, .regular ⟨.polynomial 0,[17, 177, 8],⟨areaIndex (3,4,7),false,(102487/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(102487/200000)⟩, ⟨areaIndex (1,2,3),true,(295617/1000000)⟩, ⟨areaIndex (0,2,3),true,(388039/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(7671/50000)⟩, ⟨areaIndex (1,5,8),true,(53441/200000)⟩, ⟨areaIndex (0,5,8),true,(8691/50000)⟩,
   ⟨areaIndex (1,2,8),true,(157699/500000)⟩, ⟨areaIndex (0,2,8),true,(12153/40000)⟩, ⟨areaIndex (3,5,7),false,(221513/500000)⟩,
   ⟨areaIndex (2,4,7),true,(153221/1000000)⟩, ⟨areaIndex (1,5,7),true,(340053/1000000)⟩, ⟨areaIndex (1,2,7),true,(109617/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 16,[18, 3, 170],⟨areaIndex (2,3,8),false,(128059/250000)⟩⟩, .regular ⟨.polynomial 17,[179, 174, 18],⟨areaIndex (2,3,8),true,(8917/25000)⟩⟩,
   .regular ⟨.polynomial 18,[172, 19, 166],⟨areaIndex (3,4,7),true,(8917/25000)⟩⟩, .regular ⟨.polynomial 2,[5, 176, 10, 181, 2],⟨areaIndex (0,2,7),true,(31403/250000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 36, 23, 184, 145],⟨areaIndex (1,2,4),true,(95643/250000)⟩⟩, .regular ⟨.polynomial 20,[6, 178, 11, 183, 4],⟨areaIndex (1,2,7),true,(55467/500000)⟩⟩,
   .regular ⟨.polynomial 3,[186, 179, 184, 9, 5],⟨areaIndex (2,4,7),true,(76927/500000)⟩⟩, .regular ⟨.polynomial 21,[28, 174, 34, 150, 7],⟨areaIndex (0,3,9),true,(70327/500000)⟩⟩,
   .regular ⟨.polynomial 38,[191, 151, 42, 179, 170],⟨areaIndex (3,5,9),true,(141533/1000000)⟩⟩, .regular ⟨.polynomial 39,[192, 176, 191, 0, 17],⟨areaIndex (1,3,9),true,(80291/500000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 181, 191, 190, 172],⟨areaIndex (2,4,5),true,(121479/500000)⟩⟩, .regular ⟨.polynomial 7,[191, 175, 4, 181, 11],⟨areaIndex (2,4,8),true,(153873/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(153873/1000000)⟩, ⟨areaIndex (2,4,5),true,(121479/500000)⟩, ⟨areaIndex (1,3,9),true,(80291/500000)⟩,
   ⟨areaIndex (3,5,9),true,(141533/1000000)⟩, ⟨areaIndex (0,3,9),true,(70327/500000)⟩, ⟨areaIndex (2,4,7),true,(76927/500000)⟩,
   ⟨areaIndex (1,2,7),true,(55467/500000)⟩, ⟨areaIndex (1,2,4),true,(95643/250000)⟩, ⟨areaIndex (0,2,7),true,(31403/250000)⟩,
   ⟨areaIndex (3,4,7),true,(8917/25000)⟩, ⟨areaIndex (2,3,8),true,(8917/25000)⟩, ⟨areaIndex (2,3,8),false,(128059/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 40,[204, 191, 41, 31, 173],⟨areaIndex (0,2,5),true,(117047/500000)⟩⟩, .regular ⟨.polynomial 28,[0, 184, 200, 192, 152],⟨areaIndex (0,3,5),true,(404311/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[16, 195, 194, 206, 35, 33, 175],⟨areaIndex (0,2,4),true,(187811/500000)⟩⟩, .regular ⟨.polynomial 8,[182, 0, 201, 195, 7, 8, 172],⟨areaIndex (0,3,7),true,(173133/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 184, 203, 14, 3, 186, 155],⟨areaIndex (0,3,8),true,(73427/250000)⟩⟩, .regular ⟨.polynomial 41,[3, 181, 29, 187, 1, 182, 25],⟨areaIndex (0,4,8),true,(42497/250000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 2, 196],⟨areaIndex (0,2,3),true,(78349/200000)⟩⟩, .regular ⟨.polynomial 42,[2, 1, 189],⟨areaIndex (0,3,4),true,(69587/125000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 202, 198],⟨areaIndex (1,2,3),true,(148467/500000)⟩⟩, .regular ⟨.polynomial 13,[0],⟨areaIndex (1,2,5),true,(148467/500000)⟩⟩,
   .regular ⟨.polynomial 15,[11],⟨areaIndex (2,3,4),false,(378521/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[186, 195, 209, 19, 6, 21, 189],⟨areaIndex (3,7,8),true,(85787/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(85787/500000)⟩, ⟨areaIndex (2,3,4),false,(378521/500000)⟩, ⟨areaIndex (1,2,5),true,(148467/500000)⟩,
   ⟨areaIndex (1,2,3),true,(148467/500000)⟩, ⟨areaIndex (0,3,4),true,(69587/125000)⟩, ⟨areaIndex (0,2,3),true,(78349/200000)⟩,
   ⟨areaIndex (0,4,8),true,(42497/250000)⟩, ⟨areaIndex (0,3,8),true,(73427/250000)⟩, ⟨areaIndex (0,3,7),true,(173133/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(187811/500000)⟩, ⟨areaIndex (0,3,5),true,(404311/1000000)⟩, ⟨areaIndex (0,2,5),true,(117047/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[1, 21, 17, 202, 1],⟨areaIndex (3,4,7),false,(127547/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[2, 195, 13, 23, 2],⟨areaIndex (2,3,8),false,(510169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[0, 2, 199, 204, 7, 33],⟨areaIndex (0,2,7),true,(126797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[1, 3, 200, 205, 14, 13, 32],⟨areaIndex (0,5,7),true,(236107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,2, false⟩,[2, 4, 201, 206, 7, 34],⟨areaIndex (1,2,7),true,(111623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[3, 5, 202, 207, 7, 212, 33],⟨areaIndex (1,5,7),true,(342141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[4, 6, 203, 208, 210, 18],⟨areaIndex (2,4,7),true,(483/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,5, true⟩,[5, 7, 204, 209, 172, 199],⟨areaIndex (3,5,7),false,(441181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[172, 197, 200, 202, 13, 17, 19],⟨areaIndex (0,2,8),true,(61779/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[173, 198, 201, 203, 12, 28, 11],⟨areaIndex (1,2,8),true,(63669/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[9, 198, 10, 204, 20, 221, 6],⟨areaIndex (0,5,8),true,(175833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[10, 199, 11, 205, 218, 216, 5],⟨areaIndex (1,5,8),true,(268393/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(268393/1000000)⟩, ⟨areaIndex (0,5,8),true,(175833/1000000)⟩, ⟨areaIndex (1,2,8),true,(63669/200000)⟩,
   ⟨areaIndex (0,2,8),true,(61779/200000)⟩, ⟨areaIndex (3,5,7),false,(441181/1000000)⟩, ⟨areaIndex (2,4,7),true,(483/3125)⟩,
   ⟨areaIndex (1,5,7),true,(342141/1000000)⟩, ⟨areaIndex (1,2,7),true,(111623/1000000)⟩, ⟨areaIndex (0,5,7),true,(236107/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(126797/1000000)⟩, ⟨areaIndex (2,3,8),false,(510169/1000000)⟩, ⟨areaIndex (3,4,7),false,(127547/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[11, 200, 12, 206, 216, 5],⟨areaIndex (2,4,8),true,(3867/25000)⟩⟩, .regular ⟨.polynomial 44,[10, 21, 215],⟨areaIndex (0,2,3),true,(39293/100000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 220, 216],⟨areaIndex (1,2,3),true,(297623/1000000)⟩⟩, .regular ⟨.polynomial 0,[16, 217, 8],⟨areaIndex (3,4,7),false,(254741/500000)⟩⟩,
   .regular ⟨.polynomial 16,[17, 3, 210],⟨areaIndex (2,3,8),false,(254681/500000)⟩⟩, .regular ⟨.polynomial 17,[219, 214, 17],⟨areaIndex (2,3,8),true,(178787/500000)⟩⟩,
   .regular ⟨.polynomial 18,[212, 18, 206],⟨areaIndex (3,4,7),true,(178787/500000)⟩⟩, .regular ⟨.polynomial 2,[5, 216, 10, 221, 2],⟨areaIndex (0,2,7),true,(6407/50000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 33, 22, 224, 185],⟨areaIndex (1,2,4),true,(77221/200000)⟩⟩, .regular ⟨.polynomial 20,[6, 218, 11, 223, 4],⟨areaIndex (1,2,7),true,(7029/62500)⟩⟩,
   .regular ⟨.polynomial 3,[226, 219, 224, 9, 5],⟨areaIndex (2,4,7),true,(154953/1000000)⟩⟩, .regular ⟨.polynomial 21,[27, 214, 31, 190, 7],⟨areaIndex (0,3,9),true,(143281/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(143281/1000000)⟩, ⟨areaIndex (2,4,7),true,(154953/1000000)⟩, ⟨areaIndex (1,2,7),true,(7029/62500)⟩,
   ⟨areaIndex (1,2,4),true,(77221/200000)⟩, ⟨areaIndex (0,2,7),true,(6407/50000)⟩, ⟨areaIndex (3,4,7),true,(178787/500000)⟩,
   ⟨areaIndex (2,3,8),true,(178787/500000)⟩, ⟨areaIndex (2,3,8),false,(254681/500000)⟩, ⟨areaIndex (3,4,7),false,(254741/500000)⟩,
   ⟨areaIndex (1,2,3),true,(297623/1000000)⟩, ⟨areaIndex (0,2,3),true,(39293/100000)⟩, ⟨areaIndex (2,4,8),true,(3867/25000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 38,[231, 191, 38, 219, 210],⟨areaIndex (3,5,9),true,(141861/1000000)⟩⟩, .regular ⟨.polynomial 39,[232, 216, 231, 0, 17],⟨areaIndex (1,3,9),true,(80661/500000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 221, 231, 230, 212],⟨areaIndex (2,4,5),true,(244111/1000000)⟩⟩, .regular ⟨.polynomial 7,[231, 215, 4, 221, 11],⟨areaIndex (2,4,8),true,(77483/500000)⟩⟩,
   .regular ⟨.polynomial 40,[244, 231, 38, 30, 213],⟨areaIndex (0,2,5),true,(237017/1000000)⟩⟩, .regular ⟨.polynomial 28,[0, 224, 240, 232, 192],⟨areaIndex (0,3,5),true,(6359/15625)⟩⟩,
   .regular ⟨.polynomial 29,[16, 235, 234, 246, 34, 32, 215],⟨areaIndex (0,2,4),true,(381131/1000000)⟩⟩, .regular ⟨.polynomial 8,[222, 0, 241, 235, 7, 8, 212],⟨areaIndex (0,3,7),true,(43667/250000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 224, 243, 14, 3, 226, 195],⟨areaIndex (0,3,8),true,(148271/500000)⟩⟩, .regular ⟨.polynomial 41,[3, 221, 29, 227, 1, 222, 25],⟨areaIndex (0,4,8),true,(8619/50000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 2, 236],⟨areaIndex (0,2,3),true,(12369/31250)⟩⟩, .regular ⟨.polynomial 42,[2, 1, 229],⟨areaIndex (0,3,4),true,(280961/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(280961/500000)⟩, ⟨areaIndex (0,2,3),true,(12369/31250)⟩, ⟨areaIndex (0,4,8),true,(8619/50000)⟩,
   ⟨areaIndex (0,3,8),true,(148271/500000)⟩, ⟨areaIndex (0,3,7),true,(43667/250000)⟩, ⟨areaIndex (0,2,4),true,(381131/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(6359/15625)⟩, ⟨areaIndex (0,2,5),true,(237017/1000000)⟩, ⟨areaIndex (2,4,8),true,(77483/500000)⟩,
   ⟨areaIndex (2,4,5),true,(244111/1000000)⟩, ⟨areaIndex (1,3,9),true,(80661/500000)⟩, ⟨areaIndex (3,5,9),true,(141861/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 34,[14, 242, 238],⟨areaIndex (1,2,3),true,(9327/31250)⟩⟩, .regular ⟨.polynomial 13,[0],⟨areaIndex (1,2,5),true,(9327/31250)⟩⟩,
   .regular ⟨.polynomial 15,[11],⟨areaIndex (2,3,4),false,(755889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[226, 235, 249, 19, 6, 21, 229],⟨areaIndex (3,7,8),true,(43051/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[1, 21, 17, 242, 1],⟨areaIndex (3,4,7),false,(15873/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[2, 235, 13, 23, 2],⟨areaIndex (2,3,8),false,(507923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[0, 2, 239, 244, 7, 33],⟨areaIndex (0,2,7),true,(12903/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[1, 3, 240, 245, 14, 13, 32],⟨areaIndex (0,5,7),true,(119449/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,2, false⟩,[2, 4, 241, 246, 7, 34],⟨areaIndex (1,2,7),true,(14117/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[3, 5, 242, 247, 7, 252, 33],⟨areaIndex (1,5,7),true,(68719/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[4, 6, 243, 248, 250, 18],⟨areaIndex (2,4,7),true,(38861/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,5, true⟩,[5, 7, 244, 249, 212, 239],⟨areaIndex (3,5,7),false,(54993/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(54993/125000)⟩, ⟨areaIndex (2,4,7),true,(38861/250000)⟩, ⟨areaIndex (1,5,7),true,(68719/200000)⟩,
   ⟨areaIndex (1,2,7),true,(14117/125000)⟩, ⟨areaIndex (0,5,7),true,(119449/500000)⟩, ⟨areaIndex (0,2,7),true,(12903/100000)⟩,
   ⟨areaIndex (2,3,8),false,(507923/1000000)⟩, ⟨areaIndex (3,4,7),false,(15873/31250)⟩, ⟨areaIndex (3,7,8),true,(43051/250000)⟩,
   ⟨areaIndex (2,3,4),false,(755889/1000000)⟩, ⟨areaIndex (1,2,5),true,(9327/31250)⟩, ⟨areaIndex (1,2,3),true,(9327/31250)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[212, 237, 240, 242, 13, 17, 19],⟨areaIndex (0,2,8),true,(312749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[213, 238, 241, 243, 12, 28, 11],⟨areaIndex (1,2,8),true,(40047/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[9, 238, 10, 244, 20, 261, 6],⟨areaIndex (0,5,8),true,(443/2500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[10, 239, 11, 245, 258, 256, 5],⟨areaIndex (1,5,8),true,(67301/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[11, 240, 12, 246, 256, 5],⟨areaIndex (2,4,8),true,(19441/125000)⟩⟩, .regular ⟨.polynomial 44,[10, 21, 255],⟨areaIndex (0,2,3),true,(198349/500000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 260, 256],⟨areaIndex (1,2,3),true,(37367/125000)⟩⟩, .regular ⟨.polynomial 0,[16, 257, 8],⟨areaIndex (3,4,7),false,(101489/200000)⟩⟩,
   .regular ⟨.polynomial 16,[17, 3, 250],⟨areaIndex (2,3,8),false,(507361/1000000)⟩⟩, .regular ⟨.polynomial 17,[259, 254, 17],⟨areaIndex (2,3,8),true,(89551/250000)⟩⟩,
   .regular ⟨.polynomial 18,[252, 18, 246],⟨areaIndex (3,4,7),true,(89551/250000)⟩⟩, .regular ⟨.polynomial 2,[5, 256, 10, 261, 2],⟨areaIndex (0,2,7),true,(65021/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(65021/500000)⟩, ⟨areaIndex (3,4,7),true,(89551/250000)⟩, ⟨areaIndex (2,3,8),true,(89551/250000)⟩,
   ⟨areaIndex (2,3,8),false,(507361/1000000)⟩, ⟨areaIndex (3,4,7),false,(101489/200000)⟩, ⟨areaIndex (1,2,3),true,(37367/125000)⟩,
   ⟨areaIndex (0,2,3),true,(198349/500000)⟩, ⟨areaIndex (2,4,8),true,(19441/125000)⟩, ⟨areaIndex (1,5,8),true,(67301/250000)⟩,
   ⟨areaIndex (0,5,8),true,(443/2500)⟩, ⟨areaIndex (1,2,8),true,(40047/125000)⟩, ⟨areaIndex (0,2,8),true,(312749/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 19,[5, 33, 22, 264, 225],⟨areaIndex (1,2,4),true,(194249/500000)⟩⟩, .regular ⟨.polynomial 20,[6, 258, 11, 263, 4],⟨areaIndex (1,2,7),true,(1419/12500)⟩⟩,
   .regular ⟨.polynomial 3,[266, 259, 264, 9, 5],⟨areaIndex (2,4,7),true,(155719/1000000)⟩⟩, .regular ⟨.polynomial 21,[27, 254, 31, 230, 7],⟨areaIndex (0,3,9),true,(4537/31250)⟩⟩,
   .regular ⟨.polynomial 38,[271, 231, 38, 259, 250],⟨areaIndex (3,5,9),true,(71051/500000)⟩⟩, .regular ⟨.polynomial 39,[272, 256, 271, 0, 17],⟨areaIndex (1,3,9),true,(161827/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 261, 271, 270, 252],⟨areaIndex (2,4,5),true,(61223/250000)⟩⟩, .regular ⟨.polynomial 7,[271, 255, 4, 261, 11],⟨areaIndex (2,4,8),true,(9733/62500)⟩⟩,
   .regular ⟨.polynomial 40,[284, 271, 38, 30, 253],⟨areaIndex (0,2,5),true,(47779/200000)⟩⟩, .regular ⟨.polynomial 28,[0, 264, 280, 272, 232],⟨areaIndex (0,3,5),true,(408689/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[16, 275, 274, 286, 34, 32, 255],⟨areaIndex (0,2,4),true,(385061/1000000)⟩⟩, .regular ⟨.polynomial 8,[262, 0, 281, 275, 7, 8, 252],⟨areaIndex (0,3,7),true,(175771/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(175771/1000000)⟩, ⟨areaIndex (0,2,4),true,(385061/1000000)⟩, ⟨areaIndex (0,3,5),true,(408689/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(47779/200000)⟩, ⟨areaIndex (2,4,8),true,(9733/62500)⟩, ⟨areaIndex (2,4,5),true,(61223/250000)⟩,
   ⟨areaIndex (1,3,9),true,(161827/1000000)⟩, ⟨areaIndex (3,5,9),true,(71051/500000)⟩, ⟨areaIndex (0,3,9),true,(4537/31250)⟩,
   ⟨areaIndex (2,4,7),true,(155719/1000000)⟩, ⟨areaIndex (1,2,7),true,(1419/12500)⟩, ⟨areaIndex (1,2,4),true,(194249/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 31,[1, 264, 283, 14, 3, 266, 235],⟨areaIndex (0,3,8),true,(298499/1000000)⟩⟩, .regular ⟨.polynomial 41,[3, 261, 29, 267, 1, 262, 25],⟨areaIndex (0,4,8),true,(3481/20000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 2, 276],⟨areaIndex (0,2,3),true,(398813/1000000)⟩⟩, .regular ⟨.polynomial 42,[2, 1, 269],⟨areaIndex (0,3,4),true,(565549/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 282, 278],⟨areaIndex (1,2,3),true,(936/3125)⟩⟩, .regular ⟨.polynomial 13,[0],⟨areaIndex (1,2,5),true,(936/3125)⟩⟩,
   .regular ⟨.polynomial 15,[11],⟨areaIndex (2,3,4),false,(188777/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[266, 275, 289, 19, 6, 21, 269],⟨areaIndex (3,7,8),true,(86321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[1, 21, 17, 282, 1],⟨areaIndex (3,4,7),false,(506389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[2, 275, 13, 23, 2],⟨areaIndex (2,3,8),false,(25319/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[0, 2, 279, 284, 7, 33],⟨areaIndex (0,2,7),true,(130683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[1, 3, 280, 285, 14, 13, 32],⟨areaIndex (0,5,7),true,(60187/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(60187/250000)⟩, ⟨areaIndex (0,2,7),true,(130683/1000000)⟩, ⟨areaIndex (2,3,8),false,(25319/50000)⟩,
   ⟨areaIndex (3,4,7),false,(506389/1000000)⟩, ⟨areaIndex (3,7,8),true,(86321/500000)⟩, ⟨areaIndex (2,3,4),false,(188777/250000)⟩,
   ⟨areaIndex (1,2,5),true,(936/3125)⟩, ⟨areaIndex (1,2,3),true,(936/3125)⟩, ⟨areaIndex (0,3,4),true,(565549/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(398813/1000000)⟩, ⟨areaIndex (0,4,8),true,(3481/20000)⟩, ⟨areaIndex (0,3,8),true,(298499/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,2, false⟩,[2, 4, 281, 286, 7, 34],⟨areaIndex (1,2,7),true,(113847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[3, 5, 282, 287, 7, 292, 33],⟨areaIndex (1,5,7),true,(86149/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[4, 6, 283, 288, 290, 18],⟨areaIndex (2,4,7),true,(78029/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,5, true⟩,[5, 7, 284, 289, 252, 279],⟨areaIndex (3,5,7),false,(27443/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[252, 277, 280, 282, 13, 17, 19],⟨areaIndex (0,2,8),true,(157711/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[253, 278, 281, 283, 12, 28, 11],⟨areaIndex (1,2,8),true,(160883/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[9, 278, 10, 284, 20, 301, 6],⟨areaIndex (0,5,8),true,(178111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[10, 279, 11, 285, 298, 296, 5],⟨areaIndex (1,5,8),true,(134883/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[11, 280, 12, 286, 296, 5],⟨areaIndex (2,4,8),true,(31223/200000)⟩⟩, .regular ⟨.polynomial 44,[10, 21, 295],⟨areaIndex (0,2,3),true,(199727/500000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 300, 296],⟨areaIndex (1,2,3),true,(299847/1000000)⟩⟩, .regular ⟨.polynomial 0,[16, 297, 8],⟨areaIndex (3,4,7),false,(10121/20000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(10121/20000)⟩, ⟨areaIndex (1,2,3),true,(299847/1000000)⟩, ⟨areaIndex (0,2,3),true,(199727/500000)⟩,
   ⟨areaIndex (2,4,8),true,(31223/200000)⟩, ⟨areaIndex (1,5,8),true,(134883/500000)⟩, ⟨areaIndex (0,5,8),true,(178111/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(160883/500000)⟩, ⟨areaIndex (0,2,8),true,(157711/500000)⟩, ⟨areaIndex (3,5,7),false,(27443/62500)⟩,
   ⟨areaIndex (2,4,7),true,(78029/500000)⟩, ⟨areaIndex (1,5,7),true,(86149/250000)⟩, ⟨areaIndex (1,2,7),true,(113847/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 16,[17, 3, 290],⟨areaIndex (2,3,8),false,(505993/1000000)⟩⟩, .regular ⟨.polynomial 17,[299, 294, 17],⟨areaIndex (2,3,8),true,(179321/500000)⟩⟩,
   .regular ⟨.polynomial 18,[292, 18, 286],⟨areaIndex (3,4,7),true,(179321/500000)⟩⟩, .regular ⟨.polynomial 2,[5, 296, 10, 301, 2],⟨areaIndex (0,2,7),true,(2053/15625)⟩⟩,
   .regular ⟨.polynomial 19,[5, 33, 22, 304, 265],⟨areaIndex (1,2,4),true,(97537/250000)⟩⟩, .regular ⟨.polynomial 20,[6, 298, 11, 303, 4],⟨areaIndex (1,2,7),true,(457/4000)⟩⟩,
   .regular ⟨.polynomial 3,[306, 299, 304, 9, 5],⟨areaIndex (2,4,7),true,(19531/125000)⟩⟩, .regular ⟨.polynomial 21,[27, 294, 31, 270, 7],⟨areaIndex (0,3,9),true,(73259/500000)⟩⟩,
   .regular ⟨.polynomial 38,[311, 271, 38, 299, 290],⟨areaIndex (3,5,9),true,(142267/1000000)⟩⟩, .regular ⟨.polynomial 39,[312, 296, 311, 0, 17],⟨areaIndex (1,3,9),true,(162177/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 301, 311, 310, 292],⟨areaIndex (2,4,5),true,(245431/1000000)⟩⟩, .regular ⟨.polynomial 7,[311, 295, 4, 301, 11],⟨areaIndex (2,4,8),true,(31251/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(31251/200000)⟩, ⟨areaIndex (2,4,5),true,(245431/1000000)⟩, ⟨areaIndex (1,3,9),true,(162177/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(142267/1000000)⟩, ⟨areaIndex (0,3,9),true,(73259/500000)⟩, ⟨areaIndex (2,4,7),true,(19531/125000)⟩,
   ⟨areaIndex (1,2,7),true,(457/4000)⟩, ⟨areaIndex (1,2,4),true,(97537/250000)⟩, ⟨areaIndex (0,2,7),true,(2053/15625)⟩,
   ⟨areaIndex (3,4,7),true,(179321/500000)⟩, ⟨areaIndex (2,3,8),true,(179321/500000)⟩, ⟨areaIndex (2,3,8),false,(505993/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 40,[324, 311, 38, 30, 293],⟨areaIndex (0,2,5),true,(240147/1000000)⟩⟩, .regular ⟨.polynomial 28,[0, 304, 320, 312, 272],⟨areaIndex (0,3,5),true,(40983/100000)⟩⟩,
   .regular ⟨.polynomial 29,[16, 315, 314, 326, 34, 32, 295],⟨areaIndex (0,2,4),true,(24239/62500)⟩⟩, .regular ⟨.polynomial 8,[302, 0, 321, 315, 7, 8, 292],⟨areaIndex (0,3,7),true,(88273/500000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 304, 323, 14, 3, 306, 275],⟨areaIndex (0,3,8),true,(74963/250000)⟩⟩, .regular ⟨.polynomial 41,[3, 301, 29, 307, 1, 302, 25],⟨areaIndex (0,4,8),true,(175187/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 2, 316],⟨areaIndex (0,2,3),true,(200469/500000)⟩⟩, .regular ⟨.polynomial 42,[2, 1, 309],⟨areaIndex (0,3,4),true,(568039/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 322, 318],⟨areaIndex (1,2,3),true,(1201/4000)⟩⟩, .regular ⟨.polynomial 13,[0],⟨areaIndex (1,2,5),true,(1201/4000)⟩⟩,
   .regular ⟨.polynomial 15,[11],⟨areaIndex (2,3,4),false,(754569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[306, 315, 329, 19, 6, 21, 309],⟨areaIndex (3,7,8),true,(34589/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(34589/200000)⟩, ⟨areaIndex (2,3,4),false,(754569/1000000)⟩, ⟨areaIndex (1,2,5),true,(1201/4000)⟩,
   ⟨areaIndex (1,2,3),true,(1201/4000)⟩, ⟨areaIndex (0,3,4),true,(568039/1000000)⟩, ⟨areaIndex (0,2,3),true,(200469/500000)⟩,
   ⟨areaIndex (0,4,8),true,(175187/1000000)⟩, ⟨areaIndex (0,3,8),true,(74963/250000)⟩, ⟨areaIndex (0,3,7),true,(88273/500000)⟩,
   ⟨areaIndex (0,2,4),true,(24239/62500)⟩, ⟨areaIndex (0,3,5),true,(40983/100000)⟩, ⟨areaIndex (0,2,5),true,(240147/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[1, 21, 17, 322, 1],⟨areaIndex (3,4,7),false,(505321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[2, 315, 13, 23, 2],⟨areaIndex (2,3,8),false,(252657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[0, 2, 319, 324, 7, 33],⟨areaIndex (0,2,7),true,(131841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[1, 3, 320, 325, 14, 13, 32],⟨areaIndex (0,5,7),true,(241989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,2, false⟩,[2, 4, 321, 326, 7, 34],⟨areaIndex (1,2,7),true,(57239/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[3, 5, 322, 327, 7, 332, 33],⟨areaIndex (1,5,7),true,(345289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[4, 6, 323, 328, 330, 18],⟨areaIndex (2,4,7),true,(39121/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,5, true⟩,[5, 7, 324, 329, 292, 319],⟨areaIndex (3,5,7),false,(438493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[292, 317, 320, 322, 13, 17, 19],⟨areaIndex (0,2,8),true,(31727/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[293, 318, 321, 323, 12, 28, 11],⟨areaIndex (1,2,8),true,(161363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[9, 318, 10, 324, 337, 335, 4],⟨areaIndex (1,5,8),true,(270157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[10, 319, 11, 325, 335, 4],⟨areaIndex (2,4,8),true,(39131/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(39131/250000)⟩, ⟨areaIndex (1,5,8),true,(270157/1000000)⟩, ⟨areaIndex (1,2,8),true,(161363/500000)⟩,
   ⟨areaIndex (0,2,8),true,(31727/100000)⟩, ⟨areaIndex (3,5,7),false,(438493/1000000)⟩, ⟨areaIndex (2,4,7),true,(39121/250000)⟩,
   ⟨areaIndex (1,5,7),true,(345289/1000000)⟩, ⟨areaIndex (1,2,7),true,(57239/500000)⟩, ⟨areaIndex (0,5,7),true,(241989/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(131841/1000000)⟩, ⟨areaIndex (2,3,8),false,(252657/500000)⟩, ⟨areaIndex (3,4,7),false,(505321/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 44,[9, 20, 334],⟨areaIndex (0,2,3),true,(401387/1000000)⟩⟩, .regular ⟨.polynomial 37,[8, 339, 335],⟨areaIndex (1,2,3),true,(150239/500000)⟩⟩,
   .regular ⟨.polynomial 0,[15, 336, 7],⟨areaIndex (3,4,7),false,(101017/200000)⟩⟩, .regular ⟨.polynomial 16,[16, 3, 329],⟨areaIndex (2,3,8),false,(101009/200000)⟩⟩,
   .regular ⟨.polynomial 17,[338, 333, 16],⟨areaIndex (2,3,8),true,(71789/200000)⟩⟩, .regular ⟨.polynomial 18,[331, 17, 325],⟨areaIndex (3,4,7),true,(71789/200000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 335, 9, 340, 2],⟨areaIndex (0,2,7),true,(66167/500000)⟩⟩, .regular ⟨.polynomial 19,[5, 32, 21, 343, 304],⟨areaIndex (1,2,4),true,(39129/100000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 337, 10, 342, 4],⟨areaIndex (1,2,7),true,(57379/500000)⟩⟩, .regular ⟨.polynomial 3,[345, 338, 343, 9, 5],⟨areaIndex (2,4,7),true,(156617/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[26, 333, 30, 309, 7],⟨areaIndex (0,3,9),true,(29489/200000)⟩⟩, .regular ⟨.polynomial 38,[350, 310, 37, 338, 329],⟨areaIndex (3,5,9),true,(71191/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(71191/500000)⟩, ⟨areaIndex (0,3,9),true,(29489/200000)⟩, ⟨areaIndex (2,4,7),true,(156617/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(57379/500000)⟩, ⟨areaIndex (1,2,4),true,(39129/100000)⟩, ⟨areaIndex (0,2,7),true,(66167/500000)⟩,
   ⟨areaIndex (3,4,7),true,(71789/200000)⟩, ⟨areaIndex (2,3,8),true,(71789/200000)⟩, ⟨areaIndex (2,3,8),false,(101009/200000)⟩,
   ⟨areaIndex (3,4,7),false,(101017/200000)⟩, ⟨areaIndex (1,2,3),true,(150239/500000)⟩, ⟨areaIndex (0,2,3),true,(401387/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 39,[351, 335, 350, 0, 16],⟨areaIndex (1,3,9),true,(81211/500000)⟩⟩, .regular ⟨.polynomial 26,[5, 340, 350, 349, 331],⟨areaIndex (2,4,5),true,(61451/250000)⟩⟩,
   .regular ⟨.polynomial 7,[350, 334, 4, 340, 11],⟨areaIndex (2,4,8),true,(156621/1000000)⟩⟩, .regular ⟨.polynomial 40,[363, 350, 37, 29, 332],⟨areaIndex (0,2,5),true,(120499/500000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 343, 359, 351, 311],⟨areaIndex (0,3,5),true,(205303/500000)⟩⟩, .regular ⟨.polynomial 29,[16, 354, 353, 365, 33, 31, 334],⟨areaIndex (0,2,4),true,(389739/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[341, 0, 360, 354, 7, 8, 331],⟨areaIndex (0,3,7),true,(35417/200000)⟩⟩, .regular ⟨.polynomial 31,[1, 343, 362, 14, 3, 345, 314],⟨areaIndex (0,3,8),true,(60157/200000)⟩⟩,
   .regular ⟨.polynomial 41,[3, 340, 28, 346, 1, 341, 24],⟨areaIndex (0,4,8),true,(87983/500000)⟩⟩, .regular ⟨.polynomial 43,[14, 2, 355],⟨areaIndex (0,2,3),true,(402419/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[2, 1, 348],⟨areaIndex (0,3,4),true,(569751/1000000)⟩⟩, .regular ⟨.polynomial 34,[14, 361, 357],⟨areaIndex (1,2,3),true,(150379/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(150379/500000)⟩, ⟨areaIndex (0,3,4),true,(569751/1000000)⟩, ⟨areaIndex (0,2,3),true,(402419/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(87983/500000)⟩, ⟨areaIndex (0,3,8),true,(60157/200000)⟩, ⟨areaIndex (0,3,7),true,(35417/200000)⟩,
   ⟨areaIndex (0,2,4),true,(389739/1000000)⟩, ⟨areaIndex (0,3,5),true,(205303/500000)⟩, ⟨areaIndex (0,2,5),true,(120499/500000)⟩,
   ⟨areaIndex (2,4,8),true,(156621/1000000)⟩, ⟨areaIndex (2,4,5),true,(61451/250000)⟩, ⟨areaIndex (1,3,9),true,(81211/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 13,[0],⟨areaIndex (1,2,5),true,(150379/500000)⟩⟩, .regular ⟨.polynomial 15,[11],⟨areaIndex (2,3,4),false,(188549/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[345, 354, 368, 19, 6, 21, 348],⟨areaIndex (3,7,8),true,(86577/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[1, 21, 17, 361, 1],⟨areaIndex (3,4,7),false,(504579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[2, 354, 13, 23, 2],⟨areaIndex (2,3,8),false,(20183/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[0, 2, 358, 363, 7, 32],⟨areaIndex (0,2,7),true,(16581/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,2, false⟩,[1, 3, 359, 364, 6, 32],⟨areaIndex (1,2,7),true,(28729/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[2, 4, 360, 365, 6, 370, 32],⟨areaIndex (1,5,7),true,(86443/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[3, 5, 361, 366, 368, 17],⟨areaIndex (2,4,7),true,(7839/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,5, true⟩,[4, 6, 362, 367, 330, 357],⟨areaIndex (3,5,7),false,(438079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[330, 355, 358, 360, 12, 16, 18],⟨areaIndex (0,2,8),true,(63709/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[331, 356, 359, 361, 11, 27, 10],⟨areaIndex (1,2,8),true,(323393/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(323393/1000000)⟩, ⟨areaIndex (0,2,8),true,(63709/200000)⟩, ⟨areaIndex (3,5,7),false,(438079/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(7839/50000)⟩, ⟨areaIndex (1,5,7),true,(86443/250000)⟩, ⟨areaIndex (1,2,7),true,(28729/250000)⟩,
   ⟨areaIndex (0,2,7),true,(16581/125000)⟩, ⟨areaIndex (2,3,8),false,(20183/40000)⟩, ⟨areaIndex (3,4,7),false,(504579/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(86577/500000)⟩, ⟨areaIndex (2,3,4),false,(188549/250000)⟩, ⟨areaIndex (1,2,5),true,(150379/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[8, 356, 9, 362, 372, 3],⟨areaIndex (2,4,8),true,(156809/1000000)⟩⟩, .regular ⟨.polynomial 44,[7, 18, 371],⟨areaIndex (0,2,3),true,(402733/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 376, 372],⟨areaIndex (1,2,3),true,(75229/250000)⟩⟩, .regular ⟨.polynomial 0,[13, 373, 6],⟨areaIndex (3,4,7),false,(15763/31250)⟩⟩,
   .regular ⟨.polynomial 16,[14, 3, 366],⟨areaIndex (2,3,8),false,(504387/1000000)⟩⟩, .regular ⟨.polynomial 17,[375, 370, 14],⟨areaIndex (2,3,8),true,(179577/500000)⟩⟩,
   .regular ⟨.polynomial 18,[368, 15, 362],⟨areaIndex (3,4,7),true,(179577/500000)⟩⟩, .regular ⟨.polynomial 2,[5, 372, 8, 377, 2],⟨areaIndex (0,2,7),true,(13299/100000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 30, 19, 380, 341],⟨areaIndex (1,2,4),true,(392083/1000000)⟩⟩, .regular ⟨.polynomial 20,[6, 374, 9, 379, 4],⟨areaIndex (1,2,7),true,(115111/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[382, 375, 380, 9, 5],⟨areaIndex (2,4,7),true,(78437/500000)⟩⟩, .regular ⟨.polynomial 38,[386, 346, 34, 374, 365],⟨areaIndex (3,5,9),true,(71231/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(71231/500000)⟩, ⟨areaIndex (2,4,7),true,(78437/500000)⟩, ⟨areaIndex (1,2,7),true,(115111/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(392083/1000000)⟩, ⟨areaIndex (0,2,7),true,(13299/100000)⟩, ⟨areaIndex (3,4,7),true,(179577/500000)⟩,
   ⟨areaIndex (2,3,8),true,(179577/500000)⟩, ⟨areaIndex (2,3,8),false,(504387/1000000)⟩, ⟨areaIndex (3,4,7),false,(15763/31250)⟩,
   ⟨areaIndex (1,2,3),true,(75229/250000)⟩, ⟨areaIndex (0,2,3),true,(402733/1000000)⟩, ⟨areaIndex (2,4,8),true,(156809/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 39,[387, 371, 386, 0, 14],⟨areaIndex (1,3,9),true,(5081/31250)⟩⟩, .regular ⟨.polynomial 26,[4, 376, 386, 385, 367],⟨areaIndex (2,4,5),true,(246063/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[386, 370, 3, 376, 10],⟨areaIndex (2,4,8),true,(156877/1000000)⟩⟩, .regular ⟨.polynomial 40,[399, 386, 34, 26, 368],⟨areaIndex (0,2,5),true,(48317/200000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 379, 395, 387, 347],⟨areaIndex (0,3,5),true,(411141/1000000)⟩⟩, .regular ⟨.polynomial 29,[15, 390, 389, 401, 30, 28, 370],⟨areaIndex (0,2,4),true,(195533/500000)⟩⟩,
   .regular ⟨.polynomial 45,[390, 22, 381, 8, 4, 392, 351],⟨areaIndex (1,4,7),true,(204553/500000)⟩⟩, .regular ⟨.polynomial 31,[1, 379, 398, 13, 3, 381, 350],⟨areaIndex (0,3,8),true,(30143/100000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 380, 393, 14, 31, 382, 351],⟨areaIndex (1,3,8),true,(381209/1000000)⟩⟩, .regular ⟨.polynomial 33,[396, 377, 25, 383, 395, 378, 23],⟨areaIndex (1,4,8),true,(28187/125000)⟩⟩,
   .regular ⟨.polynomial 46,[14, 400, 386],⟨areaIndex (0,2,9),true,(31899/100000)⟩⟩, .regular ⟨.polynomial 34,[13, 397, 393],⟨areaIndex (1,2,3),true,(301111/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(301111/1000000)⟩, ⟨areaIndex (0,2,9),true,(31899/100000)⟩, ⟨areaIndex (1,4,8),true,(28187/125000)⟩,
   ⟨areaIndex (1,3,8),true,(381209/1000000)⟩, ⟨areaIndex (0,3,8),true,(30143/100000)⟩, ⟨areaIndex (1,4,7),true,(204553/500000)⟩,
   ⟨areaIndex (0,2,4),true,(195533/500000)⟩, ⟨areaIndex (0,3,5),true,(411141/1000000)⟩, ⟨areaIndex (0,2,5),true,(48317/200000)⟩,
   ⟨areaIndex (2,4,8),true,(156877/1000000)⟩, ⟨areaIndex (2,4,5),true,(246063/1000000)⟩, ⟨areaIndex (1,3,9),true,(5081/31250)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 13,[0],⟨areaIndex (1,2,5),true,(301111/1000000)⟩⟩, .regular ⟨.polynomial 15,[11],⟨areaIndex (2,3,4),false,(753937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[381, 390, 404, 18, 6, 20, 384],⟨areaIndex (3,7,8),true,(173299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,5, false⟩,[381, 389, 5, 6, 2, 360, 358],⟨areaIndex (2,5,8),false,(212329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[2, 21, 17, 398, 2],⟨areaIndex (3,4,7),false,(504063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[3, 391, 14, 23, 3],⟨areaIndex (2,3,8),false,(25203/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,2, false⟩,[0, 3, 395, 400, 6, 30],⟨areaIndex (1,2,7),true,(57611/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[1, 4, 396, 401, 403, 16],⟨areaIndex (2,4,7),true,(39247/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,5, true⟩,[2, 5, 397, 402, 365, 392],⟨areaIndex (3,5,7),false,(43779/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[4, 389, 6, 395, 405, 1],⟨areaIndex (2,4,8),true,(157007/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(157007/1000000)⟩, ⟨areaIndex (3,5,7),false,(43779/100000)⟩, ⟨areaIndex (2,4,7),true,(39247/250000)⟩,
   ⟨areaIndex (1,2,7),true,(57611/500000)⟩, ⟨areaIndex (2,3,8),false,(25203/50000)⟩, ⟨areaIndex (3,4,7),false,(504063/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(212329/500000)⟩, ⟨areaIndex (3,7,8),true,(173299/1000000)⟩, ⟨areaIndex (2,3,4),false,(753937/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(301111/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(31899/100000)⟩,
   ⟨areaIndex (0,3,5),true,(411141/1000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(301111/1000000)⟩, ⟨areaIndex (1,2,4),false,(287839/500000)⟩, ⟨areaIndex (1,2,7),true,(57611/500000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(5081/31250)⟩, ⟨areaIndex (1,4,7),true,(204553/500000)⟩,
   ⟨areaIndex (1,4,8),true,(28187/125000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(179577/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(157007/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(212329/500000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(179577/500000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(43779/100000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hsub : exported.all (state31.contains) = true := by decide +kernel
  intro e he
  exact hb32 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmmpStage1
