module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((12061/100000),(752021/1000000)), ((21151/200000),(373807/1000000)), ((442937/1000000),(875441/1000000)), ((303051/500000),(432777/500000)), ((141737/1000000),(53503/62500)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((192473/500000),(875157/1000000)), ((41559/250000),(640719/1000000)), ((12013/62500),(337661/500000)), ((699061/1000000),(907/1000)), ((71/100),(1)), ((6031/50000),(689753/1000000))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(196949/500000)⟩, ⟨areaIndex (2,3,4),false,(1022209831/1250000000)⟩, ⟨areaIndex (1,5,8),false,(133097357/200000000)⟩,
   ⟨areaIndex (1,3,5),false,(98578166327/100000000000)⟩, ⟨areaIndex (1,2,3),false,(166551199011/250000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(606079160417/1000000000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,4,5),true,(63781143451/500000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(121213067191/200000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(6136318563/62500000000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(83913092501/250000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,5) true (196949/500000) (by decide) (by decide +kernel) (by
        have hc := S.contact_caps.2.2.2.2.1
        have hb := (hbox 3).1
        norm_num [Box.lower,Box.upper,box,physical,pointAt,cloud,Bracket.eval,sgArea] at hb hc ⊢
        linarith only [hb,hc]),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (1022209831/1250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (133097357/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (98578166327/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (166551199011/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (606079160417/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (63781143451/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (121213067191/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (6136318563/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (83913092501/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨5,0,1,3,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,3,4,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 3 5 0 2 4 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 3 5 0 4 8 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,2,4,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,4,8,9)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,4,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (4,5,7,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def terms13 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms15 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation18 : Relation := .fan (0,2,9) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (0,4,9) 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .fan (1,2,3) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (2,3,4) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (2,3,8) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (2,4,5) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 2 4 0 3 5 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 2 4 0 3 7 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,2,3,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,3,4,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,2,3,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,2,3) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨9,0,3,4,7⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨2,1,3,7,8⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def terms40 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   clause13_holds S hbox hs,
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   clause40_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[41, 37, 19],⟨areaIndex (0,2,4),true,(284181/1000000)⟩⟩, .regular ⟨.polynomial 1,[30, 25, 29, 26, 5],⟨areaIndex (3,5,7),true,(169211/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[27, 15, 24, 17, 3],⟨areaIndex (3,5,9),true,(50327/500000)⟩⟩, .regular ⟨.polynomial 3,[48, 15, 38, 32, 5],⟨areaIndex (0,3,5),true,(24423/250000)⟩⟩,
   .regular ⟨.polynomial 4,[33, 12, 31, 16, 4],⟨areaIndex (1,5,8),true,(17321/100000)⟩⟩, .regular ⟨.polynomial 5,[30, 13, 26, 17, 5],⟨areaIndex (2,5,8),true,(26121/125000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 14, 18, 15, 6],⟨areaIndex (5,7,8),true,(105823/1000000)⟩⟩, .regular ⟨.polynomial 7,[6, 19, 26, 3, 44, 32, 7],⟨areaIndex (0,2,8),true,(233257/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[45, 5, 14, 4, 44, 20, 8],⟨areaIndex (0,8,9),true,(56351/500000)⟩⟩, .regular ⟨.polynomial 9,[1, 46, 28],⟨areaIndex (0,2,4),true,(419257/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[47, 1, 16],⟨areaIndex (0,4,9),true,(149351/500000)⟩⟩, .regular ⟨.polynomial 11,[30, 5, 19],⟨areaIndex (2,4,5),true,(49371/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(49371/125000)⟩, ⟨areaIndex (0,4,9),true,(149351/500000)⟩, ⟨areaIndex (0,2,4),true,(419257/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(56351/500000)⟩, ⟨areaIndex (0,2,8),true,(233257/1000000)⟩, ⟨areaIndex (5,7,8),true,(105823/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(26121/125000)⟩, ⟨areaIndex (1,5,8),true,(17321/100000)⟩, ⟨areaIndex (0,3,5),true,(24423/250000)⟩,
   ⟨areaIndex (3,5,9),true,(50327/500000)⟩, ⟨areaIndex (3,5,7),true,(169211/1000000)⟩, ⟨areaIndex (0,2,4),true,(284181/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[20, 19, 5],⟨areaIndex (4,5,7),true,(291823/1000000)⟩⟩, .regular ⟨.polynomial 13,[1],⟨areaIndex (2,4,9),false,(75629/125000)⟩⟩,
   .regular ⟨.polynomial 13,[32],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .support 14 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [2, 15] ⟨areaIndex (3,5,7),true,(89729/500000)⟩,
   .regular ⟨.polynomial 15,[48],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 16,[32],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 17,[6],⟨areaIndex (2,3,4),false,(75629/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[24, 35, 52, 61, 59, 45, 32],⟨areaIndex (3,4,7),true,(2857/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[25, 36, 53, 62, 59, 43, 30],⟨areaIndex (3,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[25, 45, 49, 52, 16, 15, 33],⟨areaIndex (5,7,8),true,(24077/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[3, 2, 42, 46, 66, 12],⟨areaIndex (0,2,7),true,(116037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[4, 3, 43, 47, 48, 11],⟨areaIndex (2,5,7),true,(153871/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(153871/1000000)⟩, ⟨areaIndex (0,2,7),true,(116037/1000000)⟩, ⟨areaIndex (5,7,8),true,(24077/200000)⟩,
   ⟨areaIndex (3,7,8),true,(4717/40000)⟩, ⟨areaIndex (3,4,7),true,(2857/20000)⟩, ⟨areaIndex (2,3,4),false,(75629/125000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,7),true,(89729/500000)⟩,
   ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,4,9),false,(75629/125000)⟩, ⟨areaIndex (4,5,7),true,(291823/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[6, 8, 0, 48, 56, 7],⟨areaIndex (1,2,7),true,(95529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[7, 9, 1, 49, 10, 25],⟨areaIndex (4,5,7),false,(558193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[11, 34, 20, 45, 11],⟨areaIndex (2,5,8),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[27, 35, 39, 41, 65, 16, 61],⟨areaIndex (0,8,9),true,(70783/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[28, 36, 40, 42, 53, 16],⟨areaIndex (2,5,8),true,(59087/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 7, 36, 37, 42, 26, 40],⟨areaIndex (3,8,9),true,(3771/40000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 63, 46],⟨areaIndex (0,2,9),true,(302037/1000000)⟩⟩, .regular ⟨.polynomial 19,[68, 3, 37],⟨areaIndex (0,4,9),true,(163783/500000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 60, 56],⟨areaIndex (1,2,3),true,(281529/1000000)⟩⟩, .regular ⟨.polynomial 21,[57, 53, 13],⟨areaIndex (2,3,4),true,(6577/20000)⟩⟩,
   .regular ⟨.polynomial 22,[58, 51, 13],⟨areaIndex (2,3,8),true,(12157/40000)⟩⟩, .regular ⟨.polynomial 23,[54, 6, 43],⟨areaIndex (2,4,5),true,(105587/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(105587/250000)⟩, ⟨areaIndex (2,3,8),true,(12157/40000)⟩, ⟨areaIndex (2,3,4),true,(6577/20000)⟩,
   ⟨areaIndex (1,2,3),true,(281529/1000000)⟩, ⟨areaIndex (0,4,9),true,(163783/500000)⟩, ⟨areaIndex (0,2,9),true,(302037/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(3771/40000)⟩, ⟨areaIndex (2,5,8),true,(59087/250000)⟩, ⟨areaIndex (0,8,9),true,(70783/500000)⟩,
   ⟨areaIndex (2,5,8),false,(107/200)⟩, ⟨areaIndex (4,5,7),false,(558193/1000000)⟩, ⟨areaIndex (1,2,7),true,(95529/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 24,[3, 12, 19, 60, 18],⟨areaIndex (1,2,7),true,(96069/1000000)⟩⟩, .regular ⟨.polynomial 2,[62, 50, 59, 52, 18],⟨areaIndex (3,5,9),true,(68023/500000)⟩⟩,
   .regular ⟨.polynomial 25,[81, 50, 73, 63, 11],⟨areaIndex (0,3,5),true,(60761/500000)⟩⟩, .regular ⟨.polynomial 5,[64, 47, 3, 51, 39],⟨areaIndex (2,5,8),true,(242813/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 53, 8, 62, 26],⟨areaIndex (0,3,9),true,(12097/125000)⟩⟩, .regular ⟨.polynomial 27,[2, 60, 53, 31, 76, 7, 26],⟨areaIndex (0,3,8),true,(112171/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[53, 32, 75, 8, 1, 62, 28],⟨areaIndex (0,3,7),true,(129867/1000000)⟩⟩, .regular ⟨.polynomial 7,[33, 55, 62, 4, 80, 68, 43],⟨areaIndex (0,2,8),true,(10831/40000)⟩⟩,
   .regular ⟨.polynomial 29,[21, 1, 68],⟨areaIndex (0,2,3),true,(42363/125000)⟩⟩, .regular ⟨.polynomial 9,[1, 82, 64],⟨areaIndex (0,2,4),true,(18271/40000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 83, 60],⟨areaIndex (0,3,4),true,(298171/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 75, 71],⟨areaIndex (1,2,3),true,(282069/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(282069/1000000)⟩, ⟨areaIndex (0,3,4),true,(298171/1000000)⟩, ⟨areaIndex (0,2,4),true,(18271/40000)⟩,
   ⟨areaIndex (0,2,3),true,(42363/125000)⟩, ⟨areaIndex (0,2,8),true,(10831/40000)⟩, ⟨areaIndex (0,3,7),true,(129867/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(112171/1000000)⟩, ⟨areaIndex (0,3,9),true,(12097/125000)⟩, ⟨areaIndex (2,5,8),true,(242813/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(60761/500000)⟩, ⟨areaIndex (3,5,9),true,(68023/500000)⟩, ⟨areaIndex (1,2,7),true,(96069/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 11,[67, 8, 56],⟨areaIndex (2,4,5),true,(428813/1000000)⟩⟩, .regular ⟨.polynomial 13,[0],⟨areaIndex (2,4,9),false,(571187/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[2],⟨areaIndex (1,2,5),true,(282069/1000000)⟩⟩, .regular ⟨.polynomial 17,[17],⟨areaIndex (2,4,5),false,(13423/20000)⟩⟩,
   .regular ⟨.polynomial 17,[3],⟨areaIndex (2,3,4),false,(571187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[58, 69, 86, 30, 6, 19, 66],⟨areaIndex (3,4,7),true,(152099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[59, 70, 87, 31, 15, 79, 16],⟨areaIndex (3,5,7),true,(188883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[60, 71, 88, 32, 13, 20, 25],⟨areaIndex (3,7,8),true,(124767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[60, 80, 84, 19, 51, 16, 68],⟨areaIndex (5,7,8),true,(12511/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 3, 77, 81, 12, 11],⟨areaIndex (0,2,7),true,(129551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 4, 78, 82, 83, 9],⟨areaIndex (2,5,7),true,(168499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[6, 5, 79, 83, 7, 59],⟨areaIndex (4,5,7),false,(516733/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(516733/1000000)⟩, ⟨areaIndex (2,5,7),true,(168499/1000000)⟩, ⟨areaIndex (0,2,7),true,(129551/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(12511/100000)⟩, ⟨areaIndex (3,7,8),true,(124767/1000000)⟩, ⟨areaIndex (3,5,7),true,(188883/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(152099/1000000)⟩, ⟨areaIndex (2,3,4),false,(571187/1000000)⟩, ⟨areaIndex (2,4,5),false,(13423/20000)⟩,
   ⟨areaIndex (1,2,5),true,(282069/1000000)⟩, ⟨areaIndex (2,4,9),false,(571187/1000000)⟩, ⟨areaIndex (2,4,5),true,(428813/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[7, 6, 80, 84, 10, 73],⟨areaIndex (4,7,9),false,(74009/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[43, 6, 2, 85, 13, 10],⟨areaIndex (1,2,7),true,(102303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[10, 70, 22, 81, 10],⟨areaIndex (2,5,8),false,(9703/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[63, 71, 75, 77, 22, 31, 97],⟨areaIndex (0,8,9),true,(18659/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[64, 72, 76, 78, 89, 15],⟨areaIndex (2,5,8),true,(244339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[5, 8, 72, 73, 78, 27, 76],⟨areaIndex (3,8,9),true,(100747/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 23, 90],⟨areaIndex (0,2,3),true,(176209/500000)⟩⟩, .regular ⟨.polynomial 19,[104, 3, 73],⟨areaIndex (0,4,9),true,(41909/125000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 96, 92],⟨areaIndex (1,2,3),true,(288303/1000000)⟩⟩, .regular ⟨.polynomial 21,[93, 89, 15],⟨areaIndex (2,3,4),true,(338099/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[94, 87, 14],⟨areaIndex (2,3,8),true,(310767/1000000)⟩⟩, .regular ⟨.polynomial 23,[90, 6, 79],⟨areaIndex (2,4,5),true,(430339/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(430339/1000000)⟩, ⟨areaIndex (2,3,8),true,(310767/1000000)⟩, ⟨areaIndex (2,3,4),true,(338099/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(288303/1000000)⟩, ⟨areaIndex (0,4,9),true,(41909/125000)⟩, ⟨areaIndex (0,2,3),true,(176209/500000)⟩,
   ⟨areaIndex (3,8,9),true,(100747/1000000)⟩, ⟨areaIndex (2,5,8),true,(244339/1000000)⟩, ⟨areaIndex (0,8,9),true,(18659/125000)⟩,
   ⟨areaIndex (2,5,8),false,(9703/20000)⟩, ⟨areaIndex (1,2,7),true,(102303/1000000)⟩, ⟨areaIndex (4,7,9),false,(74009/200000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 33,[5, 92, 26, 96, 19],⟨areaIndex (0,2,7),true,(131751/1000000)⟩⟩, .regular ⟨.polynomial 24,[4, 14, 22, 97, 55],⟨areaIndex (1,2,7),true,(1297/12500)⟩⟩,
   .regular ⟨.polynomial 2,[99, 87, 96, 89, 21],⟨areaIndex (3,5,9),true,(144107/1000000)⟩⟩, .regular ⟨.polynomial 25,[118, 87, 110, 100, 12],⟨areaIndex (0,3,5),true,(16751/125000)⟩⟩,
   .regular ⟨.polynomial 5,[101, 84, 4, 88, 76],⟨areaIndex (2,5,8),true,(2447/10000)⟩⟩, .regular ⟨.polynomial 34,[9, 88, 110, 90, 16],⟨areaIndex (0,3,9),true,(107633/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 97, 90, 32, 113, 8, 26],⟨areaIndex (0,3,8),true,(128713/1000000)⟩⟩, .regular ⟨.polynomial 28,[90, 33, 112, 9, 1, 99, 29],⟨areaIndex (0,3,7),true,(29389/200000)⟩⟩,
   .regular ⟨.polynomial 7,[34, 92, 99, 4, 117, 105, 80],⟨areaIndex (0,2,8),true,(282581/1000000)⟩⟩, .regular ⟨.polynomial 29,[8, 1, 105],⟨areaIndex (0,2,3),true,(23231/62500)⟩⟩,
   .regular ⟨.polynomial 9,[1, 119, 101],⟨areaIndex (0,2,4),true,(468581/1000000)⟩⟩, .regular ⟨.polynomial 30,[4, 120, 97],⟨areaIndex (0,3,4),true,(314713/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(314713/1000000)⟩, ⟨areaIndex (0,2,4),true,(468581/1000000)⟩, ⟨areaIndex (0,2,3),true,(23231/62500)⟩,
   ⟨areaIndex (0,2,8),true,(282581/1000000)⟩, ⟨areaIndex (0,3,7),true,(29389/200000)⟩, ⟨areaIndex (0,3,8),true,(128713/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(107633/1000000)⟩, ⟨areaIndex (2,5,8),true,(2447/10000)⟩, ⟨areaIndex (0,3,5),true,(16751/125000)⟩,
   ⟨areaIndex (3,5,9),true,(144107/1000000)⟩, ⟨areaIndex (1,2,7),true,(1297/12500)⟩, ⟨areaIndex (0,2,7),true,(131751/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 31,[10, 112, 108],⟨areaIndex (1,2,3),true,(1811/6250)⟩⟩, .regular ⟨.polynomial 11,[104, 8, 93],⟨areaIndex (2,4,5),true,(4307/10000)⟩⟩,
   .regular ⟨.polynomial 13,[0],⟨areaIndex (2,4,9),false,(5693/10000)⟩⟩, .regular ⟨.polynomial 15,[2],⟨areaIndex (1,2,5),true,(1811/6250)⟩⟩,
   .regular ⟨.polynomial 17,[18],⟨areaIndex (2,4,5),false,(661901/1000000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (2,3,4),false,(5693/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[95, 106, 123, 17, 6, 20, 103],⟨areaIndex (3,4,7),true,(31111/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[96, 107, 124, 18, 15, 116, 16],⟨areaIndex (3,5,7),true,(39837/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[97, 108, 125, 19, 13, 21, 26],⟨areaIndex (3,7,8),true,(66319/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[97, 117, 121, 19, 88, 16, 105],⟨areaIndex (5,7,8),true,(125373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 3, 114, 118, 12, 11],⟨areaIndex (0,2,7),true,(68633/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 4, 115, 119, 120, 9],⟨areaIndex (2,5,7),true,(84683/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(84683/500000)⟩, ⟨areaIndex (0,2,7),true,(68633/500000)⟩, ⟨areaIndex (5,7,8),true,(125373/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(66319/500000)⟩, ⟨areaIndex (3,5,7),true,(39837/200000)⟩, ⟨areaIndex (3,4,7),true,(31111/200000)⟩,
   ⟨areaIndex (2,3,4),false,(5693/10000)⟩, ⟨areaIndex (2,4,5),false,(661901/1000000)⟩, ⟨areaIndex (1,2,5),true,(1811/6250)⟩,
   ⟨areaIndex (2,4,9),false,(5693/10000)⟩, ⟨areaIndex (2,4,5),true,(4307/10000)⟩, ⟨areaIndex (1,2,3),true,(1811/6250)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[6, 5, 116, 120, 7, 96],⟨areaIndex (4,5,7),false,(254997/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[79, 5, 1, 121, 12, 9],⟨areaIndex (1,2,7),true,(105441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[9, 106, 21, 117, 9],⟨areaIndex (2,5,8),false,(475901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[99, 107, 111, 113, 124, 13],⟨areaIndex (2,5,8),true,(48957/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 6, 107, 108, 113, 25, 111],⟨areaIndex (3,8,9),true,(102319/1000000)⟩⟩, .regular ⟨.polynomial 32,[6, 21, 125],⟨areaIndex (0,2,3),true,(377211/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 130, 126],⟨areaIndex (1,2,3),true,(291441/1000000)⟩⟩, .regular ⟨.polynomial 21,[127, 123, 12],⟨areaIndex (2,3,4),true,(68311/200000)⟩⟩,
   .regular ⟨.polynomial 22,[128, 121, 11],⟨areaIndex (2,3,8),true,(159319/500000)⟩⟩, .regular ⟨.polynomial 23,[124, 5, 113],⟨areaIndex (2,4,5),true,(86157/200000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 126, 23, 130, 16],⟨areaIndex (0,2,7),true,(138167/1000000)⟩⟩, .regular ⟨.polynomial 35,[4, 1, 19, 3, 89],⟨areaIndex (1,2,4),true,(311397/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(311397/1000000)⟩, ⟨areaIndex (0,2,7),true,(138167/1000000)⟩, ⟨areaIndex (2,4,5),true,(86157/200000)⟩,
   ⟨areaIndex (2,3,8),true,(159319/500000)⟩, ⟨areaIndex (2,3,4),true,(68311/200000)⟩, ⟨areaIndex (1,2,3),true,(291441/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(377211/1000000)⟩, ⟨areaIndex (3,8,9),true,(102319/1000000)⟩, ⟨areaIndex (2,5,8),true,(48957/200000)⟩,
   ⟨areaIndex (2,5,8),false,(475901/1000000)⟩, ⟨areaIndex (1,2,7),true,(105441/1000000)⟩, ⟨areaIndex (4,5,7),false,(254997/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 24,[5, 12, 20, 132, 90],⟨areaIndex (1,2,7),true,(26459/250000)⟩⟩, .regular ⟨.polynomial 36,[7, 122, 25, 131, 19],⟨areaIndex (0,3,9),true,(113031/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[135, 123, 132, 125, 20],⟨areaIndex (3,5,9),true,(28917/200000)⟩⟩, .regular ⟨.polynomial 37,[156, 136, 35, 23, 114],⟨areaIndex (0,2,5),true,(12071/125000)⟩⟩,
   .regular ⟨.polynomial 25,[0, 124, 147, 137, 13],⟨areaIndex (0,3,5),true,(13731/100000)⟩⟩, .regular ⟨.polynomial 5,[138, 121, 7, 125, 113],⟨areaIndex (2,5,8),true,(48961/200000)⟩⟩,
   .regular ⟨.polynomial 27,[1, 133, 126, 31, 149, 10, 25],⟨areaIndex (0,3,8),true,(416/3125)⟩⟩, .regular ⟨.polynomial 28,[126, 32, 148, 11, 5, 135, 28],⟨areaIndex (0,3,7),true,(150807/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[33, 128, 135, 3, 153, 141, 116],⟨areaIndex (0,2,8),true,(71537/250000)⟩⟩, .regular ⟨.polynomial 29,[10, 1, 141],⟨areaIndex (0,2,3),true,(190987/500000)⟩⟩,
   .regular ⟨.polynomial 9,[1, 155, 137],⟨areaIndex (0,2,4),true,(118037/250000)⟩⟩, .regular ⟨.polynomial 30,[4, 156, 133],⟨areaIndex (0,3,4),true,(3989/12500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(3989/12500)⟩, ⟨areaIndex (0,2,4),true,(118037/250000)⟩, ⟨areaIndex (0,2,3),true,(190987/500000)⟩,
   ⟨areaIndex (0,2,8),true,(71537/250000)⟩, ⟨areaIndex (0,3,7),true,(150807/1000000)⟩, ⟨areaIndex (0,3,8),true,(416/3125)⟩,
   ⟨areaIndex (2,5,8),true,(48961/200000)⟩, ⟨areaIndex (0,3,5),true,(13731/100000)⟩, ⟨areaIndex (0,2,5),true,(12071/125000)⟩,
   ⟨areaIndex (3,5,9),true,(28917/200000)⟩, ⟨areaIndex (0,3,9),true,(113031/1000000)⟩, ⟨areaIndex (1,2,7),true,(26459/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 31,[11, 148, 144],⟨areaIndex (1,2,3),true,(72959/250000)⟩⟩, .regular ⟨.polynomial 11,[140, 7, 129],⟨areaIndex (2,4,5),true,(86161/200000)⟩⟩,
   .regular ⟨.polynomial 13,[0],⟨areaIndex (2,4,9),false,(113839/200000)⟩⟩, .regular ⟨.polynomial 15,[2],⟨areaIndex (1,2,5),true,(72959/250000)⟩⟩,
   .regular ⟨.polynomial 17,[20],⟨areaIndex (2,4,5),false,(131689/200000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (2,3,4),false,(113839/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[131, 142, 159, 19, 6, 22, 139],⟨areaIndex (3,4,7),true,(156609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[132, 143, 160, 20, 14, 152, 16],⟨areaIndex (3,5,7),true,(25197/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[133, 144, 161, 21, 13, 23, 27],⟨areaIndex (3,7,8),true,(67717/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[133, 153, 157, 20, 124, 15, 141],⟨areaIndex (5,7,8),true,(31347/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 3, 150, 154, 12, 11],⟨areaIndex (0,2,7),true,(139553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 4, 151, 155, 156, 9],⟨areaIndex (2,5,7),true,(33883/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(33883/200000)⟩, ⟨areaIndex (0,2,7),true,(139553/1000000)⟩, ⟨areaIndex (5,7,8),true,(31347/250000)⟩,
   ⟨areaIndex (3,7,8),true,(67717/500000)⟩, ⟨areaIndex (3,5,7),true,(25197/125000)⟩, ⟨areaIndex (3,4,7),true,(156609/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(113839/200000)⟩, ⟨areaIndex (2,4,5),false,(131689/200000)⟩, ⟨areaIndex (1,2,5),true,(72959/250000)⟩,
   ⟨areaIndex (2,4,9),false,(113839/200000)⟩, ⟨areaIndex (2,4,5),true,(86161/200000)⟩, ⟨areaIndex (1,2,3),true,(72959/250000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[6, 5, 152, 156, 7, 132],⟨areaIndex (4,5,7),false,(507639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[115, 5, 1, 157, 12, 9],⟨areaIndex (1,2,7),true,(13277/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[9, 142, 20, 153, 9],⟨areaIndex (2,5,8),false,(94489/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[135, 143, 147, 149, 14, 27, 11],⟨areaIndex (1,2,8),true,(148227/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[136, 144, 148, 150, 10, 118],⟨areaIndex (2,3,8),false,(51493/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[137, 145, 149, 151, 162, 15],⟨areaIndex (2,5,8),true,(24481/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[5, 8, 145, 146, 151, 27, 149],⟨areaIndex (3,8,9),true,(2049/20000)⟩⟩, .regular ⟨.polynomial 32,[8, 23, 163],⟨areaIndex (0,2,3),true,(1198/3125)⟩⟩,
   .regular ⟨.polynomial 20,[6, 168, 164],⟨areaIndex (1,2,3),true,(36527/125000)⟩⟩, .regular ⟨.polynomial 21,[165, 161, 14],⟨areaIndex (2,3,4),true,(342609/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[166, 159, 13],⟨areaIndex (2,3,8),true,(160717/500000)⟩⟩, .regular ⟨.polynomial 23,[162, 5, 151],⟨areaIndex (2,4,5),true,(43081/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(43081/100000)⟩, ⟨areaIndex (2,3,8),true,(160717/500000)⟩, ⟨areaIndex (2,3,4),true,(342609/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(36527/125000)⟩, ⟨areaIndex (0,2,3),true,(1198/3125)⟩, ⟨areaIndex (3,8,9),true,(2049/20000)⟩,
   ⟨areaIndex (2,5,8),true,(24481/100000)⟩, ⟨areaIndex (2,3,8),false,(51493/100000)⟩, ⟨areaIndex (1,2,8),true,(148227/500000)⟩,
   ⟨areaIndex (2,5,8),false,(94489/200000)⟩, ⟨areaIndex (1,2,7),true,(13277/125000)⟩, ⟨areaIndex (4,5,7),false,(507639/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 33,[4, 164, 25, 168, 18],⟨areaIndex (0,2,7),true,(6989/50000)⟩⟩, .regular ⟨.polynomial 35,[4, 1, 21, 3, 127],⟨areaIndex (1,2,4),true,(979/3125)⟩⟩,
   .regular ⟨.polynomial 38,[5, 163, 10, 170, 9],⟨areaIndex (1,2,7),true,(106317/1000000)⟩⟩, .regular ⟨.polynomial 36,[7, 160, 27, 169, 21],⟨areaIndex (0,3,9),true,(114777/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[173, 161, 170, 163, 22],⟨areaIndex (3,5,9),true,(144611/1000000)⟩⟩, .regular ⟨.polynomial 37,[194, 174, 36, 25, 152],⟨areaIndex (0,2,5),true,(24457/250000)⟩⟩,
   .regular ⟨.polynomial 25,[0, 162, 185, 175, 15],⟨areaIndex (0,3,5),true,(69281/500000)⟩⟩, .regular ⟨.polynomial 5,[176, 159, 7, 163, 151],⟨areaIndex (2,5,8),true,(244811/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[1, 171, 164, 33, 187, 10, 27],⟨areaIndex (0,3,8),true,(16831/125000)⟩⟩, .regular ⟨.polynomial 28,[164, 34, 186, 11, 5, 173, 30],⟨areaIndex (0,3,7),true,(243/1600)⟩⟩,
   .regular ⟨.polynomial 7,[35, 166, 173, 3, 191, 179, 154],⟨areaIndex (0,2,8),true,(143643/500000)⟩⟩, .regular ⟨.polynomial 29,[10, 1, 179],⟨areaIndex (0,2,3),true,(76931/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(76931/200000)⟩, ⟨areaIndex (0,2,8),true,(143643/500000)⟩, ⟨areaIndex (0,3,7),true,(243/1600)⟩,
   ⟨areaIndex (0,3,8),true,(16831/125000)⟩, ⟨areaIndex (2,5,8),true,(244811/1000000)⟩, ⟨areaIndex (0,3,5),true,(69281/500000)⟩,
   ⟨areaIndex (0,2,5),true,(24457/250000)⟩, ⟨areaIndex (3,5,9),true,(144611/1000000)⟩, ⟨areaIndex (0,3,9),true,(114777/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(106317/1000000)⟩, ⟨areaIndex (1,2,4),true,(979/3125)⟩, ⟨areaIndex (0,2,7),true,(6989/50000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 9,[1, 193, 175],⟨areaIndex (0,2,4),true,(236643/500000)⟩⟩, .regular ⟨.polynomial 30,[4, 194, 171],⟨areaIndex (0,3,4),true,(40081/125000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 186, 182],⟨areaIndex (1,2,3),true,(292317/1000000)⟩⟩, .regular ⟨.polynomial 11,[178, 7, 167],⟨areaIndex (2,4,5),true,(430811/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[0],⟨areaIndex (2,4,9),false,(569189/1000000)⟩⟩, .regular ⟨.polynomial 15,[2],⟨areaIndex (1,2,5),true,(292317/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[20],⟨areaIndex (2,4,5),false,(657391/1000000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (2,3,4),false,(569189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[169, 180, 197, 19, 6, 22, 177],⟨areaIndex (3,4,7),true,(31391/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[170, 181, 198, 20, 14, 190, 16],⟨areaIndex (3,5,7),true,(20243/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[171, 182, 199, 21, 13, 23, 27],⟨areaIndex (3,7,8),true,(136109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[171, 191, 195, 20, 162, 15, 179],⟨areaIndex (5,7,8),true,(125389/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(125389/1000000)⟩, ⟨areaIndex (3,7,8),true,(136109/1000000)⟩, ⟨areaIndex (3,5,7),true,(20243/100000)⟩,
   ⟨areaIndex (3,4,7),true,(31391/200000)⟩, ⟨areaIndex (2,3,4),false,(569189/1000000)⟩, ⟨areaIndex (2,4,5),false,(657391/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(292317/1000000)⟩, ⟨areaIndex (2,4,9),false,(569189/1000000)⟩, ⟨areaIndex (2,4,5),true,(430811/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(292317/1000000)⟩, ⟨areaIndex (0,3,4),true,(40081/125000)⟩, ⟨areaIndex (0,2,4),true,(236643/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 3, 188, 192, 12, 11],⟨areaIndex (0,2,7),true,(140179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 4, 189, 193, 194, 9],⟨areaIndex (2,5,7),true,(169417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 5, 190, 194, 152, 185],⟨areaIndex (3,5,7),false,(219903/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 6, 191, 195, 8, 171],⟨areaIndex (4,5,7),false,(31683/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[154, 6, 2, 196, 13, 10],⟨areaIndex (1,2,7),true,(13299/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[10, 181, 21, 192, 10],⟨areaIndex (2,5,8),false,(471391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[174, 182, 186, 188, 15, 28, 12],⟨areaIndex (1,2,8),true,(148633/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[175, 183, 187, 189, 11, 157],⟨areaIndex (2,3,8),false,(32183/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 8, 183, 184, 189, 27, 187],⟨areaIndex (3,8,9),true,(25617/250000)⟩⟩, .regular ⟨.polynomial 32,[8, 23, 201],⟨areaIndex (0,2,3),true,(192527/500000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 206, 202],⟨areaIndex (1,2,3),true,(36549/125000)⟩⟩, .regular ⟨.polynomial 21,[203, 199, 14],⟨areaIndex (2,3,4),true,(68591/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(68591/200000)⟩, ⟨areaIndex (1,2,3),true,(36549/125000)⟩, ⟨areaIndex (0,2,3),true,(192527/500000)⟩,
   ⟨areaIndex (3,8,9),true,(25617/250000)⟩, ⟨areaIndex (2,3,8),false,(32183/62500)⟩, ⟨areaIndex (1,2,8),true,(148633/500000)⟩,
   ⟨areaIndex (2,5,8),false,(471391/1000000)⟩, ⟨areaIndex (1,2,7),true,(13299/125000)⟩, ⟨areaIndex (4,5,7),false,(31683/62500)⟩,
   ⟨areaIndex (3,5,7),false,(219903/500000)⟩, ⟨areaIndex (2,5,7),true,(169417/1000000)⟩, ⟨areaIndex (0,2,7),true,(140179/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 22,[204, 197, 13],⟨areaIndex (2,3,8),true,(322109/1000000)⟩⟩, .regular ⟨.polynomial 33,[3, 201, 24, 205, 17],⟨areaIndex (0,2,7),true,(35061/250000)⟩⟩,
   .regular ⟨.polynomial 35,[3, 22, 20, 2, 164],⟨areaIndex (1,2,4),true,(156877/500000)⟩⟩, .regular ⟨.polynomial 38,[4, 200, 8, 207, 7],⟨areaIndex (1,2,7),true,(1664/15625)⟩⟩,
   .regular ⟨.polynomial 36,[6, 197, 26, 206, 20],⟨areaIndex (0,3,9),true,(14413/125000)⟩⟩, .regular ⟨.polynomial 2,[210, 198, 207, 200, 21],⟨areaIndex (3,5,9),true,(144613/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[231, 211, 35, 24, 189],⟨areaIndex (0,2,5),true,(49133/500000)⟩⟩, .regular ⟨.polynomial 25,[0, 199, 222, 212, 13],⟨areaIndex (0,3,5),true,(138959/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 207, 200, 31, 223, 8, 25],⟨areaIndex (0,3,8),true,(13513/100000)⟩⟩, .regular ⟨.polynomial 28,[200, 32, 222, 9, 4, 209, 28],⟨areaIndex (0,3,7),true,(30441/200000)⟩⟩,
   .regular ⟨.polynomial 7,[33, 202, 209, 2, 227, 215, 190],⟨areaIndex (0,2,8),true,(8989/31250)⟩⟩, .regular ⟨.polynomial 29,[9, 1, 215],⟨areaIndex (0,2,3),true,(385449/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(385449/1000000)⟩, ⟨areaIndex (0,2,8),true,(8989/31250)⟩, ⟨areaIndex (0,3,7),true,(30441/200000)⟩,
   ⟨areaIndex (0,3,8),true,(13513/100000)⟩, ⟨areaIndex (0,3,5),true,(138959/1000000)⟩, ⟨areaIndex (0,2,5),true,(49133/500000)⟩,
   ⟨areaIndex (3,5,9),true,(144613/1000000)⟩, ⟨areaIndex (0,3,9),true,(14413/125000)⟩, ⟨areaIndex (1,2,7),true,(1664/15625)⟩,
   ⟨areaIndex (1,2,4),true,(156877/500000)⟩, ⟨areaIndex (0,2,7),true,(35061/250000)⟩, ⟨areaIndex (2,3,8),true,(322109/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 9,[1, 229, 211],⟨areaIndex (0,2,4),true,(29603/62500)⟩⟩, .regular ⟨.polynomial 30,[4, 230, 207],⟨areaIndex (0,3,4),true,(32113/100000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 222, 218],⟨areaIndex (1,2,3),true,(18281/62500)⟩⟩, .regular ⟨.polynomial 15,[0],⟨areaIndex (1,2,5),true,(18281/62500)⟩⟩,
   .regular ⟨.polynomial 17,[16],⟨areaIndex (2,4,5),false,(131409/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[202, 213, 230, 15, 3, 17, 210],⟨areaIndex (3,4,7),true,(78533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[203, 214, 231, 16, 9, 17, 21],⟨areaIndex (3,7,8),true,(68139/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[35, 1, 219, 223, 7, 6],⟨areaIndex (0,2,7),true,(8773/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[36, 2, 220, 224, 3, 200],⟨areaIndex (4,5,7),false,(101339/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,2, false⟩,[25, 2, 218, 225, 6, 26],⟨areaIndex (1,2,7),true,(21303/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[5, 210, 50, 221, 5],⟨areaIndex (2,5,8),false,(94209/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[203, 211, 215, 217, 8, 20, 7],⟨areaIndex (1,2,8),true,(59503/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(59503/200000)⟩, ⟨areaIndex (2,5,8),false,(94209/200000)⟩, ⟨areaIndex (1,2,7),true,(21303/200000)⟩,
   ⟨areaIndex (4,5,7),false,(101339/200000)⟩, ⟨areaIndex (0,2,7),true,(8773/62500)⟩, ⟨areaIndex (3,7,8),true,(68139/500000)⟩,
   ⟨areaIndex (3,4,7),true,(78533/500000)⟩, ⟨areaIndex (2,4,5),false,(131409/200000)⟩, ⟨areaIndex (1,2,5),true,(18281/62500)⟩,
   ⟨areaIndex (1,2,3),true,(18281/62500)⟩, ⟨areaIndex (0,3,4),true,(32113/100000)⟩, ⟨areaIndex (0,2,4),true,(29603/62500)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 36, 211, 212, 217, 18, 215],⟨areaIndex (3,8,9),true,(102473/1000000)⟩⟩, .regular ⟨.polynomial 32,[5, 15, 229],⟨areaIndex (0,2,3),true,(385573/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 234, 230],⟨areaIndex (1,2,3),true,(58503/200000)⟩⟩, .regular ⟨.polynomial 21,[231, 227, 9],⟨areaIndex (2,3,4),true,(171533/500000)⟩⟩,
   .regular ⟨.polynomial 22,[232, 225, 9],⟨areaIndex (2,3,8),true,(161139/500000)⟩⟩, .regular ⟨.polynomial 33,[3, 229, 16, 233, 45],⟨areaIndex (0,2,7),true,(35097/250000)⟩⟩,
   .regular ⟨.polynomial 35,[3, 50, 14, 2, 192],⟨areaIndex (1,2,4),true,(156979/500000)⟩⟩, .regular ⟨.polynomial 38,[4, 228, 7, 235, 35],⟨areaIndex (1,2,7),true,(26641/250000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 225, 18, 234, 48],⟨areaIndex (0,3,9),true,(28867/250000)⟩⟩, .regular ⟨.polynomial 39,[242, 224, 241, 27, 42],⟨areaIndex (1,3,9),true,(9921/62500)⟩⟩,
   .regular ⟨.polynomial 37,[259, 239, 26, 18, 217],⟨areaIndex (0,2,5),true,(98409/1000000)⟩⟩, .regular ⟨.polynomial 25,[0, 227, 250, 240, 12],⟨areaIndex (0,3,5),true,(139089/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(139089/1000000)⟩, ⟨areaIndex (0,2,5),true,(98409/1000000)⟩, ⟨areaIndex (1,3,9),true,(9921/62500)⟩,
   ⟨areaIndex (0,3,9),true,(28867/250000)⟩, ⟨areaIndex (1,2,7),true,(26641/250000)⟩, ⟨areaIndex (1,2,4),true,(156979/500000)⟩,
   ⟨areaIndex (0,2,7),true,(35097/250000)⟩, ⟨areaIndex (2,3,8),true,(161139/500000)⟩, ⟨areaIndex (2,3,4),true,(171533/500000)⟩,
   ⟨areaIndex (1,2,3),true,(58503/200000)⟩, ⟨areaIndex (0,2,3),true,(385573/1000000)⟩, ⟨areaIndex (3,8,9),true,(102473/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 27,[0, 235, 228, 23, 251, 8, 19],⟨areaIndex (0,3,8),true,(135287/1000000)⟩⟩, .regular ⟨.polynomial 28,[228, 24, 250, 9, 4, 237, 56],⟨areaIndex (0,3,7),true,(152309/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[25, 230, 237, 2, 255, 243, 218],⟨areaIndex (0,2,8),true,(71941/250000)⟩⟩, .regular ⟨.polynomial 29,[9, 1, 243],⟨areaIndex (0,2,3),true,(385697/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[1, 257, 239],⟨areaIndex (0,2,4),true,(118441/250000)⟩⟩, .regular ⟨.polynomial 30,[4, 258, 235],⟨areaIndex (0,3,4),true,(321287/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 250, 246],⟨areaIndex (1,2,3),true,(73141/250000)⟩⟩, .regular ⟨.polynomial 15,[0],⟨areaIndex (1,2,5),true,(73141/250000)⟩⟩,
   .regular ⟨.polynomial 17,[16],⟨areaIndex (2,4,5),false,(328467/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[230, 241, 258, 15, 3, 17, 238],⟨areaIndex (3,4,7),true,(78551/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[231, 242, 259, 16, 9, 17, 21],⟨areaIndex (3,7,8),true,(5453/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[63, 1, 247, 251, 7, 6],⟨areaIndex (0,2,7),true,(140427/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(140427/1000000)⟩, ⟨areaIndex (3,7,8),true,(5453/40000)⟩, ⟨areaIndex (3,4,7),true,(78551/500000)⟩,
   ⟨areaIndex (2,4,5),false,(328467/500000)⟩, ⟨areaIndex (1,2,5),true,(73141/250000)⟩, ⟨areaIndex (1,2,3),true,(73141/250000)⟩,
   ⟨areaIndex (0,3,4),true,(321287/1000000)⟩, ⟨areaIndex (0,2,4),true,(118441/250000)⟩, ⟨areaIndex (0,2,3),true,(385697/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(71941/250000)⟩, ⟨areaIndex (0,3,7),true,(152309/1000000)⟩, ⟨areaIndex (0,3,8),true,(135287/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[64, 2, 248, 252, 3, 228],⟨areaIndex (4,5,7),false,(25331/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,2, false⟩,[53, 2, 246, 253, 6, 25],⟨areaIndex (1,2,7),true,(26643/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[5, 238, 78, 249, 5],⟨areaIndex (2,5,8),false,(235467/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[231, 239, 243, 245, 8, 20, 7],⟨areaIndex (1,2,8),true,(59523/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 64, 239, 240, 245, 46, 243],⟨areaIndex (3,8,9),true,(51237/500000)⟩⟩, .regular ⟨.polynomial 32,[5, 15, 257],⟨areaIndex (0,2,3),true,(48217/125000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 262, 258],⟨areaIndex (1,2,3),true,(73143/250000)⟩⟩, .regular ⟨.polynomial 21,[259, 255, 9],⟨areaIndex (2,3,4),true,(171551/500000)⟩⟩,
   .regular ⟨.polynomial 22,[260, 253, 9],⟨areaIndex (2,3,8),true,(12893/40000)⟩⟩, .regular ⟨.polynomial 33,[3, 257, 16, 261, 73],⟨areaIndex (0,2,7),true,(70217/500000)⟩⟩,
   .regular ⟨.polynomial 35,[3, 78, 14, 2, 220],⟨areaIndex (1,2,4),true,(314039/1000000)⟩⟩, .regular ⟨.polynomial 38,[4, 256, 7, 263, 63],⟨areaIndex (1,2,7),true,(3331/31250)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(3331/31250)⟩, ⟨areaIndex (1,2,4),true,(314039/1000000)⟩, ⟨areaIndex (0,2,7),true,(70217/500000)⟩,
   ⟨areaIndex (2,3,8),true,(12893/40000)⟩, ⟨areaIndex (2,3,4),true,(171551/500000)⟩, ⟨areaIndex (1,2,3),true,(73143/250000)⟩,
   ⟨areaIndex (0,2,3),true,(48217/125000)⟩, ⟨areaIndex (3,8,9),true,(51237/500000)⟩, ⟨areaIndex (1,2,8),true,(59523/200000)⟩,
   ⟨areaIndex (2,5,8),false,(235467/500000)⟩, ⟨areaIndex (1,2,7),true,(26643/250000)⟩, ⟨areaIndex (4,5,7),false,(25331/50000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 36,[6, 253, 18, 262, 76],⟨areaIndex (0,3,9),true,(361/3125)⟩⟩, .regular ⟨.polynomial 37,[286, 266, 25, 17, 244],⟨areaIndex (0,2,5),true,(98457/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[0, 254, 277, 267, 11],⟨areaIndex (0,3,5),true,(139131/1000000)⟩⟩, .regular ⟨.polynomial 27,[0, 262, 255, 22, 278, 7, 18],⟨areaIndex (0,3,8),true,(135337/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[255, 23, 277, 8, 3, 264, 83],⟨areaIndex (0,3,7),true,(76171/500000)⟩⟩, .regular ⟨.polynomial 7,[24, 257, 264, 2, 282, 270, 245],⟨areaIndex (0,2,8),true,(287801/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 1, 270],⟨areaIndex (0,2,3),true,(24111/62500)⟩⟩, .regular ⟨.polynomial 9,[1, 284, 266],⟨areaIndex (0,2,4),true,(473801/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 285, 262],⟨areaIndex (0,3,4),true,(321337/1000000)⟩⟩, .regular ⟨.polynomial 31,[9, 277, 273],⟨areaIndex (1,2,3),true,(18287/62500)⟩⟩,
   .regular ⟨.polynomial 15,[0],⟨areaIndex (1,2,5),true,(18287/62500)⟩⟩, .regular ⟨.polynomial 17,[15],⟨areaIndex (2,4,5),false,(328449/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(328449/500000)⟩, ⟨areaIndex (1,2,5),true,(18287/62500)⟩, ⟨areaIndex (1,2,3),true,(18287/62500)⟩,
   ⟨areaIndex (0,3,4),true,(321337/1000000)⟩, ⟨areaIndex (0,2,4),true,(473801/1000000)⟩, ⟨areaIndex (0,2,3),true,(24111/62500)⟩,
   ⟨areaIndex (0,2,8),true,(287801/1000000)⟩, ⟨areaIndex (0,3,7),true,(76171/500000)⟩, ⟨areaIndex (0,3,8),true,(135337/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(139131/1000000)⟩, ⟨areaIndex (0,2,5),true,(98457/1000000)⟩, ⟨areaIndex (0,3,9),true,(361/3125)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[257, 268, 285, 14, 3, 16, 265],⟨areaIndex (3,4,7),true,(157113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[258, 269, 286, 15, 9, 16, 20],⟨areaIndex (3,7,8),true,(136339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[90, 1, 274, 278, 7, 6],⟨areaIndex (0,2,7),true,(70223/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[91, 2, 275, 279, 3, 255],⟨areaIndex (4,5,7),false,(126649/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,2, false⟩,[80, 2, 273, 280, 6, 24],⟨areaIndex (1,2,7),true,(21319/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[5, 265, 105, 276, 5],⟨areaIndex (2,5,8),false,(235449/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[258, 266, 270, 272, 8, 19, 7],⟨areaIndex (1,2,8),true,(59531/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 91, 266, 267, 272, 73, 270],⟨areaIndex (3,8,9),true,(4099/40000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 15, 284],⟨areaIndex (0,2,3),true,(96447/250000)⟩⟩, .regular ⟨.polynomial 20,[4, 289, 285],⟨areaIndex (1,2,3),true,(58519/200000)⟩⟩,
   .regular ⟨.polynomial 21,[286, 282, 9],⟨areaIndex (2,3,4),true,(343113/1000000)⟩⟩, .regular ⟨.polynomial 22,[287, 280, 9],⟨areaIndex (2,3,8),true,(322339/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(322339/1000000)⟩, ⟨areaIndex (2,3,4),true,(343113/1000000)⟩, ⟨areaIndex (1,2,3),true,(58519/200000)⟩,
   ⟨areaIndex (0,2,3),true,(96447/250000)⟩, ⟨areaIndex (3,8,9),true,(4099/40000)⟩, ⟨areaIndex (1,2,8),true,(59531/200000)⟩,
   ⟨areaIndex (2,5,8),false,(235449/500000)⟩, ⟨areaIndex (1,2,7),true,(21319/200000)⟩, ⟨areaIndex (4,5,7),false,(126649/250000)⟩,
   ⟨areaIndex (0,2,7),true,(70223/500000)⟩, ⟨areaIndex (3,7,8),true,(136339/1000000)⟩, ⟨areaIndex (3,4,7),true,(157113/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 33,[3, 284, 16, 288, 100],⟨areaIndex (0,2,7),true,(4389/31250)⟩⟩, .regular ⟨.polynomial 35,[3, 105, 14, 2, 247],⟨areaIndex (1,2,4),true,(314071/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 283, 7, 290, 90],⟨areaIndex (1,2,7),true,(106603/1000000)⟩⟩, .regular ⟨.polynomial 37,[312, 292, 24, 16, 270],⟨areaIndex (0,2,5),true,(49237/500000)⟩⟩,
   .regular ⟨.polynomial 25,[0, 280, 303, 293, 10],⟨areaIndex (0,3,5),true,(27829/200000)⟩⟩, .regular ⟨.polynomial 27,[0, 288, 281, 21, 304, 6, 17],⟨areaIndex (0,3,8),true,(135353/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[22, 282, 289, 1, 307, 295, 270],⟨areaIndex (0,2,8),true,(287813/1000000)⟩⟩, .regular ⟨.polynomial 9,[0, 308, 290],⟨areaIndex (0,2,4),true,(473813/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[2, 309, 286],⟨areaIndex (0,3,4),true,(321353/1000000)⟩⟩, .regular ⟨.polynomial 31,[6, 301, 297],⟨areaIndex (1,2,3),true,(292603/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[0],⟨areaIndex (1,2,5),true,(292603/1000000)⟩⟩, .regular ⟨.polynomial 17,[12],⟨areaIndex (2,4,5),false,(656887/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(656887/1000000)⟩, ⟨areaIndex (1,2,5),true,(292603/1000000)⟩, ⟨areaIndex (1,2,3),true,(292603/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(321353/1000000)⟩, ⟨areaIndex (0,2,4),true,(473813/1000000)⟩, ⟨areaIndex (0,2,8),true,(287813/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(135353/1000000)⟩, ⟨areaIndex (0,3,5),true,(27829/200000)⟩, ⟨areaIndex (0,2,5),true,(49237/500000)⟩,
   ⟨areaIndex (1,2,7),true,(106603/1000000)⟩, ⟨areaIndex (1,2,4),true,(314071/1000000)⟩, ⟨areaIndex (0,2,7),true,(4389/31250)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[281, 292, 309, 11, 3, 13, 289],⟨areaIndex (3,4,7),true,(157117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[282, 293, 310, 12, 7, 13, 17],⟨areaIndex (3,7,8),true,(136343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,2, false⟩,[102, 0, 295, 302, 4, 19],⟨areaIndex (1,2,7),true,(21321/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[3, 287, 127, 298, 3],⟨areaIndex (2,5,8),false,(470887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[280, 288, 292, 294, 6, 14, 5],⟨areaIndex (1,2,8),true,(297671/1000000)⟩⟩, .regular ⟨.polynomial 20,[2, 309, 305],⟨areaIndex (1,2,3),true,(58521/200000)⟩⟩,
   .regular ⟨.polynomial 21,[306, 302, 5],⟨areaIndex (2,3,4),true,(343117/1000000)⟩⟩, .regular ⟨.polynomial 38,[1, 300, 2, 307, 107],⟨areaIndex (1,2,7),true,(6663/62500)⟩⟩,
   .regular ⟨.polynomial 37,[329, 309, 15, 9, 287],⟨areaIndex (0,2,5),true,(98479/1000000)⟩⟩, .regular ⟨.polynomial 25,[0, 297, 320, 310, 5],⟨areaIndex (0,3,5),true,(139149/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 305, 298, 14, 321, 3, 10],⟨areaIndex (0,3,8),true,(67679/500000)⟩⟩, .regular ⟨.polynomial 30,[0, 324, 301],⟨areaIndex (0,3,4),true,(160679/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(160679/500000)⟩, ⟨areaIndex (0,3,8),true,(67679/500000)⟩, ⟨areaIndex (0,3,5),true,(139149/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(98479/1000000)⟩, ⟨areaIndex (1,2,7),true,(6663/62500)⟩, ⟨areaIndex (2,3,4),true,(343117/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(58521/200000)⟩, ⟨areaIndex (1,2,8),true,(297671/1000000)⟩, ⟨areaIndex (2,5,8),false,(470887/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(21321/200000)⟩, ⟨areaIndex (3,7,8),true,(136343/1000000)⟩, ⟨areaIndex (3,4,7),true,(157117/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 31,[4, 316, 312],⟨areaIndex (1,2,3),true,(4572/15625)⟩⟩, .regular ⟨.polynomial 40,[1],⟨areaIndex (0,1,3),false,(339321/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(339321/500000)⟩, ⟨areaIndex (1,2,3),true,(4572/15625)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),false,(339321/500000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(4572/15625)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(9921/62500)⟩, ⟨areaIndex (2,3,4),true,(343117/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(569189/1000000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (3,5,7),false,(219903/500000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state24.contains) = true := by decide +kernel
  intro e he
  exact hb25 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpmpStage0
