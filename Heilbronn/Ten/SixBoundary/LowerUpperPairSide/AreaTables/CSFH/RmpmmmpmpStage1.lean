module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmpmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpmpStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((60449/500000),(360921/500000)), ((105781/1000000),(186629/500000)), ((27757/62500),(874993/1000000)), ((606119/1000000),(172959/200000)), ((142163/1000000),(795151/1000000)), ((606119/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((385281/1000000),(874983/1000000)), ((166313/1000000),(639891/1000000)), ((199293/1000000),(672413/1000000)), ((699119/1000000),(907/1000)), ((71/100),(1)), ((60449/500000),(687343/1000000))]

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
  [⟨areaIndex (3,4,5),false,(393881/1000000)⟩, ⟨areaIndex (2,3,4),false,(163402397091/200000000000)⟩, ⟨areaIndex (1,4,5),false,(795151/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(197139575979/200000000000)⟩, ⟨areaIndex (1,2,3),false,(33260534577/50000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,3),false,(846924874329/1000000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(606119/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,4,5),true,(63916410729/500000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606119/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(123975591767/1000000000000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(21024404297/62500000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (393881/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (163402397091/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (795151/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (197139575979/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (33260534577/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (846924874329/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (606119/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (63916410729/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606119/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (123975591767/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (21024404297/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨5,0,1,3,4⟩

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

def relation9 : Relation := .six 7 9 0 2 3 4

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,2,4,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,4,8,9)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,4,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,4,7,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (4,5,7,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def terms15 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def relation20 : Relation := .fan (0,2,9) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (0,4,9) 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .fan (1,2,3) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (2,3,4) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,3,8) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,4,5) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 2 4 0 3 5 8

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 2 4 0 3 7 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,2,3,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,3,4,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,2,3,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,2,3) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨9,0,3,4,7⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨2,1,3,7,8⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def terms42 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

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
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   clause15_holds S hbox hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   clause42_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[41, 36, 19],⟨areaIndex (0,2,4),true,(12399/40000)⟩⟩, .regular ⟨.polynomial 1,[30, 25, 29, 26, 5],⟨areaIndex (3,5,7),true,(169477/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[27, 16, 24, 18, 3],⟨areaIndex (3,5,9),true,(6297/62500)⟩⟩, .regular ⟨.polynomial 3,[48, 19, 40, 32, 5],⟨areaIndex (0,3,5),true,(51761/500000)⟩⟩,
   .regular ⟨.polynomial 4,[33, 13, 31, 17, 4],⟨areaIndex (1,5,8),true,(86647/500000)⟩⟩, .regular ⟨.polynomial 5,[30, 14, 26, 18, 5],⟨areaIndex (2,5,8),true,(208987/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 15, 19, 16, 6],⟨areaIndex (5,7,8),true,(10589/100000)⟩⟩, .regular ⟨.polynomial 7,[6, 20, 26, 3, 43, 32, 7],⟨areaIndex (0,2,8),true,(240743/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[44, 5, 15, 4, 43, 21, 8],⟨areaIndex (0,8,9),true,(57053/500000)⟩⟩, .regular ⟨.polynomial 9,[35, 41, 49, 26, 8, 21, 15],⟨areaIndex (4,7,9),true,(95311/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 46, 29],⟨areaIndex (0,2,4),true,(426743/1000000)⟩⟩, .regular ⟨.polynomial 11,[47, 2, 18],⟨areaIndex (0,4,9),true,(150053/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(150053/500000)⟩, ⟨areaIndex (0,2,4),true,(426743/1000000)⟩, ⟨areaIndex (4,7,9),true,(95311/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(57053/500000)⟩, ⟨areaIndex (0,2,8),true,(240743/1000000)⟩, ⟨areaIndex (5,7,8),true,(10589/100000)⟩,
   ⟨areaIndex (2,5,8),true,(208987/1000000)⟩, ⟨areaIndex (1,5,8),true,(86647/500000)⟩, ⟨areaIndex (0,3,5),true,(51761/500000)⟩,
   ⟨areaIndex (3,5,9),true,(6297/62500)⟩, ⟨areaIndex (3,5,7),true,(169477/1000000)⟩, ⟨areaIndex (0,2,4),true,(12399/40000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[31, 6, 21],⟨areaIndex (2,4,5),true,(394987/1000000)⟩⟩, .regular ⟨.polynomial 13,[33, 30, 3],⟨areaIndex (2,4,9),true,(281311/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[23, 22, 7],⟨areaIndex (4,5,7),true,(29189/100000)⟩⟩, .regular ⟨.polynomial 15,[2],⟨areaIndex (2,4,9),false,(605013/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[2],⟨areaIndex (2,4,5),false,(718689/1000000)⟩⟩, .support 16 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [2, 17] ⟨areaIndex (3,5,7),true,(11219/62500)⟩,
   .regular ⟨.polynomial 17,[49],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 18,[35],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 19,[7],⟨areaIndex (2,3,4),false,(605013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[26, 38, 53, 63, 61, 47, 35],⟨areaIndex (3,4,7),true,(2857/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[27, 39, 54, 64, 61, 45, 33],⟨areaIndex (3,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[27, 47, 51, 53, 18, 17, 36],⟨areaIndex (5,7,8),true,(120441/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(120441/1000000)⟩, ⟨areaIndex (3,7,8),true,(4717/40000)⟩, ⟨areaIndex (3,4,7),true,(2857/20000)⟩,
   ⟨areaIndex (2,3,4),false,(605013/1000000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (3,5,7),true,(11219/62500)⟩, ⟨areaIndex (2,4,5),false,(718689/1000000)⟩, ⟨areaIndex (2,4,9),false,(605013/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(29189/100000)⟩, ⟨areaIndex (2,4,9),true,(281311/1000000)⟩, ⟨areaIndex (2,4,5),true,(394987/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[3, 2, 44, 48, 68, 13],⟨areaIndex (0,2,7),true,(23461/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[4, 3, 45, 49, 50, 12],⟨areaIndex (2,5,7),true,(30777/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[6, 8, 0, 50, 57, 7],⟨areaIndex (1,2,7),true,(19107/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[7, 9, 1, 51, 10, 27],⟨areaIndex (4,5,7),false,(556663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[11, 37, 22, 47, 11],⟨areaIndex (2,5,8),false,(532689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[29, 38, 42, 44, 67, 17, 62],⟨areaIndex (0,8,9),true,(1419/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[30, 39, 43, 45, 55, 17],⟨areaIndex (2,5,8),true,(236373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 7, 39, 40, 45, 28, 43],⟨areaIndex (3,8,9),true,(18859/200000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 64, 49],⟨areaIndex (0,2,9),true,(60661/200000)⟩⟩, .regular ⟨.polynomial 21,[69, 3, 40],⟨areaIndex (0,4,9),true,(3279/10000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 62, 58],⟨areaIndex (1,2,3),true,(56307/200000)⟩⟩, .regular ⟨.polynomial 23,[59, 55, 13],⟨areaIndex (2,3,4),true,(6577/20000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(6577/20000)⟩, ⟨areaIndex (1,2,3),true,(56307/200000)⟩, ⟨areaIndex (0,4,9),true,(3279/10000)⟩,
   ⟨areaIndex (0,2,9),true,(60661/200000)⟩, ⟨areaIndex (3,8,9),true,(18859/200000)⟩, ⟨areaIndex (2,5,8),true,(236373/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(1419/10000)⟩, ⟨areaIndex (2,5,8),false,(532689/1000000)⟩, ⟨areaIndex (4,5,7),false,(556663/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(19107/200000)⟩, ⟨areaIndex (2,5,7),true,(30777/200000)⟩, ⟨areaIndex (0,2,7),true,(23461/200000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 24,[60, 54, 13],⟨areaIndex (2,3,8),true,(12157/40000)⟩⟩, .regular ⟨.polynomial 25,[56, 6, 46],⟨areaIndex (2,4,5),true,(422373/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 12, 19, 62, 18],⟨areaIndex (1,2,7),true,(24019/250000)⟩⟩, .regular ⟨.polynomial 2,[64, 53, 61, 55, 18],⟨areaIndex (3,5,9),true,(17007/125000)⟩⟩,
   .regular ⟨.polynomial 27,[83, 53, 74, 65, 11],⟨areaIndex (0,3,5),true,(15257/125000)⟩⟩, .regular ⟨.polynomial 5,[66, 50, 3, 54, 41],⟨areaIndex (2,5,8),true,(242839/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 56, 8, 64, 26],⟨areaIndex (0,3,9),true,(48513/500000)⟩⟩, .regular ⟨.polynomial 29,[2, 62, 56, 32, 77, 7, 26],⟨areaIndex (0,3,8),true,(113569/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[56, 33, 76, 8, 1, 64, 28],⟨areaIndex (0,3,7),true,(6553/50000)⟩⟩, .regular ⟨.polynomial 7,[34, 58, 64, 4, 81, 70, 45],⟨areaIndex (0,2,8),true,(272689/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[21, 1, 70],⟨areaIndex (0,2,3),true,(68273/200000)⟩⟩, .regular ⟨.polynomial 10,[1, 83, 66],⟨areaIndex (0,2,4),true,(458689/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(458689/1000000)⟩, ⟨areaIndex (0,2,3),true,(68273/200000)⟩, ⟨areaIndex (0,2,8),true,(272689/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(6553/50000)⟩, ⟨areaIndex (0,3,8),true,(113569/1000000)⟩, ⟨areaIndex (0,3,9),true,(48513/500000)⟩,
   ⟨areaIndex (2,5,8),true,(242839/1000000)⟩, ⟨areaIndex (0,3,5),true,(15257/125000)⟩, ⟨areaIndex (3,5,9),true,(17007/125000)⟩,
   ⟨areaIndex (1,2,7),true,(24019/250000)⟩, ⟨areaIndex (2,4,5),true,(422373/1000000)⟩, ⟨areaIndex (2,3,8),true,(12157/40000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[4, 84, 63],⟨areaIndex (0,3,4),true,(299569/1000000)⟩⟩, .regular ⟨.polynomial 33,[10, 77, 73],⟨areaIndex (1,2,3),true,(70519/250000)⟩⟩,
   .regular ⟨.polynomial 12,[69, 8, 59],⟨areaIndex (2,4,5),true,(428839/1000000)⟩⟩, .regular ⟨.polynomial 15,[0],⟨areaIndex (2,4,9),false,(571161/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (1,2,5),true,(70519/250000)⟩⟩, .regular ⟨.polynomial 19,[17],⟨areaIndex (2,4,5),false,(13423/20000)⟩⟩,
   .regular ⟨.polynomial 19,[3],⟨areaIndex (2,3,4),false,(571161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[60, 72, 87, 30, 6, 19, 69],⟨areaIndex (3,4,7),true,(76143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[61, 73, 88, 31, 15, 81, 16],⟨areaIndex (3,5,7),true,(189289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[62, 74, 89, 32, 13, 20, 25],⟨areaIndex (3,7,8),true,(124969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[62, 82, 86, 19, 53, 16, 71],⟨areaIndex (5,7,8),true,(125173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 3, 79, 83, 12, 11],⟨areaIndex (0,2,7),true,(130269/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(130269/1000000)⟩, ⟨areaIndex (5,7,8),true,(125173/1000000)⟩, ⟨areaIndex (3,7,8),true,(124969/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(189289/1000000)⟩, ⟨areaIndex (3,4,7),true,(76143/500000)⟩, ⟨areaIndex (2,3,4),false,(571161/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(13423/20000)⟩, ⟨areaIndex (1,2,5),true,(70519/250000)⟩, ⟨areaIndex (2,4,9),false,(571161/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(428839/1000000)⟩, ⟨areaIndex (1,2,3),true,(70519/250000)⟩, ⟨areaIndex (0,3,4),true,(299569/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 4, 80, 84, 85, 9],⟨areaIndex (2,5,7),true,(84259/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[6, 5, 81, 85, 7, 61],⟨areaIndex (4,5,7),false,(516723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[7, 6, 82, 86, 10, 76],⟨areaIndex (4,7,9),false,(370019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[43, 6, 2, 87, 13, 10],⟨areaIndex (1,2,7),true,(102313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[10, 73, 22, 83, 10],⟨areaIndex (2,5,8),false,(9703/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[65, 74, 78, 80, 22, 31, 98],⟨areaIndex (0,8,9),true,(149413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[66, 75, 79, 81, 91, 15],⟨areaIndex (2,5,8),true,(48873/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[5, 8, 75, 76, 81, 27, 79],⟨areaIndex (3,8,9),true,(100749/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 23, 92],⟨areaIndex (0,2,3),true,(354329/1000000)⟩⟩, .regular ⟨.polynomial 21,[105, 3, 76],⟨areaIndex (0,4,9),true,(335413/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 98, 94],⟨areaIndex (1,2,3),true,(288313/1000000)⟩⟩, .regular ⟨.polynomial 23,[95, 91, 15],⟨areaIndex (2,3,4),true,(169143/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(169143/500000)⟩, ⟨areaIndex (1,2,3),true,(288313/1000000)⟩, ⟨areaIndex (0,4,9),true,(335413/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(354329/1000000)⟩, ⟨areaIndex (3,8,9),true,(100749/1000000)⟩, ⟨areaIndex (2,5,8),true,(48873/200000)⟩,
   ⟨areaIndex (0,8,9),true,(149413/1000000)⟩, ⟨areaIndex (2,5,8),false,(9703/20000)⟩, ⟨areaIndex (1,2,7),true,(102313/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(370019/1000000)⟩, ⟨areaIndex (4,5,7),false,(516723/1000000)⟩, ⟨areaIndex (2,5,7),true,(84259/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 24,[96, 90, 14],⟨areaIndex (2,3,8),true,(310969/1000000)⟩⟩, .regular ⟨.polynomial 25,[92, 6, 82],⟨areaIndex (2,4,5),true,(86073/200000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 94, 26, 98, 19],⟨areaIndex (0,2,7),true,(6619/50000)⟩⟩, .regular ⟨.polynomial 26,[4, 14, 22, 99, 55],⟨areaIndex (1,2,7),true,(103771/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[101, 90, 98, 92, 21],⟨areaIndex (3,5,9),true,(3603/25000)⟩⟩, .regular ⟨.polynomial 27,[120, 90, 111, 102, 12],⟨areaIndex (0,3,5),true,(2094/15625)⟩⟩,
   .regular ⟨.polynomial 5,[103, 87, 4, 91, 78],⟨areaIndex (2,5,8),true,(122363/500000)⟩⟩, .regular ⟨.polynomial 36,[9, 91, 111, 93, 16],⟨areaIndex (0,3,9),true,(26919/250000)⟩⟩,
   .regular ⟨.polynomial 29,[2, 99, 93, 32, 114, 8, 26],⟨areaIndex (0,3,8),true,(25801/200000)⟩⟩, .regular ⟨.polynomial 30,[93, 33, 113, 9, 1, 101, 29],⟨areaIndex (0,3,7),true,(1473/10000)⟩⟩,
   .regular ⟨.polynomial 7,[34, 95, 101, 4, 118, 107, 82],⟨areaIndex (0,2,8),true,(17691/62500)⟩⟩, .regular ⟨.polynomial 31,[8, 1, 107],⟨areaIndex (0,2,3),true,(9317/25000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(9317/25000)⟩, ⟨areaIndex (0,2,8),true,(17691/62500)⟩, ⟨areaIndex (0,3,7),true,(1473/10000)⟩,
   ⟨areaIndex (0,3,8),true,(25801/200000)⟩, ⟨areaIndex (0,3,9),true,(26919/250000)⟩, ⟨areaIndex (2,5,8),true,(122363/500000)⟩,
   ⟨areaIndex (0,3,5),true,(2094/15625)⟩, ⟨areaIndex (3,5,9),true,(3603/25000)⟩, ⟨areaIndex (1,2,7),true,(103771/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(6619/50000)⟩, ⟨areaIndex (2,4,5),true,(86073/200000)⟩, ⟨areaIndex (2,3,8),true,(310969/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 10,[1, 120, 103],⟨areaIndex (0,2,4),true,(7329/15625)⟩⟩, .regular ⟨.polynomial 32,[4, 121, 100],⟨areaIndex (0,3,4),true,(63001/200000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 114, 110],⟨areaIndex (1,2,3),true,(289771/1000000)⟩⟩, .regular ⟨.polynomial 12,[106, 8, 96],⟨areaIndex (2,4,5),true,(215363/500000)⟩⟩,
   .regular ⟨.polynomial 15,[0],⟨areaIndex (2,4,9),false,(284637/500000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (1,2,5),true,(289771/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[18],⟨areaIndex (2,4,5),false,(330857/500000)⟩⟩, .regular ⟨.polynomial 19,[3],⟨areaIndex (2,3,4),false,(284637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[97, 109, 124, 17, 6, 20, 106],⟨areaIndex (3,4,7),true,(155619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[98, 110, 125, 18, 15, 118, 16],⟨areaIndex (3,5,7),true,(199207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[99, 111, 126, 19, 13, 21, 26],⟨areaIndex (3,7,8),true,(66353/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[99, 119, 123, 19, 90, 16, 108],⟨areaIndex (5,7,8),true,(125437/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(125437/1000000)⟩, ⟨areaIndex (3,7,8),true,(66353/500000)⟩, ⟨areaIndex (3,5,7),true,(199207/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(155619/1000000)⟩, ⟨areaIndex (2,3,4),false,(284637/500000)⟩, ⟨areaIndex (2,4,5),false,(330857/500000)⟩,
   ⟨areaIndex (1,2,5),true,(289771/1000000)⟩, ⟨areaIndex (2,4,9),false,(284637/500000)⟩, ⟨areaIndex (2,4,5),true,(215363/500000)⟩,
   ⟨areaIndex (1,2,3),true,(289771/1000000)⟩, ⟨areaIndex (0,3,4),true,(63001/200000)⟩, ⟨areaIndex (0,2,4),true,(7329/15625)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 3, 116, 120, 12, 11],⟨areaIndex (0,2,7),true,(137511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 4, 117, 121, 122, 9],⟨areaIndex (2,5,7),true,(33877/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[6, 5, 118, 122, 7, 98],⟨areaIndex (4,5,7),false,(254929/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[79, 5, 1, 123, 12, 9],⟨areaIndex (1,2,7),true,(26363/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[9, 109, 21, 119, 9],⟨areaIndex (2,5,8),false,(237857/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[101, 110, 114, 116, 126, 13],⟨areaIndex (2,5,8),true,(244811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 6, 110, 111, 116, 25, 114],⟨areaIndex (3,8,9),true,(25581/250000)⟩⟩, .regular ⟨.polynomial 34,[6, 21, 127],⟨areaIndex (0,2,3),true,(377811/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 132, 128],⟨areaIndex (1,2,3),true,(72863/250000)⟩⟩, .regular ⟨.polynomial 23,[129, 125, 12],⟨areaIndex (2,3,4),true,(341619/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[130, 124, 11],⟨areaIndex (2,3,8),true,(159353/500000)⟩⟩, .regular ⟨.polynomial 25,[126, 5, 116],⟨areaIndex (2,4,5),true,(430811/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(430811/1000000)⟩, ⟨areaIndex (2,3,8),true,(159353/500000)⟩, ⟨areaIndex (2,3,4),true,(341619/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(72863/250000)⟩, ⟨areaIndex (0,2,3),true,(377811/1000000)⟩, ⟨areaIndex (3,8,9),true,(25581/250000)⟩,
   ⟨areaIndex (2,5,8),true,(244811/1000000)⟩, ⟨areaIndex (2,5,8),false,(237857/500000)⟩, ⟨areaIndex (1,2,7),true,(26363/250000)⟩,
   ⟨areaIndex (4,5,7),false,(254929/500000)⟩, ⟨areaIndex (2,5,7),true,(33877/200000)⟩, ⟨areaIndex (0,2,7),true,(137511/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 35,[4, 128, 23, 132, 16],⟨areaIndex (0,2,7),true,(138349/1000000)⟩⟩, .regular ⟨.polynomial 37,[4, 1, 19, 3, 89],⟨areaIndex (1,2,4),true,(62289/200000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 12, 20, 134, 90],⟨areaIndex (1,2,7),true,(105847/1000000)⟩⟩, .regular ⟨.polynomial 38,[7, 125, 25, 133, 19],⟨areaIndex (0,3,9),true,(56591/500000)⟩⟩,
   .regular ⟨.polynomial 2,[137, 126, 134, 128, 20],⟨areaIndex (3,5,9),true,(72299/500000)⟩⟩, .regular ⟨.polynomial 39,[158, 138, 35, 23, 116],⟨areaIndex (0,2,5),true,(12073/125000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 127, 148, 139, 13],⟨areaIndex (0,3,5),true,(1099/8000)⟩⟩, .regular ⟨.polynomial 5,[140, 124, 7, 128, 115],⟨areaIndex (2,5,8),true,(244831/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[1, 135, 129, 31, 150, 10, 25],⟨areaIndex (0,3,8),true,(66621/500000)⟩⟩, .regular ⟨.polynomial 30,[129, 32, 149, 11, 5, 137, 28],⟨areaIndex (0,3,7),true,(75463/500000)⟩⟩,
   .regular ⟨.polynomial 7,[33, 131, 137, 3, 154, 143, 118],⟨areaIndex (0,2,8),true,(286297/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 1, 143],⟨areaIndex (0,2,3),true,(15291/40000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(15291/40000)⟩, ⟨areaIndex (0,2,8),true,(286297/1000000)⟩, ⟨areaIndex (0,3,7),true,(75463/500000)⟩,
   ⟨areaIndex (0,3,8),true,(66621/500000)⟩, ⟨areaIndex (2,5,8),true,(244831/1000000)⟩, ⟨areaIndex (0,3,5),true,(1099/8000)⟩,
   ⟨areaIndex (0,2,5),true,(12073/125000)⟩, ⟨areaIndex (3,5,9),true,(72299/500000)⟩, ⟨areaIndex (0,3,9),true,(56591/500000)⟩,
   ⟨areaIndex (1,2,7),true,(105847/1000000)⟩, ⟨areaIndex (1,2,4),true,(62289/200000)⟩, ⟨areaIndex (0,2,7),true,(138349/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 10,[1, 156, 139],⟨areaIndex (0,2,4),true,(472297/1000000)⟩⟩, .regular ⟨.polynomial 32,[4, 157, 136],⟨areaIndex (0,3,4),true,(159621/500000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 150, 146],⟨areaIndex (1,2,3),true,(291847/1000000)⟩⟩, .regular ⟨.polynomial 12,[142, 7, 132],⟨areaIndex (2,4,5),true,(430831/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[0],⟨areaIndex (2,4,9),false,(569169/1000000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (1,2,5),true,(291847/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[20],⟨areaIndex (2,4,5),false,(658381/1000000)⟩⟩, .regular ⟨.polynomial 19,[3],⟨areaIndex (2,3,4),false,(569169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[133, 145, 160, 19, 6, 22, 142],⟨areaIndex (3,4,7),true,(78317/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[134, 146, 161, 20, 14, 154, 16],⟨areaIndex (3,5,7),true,(201629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[135, 147, 162, 21, 13, 23, 27],⟨areaIndex (3,7,8),true,(135463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[135, 155, 159, 20, 126, 15, 144],⟨areaIndex (5,7,8),true,(31363/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(31363/250000)⟩, ⟨areaIndex (3,7,8),true,(135463/1000000)⟩, ⟨areaIndex (3,5,7),true,(201629/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(78317/500000)⟩, ⟨areaIndex (2,3,4),false,(569169/1000000)⟩, ⟨areaIndex (2,4,5),false,(658381/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(291847/1000000)⟩, ⟨areaIndex (2,4,9),false,(569169/1000000)⟩, ⟨areaIndex (2,4,5),true,(430831/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(291847/1000000)⟩, ⟨areaIndex (0,3,4),true,(159621/500000)⟩, ⟨areaIndex (0,2,4),true,(472297/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 3, 152, 156, 12, 11],⟨areaIndex (0,2,7),true,(139633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 4, 153, 157, 158, 9],⟨areaIndex (2,5,7),true,(169433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[6, 5, 154, 158, 7, 134],⟨areaIndex (4,5,7),false,(253793/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[115, 5, 1, 159, 12, 9],⟨areaIndex (1,2,7),true,(106227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[9, 145, 20, 155, 9],⟨areaIndex (2,5,8),false,(472381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[137, 146, 150, 152, 14, 27, 11],⟨areaIndex (1,2,8),true,(148237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[138, 147, 151, 153, 10, 118],⟨areaIndex (2,3,8),false,(102983/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[139, 148, 152, 154, 164, 15],⟨areaIndex (2,5,8),true,(61209/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[5, 8, 148, 149, 154, 27, 152],⟨areaIndex (3,8,9),true,(102453/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 23, 165],⟨areaIndex (0,2,3),true,(383559/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 170, 166],⟨areaIndex (1,2,3),true,(292227/1000000)⟩⟩, .regular ⟨.polynomial 23,[167, 163, 14],⟨areaIndex (2,3,4),true,(171317/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(171317/500000)⟩, ⟨areaIndex (1,2,3),true,(292227/1000000)⟩, ⟨areaIndex (0,2,3),true,(383559/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(102453/1000000)⟩, ⟨areaIndex (2,5,8),true,(61209/250000)⟩, ⟨areaIndex (2,3,8),false,(102983/200000)⟩,
   ⟨areaIndex (1,2,8),true,(148237/500000)⟩, ⟨areaIndex (2,5,8),false,(472381/1000000)⟩, ⟨areaIndex (1,2,7),true,(106227/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(253793/500000)⟩, ⟨areaIndex (2,5,7),true,(169433/1000000)⟩, ⟨areaIndex (0,2,7),true,(139633/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 24,[168, 162, 13],⟨areaIndex (2,3,8),true,(321463/1000000)⟩⟩, .regular ⟨.polynomial 25,[164, 5, 154],⟨areaIndex (2,4,5),true,(107709/250000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 166, 25, 170, 18],⟨areaIndex (0,2,7),true,(139843/1000000)⟩⟩, .regular ⟨.polynomial 37,[4, 1, 21, 3, 127],⟨areaIndex (1,2,4),true,(9791/31250)⟩⟩,
   .regular ⟨.polynomial 40,[5, 166, 10, 172, 9],⟨areaIndex (1,2,7),true,(53163/500000)⟩⟩, .regular ⟨.polynomial 38,[7, 163, 27, 171, 21],⟨areaIndex (0,3,9),true,(57417/500000)⟩⟩,
   .regular ⟨.polynomial 2,[175, 164, 172, 166, 22],⟨areaIndex (3,5,9),true,(1157/8000)⟩⟩, .regular ⟨.polynomial 39,[196, 176, 36, 25, 154],⟨areaIndex (0,2,5),true,(97861/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 165, 186, 177, 15],⟨areaIndex (0,3,5),true,(34649/250000)⟩⟩, .regular ⟨.polynomial 5,[178, 162, 7, 166, 153],⟨areaIndex (2,5,8),true,(244837/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[1, 173, 167, 33, 188, 10, 27],⟨areaIndex (0,3,8),true,(134691/1000000)⟩⟩, .regular ⟨.polynomial 30,[167, 34, 187, 11, 5, 175, 30],⟨areaIndex (0,3,7),true,(151919/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(151919/1000000)⟩, ⟨areaIndex (0,3,8),true,(134691/1000000)⟩, ⟨areaIndex (2,5,8),true,(244837/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(34649/250000)⟩, ⟨areaIndex (0,2,5),true,(97861/1000000)⟩, ⟨areaIndex (3,5,9),true,(1157/8000)⟩,
   ⟨areaIndex (0,3,9),true,(57417/500000)⟩, ⟨areaIndex (1,2,7),true,(53163/500000)⟩, ⟨areaIndex (1,2,4),true,(9791/31250)⟩,
   ⟨areaIndex (0,2,7),true,(139843/1000000)⟩, ⟨areaIndex (2,4,5),true,(107709/250000)⟩, ⟨areaIndex (2,3,8),true,(321463/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 7,[35, 169, 175, 3, 192, 181, 156],⟨areaIndex (0,2,8),true,(287351/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 1, 181],⟨areaIndex (0,2,3),true,(192381/500000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 194, 177],⟨areaIndex (0,2,4),true,(473351/1000000)⟩⟩, .regular ⟨.polynomial 32,[4, 195, 174],⟨areaIndex (0,3,4),true,(320691/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 188, 184],⟨areaIndex (1,2,3),true,(146163/500000)⟩⟩, .regular ⟨.polynomial 12,[180, 7, 170],⟨areaIndex (2,4,5),true,(430837/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[0],⟨areaIndex (2,4,9),false,(569163/1000000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (1,2,5),true,(146163/500000)⟩⟩,
   .regular ⟨.polynomial 19,[20],⟨areaIndex (2,4,5),false,(328683/500000)⟩⟩, .regular ⟨.polynomial 19,[3],⟨areaIndex (2,3,4),false,(569163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[171, 183, 198, 19, 6, 22, 180],⟨areaIndex (3,4,7),true,(39241/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[172, 184, 199, 20, 14, 192, 16],⟨areaIndex (3,5,7),true,(202461/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(202461/1000000)⟩, ⟨areaIndex (3,4,7),true,(39241/250000)⟩, ⟨areaIndex (2,3,4),false,(569163/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(328683/500000)⟩, ⟨areaIndex (1,2,5),true,(146163/500000)⟩, ⟨areaIndex (2,4,9),false,(569163/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(430837/1000000)⟩, ⟨areaIndex (1,2,3),true,(146163/500000)⟩, ⟨areaIndex (0,3,4),true,(320691/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(473351/1000000)⟩, ⟨areaIndex (0,2,3),true,(192381/500000)⟩, ⟨areaIndex (0,2,8),true,(287351/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[173, 185, 200, 21, 13, 23, 27],⟨areaIndex (3,7,8),true,(136121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[173, 193, 197, 20, 164, 15, 182],⟨areaIndex (5,7,8),true,(125453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 3, 190, 194, 12, 11],⟨areaIndex (0,2,7),true,(140213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 4, 191, 195, 196, 9],⟨areaIndex (2,5,7),true,(42359/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 5, 192, 196, 152, 188],⟨areaIndex (3,5,7),false,(439793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 6, 193, 197, 8, 173],⟨areaIndex (4,5,7),false,(506901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[154, 6, 2, 198, 13, 10],⟨areaIndex (1,2,7),true,(106403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[10, 184, 21, 194, 10],⟨areaIndex (2,5,8),false,(235683/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[176, 185, 189, 191, 15, 28, 12],⟨areaIndex (1,2,8),true,(297281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[177, 186, 190, 192, 11, 157],⟨areaIndex (2,3,8),false,(514913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 8, 186, 187, 192, 27, 190],⟨areaIndex (3,8,9),true,(102471/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 23, 203],⟨areaIndex (0,2,3),true,(96283/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(96283/250000)⟩, ⟨areaIndex (3,8,9),true,(102471/1000000)⟩, ⟨areaIndex (2,3,8),false,(514913/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(297281/1000000)⟩, ⟨areaIndex (2,5,8),false,(235683/500000)⟩, ⟨areaIndex (1,2,7),true,(106403/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(506901/1000000)⟩, ⟨areaIndex (3,5,7),false,(439793/1000000)⟩, ⟨areaIndex (2,5,7),true,(42359/250000)⟩,
   ⟨areaIndex (0,2,7),true,(140213/1000000)⟩, ⟨areaIndex (5,7,8),true,(125453/1000000)⟩, ⟨areaIndex (3,7,8),true,(136121/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 22,[5, 208, 204],⟨areaIndex (1,2,3),true,(292403/1000000)⟩⟩, .regular ⟨.polynomial 23,[205, 201, 14],⟨areaIndex (2,3,4),true,(85741/250000)⟩⟩,
   .regular ⟨.polynomial 24,[206, 200, 13],⟨areaIndex (2,3,8),true,(322121/1000000)⟩⟩, .regular ⟨.polynomial 35,[3, 203, 24, 207, 17],⟨areaIndex (0,2,7),true,(70137/500000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 22, 20, 2, 164],⟨areaIndex (1,2,4),true,(313779/1000000)⟩⟩, .regular ⟨.polynomial 40,[4, 203, 8, 209, 7],⟨areaIndex (1,2,7),true,(13313/125000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 200, 26, 208, 20],⟨areaIndex (0,3,9),true,(115329/1000000)⟩⟩, .regular ⟨.polynomial 41,[216, 199, 215, 36, 14],⟨areaIndex (1,3,9),true,(79377/500000)⟩⟩,
   .regular ⟨.polynomial 2,[213, 202, 210, 204, 22],⟨areaIndex (3,5,9),true,(72313/500000)⟩⟩, .regular ⟨.polynomial 39,[234, 214, 36, 25, 192],⟨areaIndex (0,2,5),true,(9829/100000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 203, 224, 215, 14],⟨areaIndex (0,3,5),true,(138979/1000000)⟩⟩, .regular ⟨.polynomial 29,[0, 210, 204, 32, 225, 9, 26],⟨areaIndex (0,3,8),true,(33787/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(33787/250000)⟩, ⟨areaIndex (0,3,5),true,(138979/1000000)⟩, ⟨areaIndex (0,2,5),true,(9829/100000)⟩,
   ⟨areaIndex (3,5,9),true,(72313/500000)⟩, ⟨areaIndex (1,3,9),true,(79377/500000)⟩, ⟨areaIndex (0,3,9),true,(115329/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(13313/125000)⟩, ⟨areaIndex (1,2,4),true,(313779/1000000)⟩, ⟨areaIndex (0,2,7),true,(70137/500000)⟩,
   ⟨areaIndex (2,3,8),true,(322121/1000000)⟩, ⟨areaIndex (2,3,4),true,(85741/250000)⟩, ⟨areaIndex (1,2,3),true,(292403/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 30,[204, 33, 224, 10, 5, 212, 29],⟨areaIndex (0,3,7),true,(38057/250000)⟩⟩, .regular ⟨.polynomial 7,[34, 206, 212, 2, 229, 218, 193],⟨areaIndex (0,2,8),true,(28769/100000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 1, 218],⟨areaIndex (0,2,3),true,(192751/500000)⟩⟩, .regular ⟨.polynomial 10,[1, 231, 214],⟨areaIndex (0,2,4),true,(47369/100000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 232, 211],⟨areaIndex (0,3,4),true,(80287/250000)⟩⟩, .regular ⟨.polynomial 33,[11, 225, 221],⟨areaIndex (1,2,3),true,(36563/125000)⟩⟩,
   .regular ⟨.polynomial 17,[0],⟨areaIndex (1,2,5),true,(36563/125000)⟩⟩, .regular ⟨.polynomial 19,[17],⟨areaIndex (2,4,5),false,(164259/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[205, 217, 232, 16, 3, 18, 214],⟨areaIndex (3,4,7),true,(157069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[206, 218, 233, 17, 9, 18, 22],⟨areaIndex (3,7,8),true,(34071/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[36, 1, 222, 226, 7, 6],⟨areaIndex (0,2,7),true,(14039/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[37, 2, 223, 227, 3, 203],⟨areaIndex (4,5,7),false,(506679/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(506679/1000000)⟩, ⟨areaIndex (0,2,7),true,(14039/100000)⟩, ⟨areaIndex (3,7,8),true,(34071/250000)⟩,
   ⟨areaIndex (3,4,7),true,(157069/1000000)⟩, ⟨areaIndex (2,4,5),false,(164259/250000)⟩, ⟨areaIndex (1,2,5),true,(36563/125000)⟩,
   ⟨areaIndex (1,2,3),true,(36563/125000)⟩, ⟨areaIndex (0,3,4),true,(80287/250000)⟩, ⟨areaIndex (0,2,4),true,(47369/100000)⟩,
   ⟨areaIndex (0,2,3),true,(192751/500000)⟩, ⟨areaIndex (0,2,8),true,(28769/100000)⟩, ⟨areaIndex (0,3,7),true,(38057/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,2, false⟩,[26, 2, 222, 228, 6, 27],⟨areaIndex (1,2,7),true,(53261/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[5, 214, 51, 224, 5],⟨areaIndex (2,5,8),false,(117759/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[206, 215, 219, 221, 8, 21, 7],⟨areaIndex (1,2,8),true,(297527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 37, 215, 216, 221, 18, 219],⟨areaIndex (3,8,9),true,(4099/40000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 15, 232],⟨areaIndex (0,2,3),true,(192809/500000)⟩⟩, .regular ⟨.polynomial 22,[4, 237, 233],⟨areaIndex (1,2,3),true,(146261/500000)⟩⟩,
   .regular ⟨.polynomial 23,[234, 230, 9],⟨areaIndex (2,3,4),true,(343069/1000000)⟩⟩, .regular ⟨.polynomial 24,[235, 229, 9],⟨areaIndex (2,3,8),true,(80571/250000)⟩⟩,
   .regular ⟨.polynomial 35,[3, 232, 16, 236, 46],⟨areaIndex (0,2,7),true,(140409/1000000)⟩⟩, .regular ⟨.polynomial 37,[3, 51, 14, 2, 193],⟨areaIndex (1,2,4),true,(156989/500000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 232, 7, 238, 36],⟨areaIndex (1,2,7),true,(10657/100000)⟩⟩, .regular ⟨.polynomial 38,[6, 229, 18, 237, 49],⟨areaIndex (0,3,9),true,(28871/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(28871/250000)⟩, ⟨areaIndex (1,2,7),true,(10657/100000)⟩, ⟨areaIndex (1,2,4),true,(156989/500000)⟩,
   ⟨areaIndex (0,2,7),true,(140409/1000000)⟩, ⟨areaIndex (2,3,8),true,(80571/250000)⟩, ⟨areaIndex (2,3,4),true,(343069/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(146261/500000)⟩, ⟨areaIndex (0,2,3),true,(192809/500000)⟩, ⟨areaIndex (3,8,9),true,(4099/40000)⟩,
   ⟨areaIndex (1,2,8),true,(297527/1000000)⟩, ⟨areaIndex (2,5,8),false,(117759/250000)⟩, ⟨areaIndex (1,2,7),true,(53261/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 39,[261, 241, 25, 17, 219],⟨areaIndex (0,2,5),true,(24607/250000)⟩⟩, .regular ⟨.polynomial 27,[0, 230, 251, 242, 11],⟨areaIndex (0,3,5),true,(139103/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[0, 237, 231, 22, 252, 7, 18],⟨areaIndex (0,3,8),true,(135297/1000000)⟩⟩, .regular ⟨.polynomial 30,[231, 23, 251, 8, 3, 239, 56],⟨areaIndex (0,3,7),true,(76163/500000)⟩⟩,
   .regular ⟨.polynomial 7,[24, 233, 239, 2, 256, 245, 220],⟨areaIndex (0,2,8),true,(287799/1000000)⟩⟩, .regular ⟨.polynomial 31,[8, 1, 245],⟨areaIndex (0,2,3),true,(77147/200000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 258, 241],⟨areaIndex (0,2,4),true,(473799/1000000)⟩⟩, .regular ⟨.polynomial 32,[4, 259, 238],⟨areaIndex (0,3,4),true,(321297/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 252, 248],⟨areaIndex (1,2,3),true,(29257/100000)⟩⟩, .regular ⟨.polynomial 17,[0],⟨areaIndex (1,2,5),true,(29257/100000)⟩⟩,
   .regular ⟨.polynomial 19,[15],⟨areaIndex (2,4,5),false,(656931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[232, 244, 259, 14, 3, 16, 241],⟨areaIndex (3,4,7),true,(157103/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(157103/1000000)⟩, ⟨areaIndex (2,4,5),false,(656931/1000000)⟩, ⟨areaIndex (1,2,5),true,(29257/100000)⟩,
   ⟨areaIndex (1,2,3),true,(29257/100000)⟩, ⟨areaIndex (0,3,4),true,(321297/1000000)⟩, ⟨areaIndex (0,2,4),true,(473799/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(77147/200000)⟩, ⟨areaIndex (0,2,8),true,(287799/1000000)⟩, ⟨areaIndex (0,3,7),true,(76163/500000)⟩,
   ⟨areaIndex (0,3,8),true,(135297/1000000)⟩, ⟨areaIndex (0,3,5),true,(139103/1000000)⟩, ⟨areaIndex (0,2,5),true,(24607/250000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[233, 245, 260, 15, 9, 16, 20],⟨areaIndex (3,7,8),true,(136329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[63, 1, 249, 253, 7, 6],⟨areaIndex (0,2,7),true,(28089/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[64, 2, 250, 254, 3, 230],⟨areaIndex (4,5,7),false,(506609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,2, false⟩,[53, 2, 249, 255, 6, 24],⟨areaIndex (1,2,7),true,(106579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[5, 241, 78, 251, 5],⟨areaIndex (2,5,8),false,(470931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[233, 242, 246, 248, 8, 19, 7],⟨areaIndex (1,2,8),true,(37203/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 64, 242, 243, 248, 45, 246],⟨areaIndex (3,8,9),true,(102477/1000000)⟩⟩, .regular ⟨.polynomial 34,[5, 15, 259],⟨areaIndex (0,2,3),true,(385771/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 264, 260],⟨areaIndex (1,2,3),true,(292579/1000000)⟩⟩, .regular ⟨.polynomial 23,[261, 257, 9],⟨areaIndex (2,3,4),true,(343103/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[262, 256, 9],⟨areaIndex (2,3,8),true,(322329/1000000)⟩⟩, .regular ⟨.polynomial 35,[3, 259, 16, 263, 73],⟨areaIndex (0,2,7),true,(140451/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(140451/1000000)⟩, ⟨areaIndex (2,3,8),true,(322329/1000000)⟩, ⟨areaIndex (2,3,4),true,(343103/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(292579/1000000)⟩, ⟨areaIndex (0,2,3),true,(385771/1000000)⟩, ⟨areaIndex (3,8,9),true,(102477/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(37203/125000)⟩, ⟨areaIndex (2,5,8),false,(470931/1000000)⟩, ⟨areaIndex (1,2,7),true,(106579/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(506609/1000000)⟩, ⟨areaIndex (0,2,7),true,(28089/200000)⟩, ⟨areaIndex (3,7,8),true,(136329/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 37,[3, 78, 14, 2, 220],⟨areaIndex (1,2,4),true,(314057/1000000)⟩⟩, .regular ⟨.polynomial 40,[4, 259, 7, 265, 63],⟨areaIndex (1,2,7),true,(53299/500000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 256, 18, 264, 76],⟨areaIndex (0,3,9),true,(115533/1000000)⟩⟩, .regular ⟨.polynomial 39,[288, 268, 25, 17, 246],⟨areaIndex (0,2,5),true,(49237/500000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 257, 278, 269, 11],⟨areaIndex (0,3,5),true,(139143/1000000)⟩⟩, .regular ⟨.polynomial 29,[0, 264, 258, 22, 279, 7, 18],⟨areaIndex (0,3,8),true,(8459/62500)⟩⟩,
   .regular ⟨.polynomial 30,[258, 23, 278, 8, 3, 266, 83],⟨areaIndex (0,3,7),true,(152357/1000000)⟩⟩, .regular ⟨.polynomial 7,[24, 260, 266, 2, 283, 272, 247],⟨areaIndex (0,2,8),true,(143917/500000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 1, 272],⟨areaIndex (0,2,3),true,(24113/62500)⟩⟩, .regular ⟨.polynomial 10,[1, 285, 268],⟨areaIndex (0,2,4),true,(236917/500000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 286, 265],⟨areaIndex (0,3,4),true,(5021/15625)⟩⟩, .regular ⟨.polynomial 33,[9, 279, 275],⟨areaIndex (1,2,3),true,(146299/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(146299/500000)⟩, ⟨areaIndex (0,3,4),true,(5021/15625)⟩, ⟨areaIndex (0,2,4),true,(236917/500000)⟩,
   ⟨areaIndex (0,2,3),true,(24113/62500)⟩, ⟨areaIndex (0,2,8),true,(143917/500000)⟩, ⟨areaIndex (0,3,7),true,(152357/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(8459/62500)⟩, ⟨areaIndex (0,3,5),true,(139143/1000000)⟩, ⟨areaIndex (0,2,5),true,(49237/500000)⟩,
   ⟨areaIndex (0,3,9),true,(115533/1000000)⟩, ⟨areaIndex (1,2,7),true,(53299/500000)⟩, ⟨areaIndex (1,2,4),true,(314057/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 17,[0],⟨areaIndex (1,2,5),true,(146299/500000)⟩⟩, .regular ⟨.polynomial 19,[15],⟨areaIndex (2,4,5),false,(656897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[259, 271, 286, 14, 3, 16, 268],⟨areaIndex (3,4,7),true,(78557/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[260, 272, 287, 15, 9, 16, 20],⟨areaIndex (3,7,8),true,(68171/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[90, 1, 276, 280, 7, 6],⟨areaIndex (0,2,7),true,(140463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,2, false⟩,[79, 1, 275, 281, 5, 23],⟨areaIndex (1,2,7),true,(106601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[4, 267, 104, 277, 4],⟨areaIndex (2,5,8),false,(470897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[259, 268, 272, 274, 7, 18, 6],⟨areaIndex (1,2,8),true,(4651/15625)⟩⟩,
   .regular ⟨.polynomial 34,[3, 13, 284],⟨areaIndex (0,2,3),true,(19291/50000)⟩⟩, .regular ⟨.polynomial 22,[3, 289, 285],⟨areaIndex (1,2,3),true,(292601/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[286, 282, 7],⟨areaIndex (2,3,4),true,(171557/500000)⟩⟩, .regular ⟨.polynomial 24,[287, 281, 7],⟨areaIndex (2,3,8),true,(161171/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(161171/500000)⟩, ⟨areaIndex (2,3,4),true,(171557/500000)⟩, ⟨areaIndex (1,2,3),true,(292601/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(19291/50000)⟩, ⟨areaIndex (1,2,8),true,(4651/15625)⟩, ⟨areaIndex (2,5,8),false,(470897/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(106601/1000000)⟩, ⟨areaIndex (0,2,7),true,(140463/1000000)⟩, ⟨areaIndex (3,7,8),true,(68171/500000)⟩,
   ⟨areaIndex (3,4,7),true,(78557/500000)⟩, ⟨areaIndex (2,4,5),false,(656897/1000000)⟩, ⟨areaIndex (1,2,5),true,(146299/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 35,[3, 284, 14, 288, 98],⟨areaIndex (0,2,7),true,(28093/200000)⟩⟩, .regular ⟨.polynomial 37,[3, 103, 12, 2, 245],⟨areaIndex (1,2,4),true,(39261/125000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 284, 6, 290, 88],⟨areaIndex (1,2,7),true,(106609/1000000)⟩⟩, .regular ⟨.polynomial 39,[312, 292, 22, 14, 270],⟨areaIndex (0,2,5),true,(9849/100000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 281, 302, 293, 9],⟨areaIndex (0,3,5),true,(139157/1000000)⟩⟩, .regular ⟨.polynomial 29,[0, 288, 282, 19, 303, 6, 15],⟨areaIndex (0,3,8),true,(423/3125)⟩⟩,
   .regular ⟨.polynomial 7,[20, 283, 289, 1, 306, 295, 270],⟨areaIndex (0,2,8),true,(143923/500000)⟩⟩, .regular ⟨.polynomial 10,[0, 307, 290],⟨areaIndex (0,2,4),true,(236923/500000)⟩⟩,
   .regular ⟨.polynomial 32,[2, 308, 287],⟨areaIndex (0,3,4),true,(4017/12500)⟩⟩, .regular ⟨.polynomial 33,[6, 301, 297],⟨areaIndex (1,2,3),true,(292609/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[0],⟨areaIndex (1,2,5),true,(292609/1000000)⟩⟩, .regular ⟨.polynomial 19,[12],⟨areaIndex (2,4,5),false,(328443/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(328443/500000)⟩, ⟨areaIndex (1,2,5),true,(292609/1000000)⟩, ⟨areaIndex (1,2,3),true,(292609/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(4017/12500)⟩, ⟨areaIndex (0,2,4),true,(236923/500000)⟩, ⟨areaIndex (0,2,8),true,(143923/500000)⟩,
   ⟨areaIndex (0,3,8),true,(423/3125)⟩, ⟨areaIndex (0,3,5),true,(139157/1000000)⟩, ⟨areaIndex (0,2,5),true,(9849/100000)⟩,
   ⟨areaIndex (1,2,7),true,(106609/1000000)⟩, ⟨areaIndex (1,2,4),true,(39261/125000)⟩, ⟨areaIndex (0,2,7),true,(28093/200000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[281, 293, 308, 11, 3, 13, 290],⟨areaIndex (3,4,7),true,(78559/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[282, 294, 309, 12, 7, 13, 42],⟨areaIndex (3,7,8),true,(68173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,2, false⟩,[100, 0, 296, 302, 4, 18],⟨areaIndex (1,2,7),true,(10661/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[3, 288, 125, 298, 3],⟨areaIndex (2,5,8),false,(235443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[280, 289, 293, 295, 6, 14, 5],⟨areaIndex (1,2,8),true,(3721/12500)⟩⟩, .regular ⟨.polynomial 22,[2, 309, 305],⟨areaIndex (1,2,3),true,(29261/100000)⟩⟩,
   .regular ⟨.polynomial 23,[306, 302, 5],⟨areaIndex (2,3,4),true,(171559/500000)⟩⟩, .regular ⟨.polynomial 40,[1, 301, 2, 307, 105],⟨areaIndex (1,2,7),true,(53307/500000)⟩⟩,
   .regular ⟨.polynomial 39,[329, 309, 15, 9, 287],⟨areaIndex (0,2,5),true,(1539/15625)⟩⟩, .regular ⟨.polynomial 27,[0, 298, 319, 310, 5],⟨areaIndex (0,3,5),true,(139161/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[0, 305, 299, 14, 320, 3, 10],⟨areaIndex (0,3,8),true,(27073/200000)⟩⟩, .regular ⟨.polynomial 32,[0, 323, 302],⟨areaIndex (0,3,4),true,(64273/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(64273/200000)⟩, ⟨areaIndex (0,3,8),true,(27073/200000)⟩, ⟨areaIndex (0,3,5),true,(139161/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(1539/15625)⟩, ⟨areaIndex (1,2,7),true,(53307/500000)⟩, ⟨areaIndex (2,3,4),true,(171559/500000)⟩,
   ⟨areaIndex (1,2,3),true,(29261/100000)⟩, ⟨areaIndex (1,2,8),true,(3721/12500)⟩, ⟨areaIndex (2,5,8),false,(235443/500000)⟩,
   ⟨areaIndex (1,2,7),true,(10661/100000)⟩, ⟨areaIndex (3,7,8),true,(68173/500000)⟩, ⟨areaIndex (3,4,7),true,(78559/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 33,[4, 316, 312],⟨areaIndex (1,2,3),true,(146307/500000)⟩⟩, .regular ⟨.polynomial 42,[1],⟨areaIndex (0,1,3),false,(135727/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(135727/200000)⟩, ⟨areaIndex (1,2,3),true,(146307/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(135727/200000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(146307/500000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(79377/500000)⟩, ⟨areaIndex (2,3,4),true,(171559/500000)⟩,
   ⟨areaIndex (2,3,4),false,(569163/1000000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),false,(439793/1000000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpmpStage1
