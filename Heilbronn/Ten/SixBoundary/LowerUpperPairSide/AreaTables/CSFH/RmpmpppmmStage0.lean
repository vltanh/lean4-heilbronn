module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmpppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpppmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(721/1000)), ((21139/200000),(589857/1000000)), ((53829/125000),(881577/1000000)), ((83193/200000),(907/1000)), ((53829/125000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((69101/500000),(788577/1000000)), ((184319/1000000),(177037/250000)), ((21133/200000),(602577/1000000)), ((99879/250000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(110421/200000))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(151828516159/200000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(16206710209/25000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (151828516159/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (16206710209/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms1 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation2 : Relation := .fan (0,2,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,4,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,2,4,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 7 0 4 8 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 7 9 0 2 4 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (0,2,4,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,3,4,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,4,8,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,4,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def terms15 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms19 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation22 : Relation := .fan (0,3,4) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (1,2,4) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,4,8) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,8,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (4,5,7) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨7,0,4,8,9⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨7,1,3,4,9⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨8,2,4,7,9⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨9,2,3,4,8⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 7 8 0 2 4 9

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 7 8 1 2 3 5

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 7 8 2 3 4 9

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,1,3,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,2,4,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,7,8,9)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (1,7,8,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (2,3,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (2,4,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (3,5,7,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (0,8,9) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (1,8,9) 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (2,3,8) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (3,5,7) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨8,0,2,7,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨8,1,2,7,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨8,2,3,7,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 2 7 0 3 4 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (2,4,8,9)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (0,4,7) 8

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨7,0,2,8,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (2,7,8,9)

def clause62 : Clause := [(relation62.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   clause15_holds S hbox hs,
   clause16_holds S hbox hs,
   clause17_holds S hbox hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 18],⟨areaIndex (0,7,8),false,(281727/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 9],⟨areaIndex (4,7,8),false,(280287/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 40, 22],⟨areaIndex (0,2,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 3,[8, 41, 38],⟨areaIndex (4,8,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 39, 48, 42, 9],⟨areaIndex (0,2,8),true,(114911/500000)⟩⟩, .regular ⟨.polynomial 5,[45, 25, 43, 27, 12],⟨areaIndex (4,5,8),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 6,[44, 25, 43, 26, 13],⟨areaIndex (4,8,9),true,(114723/500000)⟩⟩, .regular ⟨.polynomial 7,[49, 27, 45, 31, 4],⟨areaIndex (3,4,8),true,(101837/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[28, 17, 26, 2, 6],⟨areaIndex (2,5,8),true,(12663/100000)⟩⟩, .regular ⟨.polynomial 9,[47, 26, 44, 30, 46, 27, 5],⟨areaIndex (0,2,7),true,(1951/10000)⟩⟩,
   .regular ⟨.polynomial 10,[55, 18, 30, 46, 48, 27, 7],⟨areaIndex (4,7,9),true,(194549/1000000)⟩⟩, .regular ⟨.polynomial 11,[18, 6, 49],⟨areaIndex (2,4,8),false,(111751/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(111751/200000)⟩, ⟨areaIndex (4,7,9),true,(194549/1000000)⟩, ⟨areaIndex (0,2,7),true,(1951/10000)⟩,
   ⟨areaIndex (2,5,8),true,(12663/100000)⟩, ⟨areaIndex (3,4,8),true,(101837/1000000)⟩, ⟨areaIndex (4,8,9),true,(114723/500000)⟩,
   ⟨areaIndex (4,5,8),true,(25661/250000)⟩, ⟨areaIndex (0,2,8),true,(114911/500000)⟩, ⟨areaIndex (4,8,9),false,(508137/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(509577/1000000)⟩, ⟨areaIndex (4,7,8),false,(280287/1000000)⟩, ⟨areaIndex (0,7,8),false,(281727/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[54, 50, 4],⟨areaIndex (0,3,4),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 13,[51, 18, 6],⟨areaIndex (0,8,9),false,(557691/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[14, 34, 5],⟨areaIndex (4,5,8),false,(475947/1000000)⟩⟩, .regular ⟨.polynomial 15,[2],⟨areaIndex (0,1,3),false,(712163/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[47],⟨areaIndex (0,1,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 17,[39],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .support 18 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [34, 4] ⟨areaIndex (0,2,9),true,(63451/500000)⟩, .support 19 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [35, 7] ⟨areaIndex (2,4,9),true,(31653/250000)⟩,
   .regular ⟨.polynomial 20,[35],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 20,[46],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 21,[44],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[30, 44, 62, 13, 64, 46, 37],⟨areaIndex (3,7,9),true,(112621/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(112621/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,4,9),true,(31653/250000)⟩, ⟨areaIndex (0,2,9),true,(63451/500000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (0,1,4),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(712163/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(475947/1000000)⟩, ⟨areaIndex (0,8,9),false,(557691/1000000)⟩, ⟨areaIndex (0,3,4),true,(287837/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,1,3, true⟩,[31, 44, 62, 19, 8, 58, 27],⟨areaIndex (1,3,8),false,(32719/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[32, 45, 63, 20, 12, 51],⟨areaIndex (3,4,8),true,(51793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[33, 46, 64, 21, 63, 6],⟨areaIndex (4,8,9),true,(7281/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[32, 16, 63, 66, 74, 60, 59],⟨areaIndex (1,2,7),true,(112653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,2, false⟩,[33, 1, 63, 66, 73, 9],⟨areaIndex (0,2,8),true,(58351/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[34, 2, 64, 67, 36, 9],⟨areaIndex (2,4,8),false,(49559/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[35, 3, 65, 68, 36, 12],⟨areaIndex (2,8,9),false,(58909/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[6, 42, 58, 60, 63, 54, 47],⟨areaIndex (2,7,9),true,(59717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[32, 26, 23, 52, 9, 10],⟨areaIndex (3,4,8),false,(262047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[3, 43, 51, 54, 10, 0],⟨areaIndex (3,4,7),false,(24033/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[4, 44, 52, 55, 34, 19],⟨areaIndex (4,5,7),false,(640027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[4, 43, 3, 53, 80, 73, 72],⟨areaIndex (0,4,7),true,(1651/5000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(1651/5000)⟩, ⟨areaIndex (4,5,7),false,(640027/1000000)⟩, ⟨areaIndex (3,4,7),false,(24033/100000)⟩,
   ⟨areaIndex (3,4,8),false,(262047/1000000)⟩, ⟨areaIndex (2,7,9),true,(59717/500000)⟩, ⟨areaIndex (2,8,9),false,(58909/125000)⟩,
   ⟨areaIndex (2,4,8),false,(49559/100000)⟩, ⟨areaIndex (0,2,8),true,(58351/250000)⟩, ⟨areaIndex (1,2,7),true,(112653/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(7281/31250)⟩, ⟨areaIndex (3,4,8),true,(51793/500000)⟩, ⟨areaIndex (1,3,8),false,(32719/50000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,8, true⟩,[5, 44, 4, 54, 7, 71],⟨areaIndex (0,7,8),true,(25279/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,8, false⟩,[6, 45, 5, 55, 57, 10],⟨areaIndex (4,7,8),true,(20207/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, false⟩,[7, 46, 6, 56, 20, 34],⟨areaIndex (4,7,9),false,(367973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[4, 48, 1, 33, 17, 5],⟨areaIndex (3,4,8),false,(50201/200000)⟩⟩,
   .regular ⟨.polynomial 0,[3, 58],⟨areaIndex (0,2,4),true,(350483/500000)⟩⟩, .regular ⟨.polynomial 1,[3, 49],⟨areaIndex (0,4,9),true,(140177/200000)⟩⟩,
   .regular ⟨.polynomial 22,[84, 80, 16],⟨areaIndex (0,3,4),true,(144793/500000)⟩⟩, .regular ⟨.polynomial 23,[15, 71, 64],⟨areaIndex (1,2,4),true,(298653/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[65, 62, 6],⟨areaIndex (2,4,8),true,(57407/200000)⟩⟩, .regular ⟨.polynomial 25,[63, 13, 53],⟨areaIndex (2,8,9),true,(152717/500000)⟩⟩,
   .regular ⟨.polynomial 26,[40, 8, 55],⟨areaIndex (4,5,7),true,(296679/1000000)⟩⟩, .regular ⟨.polynomial 27,[94, 87, 93, 6, 30],⟨areaIndex (0,2,5),true,(102411/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(102411/1000000)⟩, ⟨areaIndex (4,5,7),true,(296679/1000000)⟩, ⟨areaIndex (2,8,9),true,(152717/500000)⟩,
   ⟨areaIndex (2,4,8),true,(57407/200000)⟩, ⟨areaIndex (1,2,4),true,(298653/1000000)⟩, ⟨areaIndex (0,3,4),true,(144793/500000)⟩,
   ⟨areaIndex (0,4,9),true,(140177/200000)⟩, ⟨areaIndex (0,2,4),true,(350483/500000)⟩, ⟨areaIndex (3,4,8),false,(50201/200000)⟩,
   ⟨areaIndex (4,7,9),false,(367973/1000000)⟩, ⟨areaIndex (4,7,8),true,(20207/200000)⟩, ⟨areaIndex (0,7,8),true,(25279/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[95, 70, 0, 4, 55],⟨areaIndex (1,2,5),true,(21581/200000)⟩⟩, .regular ⟨.polynomial 29,[5, 72, 81, 75, 31],⟨areaIndex (1,2,3),true,(63379/500000)⟩⟩,
   .regular ⟨.polynomial 30,[0, 63, 79, 75, 52],⟨areaIndex (2,3,7),true,(100899/1000000)⟩⟩, .regular ⟨.polynomial 31,[8, 6, 89, 77, 58],⟨areaIndex (3,4,8),true,(106779/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[90, 32, 10, 7, 59],⟨areaIndex (4,8,9),true,(241559/1000000)⟩⟩, .regular ⟨.polynomial 32,[57, 31, 54, 30, 75],⟨areaIndex (1,3,4),false,(730811/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[97, 82, 18, 83, 20],⟨areaIndex (0,1,7),true,(40941/250000)⟩⟩, .regular ⟨.polynomial 34,[19, 63, 91, 17, 16],⟨areaIndex (0,7,8),true,(27247/250000)⟩⟩,
   .regular ⟨.polynomial 35,[85, 9, 84, 69, 22],⟨areaIndex (1,5,7),true,(222769/1000000)⟩⟩, .regular ⟨.polynomial 36,[86, 46, 85, 33, 23],⟨areaIndex (1,7,9),true,(7429/62500)⟩⟩,
   .regular ⟨.polynomial 37,[13, 66, 76, 5, 27],⟨areaIndex (4,7,8),true,(104311/1000000)⟩⟩, .regular ⟨.polynomial 38,[82, 6, 13, 73, 41],⟨areaIndex (3,8,9),true,(83121/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(83121/500000)⟩, ⟨areaIndex (4,7,8),true,(104311/1000000)⟩, ⟨areaIndex (1,7,9),true,(7429/62500)⟩,
   ⟨areaIndex (1,5,7),true,(222769/1000000)⟩, ⟨areaIndex (0,7,8),true,(27247/250000)⟩, ⟨areaIndex (0,1,7),true,(40941/250000)⟩,
   ⟨areaIndex (1,3,4),false,(730811/1000000)⟩, ⟨areaIndex (4,8,9),true,(241559/1000000)⟩, ⟨areaIndex (3,4,8),true,(106779/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(100899/1000000)⟩, ⟨areaIndex (1,2,3),true,(63379/500000)⟩, ⟨areaIndex (1,2,5),true,(21581/200000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[19, 68, 18, 78, 42, 59, 58],⟨areaIndex (0,2,9),true,(31513/200000)⟩⟩, .regular ⟨.polynomial 40,[11, 70, 91, 79, 12, 72, 40],⟨areaIndex (1,7,8),true,(95221/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[88, 70, 76, 80, 85, 3, 44],⟨areaIndex (3,7,8),true,(47979/500000)⟩⟩, .regular ⟨.polynomial 10,[22, 71, 18, 99, 101, 31, 24],⟨areaIndex (0,2,8),true,(17493/62500)⟩⟩,
   .regular ⟨.polynomial 10,[23, 72, 19, 100, 102, 32, 61],⟨areaIndex (4,7,9),true,(202111/1000000)⟩⟩, .regular ⟨.polynomial 42,[10, 108, 94],⟨areaIndex (0,1,3),true,(87441/250000)⟩⟩,
   .regular ⟨.polynomial 43,[73, 24, 48],⟨areaIndex (0,2,9),false,(121673/250000)⟩⟩, .regular ⟨.polynomial 12,[109, 105, 15],⟨areaIndex (0,3,4),true,(292779/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[12, 104, 76],⟨areaIndex (0,8,9),true,(73747/250000)⟩⟩, .regular ⟨.polynomial 45,[7, 11, 77],⟨areaIndex (1,8,9),true,(61417/200000)⟩⟩,
   .regular ⟨.polynomial 46,[19, 88, 7],⟨areaIndex (2,3,8),true,(289857/1000000)⟩⟩, .regular ⟨.polynomial 47,[92, 89, 12],⟨areaIndex (2,4,8),true,(290311/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(290311/1000000)⟩, ⟨areaIndex (2,3,8),true,(289857/1000000)⟩, ⟨areaIndex (1,8,9),true,(61417/200000)⟩,
   ⟨areaIndex (0,8,9),true,(73747/250000)⟩, ⟨areaIndex (0,3,4),true,(292779/1000000)⟩, ⟨areaIndex (0,2,9),false,(121673/250000)⟩,
   ⟨areaIndex (0,1,3),true,(87441/250000)⟩, ⟨areaIndex (4,7,9),true,(202111/1000000)⟩, ⟨areaIndex (0,2,8),true,(17493/62500)⟩,
   ⟨areaIndex (3,7,8),true,(47979/500000)⟩, ⟨areaIndex (1,7,8),true,(95221/1000000)⟩, ⟨areaIndex (0,2,9),true,(31513/200000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[84, 9, 81],⟨areaIndex (3,5,7),true,(140979/500000)⟩⟩, .regular ⟨.polynomial 15,[5],⟨areaIndex (0,1,3),false,(707221/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[8],⟨areaIndex (0,3,4),false,(162559/250000)⟩⟩, .support 19 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [29, 45] ⟨areaIndex (2,4,9),true,(157467/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[83, 4, 114, 12, 83],⟨areaIndex (0,2,8),false,(249133/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[84, 5, 115, 13, 9, 103],⟨areaIndex (3,4,8),true,(108907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[85, 6, 116, 14, 36, 2],⟨areaIndex (4,8,9),true,(247419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[4, 1, 117, 121, 5, 25],⟨areaIndex (1,3,8),false,(9724/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[85, 15, 116, 44, 127, 36, 112],⟨areaIndex (1,2,7),true,(11473/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[86, 2, 12, 119, 128, 37, 113],⟨areaIndex (1,2,8),true,(80963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[87, 3, 13, 120, 89, 6],⟨areaIndex (2,4,8),false,(119079/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[88, 4, 14, 121, 16, 65],⟨areaIndex (2,8,9),false,(74941/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(74941/200000)⟩, ⟨areaIndex (2,4,8),false,(119079/250000)⟩, ⟨areaIndex (1,2,8),true,(80963/500000)⟩,
   ⟨areaIndex (1,2,7),true,(11473/100000)⟩, ⟨areaIndex (1,3,8),false,(9724/15625)⟩, ⟨areaIndex (4,8,9),true,(247419/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(108907/1000000)⟩, ⟨areaIndex (0,2,8),false,(249133/500000)⟩, ⟨areaIndex (2,4,9),true,(157467/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(162559/250000)⟩, ⟨areaIndex (0,1,3),false,(707221/1000000)⟩, ⟨areaIndex (3,5,7),true,(140979/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,4,9, false⟩,[89, 5, 15, 122, 89],⟨areaIndex (4,8,9),false,(492149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[87, 12, 28, 114, 35, 110],⟨areaIndex (2,3,7),true,(101277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[6, 23, 24, 115, 118, 109, 40],⟨areaIndex (2,7,9),true,(24949/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[4, 28, 105, 108, 64, 47],⟨areaIndex (3,4,7),false,(235517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,2, true⟩,[4, 96, 1, 106, 11, 21],⟨areaIndex (0,2,7),false,(371727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[5, 97, 2, 107, 48, 127, 47],⟨areaIndex (0,4,7),true,(24673/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,8, true⟩,[6, 98, 3, 108, 26, 21],⟨areaIndex (0,7,8),true,(142681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,8, true⟩,[7, 99, 4, 109, 9, 21],⟨areaIndex (1,7,8),true,(58203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,8, false⟩,[8, 100, 5, 110, 21, 32],⟨areaIndex (3,7,8),true,(113201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,8, false⟩,[9, 101, 6, 111, 21, 14],⟨areaIndex (4,7,8),true,(66731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, false⟩,[10, 102, 7, 112, 76, 9],⟨areaIndex (4,7,9),false,(323799/1000000)⟩⟩, .regular ⟨.polynomial 0,[4, 113],⟨areaIndex (0,2,4),true,(742531/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(742531/1000000)⟩, ⟨areaIndex (4,7,9),false,(323799/1000000)⟩, ⟨areaIndex (4,7,8),true,(66731/500000)⟩,
   ⟨areaIndex (3,7,8),true,(113201/1000000)⟩, ⟨areaIndex (1,7,8),true,(58203/500000)⟩, ⟨areaIndex (0,7,8),true,(142681/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(24673/62500)⟩, ⟨areaIndex (0,2,7),false,(371727/1000000)⟩, ⟨areaIndex (3,4,7),false,(235517/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(24949/200000)⟩, ⟨areaIndex (2,3,7),true,(101277/1000000)⟩, ⟨areaIndex (4,8,9),false,(492149/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 1,[2, 104],⟨areaIndex (0,4,9),true,(11458/15625)⟩⟩, .regular ⟨.polynomial 22,[139, 135, 19],⟨areaIndex (0,3,4),true,(294907/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[7, 134, 106],⟨areaIndex (0,8,9),true,(328681/1000000)⟩⟩, .regular ⟨.polynomial 23,[18, 127, 120],⟨areaIndex (1,2,4),true,(30073/100000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 42, 108],⟨areaIndex (1,8,9),true,(32827/100000)⟩⟩, .regular ⟨.polynomial 51,[15, 119, 8],⟨areaIndex (2,3,8),true,(153739/500000)⟩⟩,
   .regular ⟨.polynomial 24,[123, 120, 8],⟨areaIndex (2,4,8),true,(159731/500000)⟩⟩, .regular ⟨.polynomial 25,[121, 16, 111],⟨areaIndex (2,8,9),true,(62149/200000)⟩⟩,
   .regular ⟨.polynomial 52,[116, 11, 113],⟨areaIndex (3,5,7),true,(299201/1000000)⟩⟩, .regular ⟨.polynomial 4,[9, 6, 44, 143, 110],⟨areaIndex (0,2,8),true,(146971/500000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 129, 138, 132, 88],⟨areaIndex (1,2,3),true,(127389/1000000)⟩⟩, .regular ⟨.polynomial 30,[0, 2, 136, 132, 109],⟨areaIndex (2,3,7),true,(25919/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(25919/250000)⟩, ⟨areaIndex (1,2,3),true,(127389/1000000)⟩, ⟨areaIndex (0,2,8),true,(146971/500000)⟩,
   ⟨areaIndex (3,5,7),true,(299201/1000000)⟩, ⟨areaIndex (2,8,9),true,(62149/200000)⟩, ⟨areaIndex (2,4,8),true,(159731/500000)⟩,
   ⟨areaIndex (2,3,8),true,(153739/500000)⟩, ⟨areaIndex (1,8,9),true,(32827/100000)⟩, ⟨areaIndex (1,2,4),true,(30073/100000)⟩,
   ⟨areaIndex (0,8,9),true,(328681/1000000)⟩, ⟨areaIndex (0,3,4),true,(294907/1000000)⟩, ⟨areaIndex (0,4,9),true,(11458/15625)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 53,[12, 122, 10, 32, 113],⟨areaIndex (2,3,4),true,(65611/500000)⟩⟩, .regular ⟨.polynomial 6,[147, 33, 12, 6, 116],⟨areaIndex (4,8,9),true,(141173/500000)⟩⟩,
   .regular ⟨.polynomial 33,[153, 138, 20, 139, 22],⟨areaIndex (0,1,7),true,(192607/1000000)⟩⟩, .regular ⟨.polynomial 54,[5, 119, 12, 129, 27],⟨areaIndex (0,7,8),true,(38633/250000)⟩⟩,
   .regular ⟨.polynomial 55,[30, 120, 11, 130, 28],⟨areaIndex (1,7,8),true,(1901/15625)⟩⟩, .regular ⟨.polynomial 56,[11, 121, 131, 53, 29],⟨areaIndex (3,7,8),true,(4703/40000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 122, 132, 4, 30],⟨areaIndex (4,7,8),true,(29873/200000)⟩⟩, .regular ⟨.polynomial 57,[17, 133, 153, 7, 157, 136, 26],⟨areaIndex (3,4,8),true,(61493/500000)⟩⟩,
   .regular ⟨.polynomial 39,[20, 124, 19, 134, 98, 115, 114],⟨areaIndex (0,2,9),true,(45529/250000)⟩⟩, .regular ⟨.polynomial 10,[21, 125, 14, 153, 155, 30, 22],⟨areaIndex (0,2,8),true,(340849/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[7, 161, 147],⟨areaIndex (0,1,3),true,(378607/1000000)⟩⟩, .regular ⟨.polynomial 11,[126, 1, 157],⟨areaIndex (2,4,8),false,(27983/62500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(27983/62500)⟩, ⟨areaIndex (0,1,3),true,(378607/1000000)⟩, ⟨areaIndex (0,2,8),true,(340849/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(45529/250000)⟩, ⟨areaIndex (3,4,8),true,(61493/500000)⟩, ⟨areaIndex (4,7,8),true,(29873/200000)⟩,
   ⟨areaIndex (3,7,8),true,(4703/40000)⟩, ⟨areaIndex (1,7,8),true,(1901/15625)⟩, ⟨areaIndex (0,7,8),true,(38633/250000)⟩,
   ⟨areaIndex (0,1,7),true,(192607/1000000)⟩, ⟨areaIndex (4,8,9),true,(141173/500000)⟩, ⟨areaIndex (2,3,4),true,(65611/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 43,[127, 23, 102],⟨areaIndex (0,2,9),false,(90853/200000)⟩⟩, .regular ⟨.polynomial 12,[163, 159, 5],⟨areaIndex (0,3,4),true,(154493/500000)⟩⟩,
   .regular ⟨.polynomial 44,[10, 158, 130],⟨areaIndex (0,8,9),true,(85133/250000)⟩⟩, .regular ⟨.polynomial 47,[144, 141, 8],⟨areaIndex (2,4,8),true,(67073/200000)⟩⟩,
   .regular ⟨.polynomial 58,[4, 106, 20],⟨areaIndex (4,8,9),false,(442983/1000000)⟩⟩, .regular ⟨.polynomial 15,[3],⟨areaIndex (0,1,3),false,(345507/500000)⟩⟩,
   .regular ⟨.polynomial 15,[7],⟨areaIndex (0,3,4),false,(621393/1000000)⟩⟩, .support 19 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [23, 7] ⟨areaIndex (2,4,9),true,(174743/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[135, 4, 166, 10, 135],⟨areaIndex (0,2,8),false,(113303/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[136, 5, 167, 11, 12, 134],⟨areaIndex (0,8,9),false,(21663/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[137, 6, 168, 12, 8, 21],⟨areaIndex (3,4,8),true,(26277/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[138, 7, 169, 13, 34, 3],⟨areaIndex (4,8,9),true,(74349/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(74349/250000)⟩, ⟨areaIndex (3,4,8),true,(26277/200000)⟩, ⟨areaIndex (0,8,9),false,(21663/50000)⟩,
   ⟨areaIndex (0,2,8),false,(113303/250000)⟩, ⟨areaIndex (2,4,9),true,(174743/1000000)⟩, ⟨areaIndex (0,3,4),false,(621393/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(345507/500000)⟩, ⟨areaIndex (4,8,9),false,(442983/1000000)⟩, ⟨areaIndex (2,4,8),true,(67073/200000)⟩,
   ⟨areaIndex (0,8,9),true,(85133/250000)⟩, ⟨areaIndex (0,3,4),true,(154493/500000)⟩, ⟨areaIndex (0,2,9),false,(90853/200000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[5, 1, 170, 174, 6, 78],⟨areaIndex (1,3,8),false,(613021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[138, 1, 10, 171, 140, 5],⟨areaIndex (2,4,8),false,(53609/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[139, 2, 11, 172, 13, 116],⟨areaIndex (2,8,9),false,(348901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,8, true⟩,[5, 143, 171, 23, 173, 10],⟨areaIndex (4,7,8),false,(232847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[3, 22, 23, 165, 168, 159, 32],⟨areaIndex (2,7,9),true,(126033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,8, false⟩,[3, 22, 155, 158, 8, 175],⟨areaIndex (0,7,8),false,(236489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,8, true⟩,[3, 146, 1, 156, 20, 15],⟨areaIndex (0,7,8),true,(90811/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,9, true⟩,[4, 147, 2, 157, 4],⟨areaIndex (2,7,9),false,(162901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,8, false⟩,[5, 148, 3, 158, 16, 8],⟨areaIndex (4,7,8),true,(168663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, false⟩,[6, 149, 4, 159, 123, 16],⟨areaIndex (4,7,9),false,(288393/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[3, 160],⟨areaIndex (0,2,4),true,(24421/31250)⟩⟩, .regular ⟨.polynomial 1,[2, 151],⟨areaIndex (0,4,9),true,(768513/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(768513/1000000)⟩, ⟨areaIndex (0,2,4),true,(24421/31250)⟩, ⟨areaIndex (4,7,9),false,(288393/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(168663/1000000)⟩, ⟨areaIndex (2,7,9),false,(162901/1000000)⟩, ⟨areaIndex (0,7,8),true,(90811/500000)⟩,
   ⟨areaIndex (0,7,8),false,(236489/1000000)⟩, ⟨areaIndex (2,7,9),true,(126033/1000000)⟩, ⟨areaIndex (4,7,8),false,(232847/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(348901/1000000)⟩, ⟨areaIndex (2,4,8),false,(53609/125000)⟩, ⟨areaIndex (1,3,8),false,(613021/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 59,[182, 5, 3],⟨areaIndex (0,4,7),true,(88657/200000)⟩⟩, .regular ⟨.polynomial 49,[6, 181, 153],⟨areaIndex (0,8,9),true,(183811/500000)⟩⟩,
   .regular ⟨.polynomial 24,[167, 164, 5],⟨areaIndex (2,4,8),true,(354663/1000000)⟩⟩, .regular ⟨.polynomial 60,[2, 165, 8, 168, 11],⟨areaIndex (0,2,7),true,(24959/100000)⟩⟩,
   .regular ⟨.polynomial 61,[0, 156, 184, 166, 10],⟨areaIndex (2,7,9),true,(33681/250000)⟩⟩, .regular ⟨.polynomial 61,[11, 9, 185, 167, 157],⟨areaIndex (0,2,7),false,(8031/25000)⟩⟩,
   .regular ⟨.polynomial 9,[188, 1, 4, 171, 6, 168, 0],⟨areaIndex (4,8,9),true,(367917/1000000)⟩⟩, .regular ⟨.polynomial 10,[8, 159, 4, 187, 189, 2, 9],⟨areaIndex (0,2,8),true,(204911/500000)⟩⟩,
   .regular ⟨.polynomial 11,[159, 0, 190],⟨areaIndex (2,4,8),false,(75751/200000)⟩⟩, .regular ⟨.polynomial 58,[0, 135, 2],⟨areaIndex (2,8,9),false,(158419/500000)⟩⟩,
   .regular ⟨.polynomial 62,[5, 0, 162],⟨areaIndex (2,7,8),false,(44557/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(44557/500000)⟩, ⟨areaIndex (2,8,9),false,(158419/500000)⟩, ⟨areaIndex (2,4,8),false,(75751/200000)⟩,
   ⟨areaIndex (0,2,8),true,(204911/500000)⟩, ⟨areaIndex (4,8,9),true,(367917/1000000)⟩, ⟨areaIndex (0,2,7),false,(8031/25000)⟩,
   ⟨areaIndex (2,7,9),true,(33681/250000)⟩, ⟨areaIndex (0,2,7),true,(24959/100000)⟩, ⟨areaIndex (2,4,8),true,(354663/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(183811/500000)⟩, ⟨areaIndex (0,4,7),true,(88657/200000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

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
  exact false_of_endpoints (l := 173) (u := 0)
    (index := areaIndex (2,7,8)) (low := (93/1000))
    (high := (44557/500000)) hb13
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpppmmStage0
