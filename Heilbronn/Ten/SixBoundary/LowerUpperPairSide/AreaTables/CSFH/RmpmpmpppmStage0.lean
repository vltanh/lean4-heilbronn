module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmpmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmpppmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(721/1000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((143963/500000),(907/1000)), ((119863/1000000),(664909/1000000)), ((21133/200000),(788577/1000000)), ((4883/20000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(119149/157000))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,4,7) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,9),false,(46222782209/78500000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,1,9),false,(911779913/1226562500)⟩, ⟨areaIndex (0,1,3),false,(415356701/500000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (46222782209/78500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (911779913/1226562500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (415356701/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,3,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (1,4,9) 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,3,4,7,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨7,0,1,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 0 4 7 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 4 0 3 7 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 4 8 1 3 5 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 5 8 1 3 4 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,1,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,1,7,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,3,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,2,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,3,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,3,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,3,4,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,3,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (2,4,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def terms25 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-1),[(4,5,7),(1,4,7)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(1,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 5) (c := 0) (d := 1) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,1,3) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,2,4) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,3,5) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,4,9) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,2,4) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,4,7) 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (2,3,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,4,5) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,4,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (3,5,7) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 0 7 1 3 4 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 0 8 1 3 4 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 1 3 0 2 4 7

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 2 4 0 1 3 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 2 4 1 3 5 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 2 4 1 3 7 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 2 4 1 5 7 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 2 4 3 5 7 8

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (0,2,7,9)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (1,3,4,5)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (1,3,7,8)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (1,4,7,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (2,4,7,9)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (3,5,7,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def terms63 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation64 : Relation := .fan (0,4,7) 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .fan (2,3,4) 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (2,8,9) 7

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 2 4 0 5 7 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 3 7 1 2 4 9

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (0,4,7,8)

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨4,0,1,5,7⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 1 3 2 5 7 8

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨7,0,4,5,8⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨8,3,4,5,7⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 4 8 0 1 3 7

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 7 8 1 3 4 5

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (1,3,5,7)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨1,0,4,7,9⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨7,3,4,5,8⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨8,1,3,4,7⟩

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (4,5,7,8)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .fan (1,3,5) 8

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .fan (1,3,8) 7

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨0,1,4,5,7⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .plucker ⟨8,0,1,4,7⟩

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .plucker ⟨8,1,4,5,7⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def terms89 : SignedPoly := [((-1),[(0,4,7),(0,3,4)]), ((1023/1000),[(0,4,7)]), ((-1023/1000),[(0,3,7)])]

def clause89 : Clause := [(terms89.index facts).getD []]

theorem clause89_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause89).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms89 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms89,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   clause25_holds S hbox hs,
   clause26_holds S hbox hs,
   clause27_holds S hbox hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   clause63_holds S hs,
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   clause89_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 9],⟨areaIndex (3,7,8),false,(58891/200000)⟩⟩, .regular ⟨.polynomial 1,[3, 34, 31],⟨areaIndex (3,4,7),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 34, 31],⟨areaIndex (3,4,8),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 3,[4, 36, 19],⟨areaIndex (1,5,7),false,(618171/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 34, 30],⟨areaIndex (4,7,9),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 5,[43, 36, 41, 40, 5],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 34, 37, 36, 8],⟨areaIndex (1,7,9),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 7,[1, 23, 40, 32, 8],⟨areaIndex (2,3,7),true,(93693/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[43, 24, 41, 26, 9],⟨areaIndex (3,4,7),true,(204283/1000000)⟩⟩, .regular ⟨.polynomial 9,[53, 2, 49, 39, 4],⟨areaIndex (0,1,7),true,(51863/500000)⟩⟩,
   .regular ⟨.polynomial 10,[42, 31, 39, 34, 7],⟨areaIndex (1,2,8),true,(19871/200000)⟩⟩, .regular ⟨.polynomial 11,[35, 19, 31, 26, 10],⟨areaIndex (2,5,8),true,(117491/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(117491/1000000)⟩, ⟨areaIndex (1,2,8),true,(19871/200000)⟩, ⟨areaIndex (0,1,7),true,(51863/500000)⟩,
   ⟨areaIndex (3,4,7),true,(204283/1000000)⟩, ⟨areaIndex (2,3,7),true,(93693/1000000)⟩, ⟨areaIndex (1,7,9),true,(101183/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (4,7,9),false,(104461/200000)⟩, ⟨areaIndex (1,5,7),false,(618171/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(104461/200000)⟩, ⟨areaIndex (3,4,7),false,(104461/200000)⟩, ⟨areaIndex (3,7,8),false,(58891/200000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[56, 43, 52, 47, 54, 45, 19],⟨areaIndex (4,7,9),true,(140163/1000000)⟩⟩, .regular ⟨.polynomial 13,[26, 67, 53, 48, 59, 43, 13],⟨areaIndex (0,3,7),true,(56087/500000)⟩⟩,
   .regular ⟨.polynomial 14,[48, 23, 30, 43, 47, 24, 10],⟨areaIndex (3,4,8),true,(160373/1000000)⟩⟩, .regular ⟨.polynomial 15,[50, 23, 45, 30, 48, 25, 13],⟨areaIndex (1,5,8),true,(11863/62500)⟩⟩,
   .regular ⟨.polynomial 16,[6, 2, 49],⟨areaIndex (0,1,3),true,(3089/10000)⟩⟩, .regular ⟨.polynomial 17,[7, 57, 10],⟨areaIndex (0,1,9),true,(297909/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[65, 61, 3],⟨areaIndex (0,3,4),true,(346373/1000000)⟩⟩, .regular ⟨.polynomial 19,[8, 48, 40],⟨areaIndex (1,2,4),true,(57071/200000)⟩⟩,
   .regular ⟨.polynomial 20,[22, 53, 11],⟨areaIndex (1,4,7),false,(298511/500000)⟩⟩, .regular ⟨.polynomial 21,[23, 50, 6],⟨areaIndex (1,3,8),false,(160233/250000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 44, 13],⟨areaIndex (2,3,4),true,(6109/15625)⟩⟩, .regular ⟨.polynomial 23,[15, 43, 37],⟨areaIndex (2,3,8),true,(279693/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(279693/1000000)⟩, ⟨areaIndex (2,3,4),true,(6109/15625)⟩, ⟨areaIndex (1,3,8),false,(160233/250000)⟩,
   ⟨areaIndex (1,4,7),false,(298511/500000)⟩, ⟨areaIndex (1,2,4),true,(57071/200000)⟩, ⟨areaIndex (0,3,4),true,(346373/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(297909/1000000)⟩, ⟨areaIndex (0,1,3),true,(3089/10000)⟩, ⟨areaIndex (1,5,8),true,(11863/62500)⟩,
   ⟨areaIndex (3,4,8),true,(160373/1000000)⟩, ⟨areaIndex (0,3,7),true,(56087/500000)⟩, ⟨areaIndex (4,7,9),true,(140163/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[45, 12, 34],⟨areaIndex (2,4,5),true,(303491/1000000)⟩⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (0,1,3),false,(653627/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[9],⟨areaIndex (0,3,4),false,(6911/10000)⟩⟩, .regular ⟨.polynomial 26,[62],⟨areaIndex (0,1,4),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 27,[3],⟨areaIndex (2,4,9),false,(696509/1000000)⟩⟩, .support 28 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [40, 8] ⟨areaIndex (1,4,5),true,(4647/40000)⟩,
   .regular ⟨.polynomial 29,[24],⟨areaIndex (1,2,5),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 30,[49],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 30,[57],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 31,[10],⟨areaIndex (2,4,5),false,(9516/15625)⟩⟩,
   .regular ⟨.polynomial 31,[9],⟨areaIndex (2,3,4),false,(696509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[9, 68, 21, 25, 7, 8],⟨areaIndex (0,4,7),false,(526679/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(526679/1000000)⟩, ⟨areaIndex (2,3,4),false,(696509/1000000)⟩, ⟨areaIndex (2,4,5),false,(9516/15625)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(101183/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(4647/40000)⟩, ⟨areaIndex (2,4,9),false,(696509/1000000)⟩, ⟨areaIndex (0,1,4),false,(153/500)⟩,
   ⟨areaIndex (0,3,4),false,(6911/10000)⟩, ⟨areaIndex (0,1,3),false,(653627/1000000)⟩, ⟨areaIndex (2,4,5),true,(303491/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[10, 69, 22, 26, 85, 72, 59],⟨areaIndex (2,7,9),true,(14933/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[42, 0, 77, 87, 84, 13, 49],⟨areaIndex (3,7,8),true,(118017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[11, 23, 81, 85, 78, 51, 25],⟨areaIndex (7,8,9),true,(49673/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[3, 48, 80, 82, 94, 19, 76],⟨areaIndex (1,2,8),true,(25393/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[44, 61, 69, 0, 43, 11],⟨areaIndex (2,8,9),false,(150029/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,5, true⟩,[43, 32, 71, 74, 75, 11],⟨areaIndex (1,5,7),true,(228591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,3,5, true⟩,[44, 33, 72, 75, 43, 60],⟨areaIndex (3,5,7),false,(568623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[45, 28, 72, 75, 96, 91, 88],⟨areaIndex (0,5,8),true,(56171/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[45, 60, 2, 77, 46, 14],⟨areaIndex (1,4,7),false,(54741/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[23, 7, 72, 78, 81, 68, 64],⟨areaIndex (2,7,9),true,(29997/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[1, 55, 73, 75, 74, 33],⟨areaIndex (4,8,9),true,(35429/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[12, 38, 69, 39, 72, 22],⟨areaIndex (2,5,7),true,(133489/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(133489/1000000)⟩, ⟨areaIndex (4,8,9),true,(35429/250000)⟩, ⟨areaIndex (2,7,9),true,(29997/250000)⟩,
   ⟨areaIndex (1,4,7),false,(54741/100000)⟩, ⟨areaIndex (0,5,8),true,(56171/500000)⟩, ⟨areaIndex (3,5,7),false,(568623/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(228591/1000000)⟩, ⟨areaIndex (2,8,9),false,(150029/250000)⟩, ⟨areaIndex (1,2,8),true,(25393/200000)⟩,
   ⟨areaIndex (7,8,9),true,(49673/500000)⟩, ⟨areaIndex (3,7,8),true,(118017/1000000)⟩, ⟨areaIndex (2,7,9),true,(14933/125000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[13, 39, 70, 40, 13],⟨areaIndex (3,4,7),false,(63727/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[14, 40, 71, 41, 15, 16],⟨areaIndex (4,5,7),false,(486639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[18, 65, 38, 26, 105, 33, 103],⟨areaIndex (0,1,8),true,(120967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[10, 12, 5, 71, 106, 0, 33],⟨areaIndex (0,1,7),true,(65173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[9, 60, 14, 67, 35, 105, 0],⟨areaIndex (0,1,8),true,(134419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[10, 61, 15, 68, 78, 5],⟨areaIndex (2,5,8),true,(67669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 62, 63, 64, 106, 105, 104],⟨areaIndex (0,2,8),true,(25709/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 63, 64, 65, 35, 24, 92],⟨areaIndex (1,2,8),true,(32831/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[6, 64, 65, 66, 91, 90, 89],⟨areaIndex (1,3,8),true,(32271/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[7, 65, 66, 67, 87, 15],⟨areaIndex (1,7,8),true,(24251/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[8, 66, 67, 68, 25, 9],⟨areaIndex (3,4,8),false,(373437/1000000)⟩⟩, .regular ⟨.polynomial 0,[21, 68],⟨areaIndex (1,3,4),true,(717867/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(717867/1000000)⟩, ⟨areaIndex (3,4,8),false,(373437/1000000)⟩, ⟨areaIndex (1,7,8),true,(24251/250000)⟩,
   ⟨areaIndex (1,3,8),true,(32271/100000)⟩, ⟨areaIndex (1,2,8),true,(32831/250000)⟩, ⟨areaIndex (0,2,8),true,(25709/200000)⟩,
   ⟨areaIndex (2,5,8),true,(67669/500000)⟩, ⟨areaIndex (0,1,8),true,(134419/1000000)⟩, ⟨areaIndex (0,1,7),true,(65173/500000)⟩,
   ⟨areaIndex (0,1,8),true,(120967/1000000)⟩, ⟨areaIndex (4,5,7),false,(486639/1000000)⟩, ⟨areaIndex (3,4,7),false,(63727/125000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 32,[2, 68],⟨areaIndex (1,3,5),true,(348427/500000)⟩⟩, .regular ⟨.polynomial 33,[70, 22],⟨areaIndex (1,4,9),true,(174799/250000)⟩⟩,
   .regular ⟨.polynomial 34,[10, 48, 95],⟨areaIndex (0,1,3),true,(2097/6250)⟩⟩, .regular ⟨.polynomial 35,[8, 106, 84],⟨areaIndex (0,2,4),true,(62909/200000)⟩⟩,
   .regular ⟨.polynomial 36,[111, 20, 79],⟨areaIndex (0,3,5),true,(149171/500000)⟩⟩, .regular ⟨.polynomial 37,[108, 104, 18],⟨areaIndex (0,4,9),true,(81929/250000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 95, 87],⟨areaIndex (1,2,4),true,(79331/250000)⟩⟩, .regular ⟨.polynomial 39,[96, 9, 76],⟨areaIndex (1,4,7),true,(70751/250000)⟩⟩,
   .regular ⟨.polynomial 40,[60, 88, 30],⟨areaIndex (2,3,8),true,(30471/100000)⟩⟩, .regular ⟨.polynomial 41,[90, 15, 79],⟨areaIndex (2,4,5),true,(160669/500000)⟩⟩,
   .regular ⟨.polynomial 42,[92, 24, 57],⟨areaIndex (2,4,9),true,(353151/1000000)⟩⟩, .regular ⟨.polynomial 43,[86, 33, 79],⟨areaIndex (3,5,7),true,(304017/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(304017/1000000)⟩, ⟨areaIndex (2,4,9),true,(353151/1000000)⟩, ⟨areaIndex (2,4,5),true,(160669/500000)⟩,
   ⟨areaIndex (2,3,8),true,(30471/100000)⟩, ⟨areaIndex (1,4,7),true,(70751/250000)⟩, ⟨areaIndex (1,2,4),true,(79331/250000)⟩,
   ⟨areaIndex (0,4,9),true,(81929/250000)⟩, ⟨areaIndex (0,3,5),true,(149171/500000)⟩, ⟨areaIndex (0,2,4),true,(62909/200000)⟩,
   ⟨areaIndex (0,1,3),true,(2097/6250)⟩, ⟨areaIndex (1,4,9),true,(174799/250000)⟩, ⟨areaIndex (1,3,5),true,(348427/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[127, 117, 125, 8, 44],⟨areaIndex (0,2,5),true,(123861/1000000)⟩⟩, .regular ⟨.polynomial 45,[10, 43, 126, 13, 74],⟨areaIndex (0,1,4),true,(10679/100000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 105, 110, 14, 74],⟨areaIndex (1,2,3),true,(2153/20000)⟩⟩, .regular ⟨.polynomial 46,[100, 97, 67, 5, 40],⟨areaIndex (2,5,7),true,(13589/100000)⟩⟩,
   .regular ⟨.polynomial 47,[1, 93, 16, 99, 41],⟨areaIndex (1,3,9),true,(4409/40000)⟩⟩, .regular ⟨.polynomial 7,[2, 5, 110, 102, 78],⟨areaIndex (2,3,7),true,(19647/200000)⟩⟩,
   .regular ⟨.polynomial 8,[18, 6, 111, 96, 79],⟨areaIndex (3,4,7),true,(45829/200000)⟩⟩, .regular ⟨.polynomial 48,[104, 87, 3, 94, 36],⟨areaIndex (2,5,8),true,(135731/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[23, 101, 109, 11, 21],⟨areaIndex (1,2,8),true,(156251/1000000)⟩⟩, .regular ⟨.polynomial 49,[21, 121, 98, 29, 4, 125, 81],⟨areaIndex (0,3,7),true,(61297/500000)⟩⟩,
   .regular ⟨.polynomial 50,[99, 29, 20, 129, 5, 125, 84],⟨areaIndex (0,8,9),true,(98151/1000000)⟩⟩, .regular ⟨.polynomial 51,[19, 116, 105, 20, 127, 8, 85],⟨areaIndex (0,2,7),true,(20237/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(20237/200000)⟩, ⟨areaIndex (0,8,9),true,(98151/1000000)⟩, ⟨areaIndex (0,3,7),true,(61297/500000)⟩,
   ⟨areaIndex (1,2,8),true,(156251/1000000)⟩, ⟨areaIndex (2,5,8),true,(135731/1000000)⟩, ⟨areaIndex (3,4,7),true,(45829/200000)⟩,
   ⟨areaIndex (2,3,7),true,(19647/200000)⟩, ⟨areaIndex (1,3,9),true,(4409/40000)⟩, ⟨areaIndex (2,5,7),true,(13589/100000)⟩,
   ⟨areaIndex (1,2,3),true,(2153/20000)⟩, ⟨areaIndex (0,1,4),true,(10679/100000)⟩, ⟨areaIndex (0,2,5),true,(123861/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 12,[128, 7, 124, 24, 18, 117, 58],⟨areaIndex (4,7,9),true,(97909/500000)⟩⟩, .regular ⟨.polynomial 52,[22, 107, 118, 21, 3, 18, 50],⟨areaIndex (0,1,7),true,(142651/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[25, 108, 14, 19, 119, 16, 51],⟨areaIndex (1,5,7),true,(274459/1000000)⟩⟩, .regular ⟨.polynomial 54,[120, 16, 100, 20, 10, 109, 52],⟨areaIndex (1,7,9),true,(104241/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[1, 109, 96, 21, 72, 110, 54],⟨areaIndex (1,7,8),true,(119351/1000000)⟩⟩, .regular ⟨.polynomial 56,[17, 110, 97, 66, 104, 111, 55],⟨areaIndex (3,7,8),true,(120329/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[29, 99, 18, 119, 123, 100, 86],⟨areaIndex (3,4,8),true,(82283/500000)⟩⟩, .regular ⟨.polynomial 15,[31, 99, 23, 106, 124, 101, 42],⟨areaIndex (1,5,8),true,(99771/500000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 10, 125],⟨areaIndex (0,1,3),true,(71649/200000)⟩⟩, .regular ⟨.polynomial 57,[9, 133, 47],⟨areaIndex (0,2,9),true,(314173/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[141, 137, 3],⟨areaIndex (0,3,4),true,(175283/500000)⟩⟩, .regular ⟨.polynomial 19,[14, 124, 116],⟨areaIndex (1,2,4),true,(342251/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(342251/1000000)⟩, ⟨areaIndex (0,3,4),true,(175283/500000)⟩, ⟨areaIndex (0,2,9),true,(314173/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(71649/200000)⟩, ⟨areaIndex (1,5,8),true,(99771/500000)⟩, ⟨areaIndex (3,4,8),true,(82283/500000)⟩,
   ⟨areaIndex (3,7,8),true,(120329/1000000)⟩, ⟨areaIndex (1,7,8),true,(119351/1000000)⟩, ⟨areaIndex (1,7,9),true,(104241/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(274459/1000000)⟩, ⟨areaIndex (0,1,7),true,(142651/1000000)⟩, ⟨areaIndex (4,7,9),true,(97909/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 58,[36, 97, 63],⟨areaIndex (1,4,5),false,(9036/15625)⟩⟩, .regular ⟨.polynomial 59,[130, 8, 7],⟨areaIndex (1,3,8),true,(8317/25000)⟩⟩,
   .regular ⟨.polynomial 60,[127, 9, 107],⟨areaIndex (1,4,7),true,(305351/1000000)⟩⟩, .regular ⟨.polynomial 22,[21, 121, 20],⟨areaIndex (2,3,4),true,(21019/50000)⟩⟩,
   .regular ⟨.polynomial 24,[121, 20, 110],⟨areaIndex (2,4,5),true,(321731/1000000)⟩⟩, .regular ⟨.polynomial 61,[123, 55, 16],⟨areaIndex (2,4,9),true,(204403/500000)⟩⟩,
   .regular ⟨.polynomial 62,[117, 12, 110],⟨areaIndex (3,5,7),true,(306329/1000000)⟩⟩, .regular ⟨.polynomial 25,[8],⟨areaIndex (0,1,3),false,(324717/500000)⟩⟩,
   .regular ⟨.polynomial 25,[11],⟨areaIndex (0,3,4),false,(128351/200000)⟩⟩, .regular ⟨.polynomial 26,[45],⟨areaIndex (0,1,4),false,(282133/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[32],⟨areaIndex (1,3,4),false,(89321/100000)⟩⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (2,4,9),false,(678269/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(678269/1000000)⟩, ⟨areaIndex (1,3,4),false,(89321/100000)⟩, ⟨areaIndex (0,1,4),false,(282133/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(128351/200000)⟩, ⟨areaIndex (0,1,3),false,(324717/500000)⟩, ⟨areaIndex (3,5,7),true,(306329/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(204403/500000)⟩, ⟨areaIndex (2,4,5),true,(321731/1000000)⟩, ⟨areaIndex (2,3,4),true,(21019/50000)⟩,
   ⟨areaIndex (1,4,7),true,(305351/1000000)⟩, ⟨areaIndex (1,3,8),true,(8317/25000)⟩, ⟨areaIndex (1,4,5),false,(9036/15625)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 27,[6],⟨areaIndex (2,4,5),false,(295597/500000)⟩⟩, .support 63 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [13, 0] ⟨areaIndex (1,2,5),true,(144463/1000000)⟩,
   .support 28 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [121, 65] ⟨areaIndex (1,4,5),true,(64853/500000)⟩, .regular ⟨.polynomial 31,[11],⟨areaIndex (2,4,5),false,(28981/50000)⟩⟩,
   .regular ⟨.polynomial 31,[11],⟨areaIndex (2,3,4),false,(678269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[119, 25, 153, 27, 160, 15, 125],⟨areaIndex (3,7,8),true,(24597/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[9, 23, 157, 161, 154, 127, 29],⟨areaIndex (7,8,9),true,(107899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[8, 36, 16, 148, 168, 50, 160],⟨areaIndex (0,5,7),true,(163197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[9, 37, 17, 149, 152, 139, 14],⟨areaIndex (2,7,9),true,(125881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,3,5, true⟩,[10, 38, 18, 150, 118, 135],⟨areaIndex (3,5,7),false,(107779/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,4,5, true⟩,[11, 39, 19, 151, 21, 85],⟨areaIndex (4,5,7),false,(425003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[12, 28, 148, 21, 172, 54, 164],⟨areaIndex (0,5,8),true,(114379/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(114379/1000000)⟩, ⟨areaIndex (4,5,7),false,(425003/1000000)⟩, ⟨areaIndex (3,5,7),false,(107779/200000)⟩,
   ⟨areaIndex (2,7,9),true,(125881/1000000)⟩, ⟨areaIndex (0,5,7),true,(163197/1000000)⟩, ⟨areaIndex (7,8,9),true,(107899/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(24597/200000)⟩, ⟨areaIndex (2,3,4),false,(678269/1000000)⟩, ⟨areaIndex (2,4,5),false,(28981/50000)⟩,
   ⟨areaIndex (1,4,5),true,(64853/500000)⟩, ⟨areaIndex (1,2,5),true,(144463/1000000)⟩, ⟨areaIndex (2,4,5),false,(295597/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[121, 17, 33, 153, 13, 9],⟨areaIndex (1,4,7),false,(520803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[122, 18, 34, 154, 122],⟨areaIndex (1,5,7),false,(295421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[123, 19, 35, 155, 47, 147],⟨areaIndex (2,3,7),true,(49243/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[124, 20, 36, 156, 63, 141],⟨areaIndex (3,4,7),true,(230821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[3, 133, 35, 153, 62, 39],⟨areaIndex (4,8,9),true,(159823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[12, 1, 147, 2, 150, 24],⟨areaIndex (2,5,7),true,(8867/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[13, 2, 148, 3, 13],⟨areaIndex (3,4,7),false,(486783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, false⟩,[19, 42, 10, 149, 63, 33],⟨areaIndex (0,2,7),true,(50727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[10, 136, 14, 143, 35, 181, 42],⟨areaIndex (0,1,8),true,(147343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[11, 137, 15, 144, 154, 3],⟨areaIndex (2,5,8),true,(577/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[11, 138, 139, 140, 66, 57, 2],⟨areaIndex (0,2,8),true,(76493/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,7, false⟩,[12, 139, 140, 141, 175, 15],⟨areaIndex (0,7,8),true,(48381/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(48381/500000)⟩, ⟨areaIndex (0,2,8),true,(76493/500000)⟩, ⟨areaIndex (2,5,8),true,(577/4000)⟩,
   ⟨areaIndex (0,1,8),true,(147343/1000000)⟩, ⟨areaIndex (0,2,7),true,(50727/500000)⟩, ⟨areaIndex (3,4,7),false,(486783/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(8867/62500)⟩, ⟨areaIndex (4,8,9),true,(159823/1000000)⟩, ⟨areaIndex (3,4,7),true,(230821/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(49243/500000)⟩, ⟨areaIndex (1,5,7),false,(295421/500000)⟩, ⟨areaIndex (1,4,7),false,(520803/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[13, 140, 141, 142, 36, 22, 169],⟨areaIndex (1,2,8),true,(79401/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[14, 141, 142, 143, 73, 72, 166],⟨areaIndex (1,3,8),true,(361871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[15, 142, 143, 144, 35, 47],⟨areaIndex (1,7,8),true,(203/1600)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[16, 143, 144, 145, 102, 8],⟨areaIndex (3,4,8),false,(68141/200000)⟩⟩,
   .regular ⟨.polynomial 0,[22, 145],⟨areaIndex (1,3,4),true,(144567/200000)⟩⟩, .regular ⟨.polynomial 32,[2, 145],⟨areaIndex (1,3,5),true,(29069/40000)⟩⟩,
   .regular ⟨.polynomial 33,[147, 23],⟨areaIndex (1,4,9),true,(707749/1000000)⟩⟩, .regular ⟨.polynomial 35,[8, 182, 160],⟨areaIndex (0,2,4),true,(169493/500000)⟩⟩,
   .regular ⟨.polynomial 36,[187, 20, 155],⟨areaIndex (0,3,5),true,(300379/1000000)⟩⟩, .regular ⟨.polynomial 64,[184, 9, 150],⟨areaIndex (0,4,7),true,(141381/500000)⟩⟩,
   .regular ⟨.polynomial 37,[185, 59, 17],⟨areaIndex (0,4,9),true,(175487/500000)⟩⟩, .regular ⟨.polynomial 38,[10, 172, 164],⟨areaIndex (1,2,4),true,(172401/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(172401/500000)⟩, ⟨areaIndex (0,4,9),true,(175487/500000)⟩, ⟨areaIndex (0,4,7),true,(141381/500000)⟩,
   ⟨areaIndex (0,3,5),true,(300379/1000000)⟩, ⟨areaIndex (0,2,4),true,(169493/500000)⟩, ⟨areaIndex (1,4,9),true,(707749/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(29069/40000)⟩, ⟨areaIndex (1,3,4),true,(144567/200000)⟩, ⟨areaIndex (3,4,8),false,(68141/200000)⟩,
   ⟨areaIndex (1,7,8),true,(203/1600)⟩, ⟨areaIndex (1,3,8),true,(361871/1000000)⟩, ⟨areaIndex (1,2,8),true,(79401/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 39,[173, 9, 153],⟨areaIndex (1,4,7),true,(2503/8000)⟩⟩, .regular ⟨.polynomial 65,[22, 167, 21],⟨areaIndex (2,3,4),true,(422307/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[23, 166, 32],⟨areaIndex (2,3,8),true,(314471/1000000)⟩⟩, .regular ⟨.polynomial 41,[168, 17, 157],⟨areaIndex (2,4,5),true,(1321/4000)⟩⟩,
   .regular ⟨.polynomial 42,[170, 31, 63],⟨areaIndex (2,4,9),true,(414699/1000000)⟩⟩, .regular ⟨.polynomial 66,[169, 32, 34],⟨areaIndex (2,8,9),true,(16339/50000)⟩⟩,
   .regular ⟨.polynomial 43,[165, 36, 158],⟨areaIndex (3,5,7),true,(61797/200000)⟩⟩, .regular ⟨.polynomial 44,[206, 196, 204, 11, 45],⟨areaIndex (0,2,5),true,(35599/250000)⟩⟩,
   .regular ⟨.polynomial 45,[59, 41, 205, 15, 153],⟨areaIndex (0,1,4),true,(57409/500000)⟩⟩, .regular ⟨.polynomial 5,[9, 76, 189, 16, 153],⟨areaIndex (1,2,3),true,(58833/500000)⟩⟩,
   .regular ⟨.polynomial 46,[179, 176, 31, 6, 41],⟨areaIndex (2,5,7),true,(143109/1000000)⟩⟩, .regular ⟨.polynomial 47,[1, 172, 18, 178, 42],⟨areaIndex (1,3,9),true,(28811/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(28811/250000)⟩, ⟨areaIndex (2,5,7),true,(143109/1000000)⟩, ⟨areaIndex (1,2,3),true,(58833/500000)⟩,
   ⟨areaIndex (0,1,4),true,(57409/500000)⟩, ⟨areaIndex (0,2,5),true,(35599/250000)⟩, ⟨areaIndex (3,5,7),true,(61797/200000)⟩,
   ⟨areaIndex (2,8,9),true,(16339/50000)⟩, ⟨areaIndex (2,4,9),true,(414699/1000000)⟩, ⟨areaIndex (2,4,5),true,(1321/4000)⟩,
   ⟨areaIndex (2,3,8),true,(314471/1000000)⟩, ⟨areaIndex (2,3,4),true,(422307/1000000)⟩, ⟨areaIndex (1,4,7),true,(2503/8000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 8,[19, 5, 189, 174, 157],⟨areaIndex (3,4,7),true,(234297/1000000)⟩⟩, .regular ⟨.polynomial 48,[182, 165, 2, 172, 39],⟨areaIndex (2,5,8),true,(9029/62500)⟩⟩,
   .regular ⟨.polynomial 10,[24, 179, 187, 11, 22],⟨areaIndex (1,2,8),true,(23077/125000)⟩⟩, .regular ⟨.polynomial 49,[22, 199, 176, 73, 3, 17, 159],⟨areaIndex (0,3,7),true,(126441/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[177, 31, 21, 207, 4, 203, 53],⟨areaIndex (0,8,9),true,(10103/100000)⟩⟩, .regular ⟨.polynomial 51,[21, 194, 183, 68, 19, 7, 54],⟨areaIndex (0,2,7),true,(27461/250000)⟩⟩,
   .regular ⟨.polynomial 12,[20, 6, 202, 25, 19, 195, 58],⟨areaIndex (4,7,9),true,(50987/250000)⟩⟩, .regular ⟨.polynomial 52,[70, 185, 196, 23, 3, 19, 50],⟨areaIndex (0,1,7),true,(39969/250000)⟩⟩,
   .regular ⟨.polynomial 67,[48, 185, 172, 24, 44, 186, 52],⟨areaIndex (0,7,8),true,(98927/1000000)⟩⟩, .regular ⟨.polynomial 53,[27, 187, 14, 21, 198, 17, 52],⟨areaIndex (1,5,7),true,(151/500)⟩⟩,
   .regular ⟨.polynomial 55,[0, 187, 174, 22, 74, 188, 54],⟨areaIndex (1,7,8),true,(27159/200000)⟩⟩, .regular ⟨.polynomial 56,[16, 188, 175, 21, 182, 189, 55],⟨areaIndex (3,7,8),true,(132257/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(132257/1000000)⟩, ⟨areaIndex (1,7,8),true,(27159/200000)⟩, ⟨areaIndex (1,5,7),true,(151/500)⟩,
   ⟨areaIndex (0,7,8),true,(98927/1000000)⟩, ⟨areaIndex (0,1,7),true,(39969/250000)⟩, ⟨areaIndex (4,7,9),true,(50987/250000)⟩,
   ⟨areaIndex (0,2,7),true,(27461/250000)⟩, ⟨areaIndex (0,8,9),true,(10103/100000)⟩, ⟨areaIndex (0,3,7),true,(126441/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(23077/125000)⟩, ⟨areaIndex (2,5,8),true,(9029/62500)⟩, ⟨areaIndex (3,4,7),true,(234297/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 68,[24, 181, 19, 201, 204, 11, 168],⟨areaIndex (2,3,7),true,(51673/500000)⟩⟩, .regular ⟨.polynomial 14,[31, 178, 18, 198, 202, 179, 33],⟨areaIndex (1,5,7),true,(4814/15625)⟩⟩,
   .regular ⟨.polynomial 14,[32, 179, 19, 199, 203, 180, 48],⟨areaIndex (3,4,8),true,(177661/1000000)⟩⟩, .regular ⟨.polynomial 15,[34, 179, 26, 186, 204, 181, 44],⟨areaIndex (1,5,8),true,(5391/25000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 12, 205],⟨areaIndex (0,1,3),true,(379317/1000000)⟩⟩, .regular ⟨.polynomial 57,[11, 213, 56],⟨areaIndex (0,2,9),true,(13149/40000)⟩⟩,
   .regular ⟨.polynomial 18,[221, 217, 3],⟨areaIndex (0,3,4),true,(363661/1000000)⟩⟩, .regular ⟨.polynomial 69,[218, 10, 184],⟨areaIndex (0,4,7),true,(284927/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[17, 205, 197],⟨areaIndex (1,2,4),true,(46327/125000)⟩⟩, .regular ⟨.polynomial 58,[40, 178, 144],⟨areaIndex (1,4,5),false,(71667/125000)⟩⟩,
   .regular ⟨.polynomial 60,[207, 11, 187],⟨areaIndex (1,4,7),true,(64359/200000)⟩⟩, .regular ⟨.polynomial 22,[10, 201, 22],⟨areaIndex (2,3,4),true,(430643/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(430643/1000000)⟩, ⟨areaIndex (1,4,7),true,(64359/200000)⟩, ⟨areaIndex (1,4,5),false,(71667/125000)⟩,
   ⟨areaIndex (1,2,4),true,(46327/125000)⟩, ⟨areaIndex (0,4,7),true,(284927/1000000)⟩, ⟨areaIndex (0,3,4),true,(363661/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(13149/40000)⟩, ⟨areaIndex (0,1,3),true,(379317/1000000)⟩, ⟨areaIndex (1,5,8),true,(5391/25000)⟩,
   ⟨areaIndex (3,4,8),true,(177661/1000000)⟩, ⟨areaIndex (1,5,7),true,(4814/15625)⟩, ⟨areaIndex (2,3,7),true,(51673/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 23,[11, 200, 12],⟨areaIndex (2,3,8),true,(328603/1000000)⟩⟩, .regular ⟨.polynomial 24,[202, 23, 191],⟨areaIndex (2,4,5),true,(10327/31250)⟩⟩,
   .regular ⟨.polynomial 62,[197, 14, 190],⟨areaIndex (3,5,7),true,(318257/1000000)⟩⟩, .regular ⟨.polynomial 25,[8],⟨areaIndex (0,1,3),false,(636339/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[11],⟨areaIndex (0,3,4),false,(620683/1000000)⟩⟩, .regular ⟨.polynomial 26,[48],⟨areaIndex (0,1,4),false,(55433/200000)⟩⟩,
   .regular ⟨.polynomial 26,[33],⟨areaIndex (1,3,4),false,(442591/500000)⟩⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (2,4,9),false,(20923/31250)⟩⟩,
   .support 28 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [199, 67] ⟨areaIndex (1,4,5),true,(68481/500000)⟩, .regular ⟨.polynomial 31,[9],⟨areaIndex (2,4,5),false,(569357/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[8],⟨areaIndex (2,3,4),false,(20923/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[6, 20, 234, 238, 231, 204, 28],⟨areaIndex (7,8,9),true,(109623/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(109623/1000000)⟩, ⟨areaIndex (2,3,4),false,(20923/31250)⟩, ⟨areaIndex (2,4,5),false,(569357/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(68481/500000)⟩, ⟨areaIndex (2,4,9),false,(20923/31250)⟩, ⟨areaIndex (1,3,4),false,(442591/500000)⟩,
   ⟨areaIndex (0,1,4),false,(55433/200000)⟩, ⟨areaIndex (0,3,4),false,(620683/1000000)⟩, ⟨areaIndex (0,1,3),false,(636339/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(318257/1000000)⟩, ⟨areaIndex (2,4,5),true,(10327/31250)⟩, ⟨areaIndex (2,3,8),true,(328603/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[5, 35, 13, 225, 245, 51, 237],⟨areaIndex (0,5,7),true,(168389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[6, 36, 14, 226, 6],⟨areaIndex (3,4,7),false,(470387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,3,5, true⟩,[7, 37, 15, 227, 195, 212],⟨areaIndex (3,5,7),false,(64551/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,4,5, true⟩,[8, 38, 16, 228, 17, 162],⟨areaIndex (4,5,7),false,(207957/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[9, 25, 225, 62, 249, 55, 241],⟨areaIndex (0,5,8),true,(114787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[10, 26, 226, 63, 10],⟨areaIndex (1,3,8),false,(614521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,0,4, false⟩,[199, 15, 28, 231, 12, 13, 243],⟨areaIndex (0,4,7),false,(11081/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[200, 16, 29, 232, 12, 10],⟨areaIndex (1,4,7),false,(504667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[201, 17, 30, 233, 201],⟨areaIndex (1,5,7),false,(289457/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[202, 18, 31, 234, 64, 219],⟨areaIndex (3,4,7),true,(48213/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 34, 35, 235, 238, 225, 52],⟨areaIndex (2,7,9),true,(128379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[3, 212, 36, 232, 64, 40],⟨areaIndex (4,8,9),true,(168007/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(168007/1000000)⟩, ⟨areaIndex (2,7,9),true,(128379/1000000)⟩, ⟨areaIndex (3,4,7),true,(48213/200000)⟩,
   ⟨areaIndex (1,5,7),false,(289457/500000)⟩, ⟨areaIndex (1,4,7),false,(504667/1000000)⟩, ⟨areaIndex (0,4,7),false,(11081/25000)⟩,
   ⟨areaIndex (1,3,8),false,(614521/1000000)⟩, ⟨areaIndex (0,5,8),true,(114787/1000000)⟩, ⟨areaIndex (4,5,7),false,(207957/500000)⟩,
   ⟨areaIndex (3,5,7),false,(64551/125000)⟩, ⟨areaIndex (3,4,7),false,(470387/1000000)⟩, ⟨areaIndex (0,5,7),true,(168389/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[13, 2, 226, 35, 229, 22],⟨areaIndex (2,5,7),true,(73703/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, false⟩,[17, 42, 2, 227, 65, 31],⟨areaIndex (0,2,7),true,(55329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[11, 214, 38, 221, 33, 259, 42],⟨areaIndex (0,1,8),true,(78303/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[12, 215, 39, 222, 232, 2],⟨areaIndex (2,5,8),true,(18941/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[12, 216, 217, 218, 68, 56, 2],⟨areaIndex (0,2,8),true,(168809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,7, false⟩,[13, 217, 218, 219, 33, 16],⟨areaIndex (0,7,8),true,(101363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[14, 218, 219, 220, 73, 72, 243],⟨areaIndex (1,3,8),true,(23471/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[15, 219, 220, 221, 32, 41],⟨areaIndex (1,7,8),true,(70423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[16, 220, 221, 222, 179, 18],⟨areaIndex (3,4,8),false,(6569/20000)⟩⟩, .regular ⟨.polynomial 0,[45, 222],⟨areaIndex (1,3,4),true,(732107/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[2, 222],⟨areaIndex (1,3,5),true,(92587/125000)⟩⟩, .regular ⟨.polynomial 33,[224, 23],⟨areaIndex (1,4,9),true,(709473/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(709473/1000000)⟩, ⟨areaIndex (1,3,5),true,(92587/125000)⟩, ⟨areaIndex (1,3,4),true,(732107/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(6569/20000)⟩, ⟨areaIndex (1,7,8),true,(70423/500000)⟩, ⟨areaIndex (1,3,8),true,(23471/62500)⟩,
   ⟨areaIndex (0,7,8),true,(101363/1000000)⟩, ⟨areaIndex (0,2,8),true,(168809/1000000)⟩, ⟨areaIndex (2,5,8),true,(18941/125000)⟩,
   ⟨areaIndex (0,1,8),true,(78303/500000)⟩, ⟨areaIndex (0,2,7),true,(55329/500000)⟩, ⟨areaIndex (2,5,7),true,(73703/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 35,[7, 259, 237],⟨areaIndex (0,2,4),true,(354809/1000000)⟩⟩, .regular ⟨.polynomial 36,[264, 20, 232],⟨areaIndex (0,3,5),true,(300787/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[261, 8, 227],⟨areaIndex (0,4,7),true,(287363/1000000)⟩⟩, .regular ⟨.polynomial 37,[262, 58, 15],⟨areaIndex (0,4,9),true,(362037/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[249, 8, 229],⟨areaIndex (1,4,7),true,(163423/500000)⟩⟩, .regular ⟨.polynomial 65,[52, 243, 19],⟨areaIndex (2,3,4),true,(437411/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[243, 14, 232],⟨areaIndex (2,4,5),true,(42191/125000)⟩⟩, .regular ⟨.polynomial 42,[245, 20, 60],⟨areaIndex (2,4,9),true,(425327/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[244, 21, 32],⟨areaIndex (2,8,9),true,(165501/500000)⟩⟩, .regular ⟨.polynomial 45,[52, 36, 278, 11, 226],⟨areaIndex (0,1,4),true,(121229/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[40, 227, 279, 12, 53],⟨areaIndex (1,4,5),false,(544017/1000000)⟩⟩, .regular ⟨.polynomial 5,[50, 71, 263, 13, 227],⟨areaIndex (1,2,3),true,(123891/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(123891/1000000)⟩, ⟨areaIndex (1,4,5),false,(544017/1000000)⟩, ⟨areaIndex (0,1,4),true,(121229/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(165501/500000)⟩, ⟨areaIndex (2,4,9),true,(425327/1000000)⟩, ⟨areaIndex (2,4,5),true,(42191/125000)⟩,
   ⟨areaIndex (2,3,4),true,(437411/1000000)⟩, ⟨areaIndex (1,4,7),true,(163423/500000)⟩, ⟨areaIndex (0,4,9),true,(362037/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(287363/1000000)⟩, ⟨areaIndex (0,3,5),true,(300787/1000000)⟩, ⟨areaIndex (0,2,4),true,(354809/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 46,[253, 250, 59, 5, 37],⟨areaIndex (2,5,7),true,(148497/1000000)⟩⟩, .regular ⟨.polynomial 47,[1, 246, 15, 252, 38],⟨areaIndex (1,3,9),true,(118899/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[16, 47, 263, 248, 231],⟨areaIndex (3,4,7),true,(122023/500000)⟩⟩, .regular ⟨.polynomial 70,[5, 242, 276, 10, 32],⟨areaIndex (1,4,5),true,(72443/500000)⟩⟩,
   .regular ⟨.polynomial 48,[257, 240, 3, 247, 37],⟨areaIndex (2,5,8),true,(6069/40000)⟩⟩, .regular ⟨.polynomial 10,[22, 254, 262, 52, 20],⟨areaIndex (1,2,8),true,(319/1600)⟩⟩,
   .regular ⟨.polynomial 49,[20, 274, 251, 70, 4, 15, 234],⟨areaIndex (0,3,7),true,(130963/1000000)⟩⟩, .regular ⟨.polynomial 50,[252, 28, 19, 282, 5, 278, 48],⟨areaIndex (0,8,9),true,(25871/250000)⟩⟩,
   .regular ⟨.polynomial 12,[17, 6, 276, 22, 16, 269, 52],⟨areaIndex (4,7,9),true,(267/1250)⟩⟩, .regular ⟨.polynomial 71,[245, 9, 257, 22, 4, 270, 39],⟨areaIndex (2,5,7),true,(30761/200000)⟩⟩,
   .regular ⟨.polynomial 52,[65, 260, 271, 21, 3, 61, 47],⟨areaIndex (0,1,7),true,(34893/200000)⟩⟩, .regular ⟨.polynomial 67,[46, 260, 247, 22, 42, 261, 49],⟨areaIndex (0,7,8),true,(104209/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(104209/1000000)⟩, ⟨areaIndex (0,1,7),true,(34893/200000)⟩, ⟨areaIndex (2,5,7),true,(30761/200000)⟩,
   ⟨areaIndex (4,7,9),true,(267/1250)⟩, ⟨areaIndex (0,8,9),true,(25871/250000)⟩, ⟨areaIndex (0,3,7),true,(130963/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(319/1600)⟩, ⟨areaIndex (2,5,8),true,(6069/40000)⟩, ⟨areaIndex (1,4,5),true,(72443/500000)⟩,
   ⟨areaIndex (3,4,7),true,(122023/500000)⟩, ⟨areaIndex (1,3,9),true,(118899/1000000)⟩, ⟨areaIndex (2,5,7),true,(148497/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 53,[25, 262, 57, 63, 273, 17, 49],⟨areaIndex (1,5,7),true,(20371/62500)⟩⟩, .regular ⟨.polynomial 55,[0, 262, 249, 64, 69, 263, 51],⟨areaIndex (1,7,8),true,(148999/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[59, 263, 250, 20, 257, 264, 52],⟨areaIndex (3,7,8),true,(138623/1000000)⟩⟩, .regular ⟨.polynomial 68,[66, 256, 19, 276, 279, 12, 243],⟨areaIndex (2,3,7),true,(108149/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[29, 253, 61, 273, 277, 254, 31],⟨areaIndex (1,5,7),true,(326173/1000000)⟩⟩, .regular ⟨.polynomial 14,[30, 254, 62, 274, 278, 255, 44],⟨areaIndex (3,4,8),true,(5783/31250)⟩⟩,
   .regular ⟨.polynomial 15,[32, 254, 25, 261, 279, 256, 52],⟨areaIndex (1,5,8),true,(28469/125000)⟩⟩, .regular ⟨.polynomial 16,[8, 12, 280],⟨areaIndex (0,1,3),true,(99607/250000)⟩⟩,
   .regular ⟨.polynomial 18,[295, 291, 2],⟨areaIndex (0,3,4),true,(23191/62500)⟩⟩, .regular ⟨.polynomial 69,[292, 9, 258],⟨areaIndex (0,4,7),true,(290209/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[16, 279, 271],⟨areaIndex (1,2,4),true,(3083/8000)⟩⟩, .regular ⟨.polynomial 59,[284, 9, 8],⟨areaIndex (1,3,8),true,(190311/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(190311/500000)⟩, ⟨areaIndex (1,2,4),true,(3083/8000)⟩, ⟨areaIndex (0,4,7),true,(290209/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(23191/62500)⟩, ⟨areaIndex (0,1,3),true,(99607/250000)⟩, ⟨areaIndex (1,5,8),true,(28469/125000)⟩,
   ⟨areaIndex (3,4,8),true,(5783/31250)⟩, ⟨areaIndex (1,5,7),true,(326173/1000000)⟩, ⟨areaIndex (2,3,7),true,(108149/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(138623/1000000)⟩, ⟨areaIndex (1,7,8),true,(148999/1000000)⟩, ⟨areaIndex (1,5,7),true,(20371/62500)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 60,[281, 10, 261],⟨areaIndex (1,4,7),true,(334999/1000000)⟩⟩, .regular ⟨.polynomial 22,[9, 275, 22],⟨areaIndex (2,3,4),true,(89039/200000)⟩⟩,
   .regular ⟨.polynomial 23,[10, 274, 11],⟨areaIndex (2,3,8),true,(84943/250000)⟩⟩, .regular ⟨.polynomial 24,[276, 22, 265],⟨areaIndex (2,4,5),true,(13509/40000)⟩⟩,
   .regular ⟨.polynomial 62,[271, 13, 264],⟨areaIndex (3,5,7),true,(324623/1000000)⟩⟩, .regular ⟨.polynomial 25,[8],⟨areaIndex (0,1,3),false,(39309/62500)⟩⟩,
   .regular ⟨.polynomial 25,[10],⟨areaIndex (0,3,4),false,(150393/250000)⟩⟩, .regular ⟨.polynomial 26,[45],⟨areaIndex (0,1,4),false,(267893/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[34],⟨areaIndex (1,3,4),false,(878771/1000000)⟩⟩, .regular ⟨.polynomial 31,[7],⟨areaIndex (2,4,5),false,(110961/200000)⟩⟩,
   .regular ⟨.polynomial 31,[6],⟨areaIndex (2,3,4),false,(26491/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[5, 296, 28, 24, 3, 4],⟨areaIndex (0,4,7),false,(443139/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(443139/1000000)⟩, ⟨areaIndex (2,3,4),false,(26491/40000)⟩, ⟨areaIndex (2,4,5),false,(110961/200000)⟩,
   ⟨areaIndex (1,3,4),false,(878771/1000000)⟩, ⟨areaIndex (0,1,4),false,(267893/1000000)⟩, ⟨areaIndex (0,3,4),false,(150393/250000)⟩,
   ⟨areaIndex (0,1,3),false,(39309/62500)⟩, ⟨areaIndex (3,5,7),true,(324623/1000000)⟩, ⟨areaIndex (2,4,5),true,(13509/40000)⟩,
   ⟨areaIndex (2,3,8),true,(84943/250000)⟩, ⟨areaIndex (2,3,4),true,(89039/200000)⟩, ⟨areaIndex (1,4,7),true,(334999/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[5, 18, 307, 311, 304, 277, 27],⟨areaIndex (7,8,9),true,(27911/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,5, false⟩,[1, 274, 25, 308, 318, 38, 64],⟨areaIndex (1,5,8),false,(6714/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[5, 35, 13, 299, 319, 48, 311],⟨areaIndex (0,5,7),true,(172211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[6, 36, 14, 300, 6],⟨areaIndex (3,4,7),false,(112693/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,3,5, true⟩,[7, 37, 15, 301, 269, 286],⟨areaIndex (3,5,7),false,(498073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,4,5, true⟩,[8, 38, 16, 302, 42, 236],⟨areaIndex (4,5,7),false,(395709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[9, 24, 299, 18, 323, 52, 315],⟨areaIndex (0,5,8),true,(11499/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[10, 25, 300, 19, 10],⟨areaIndex (1,3,8),false,(120143/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[273, 15, 27, 305, 11, 40],⟨areaIndex (1,4,7),false,(19781/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[274, 16, 28, 306, 274],⟨areaIndex (1,5,7),false,(143137/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[275, 17, 29, 307, 60, 292],⟨areaIndex (3,4,7),true,(15547/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[3, 32, 33, 308, 311, 298, 50],⟨areaIndex (2,7,9),true,(64923/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(64923/500000)⟩, ⟨areaIndex (3,4,7),true,(15547/62500)⟩, ⟨areaIndex (1,5,7),false,(143137/250000)⟩,
   ⟨areaIndex (1,4,7),false,(19781/40000)⟩, ⟨areaIndex (1,3,8),false,(120143/200000)⟩, ⟨areaIndex (0,5,8),true,(11499/100000)⟩,
   ⟨areaIndex (4,5,7),false,(395709/1000000)⟩, ⟨areaIndex (3,5,7),false,(498073/1000000)⟩, ⟨areaIndex (3,4,7),false,(112693/250000)⟩,
   ⟨areaIndex (0,5,7),true,(172211/1000000)⟩, ⟨areaIndex (1,5,8),false,(6714/15625)⟩, ⟨areaIndex (7,8,9),true,(27911/250000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[3, 285, 34, 305, 3],⟨areaIndex (1,7,8),false,(12341/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,7, false⟩,[4, 286, 35, 306, 310, 9],⟨areaIndex (3,7,8),false,(263739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[5, 287, 36, 307, 62, 41],⟨areaIndex (4,8,9),true,(21699/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[10, 287, 36, 294, 304, 41],⟨areaIndex (2,5,8),true,(158301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,7, false⟩,[10, 288, 289, 290, 30, 13],⟨areaIndex (0,7,8),true,(54339/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[11, 289, 290, 291, 67, 66, 314],⟨areaIndex (1,3,8),true,(15817/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[12, 290, 291, 292, 29, 37],⟨areaIndex (1,7,8),true,(155389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[13, 291, 292, 293, 250, 15],⟨areaIndex (3,4,8),false,(310807/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[41, 293],⟨areaIndex (1,3,4),true,(738473/1000000)⟩⟩, .regular ⟨.polynomial 32,[2, 293],⟨areaIndex (1,3,5),true,(755239/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[333, 15, 301],⟨areaIndex (0,3,5),true,(30099/100000)⟩⟩, .regular ⟨.polynomial 64,[330, 6, 296],⟨areaIndex (0,4,7),true,(147339/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(147339/500000)⟩, ⟨areaIndex (0,3,5),true,(30099/100000)⟩, ⟨areaIndex (1,3,5),true,(755239/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(738473/1000000)⟩, ⟨areaIndex (3,4,8),false,(310807/1000000)⟩, ⟨areaIndex (1,7,8),true,(155389/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(15817/40000)⟩, ⟨areaIndex (0,7,8),true,(54339/500000)⟩, ⟨areaIndex (2,5,8),true,(158301/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(21699/125000)⟩, ⟨areaIndex (3,7,8),false,(263739/1000000)⟩, ⟨areaIndex (1,7,8),false,(12341/40000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 37,[331, 52, 9],⟨areaIndex (0,4,9),true,(92519/250000)⟩⟩, .regular ⟨.polynomial 39,[318, 6, 298],⟨areaIndex (1,4,7),true,(341389/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[46, 312, 15],⟨areaIndex (2,3,4),true,(449901/1000000)⟩⟩, .regular ⟨.polynomial 41,[312, 11, 301],⟨areaIndex (2,4,5),true,(344301/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[314, 16, 55],⟨areaIndex (2,4,9),true,(218223/500000)⟩⟩, .regular ⟨.polynomial 66,[313, 17, 28],⟨areaIndex (2,8,9),true,(33449/100000)⟩⟩,
   .regular ⟨.polynomial 45,[46, 62, 347, 9, 295],⟨areaIndex (0,1,4),true,(127659/1000000)⟩⟩, .regular ⟨.polynomial 45,[35, 296, 348, 10, 47],⟨areaIndex (1,4,5),false,(246697/500000)⟩⟩,
   .regular ⟨.polynomial 5,[45, 66, 332, 11, 296],⟨areaIndex (1,2,3),true,(12803/100000)⟩⟩, .regular ⟨.polynomial 47,[0, 314, 12, 320, 34],⟨areaIndex (1,3,9),true,(60839/500000)⟩⟩,
   .regular ⟨.polynomial 8,[13, 41, 331, 316, 299],⟨areaIndex (3,4,7),true,(250839/1000000)⟩⟩, .regular ⟨.polynomial 72,[14, 308, 328, 0, 26],⟨areaIndex (3,4,8),true,(186049/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(186049/1000000)⟩, ⟨areaIndex (3,4,7),true,(250839/1000000)⟩, ⟨areaIndex (1,3,9),true,(60839/500000)⟩,
   ⟨areaIndex (1,2,3),true,(12803/100000)⟩, ⟨areaIndex (1,4,5),false,(246697/500000)⟩, ⟨areaIndex (0,1,4),true,(127659/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(33449/100000)⟩, ⟨areaIndex (2,4,9),true,(218223/500000)⟩, ⟨areaIndex (2,4,5),true,(344301/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(449901/1000000)⟩, ⟨areaIndex (1,4,7),true,(341389/1000000)⟩, ⟨areaIndex (0,4,9),true,(92519/250000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 73,[12, 308, 33, 309, 30],⟨areaIndex (0,7,8),true,(3429/31250)⟩⟩, .regular ⟨.polynomial 10,[19, 322, 330, 46, 17],⟨areaIndex (1,2,8),true,(109993/500000)⟩⟩,
   .regular ⟨.polynomial 74,[2, 310, 317, 311, 24],⟨areaIndex (4,5,8),true,(49199/500000)⟩⟩, .regular ⟨.polynomial 49,[18, 343, 320, 64, 5, 15, 303],⟨areaIndex (0,3,7),true,(135031/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[16, 6, 344, 19, 15, 337, 46],⟨areaIndex (4,7,9),true,(220927/1000000)⟩⟩, .regular ⟨.polynomial 53,[19, 327, 48, 54, 338, 13, 42],⟨areaIndex (1,5,7),true,(343299/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[339, 13, 319, 55, 8, 328, 43],⟨areaIndex (1,7,9),true,(13249/100000)⟩⟩, .regular ⟨.polynomial 55,[1, 328, 315, 56, 60, 329, 45],⟨areaIndex (1,7,8),true,(80161/500000)⟩⟩,
   .regular ⟨.polynomial 56,[51, 329, 316, 17, 323, 330, 46],⟨areaIndex (3,7,8),true,(145419/1000000)⟩⟩, .regular ⟨.polynomial 68,[58, 322, 16, 342, 345, 10, 309],⟨areaIndex (2,3,7),true,(111547/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[62, 319, 343, 353, 6, 339, 26],⟨areaIndex (0,1,7),true,(187449/1000000)⟩⟩, .regular ⟨.polynomial 14,[25, 320, 54, 340, 344, 8, 27],⟨areaIndex (1,5,7),true,(4407/12500)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(4407/12500)⟩, ⟨areaIndex (0,1,7),true,(187449/1000000)⟩, ⟨areaIndex (2,3,7),true,(111547/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(145419/1000000)⟩, ⟨areaIndex (1,7,8),true,(80161/500000)⟩, ⟨areaIndex (1,7,9),true,(13249/100000)⟩,
   ⟨areaIndex (1,5,7),true,(343299/1000000)⟩, ⟨areaIndex (4,7,9),true,(220927/1000000)⟩, ⟨areaIndex (0,3,7),true,(135031/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(49199/500000)⟩, ⟨areaIndex (1,2,8),true,(109993/500000)⟩, ⟨areaIndex (0,7,8),true,(3429/31250)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 14,[26, 321, 55, 341, 345, 9, 38],⟨areaIndex (3,4,8),true,(95693/500000)⟩⟩, .regular ⟨.polynomial 15,[28, 321, 23, 328, 346, 10, 47],⟨areaIndex (3,4,7),true,(255013/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[29, 322, 28, 323, 281, 37, 36],⟨areaIndex (1,4,5),true,(10547/62500)⟩⟩, .regular ⟨.polynomial 16,[4, 11, 348],⟨areaIndex (0,1,3),true,(10387/25000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 356, 9],⟨areaIndex (0,1,9),true,(412939/1000000)⟩⟩, .regular ⟨.polynomial 69,[360, 16, 326],⟨areaIndex (0,4,7),true,(18483/62500)⟩⟩,
   .regular ⟨.polynomial 19,[16, 347, 339],⟨areaIndex (1,2,4),true,(202993/500000)⟩⟩, .regular ⟨.polynomial 77,[352, 7, 62],⟨areaIndex (1,3,5),true,(770183/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[353, 12, 11],⟨areaIndex (1,3,8),true,(398741/1000000)⟩⟩, .regular ⟨.polynomial 60,[350, 13, 330],⟨areaIndex (1,4,7),true,(173161/500000)⟩⟩,
   .regular ⟨.polynomial 22,[12, 344, 8],⟨areaIndex (2,3,4),true,(11489/25000)⟩⟩, .regular ⟨.polynomial 24,[344, 43, 20],⟨areaIndex (2,4,5),true,(349699/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(349699/1000000)⟩, ⟨areaIndex (2,3,4),true,(11489/25000)⟩, ⟨areaIndex (1,4,7),true,(173161/500000)⟩,
   ⟨areaIndex (1,3,8),true,(398741/1000000)⟩, ⟨areaIndex (1,3,5),true,(770183/1000000)⟩, ⟨areaIndex (1,2,4),true,(202993/500000)⟩,
   ⟨areaIndex (0,4,7),true,(18483/62500)⟩, ⟨areaIndex (0,1,9),true,(412939/1000000)⟩, ⟨areaIndex (0,1,3),true,(10387/25000)⟩,
   ⟨areaIndex (1,4,5),true,(10547/62500)⟩, ⟨areaIndex (3,4,7),true,(255013/1000000)⟩, ⟨areaIndex (3,4,8),true,(95693/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 62,[339, 15, 332],⟨areaIndex (3,5,7),true,(331419/1000000)⟩⟩, .regular ⟨.polynomial 26,[40],⟨areaIndex (0,1,4),false,(261527/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[31],⟨areaIndex (1,3,4),false,(872341/1000000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (2,4,5),false,(13511/25000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (2,3,4),false,(650301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[2, 15, 7, 362, 382, 42, 374],⟨areaIndex (0,5,7),true,(43893/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[3, 16, 8, 363, 3],⟨areaIndex (3,4,7),false,(433019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,4,5, true⟩,[4, 17, 9, 364, 35, 298],⟨areaIndex (4,5,7),false,(183199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[5, 19, 361, 11, 385, 45, 377],⟨areaIndex (0,5,8),true,(115173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[6, 20, 362, 12, 6],⟨areaIndex (1,3,8),false,(117591/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[335, 9, 22, 367, 7, 19],⟨areaIndex (1,4,7),false,(241289/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[336, 10, 23, 368, 336],⟨areaIndex (1,5,7),false,(70719/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(70719/125000)⟩, ⟨areaIndex (1,4,7),false,(241289/500000)⟩, ⟨areaIndex (1,3,8),false,(117591/200000)⟩,
   ⟨areaIndex (0,5,8),true,(115173/1000000)⟩, ⟨areaIndex (4,5,7),false,(183199/500000)⟩, ⟨areaIndex (3,4,7),false,(433019/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(43893/250000)⟩, ⟨areaIndex (2,3,4),false,(650301/1000000)⟩, ⟨areaIndex (2,4,5),false,(13511/25000)⟩,
   ⟨areaIndex (1,3,4),false,(872341/1000000)⟩, ⟨areaIndex (0,1,4),false,(261527/1000000)⟩, ⟨areaIndex (3,5,7),true,(331419/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[337, 11, 24, 369, 51, 354],⟨areaIndex (3,4,7),true,(63977/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[3, 28, 29, 370, 373, 360, 43],⟨areaIndex (2,7,9),true,(131197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[3, 347, 30, 367, 3],⟨areaIndex (1,7,8),false,(148289/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,7, false⟩,[4, 348, 31, 368, 372, 8],⟨areaIndex (3,7,8),false,(248199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,7, false⟩,[8, 348, 349, 37, 22, 10],⟨areaIndex (0,7,8),true,(59813/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[9, 349, 350, 38, 56, 21, 374],⟨areaIndex (1,3,8),true,(428719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[10, 350, 351, 39, 46, 6],⟨areaIndex (1,5,8),false,(201893/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[11, 351, 352, 40, 21, 31],⟨areaIndex (1,7,8),true,(177391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[12, 352, 353, 41, 311, 13],⟨areaIndex (3,4,8),false,(290869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,7, true⟩,[13, 353, 354, 42, 8, 20],⟨areaIndex (3,7,8),true,(37269/250000)⟩⟩,
   .regular ⟨.polynomial 0,[0, 355],⟨areaIndex (1,3,4),true,(374463/500000)⟩⟩, .regular ⟨.polynomial 32,[3, 355],⟨areaIndex (1,3,5),true,(777241/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(777241/1000000)⟩, ⟨areaIndex (1,3,4),true,(374463/500000)⟩, ⟨areaIndex (3,7,8),true,(37269/250000)⟩,
   ⟨areaIndex (3,4,8),false,(290869/1000000)⟩, ⟨areaIndex (1,7,8),true,(177391/1000000)⟩, ⟨areaIndex (1,5,8),false,(201893/500000)⟩,
   ⟨areaIndex (1,3,8),true,(428719/1000000)⟩, ⟨areaIndex (0,7,8),true,(59813/500000)⟩, ⟨areaIndex (3,7,8),false,(248199/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(148289/500000)⟩, ⟨areaIndex (2,7,9),true,(131197/1000000)⟩, ⟨areaIndex (3,4,7),true,(63977/250000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 36,[395, 15, 363],⟨areaIndex (0,3,5),true,(301173/1000000)⟩⟩, .regular ⟨.polynomial 64,[392, 8, 358],⟨areaIndex (0,4,7),true,(152813/500000)⟩⟩,
   .regular ⟨.polynomial 39,[379, 6, 359],⟨areaIndex (1,4,7),true,(363391/1000000)⟩⟩, .regular ⟨.polynomial 65,[41, 373, 14],⟨areaIndex (2,3,4),true,(92091/200000)⟩⟩,
   .regular ⟨.polynomial 42,[374, 14, 47],⟨areaIndex (2,4,9),true,(111281/250000)⟩⟩, .regular ⟨.polynomial 43,[368, 7, 361],⟨areaIndex (3,5,7),true,(83769/250000)⟩⟩,
   .regular ⟨.polynomial 45,[38, 39, 407, 7, 355],⟨areaIndex (0,1,4),true,(2823/20000)⟩⟩, .regular ⟨.polynomial 45,[29, 356, 408, 8, 39],⟨areaIndex (1,4,5),false,(455633/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[1, 49, 39, 5, 356],⟨areaIndex (0,1,7),true,(5897/31250)⟩⟩, .regular ⟨.polynomial 5,[38, 59, 393, 10, 357],⟨areaIndex (1,2,3),true,(133119/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 375, 11, 381, 29],⟨areaIndex (1,3,9),true,(126141/1000000)⟩⟩, .regular ⟨.polynomial 8,[12, 5, 392, 377, 360],⟨areaIndex (3,4,7),true,(262173/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(262173/1000000)⟩, ⟨areaIndex (1,3,9),true,(126141/1000000)⟩, ⟨areaIndex (1,2,3),true,(133119/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(5897/31250)⟩, ⟨areaIndex (1,4,5),false,(455633/1000000)⟩, ⟨areaIndex (0,1,4),true,(2823/20000)⟩,
   ⟨areaIndex (3,5,7),true,(83769/250000)⟩, ⟨areaIndex (2,4,9),true,(111281/250000)⟩, ⟨areaIndex (2,3,4),true,(92091/200000)⟩,
   ⟨areaIndex (1,4,7),true,(363391/1000000)⟩, ⟨areaIndex (0,4,7),true,(152813/500000)⟩, ⟨areaIndex (0,3,5),true,(301173/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 72,[13, 369, 389, 0, 25],⟨areaIndex (3,4,8),true,(194853/1000000)⟩⟩, .regular ⟨.polynomial 73,[11, 369, 31, 370, 29],⟨areaIndex (0,7,8),true,(61069/500000)⟩⟩,
   .regular ⟨.polynomial 79,[2, 370, 8, 371, 30],⟨areaIndex (3,7,8),true,(30319/200000)⟩⟩, .regular ⟨.polynomial 80,[21, 372, 392, 0, 18],⟨areaIndex (1,7,8),true,(23193/125000)⟩⟩,
   .regular ⟨.polynomial 74,[3, 372, 379, 373, 24],⟨areaIndex (4,5,8),true,(53929/500000)⟩⟩, .regular ⟨.polynomial 49,[18, 405, 382, 8, 6, 15, 365],⟨areaIndex (0,3,7),true,(140613/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[399, 13, 379, 47, 7, 388, 37],⟨areaIndex (1,7,9),true,(139757/1000000)⟩⟩, .regular ⟨.polynomial 56,[13, 388, 375, 15, 382, 389, 39],⟨areaIndex (3,7,8),true,(1529/10000)⟩⟩,
   .regular ⟨.polynomial 75,[52, 377, 401, 411, 2, 397, 23],⟨areaIndex (0,1,7),true,(41507/200000)⟩⟩, .regular ⟨.polynomial 14,[21, 378, 15, 398, 402, 4, 24],⟨areaIndex (1,5,7),true,(24383/62500)⟩⟩,
   .regular ⟨.polynomial 15,[23, 378, 19, 385, 403, 5, 27],⟨areaIndex (3,4,7),true,(28103/100000)⟩⟩, .regular ⟨.polynomial 15,[24, 379, 20, 386, 404, 6, 40],⟨areaIndex (1,5,8),true,(131029/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(131029/500000)⟩, ⟨areaIndex (3,4,7),true,(28103/100000)⟩, ⟨areaIndex (1,5,7),true,(24383/62500)⟩,
   ⟨areaIndex (0,1,7),true,(41507/200000)⟩, ⟨areaIndex (3,7,8),true,(1529/10000)⟩, ⟨areaIndex (1,7,9),true,(139757/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(140613/1000000)⟩, ⟨areaIndex (4,5,8),true,(53929/500000)⟩, ⟨areaIndex (1,7,8),true,(23193/125000)⟩,
   ⟨areaIndex (3,7,8),true,(30319/200000)⟩, ⟨areaIndex (0,7,8),true,(61069/500000)⟩, ⟨areaIndex (3,4,8),true,(194853/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 76,[25, 380, 24, 381, 16, 32, 33],⟨areaIndex (3,4,5),true,(48631/500000)⟩⟩, .regular ⟨.polynomial 76,[26, 381, 25, 382, 340, 34, 33],⟨areaIndex (1,4,5),true,(3222/15625)⟩⟩,
   .regular ⟨.polynomial 16,[5, 8, 407],⟨areaIndex (0,1,3),true,(110287/250000)⟩⟩, .regular ⟨.polynomial 69,[418, 13, 384],⟨areaIndex (0,4,7),true,(154069/500000)⟩⟩,
   .regular ⟨.polynomial 77,[409, 6, 22],⟨areaIndex (1,3,5),true,(204551/250000)⟩⟩, .regular ⟨.polynomial 60,[406, 13, 386],⟨areaIndex (1,4,7),true,(46443/125000)⟩⟩,
   .regular ⟨.polynomial 62,[393, 10, 386],⟨areaIndex (3,5,7),true,(3389/10000)⟩⟩, .regular ⟨.polynomial 81,[14, 388, 387],⟨areaIndex (4,5,7),true,(146929/500000)⟩⟩,
   .regular ⟨.polynomial 26,[33],⟨areaIndex (0,1,4),false,(125537/500000)⟩⟩, .regular ⟨.polynomial 26,[26],⟨areaIndex (1,3,4),false,(17177/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[0, 11, 4, 415, 435, 33, 427],⟨areaIndex (0,5,7),true,(11441/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[1, 12, 5, 416, 1],⟨areaIndex (3,4,7),false,(197153/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(197153/500000)⟩, ⟨areaIndex (0,5,7),true,(11441/62500)⟩, ⟨areaIndex (1,3,4),false,(17177/20000)⟩,
   ⟨areaIndex (0,1,4),false,(125537/500000)⟩, ⟨areaIndex (4,5,7),true,(146929/500000)⟩, ⟨areaIndex (3,5,7),true,(3389/10000)⟩,
   ⟨areaIndex (1,4,7),true,(46443/125000)⟩, ⟨areaIndex (1,3,5),true,(204551/250000)⟩, ⟨areaIndex (0,4,7),true,(154069/500000)⟩,
   ⟨areaIndex (0,1,3),true,(110287/250000)⟩, ⟨areaIndex (1,4,5),true,(3222/15625)⟩, ⟨areaIndex (3,4,5),true,(48631/500000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,3,5, true⟩,[2, 13, 6, 417, 385, 11],⟨areaIndex (3,5,7),false,(88813/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,4,5, true⟩,[3, 14, 7, 418, 29, 352],⟨areaIndex (4,5,7),false,(341563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[387, 7, 16, 419, 4, 12],⟨areaIndex (1,4,7),false,(464863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[388, 8, 17, 420, 388],⟨areaIndex (1,5,7),false,(558271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[1, 397, 24, 417, 1],⟨areaIndex (1,7,8),false,(278863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,7, false⟩,[2, 398, 25, 418, 422, 5],⟨areaIndex (3,7,8),false,(54483/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[5, 398, 22, 405, 15, 443, 21],⟨areaIndex (0,1,8),true,(189899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,7, false⟩,[5, 399, 400, 26, 15, 8],⟨areaIndex (0,7,8),true,(133741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[6, 400, 401, 27, 45, 15, 425],⟨areaIndex (1,3,8),true,(9381/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[7, 401, 402, 28, 15, 23],⟨areaIndex (1,7,8),true,(103693/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[8, 402, 403, 29, 361, 10],⟨areaIndex (3,4,8),false,(131451/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,7, true⟩,[9, 403, 404, 30, 24, 16],⟨areaIndex (3,7,8),true,(168793/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(168793/1000000)⟩, ⟨areaIndex (3,4,8),false,(131451/500000)⟩, ⟨areaIndex (1,7,8),true,(103693/500000)⟩,
   ⟨areaIndex (1,3,8),true,(9381/20000)⟩, ⟨areaIndex (0,7,8),true,(133741/1000000)⟩, ⟨areaIndex (0,1,8),true,(189899/1000000)⟩,
   ⟨areaIndex (3,7,8),false,(54483/250000)⟩, ⟨areaIndex (1,7,8),false,(278863/1000000)⟩, ⟨areaIndex (1,5,7),false,(558271/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(464863/1000000)⟩, ⟨areaIndex (4,5,7),false,(341563/1000000)⟩, ⟨areaIndex (3,5,7),false,(88813/200000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[10, 404, 405, 31, 10],⟨areaIndex (4,5,8),false,(155563/1000000)⟩⟩, .regular ⟨.polynomial 0,[1, 406],⟨areaIndex (1,3,4),true,(768643/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[441, 6, 407],⟨areaIndex (0,4,7),true,(319741/1000000)⟩⟩, .regular ⟨.polynomial 82,[6, 27, 414],⟨areaIndex (1,3,5),true,(206027/250000)⟩⟩,
   .regular ⟨.polynomial 83,[433, 6, 4],⟨areaIndex (1,3,8),true,(469179/1000000)⟩⟩, .regular ⟨.polynomial 39,[430, 7, 410],⟨areaIndex (1,4,7),true,(196693/500000)⟩⟩,
   .regular ⟨.polynomial 4,[402, 0, 35],⟨areaIndex (4,7,9),false,(180581/500000)⟩⟩, .regular ⟨.polynomial 43,[418, 7, 411],⟨areaIndex (3,5,7),true,(354793/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[457, 5, 35, 449, 23],⟨areaIndex (0,5,7),true,(195307/1000000)⟩⟩, .regular ⟨.polynomial 8,[7, 1, 438, 32, 406],⟨areaIndex (3,4,7),true,(284551/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[7, 419, 446, 0, 3],⟨areaIndex (0,3,7),true,(77803/500000)⟩⟩, .regular ⟨.polynomial 73,[8, 415, 2, 416, 21],⟨areaIndex (0,7,8),true,(35059/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(35059/250000)⟩, ⟨areaIndex (0,3,7),true,(77803/500000)⟩, ⟨areaIndex (3,4,7),true,(284551/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(195307/1000000)⟩, ⟨areaIndex (3,5,7),true,(354793/1000000)⟩, ⟨areaIndex (4,7,9),false,(180581/500000)⟩,
   ⟨areaIndex (1,4,7),true,(196693/500000)⟩, ⟨areaIndex (1,3,8),true,(469179/1000000)⟩, ⟨areaIndex (1,3,5),true,(206027/250000)⟩,
   ⟨areaIndex (0,4,7),true,(319741/1000000)⟩, ⟨areaIndex (1,3,4),true,(768643/1000000)⟩, ⟨areaIndex (4,5,8),false,(155563/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 86,[441, 28, 6, 4, 20],⟨areaIndex (3,4,7),true,(298957/1000000)⟩⟩, .regular ⟨.polynomial 79,[0, 417, 5, 418, 23],⟨areaIndex (3,7,8),true,(178001/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[19, 419, 2, 439, 21],⟨areaIndex (0,4,8),true,(110099/1000000)⟩⟩, .regular ⟨.polynomial 80,[10, 420, 440, 1, 22],⟨areaIndex (3,4,8),true,(26979/125000)⟩⟩,
   .regular ⟨.polynomial 88,[23, 15, 441, 420, 421],⟨areaIndex (1,5,8),false,(18673/50000)⟩⟩, .regular ⟨.polynomial 74,[1, 421, 428, 422, 23],⟨areaIndex (4,5,8),true,(13179/100000)⟩⟩,
   .regular ⟨.polynomial 75,[39, 423, 447, 3, 7, 443, 19],⟨areaIndex (0,1,7),true,(62511/250000)⟩⟩, .regular ⟨.polynomial 14,[15, 424, 11, 444, 448, 1, 27],⟨areaIndex (3,4,8),true,(109171/500000)⟩⟩,
   .regular ⟨.polynomial 15,[18, 424, 14, 431, 449, 2, 3],⟨areaIndex (3,4,7),true,(32219/100000)⟩⟩, .regular ⟨.polynomial 16,[2, 10, 450],⟨areaIndex (0,1,3),true,(9973/20000)⟩⟩,
   .regular ⟨.polynomial 18,[465, 7, 2],⟨areaIndex (0,3,4),true,(421441/1000000)⟩⟩, .regular ⟨.polynomial 69,[8, 11, 428],⟨areaIndex (0,4,7),true,(68667/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(68667/200000)⟩, ⟨areaIndex (0,3,4),true,(421441/1000000)⟩, ⟨areaIndex (0,1,3),true,(9973/20000)⟩,
   ⟨areaIndex (3,4,7),true,(32219/100000)⟩, ⟨areaIndex (3,4,8),true,(109171/500000)⟩, ⟨areaIndex (0,1,7),true,(62511/250000)⟩,
   ⟨areaIndex (4,5,8),true,(13179/100000)⟩, ⟨areaIndex (1,5,8),false,(18673/50000)⟩, ⟨areaIndex (3,4,8),true,(26979/125000)⟩,
   ⟨areaIndex (0,4,8),true,(110099/1000000)⟩, ⟨areaIndex (3,7,8),true,(178001/1000000)⟩, ⟨areaIndex (3,4,7),true,(298957/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 20,[453, 18, 3],⟨areaIndex (1,3,4),true,(12634/15625)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (0,1,3),false,(578559/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (0,3,4),false,(10027/20000)⟩⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (0,1,4),false,(2991/15625)⟩⟩,
   .support 89 ⟨areaIndex (0,4,7), areaIndex (0,3,4), areaIndex (0,3,7), (1023/1000)⟩ [4, 1] ⟨areaIndex (0,3,7),true,(87537/500000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[3, 458, 0, 10, 1, 2],⟨areaIndex (0,4,7),false,(326977/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(326977/1000000)⟩, ⟨areaIndex (0,3,7),true,(87537/500000)⟩, ⟨areaIndex (0,1,4),false,(2991/15625)⟩,
   ⟨areaIndex (0,3,4),false,(10027/20000)⟩, ⟨areaIndex (0,1,3),false,(578559/1000000)⟩, ⟨areaIndex (1,3,4),true,(12634/15625)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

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
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  exact false_of_endpoints (l := 6) (u := 0)
    (index := areaIndex (0,4,7)) (low := (68667/200000))
    (high := (326977/1000000)) hb36
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmpppmStage0
