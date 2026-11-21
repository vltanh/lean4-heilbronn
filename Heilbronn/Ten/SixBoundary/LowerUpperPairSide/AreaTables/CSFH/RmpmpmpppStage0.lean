module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmpmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(721/1000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((27991/100000),(907/1000)), ((119863/1000000),(694969/1000000)), ((21133/200000),(788577/1000000)), ((4883/20000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(119149/157000))]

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
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,1,3),false,(415356701/500000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (35729857/39250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (173907727/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (415356701/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .six 1 3 0 4 7 9

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .six 1 3 2 4 5 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 2 4 1 3 5 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 2 5 0 3 7 9

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 3 5 1 2 4 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 7 9 0 1 3 5

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,1,3,7)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (2,4,5,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,4,7,9)

def clause11 : Clause := [(relation11.index facts true).getD []]

def terms12 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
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

def relation16 : Relation := .fan (0,1,3) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (0,1,9) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (0,2,4) 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (1,3,4) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (2,3,4) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (2,4,5) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (3,5,7) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 1 3 0 2 4 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 2 4 0 3 7 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 4 7 1 2 3 5

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,2,7,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (2,3,4,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,3,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (2,5,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def terms34 : SignedPoly := [((-1),[(4,5,7),(1,4,7)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(1,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 5) (c := 0) (d := 1) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation35 : Relation := .fan (0,2,9) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨2,0,4,7,9⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 7 8 1 2 3 5

def clause37 : Clause := [(relation37.index facts false).getD []]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   clause12_holds S hbox hs,
   clause13_holds S hbox hs,
   clause14_holds S hs,
   clause15_holds S hs,
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   clause38_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 28, 22],⟨areaIndex (3,5,7),false,(194851/250000)⟩⟩, .regular ⟨.polynomial 1,[30, 25, 29, 26, 3],⟨areaIndex (2,5,7),true,(20813/200000)⟩⟩,
   .regular ⟨.polynomial 2,[31, 11, 0, 18, 1],⟨areaIndex (2,5,8),true,(47613/500000)⟩⟩, .regular ⟨.polynomial 3,[50, 36, 46, 39, 48, 37, 11],⟨areaIndex (4,7,9),true,(93703/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[29, 38, 17, 45, 28, 39, 8],⟨areaIndex (2,5,7),true,(130197/1000000)⟩⟩, .regular ⟨.polynomial 5,[40, 29, 22, 45, 39, 30, 7],⟨areaIndex (1,5,7),true,(26781/200000)⟩⟩,
   .regular ⟨.polynomial 6,[21, 60, 49, 35, 54, 1, 6],⟨areaIndex (0,3,7),true,(93703/1000000)⟩⟩, .regular ⟨.polynomial 7,[47, 24, 31, 42, 45, 26, 8],⟨areaIndex (1,4,7),true,(10269/100000)⟩⟩,
   .regular ⟨.polynomial 8,[43, 51, 58, 39, 66, 23, 16],⟨areaIndex (5,7,9),true,(5967/50000)⟩⟩, .regular ⟨.polynomial 9,[66, 2, 43],⟨areaIndex (0,1,3),true,(279703/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[33, 7, 22],⟨areaIndex (2,4,5),true,(140613/500000)⟩⟩, .regular ⟨.polynomial 11,[35, 31, 7],⟨areaIndex (2,4,9),true,(279703/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(279703/1000000)⟩, ⟨areaIndex (2,4,5),true,(140613/500000)⟩, ⟨areaIndex (0,1,3),true,(279703/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(5967/50000)⟩, ⟨areaIndex (1,4,7),true,(10269/100000)⟩, ⟨areaIndex (0,3,7),true,(93703/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(26781/200000)⟩, ⟨areaIndex (2,5,7),true,(130197/1000000)⟩, ⟨areaIndex (4,7,9),true,(93703/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(47613/500000)⟩, ⟨areaIndex (2,5,7),true,(20813/200000)⟩, ⟨areaIndex (3,5,7),false,(194851/250000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[63],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩, .regular ⟨.polynomial 13,[2],⟨areaIndex (2,4,9),false,(359387/500000)⟩⟩,
   .regular ⟨.polynomial 13,[2],⟨areaIndex (2,4,5),false,(720297/1000000)⟩⟩, .regular ⟨.polynomial 14,[34],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 14,[45],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 15,[6],⟨areaIndex (2,3,4),false,(359387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[5, 52, 11, 75, 70, 55, 44],⟨areaIndex (2,7,9),true,(116991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[26, 0, 62, 72, 70, 49, 37],⟨areaIndex (3,4,7),true,(933/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[27, 1, 63, 73, 69, 47, 34],⟨areaIndex (3,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[27, 37, 65, 70, 64, 36, 12],⟨areaIndex (7,8,9),true,(95783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[27, 32, 64, 68, 29, 8],⟨areaIndex (2,8,9),false,(640207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[26, 40, 17, 57, 27, 55],⟨areaIndex (1,4,7),false,(274197/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(274197/500000)⟩, ⟨areaIndex (2,8,9),false,(640207/1000000)⟩, ⟨areaIndex (7,8,9),true,(95783/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(4717/40000)⟩, ⟨areaIndex (3,4,7),true,(933/6250)⟩, ⟨areaIndex (2,7,9),true,(116991/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(359387/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,4,5),false,(720297/1000000)⟩, ⟨areaIndex (2,4,9),false,(359387/500000)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 4, 48, 52, 63, 59, 56],⟨areaIndex (1,5,7),true,(43101/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 5, 49, 53, 9, 44],⟨areaIndex (3,5,7),false,(33013/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 6, 50, 54, 11, 9],⟨areaIndex (4,5,7),false,(71687/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[11, 43, 24, 54, 86, 17, 85],⟨areaIndex (0,1,8),true,(112601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[5, 6, 9, 49, 87, 0, 84],⟨areaIndex (0,1,7),true,(123601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 38, 8, 45, 19, 87, 0],⟨areaIndex (0,1,8),true,(15451/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 39, 9, 46, 59, 25],⟨areaIndex (2,5,8),true,(116091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 40, 42, 43, 86, 85, 84],⟨areaIndex (0,2,8),true,(61581/500000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 25, 66],⟨areaIndex (0,1,3),true,(9697/31250)⟩⟩, .regular ⟨.polynomial 17,[4, 76, 64],⟨areaIndex (0,1,9),true,(309601/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 80, 57],⟨areaIndex (0,2,4),true,(154581/500000)⟩⟩, .regular ⟨.polynomial 19,[69, 27, 15],⟨areaIndex (1,3,4),true,(34497/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(34497/100000)⟩, ⟨areaIndex (0,2,4),true,(154581/500000)⟩, ⟨areaIndex (0,1,9),true,(309601/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(9697/31250)⟩, ⟨areaIndex (0,2,8),true,(61581/500000)⟩, ⟨areaIndex (2,5,8),true,(116091/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(15451/125000)⟩, ⟨areaIndex (0,1,7),true,(123601/1000000)⟩, ⟨areaIndex (0,1,8),true,(112601/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(71687/125000)⟩, ⟨areaIndex (3,5,7),false,(33013/50000)⟩, ⟨areaIndex (1,5,7),true,(43101/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 20,[64, 60, 16],⟨areaIndex (2,3,4),true,(4191/12500)⟩⟩, .regular ⟨.polynomial 21,[60, 6, 49],⟨areaIndex (2,4,5),true,(302091/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[54, 17, 47],⟨areaIndex (3,5,7),true,(12157/40000)⟩⟩, .regular ⟨.polynomial 23,[98, 74, 97, 80, 26],⟨areaIndex (1,2,5),true,(101513/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[81, 1, 74, 69, 43],⟨areaIndex (2,3,7),true,(2929/31250)⟩⟩, .regular ⟨.polynomial 25,[70, 59, 67, 60, 23],⟨areaIndex (3,5,9),true,(101827/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[100, 71, 92, 2, 45],⟨areaIndex (0,2,5),true,(46893/500000)⟩⟩, .regular ⟨.polynomial 27,[8, 77, 67, 10, 90, 84, 47],⟨areaIndex (0,2,7),true,(11679/125000)⟩⟩,
   .regular ⟨.polynomial 3,[91, 77, 87, 8, 89, 78, 31],⟨areaIndex (4,7,9),true,(116471/1000000)⟩⟩, .regular ⟨.polynomial 4,[7, 79, 58, 86, 69, 80, 49],⟨areaIndex (2,5,7),true,(66299/500000)⟩⟩,
   .regular ⟨.polynomial 28,[61, 11, 89, 9, 94, 70, 32],⟨areaIndex (0,3,7),true,(19083/200000)⟩⟩, .regular ⟨.polynomial 29,[88, 60, 82, 71, 7, 27, 31],⟨areaIndex (1,4,7),true,(4659/40000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(4659/40000)⟩, ⟨areaIndex (0,3,7),true,(19083/200000)⟩, ⟨areaIndex (2,5,7),true,(66299/500000)⟩,
   ⟨areaIndex (4,7,9),true,(116471/1000000)⟩, ⟨areaIndex (0,2,7),true,(11679/125000)⟩, ⟨areaIndex (0,2,5),true,(46893/500000)⟩,
   ⟨areaIndex (3,5,9),true,(101827/1000000)⟩, ⟨areaIndex (2,3,7),true,(2929/31250)⟩, ⟨areaIndex (1,2,5),true,(101513/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(12157/40000)⟩, ⟨areaIndex (2,4,5),true,(302091/1000000)⟩, ⟨areaIndex (2,3,4),true,(4191/12500)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 8,[83, 91, 98, 79, 106, 63, 35],⟨areaIndex (5,7,9),true,(11/80)⟩⟩, .regular ⟨.polynomial 9,[20, 2, 83],⟨areaIndex (0,1,3),true,(19501/62500)⟩⟩,
   .regular ⟨.polynomial 30,[6, 93, 31],⟨areaIndex (0,2,9),true,(303423/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 75, 31],⟨areaIndex (2,3,4),true,(42001/125000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 73, 31],⟨areaIndex (2,3,8),true,(304653/1000000)⟩⟩, .regular ⟨.polynomial 33,[7, 34, 4],⟨areaIndex (2,5,9),true,(387089/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[16],⟨areaIndex (2,4,9),false,(697909/1000000)⟩⟩, .support 34 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [68, 31] ⟨areaIndex (1,4,5),true,(64719/500000)⟩,
   .regular ⟨.polynomial 15,[4],⟨areaIndex (2,4,5),false,(82999/125000)⟩⟩, .regular ⟨.polynomial 15,[19],⟨areaIndex (2,3,4),false,(697909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[45, 92, 11, 29, 7, 95, 84],⟨areaIndex (2,7,9),true,(120141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[66, 0, 102, 15, 110, 7, 77],⟨areaIndex (3,4,7),true,(157763/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(157763/1000000)⟩, ⟨areaIndex (2,7,9),true,(120141/1000000)⟩, ⟨areaIndex (2,3,4),false,(697909/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(82999/125000)⟩, ⟨areaIndex (1,4,5),true,(64719/500000)⟩, ⟨areaIndex (2,4,9),false,(697909/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(387089/1000000)⟩, ⟨areaIndex (2,3,8),true,(304653/1000000)⟩, ⟨areaIndex (2,3,4),true,(42001/125000)⟩,
   ⟨areaIndex (0,2,9),true,(303423/1000000)⟩, ⟨areaIndex (0,1,3),true,(19501/62500)⟩, ⟨areaIndex (5,7,9),true,(11/80)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[67, 1, 103, 16, 109, 7, 74],⟨areaIndex (3,7,8),true,(60681/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[67, 77, 105, 110, 104, 76, 12],⟨areaIndex (7,8,9),true,(48851/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[67, 72, 104, 108, 69, 7],⟨areaIndex (2,8,9),false,(77969/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[66, 24, 38, 97, 100, 89, 9],⟨areaIndex (2,7,9),true,(120621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 4, 88, 23, 24, 99, 8],⟨areaIndex (1,5,7),true,(36843/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 5, 89, 24, 94, 27],⟨areaIndex (2,5,7),true,(133049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 6, 90, 25, 50, 85],⟨areaIndex (3,5,7),false,(2037/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 7, 91, 26, 10, 50],⟨areaIndex (4,5,7),false,(105423/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, false⟩,[13, 23, 4, 92, 33, 17],⟨areaIndex (0,2,7),true,(18773/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[6, 7, 5, 90, 128, 39, 35],⟨areaIndex (0,1,7),true,(131213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 79, 9, 86, 20, 128, 0],⟨areaIndex (0,1,8),true,(129699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 80, 10, 87, 100, 5],⟨areaIndex (2,5,8),true,(117997/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(117997/1000000)⟩, ⟨areaIndex (0,1,8),true,(129699/1000000)⟩, ⟨areaIndex (0,1,7),true,(131213/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(18773/200000)⟩, ⟨areaIndex (4,5,7),false,(105423/200000)⟩, ⟨areaIndex (3,5,7),false,(2037/3125)⟩,
   ⟨areaIndex (2,5,7),true,(133049/1000000)⟩, ⟨areaIndex (1,5,7),true,(36843/200000)⟩, ⟨areaIndex (2,7,9),true,(120621/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(77969/125000)⟩, ⟨areaIndex (7,8,9),true,(48851/500000)⟩, ⟨areaIndex (3,7,8),true,(60681/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 81, 83, 84, 37, 29, 3],⟨areaIndex (0,2,8),true,(131799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[5, 82, 84, 85, 91, 31, 88],⟨areaIndex (3,8,9),true,(94557/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 117, 105],⟨areaIndex (0,1,9),true,(317213/1000000)⟩⟩, .regular ⟨.polynomial 18,[2, 121, 98],⟨areaIndex (0,2,4),true,(317799/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[7, 119, 12],⟨areaIndex (0,2,9),true,(153743/500000)⟩⟩, .regular ⟨.polynomial 19,[111, 29, 17],⟨areaIndex (1,3,4),true,(183619/500000)⟩⟩,
   .regular ⟨.polynomial 20,[37, 102, 18],⟨areaIndex (2,3,4),true,(344491/1000000)⟩⟩, .regular ⟨.polynomial 21,[102, 7, 91],⟨areaIndex (2,4,5),true,(303997/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[96, 19, 89],⟨areaIndex (3,5,7),true,(153681/500000)⟩⟩, .regular ⟨.polynomial 36,[5, 17, 4, 105, 26],⟨areaIndex (0,2,7),true,(95899/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[111, 106, 41, 2, 24],⟨areaIndex (2,5,7),true,(26661/200000)⟩⟩, .regular ⟨.polynomial 24,[124, 2, 117, 112, 86],⟨areaIndex (2,3,7),true,(94051/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(94051/1000000)⟩, ⟨areaIndex (2,5,7),true,(26661/200000)⟩, ⟨areaIndex (0,2,7),true,(95899/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(153681/500000)⟩, ⟨areaIndex (2,4,5),true,(303997/1000000)⟩, ⟨areaIndex (2,3,4),true,(344491/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(183619/500000)⟩, ⟨areaIndex (0,2,9),true,(153743/500000)⟩, ⟨areaIndex (0,2,4),true,(317799/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(317213/1000000)⟩, ⟨areaIndex (3,8,9),true,(94557/1000000)⟩, ⟨areaIndex (0,2,8),true,(131799/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 25,[113, 102, 110, 103, 26],⟨areaIndex (3,5,9),true,(104871/1000000)⟩⟩, .regular ⟨.polynomial 2,[114, 94, 2, 101, 18],⟨areaIndex (2,5,8),true,(59017/500000)⟩⟩,
   .regular ⟨.polynomial 3,[133, 119, 129, 8, 131, 120, 73],⟨areaIndex (4,7,9),true,(7459/62500)⟩⟩, .regular ⟨.polynomial 28,[102, 11, 130, 8, 135, 111, 32],⟨areaIndex (0,3,7),true,(50323/500000)⟩⟩,
   .regular ⟨.polynomial 29,[129, 101, 123, 112, 48, 28, 72],⟨areaIndex (1,4,7),true,(7339/62500)⟩⟩, .regular ⟨.polynomial 37,[130, 98, 124, 110, 49, 28, 73],⟨areaIndex (1,7,8),true,(47139/500000)⟩⟩,
   .regular ⟨.polynomial 9,[20, 2, 124],⟨areaIndex (0,1,3),true,(324859/1000000)⟩⟩, .regular ⟨.polynomial 30,[9, 134, 27],⟨areaIndex (0,2,9),true,(3869/12500)⟩⟩,
   .regular ⟨.polynomial 31,[8, 116, 32],⟨areaIndex (2,3,4),true,(172407/500000)⟩⟩, .regular ⟨.polynomial 32,[9, 114, 32],⟨areaIndex (2,3,8),true,(308413/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[117, 8, 106],⟨areaIndex (2,4,5),true,(152017/500000)⟩⟩, .regular ⟨.polynomial 33,[12, 31, 46],⟨areaIndex (2,5,9),true,(195713/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(195713/500000)⟩, ⟨areaIndex (2,4,5),true,(152017/500000)⟩, ⟨areaIndex (2,3,8),true,(308413/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(172407/500000)⟩, ⟨areaIndex (0,2,9),true,(3869/12500)⟩, ⟨areaIndex (0,1,3),true,(324859/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(47139/500000)⟩, ⟨areaIndex (1,4,7),true,(7339/62500)⟩, ⟨areaIndex (0,3,7),true,(50323/500000)⟩,
   ⟨areaIndex (4,7,9),true,(7459/62500)⟩, ⟨areaIndex (2,5,8),true,(59017/500000)⟩, ⟨areaIndex (3,5,9),true,(104871/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 13,[1],⟨areaIndex (2,4,9),false,(347983/500000)⟩⟩, .regular ⟨.polynomial 15,[4],⟨areaIndex (2,4,5),false,(327593/500000)⟩⟩,
   .regular ⟨.polynomial 15,[3],⟨areaIndex (2,3,4),false,(347983/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[86, 133, 11, 29, 7, 136, 125],⟨areaIndex (2,7,9),true,(3779/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[107, 0, 143, 18, 151, 7, 118],⟨areaIndex (3,4,7),true,(79577/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[108, 1, 144, 19, 150, 7, 27],⟨areaIndex (3,7,8),true,(122081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[107, 112, 144, 148, 109, 5],⟨areaIndex (2,8,9),false,(622219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[106, 22, 38, 137, 140, 129, 7],⟨areaIndex (2,7,9),true,(121029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 3, 128, 20, 133, 9],⟨areaIndex (2,5,7),true,(133823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 4, 129, 21, 89, 124],⟨areaIndex (3,5,7),false,(650663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 5, 130, 22, 8, 89],⟨areaIndex (4,5,7),false,(259993/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, false⟩,[10, 20, 3, 131, 31, 15],⟨areaIndex (0,2,7),true,(773/8000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(773/8000)⟩, ⟨areaIndex (4,5,7),false,(259993/500000)⟩, ⟨areaIndex (3,5,7),false,(650663/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(133823/1000000)⟩, ⟨areaIndex (2,7,9),true,(121029/1000000)⟩, ⟨areaIndex (2,8,9),false,(622219/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(122081/1000000)⟩, ⟨areaIndex (3,4,7),true,(79577/500000)⟩, ⟨areaIndex (2,7,9),true,(3779/31250)⟩,
   ⟨areaIndex (2,3,4),false,(347983/500000)⟩, ⟨areaIndex (2,4,5),false,(327593/500000)⟩, ⟨areaIndex (2,4,9),false,(347983/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[5, 46, 4, 129, 167, 37, 33],⟨areaIndex (0,1,7),true,(2673/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 118, 7, 125, 18, 167, 0],⟨areaIndex (0,1,8),true,(2639/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 119, 8, 126, 139, 5],⟨areaIndex (2,5,8),true,(118321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 120, 122, 123, 35, 68, 3],⟨areaIndex (0,2,8),true,(67179/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[5, 121, 123, 124, 130, 27, 127],⟨areaIndex (3,8,9),true,(95123/1000000)⟩⟩, .regular ⟨.polynomial 38,[23, 122],⟨areaIndex (1,3,5),true,(43383/62500)⟩⟩,
   .regular ⟨.polynomial 17,[5, 157, 145],⟨areaIndex (0,1,9),true,(6393/20000)⟩⟩, .regular ⟨.polynomial 18,[3, 161, 138],⟨areaIndex (0,2,4),true,(160179/500000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 159, 12],⟨areaIndex (0,2,9),true,(155327/500000)⟩⟩, .regular ⟨.polynomial 19,[151, 28, 16],⟨areaIndex (1,3,4),true,(184789/500000)⟩⟩,
   .regular ⟨.polynomial 20,[34, 142, 17],⟨areaIndex (2,3,4),true,(69241/200000)⟩⟩, .regular ⟨.polynomial 21,[142, 8, 131],⟨areaIndex (2,4,5),true,(304321/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(304321/1000000)⟩, ⟨areaIndex (2,3,4),true,(69241/200000)⟩, ⟨areaIndex (1,3,4),true,(184789/500000)⟩,
   ⟨areaIndex (0,2,9),true,(155327/500000)⟩, ⟨areaIndex (0,2,4),true,(160179/500000)⟩, ⟨areaIndex (0,1,9),true,(6393/20000)⟩,
   ⟨areaIndex (1,3,5),true,(43383/62500)⟩, ⟨areaIndex (3,8,9),true,(95123/1000000)⟩, ⟨areaIndex (0,2,8),true,(67179/500000)⟩,
   ⟨areaIndex (2,5,8),true,(118321/1000000)⟩, ⟨areaIndex (0,1,8),true,(2639/20000)⟩, ⟨areaIndex (0,1,7),true,(2673/20000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 22,[136, 18, 129],⟨areaIndex (3,5,7),true,(308081/1000000)⟩⟩, .regular ⟨.polynomial 23,[180, 7, 179, 162, 108],⟨areaIndex (1,2,5),true,(101529/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 18, 5, 146, 25],⟨areaIndex (0,2,7),true,(48611/500000)⟩⟩, .regular ⟨.polynomial 1,[152, 147, 39, 3, 24],⟨areaIndex (2,5,7),true,(66931/500000)⟩⟩,
   .regular ⟨.polynomial 24,[165, 3, 158, 153, 127],⟨areaIndex (2,3,7),true,(47059/500000)⟩⟩, .regular ⟨.polynomial 25,[154, 143, 151, 144, 26],⟨areaIndex (3,5,9),true,(26291/250000)⟩⟩,
   .regular ⟨.polynomial 26,[184, 155, 176, 4, 129],⟨areaIndex (0,2,5),true,(9379/100000)⟩⟩, .regular ⟨.polynomial 2,[156, 136, 3, 143, 21],⟨areaIndex (2,5,8),true,(118327/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[175, 161, 171, 10, 173, 162, 115],⟨areaIndex (4,7,9),true,(23929/200000)⟩⟩, .regular ⟨.polynomial 28,[144, 13, 172, 10, 177, 153, 32],⟨areaIndex (0,3,7),true,(50749/500000)⟩⟩,
   .regular ⟨.polynomial 29,[171, 143, 16, 154, 8, 29, 114],⟨areaIndex (1,4,7),true,(29399/250000)⟩⟩, .regular ⟨.polynomial 37,[172, 140, 17, 152, 9, 29, 115],⟨areaIndex (1,7,8),true,(47187/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(47187/500000)⟩, ⟨areaIndex (1,4,7),true,(29399/250000)⟩, ⟨areaIndex (0,3,7),true,(50749/500000)⟩,
   ⟨areaIndex (4,7,9),true,(23929/200000)⟩, ⟨areaIndex (2,5,8),true,(118327/1000000)⟩, ⟨areaIndex (0,2,5),true,(9379/100000)⟩,
   ⟨areaIndex (3,5,9),true,(26291/250000)⟩, ⟨areaIndex (2,3,7),true,(47059/500000)⟩, ⟨areaIndex (2,5,7),true,(66931/500000)⟩,
   ⟨areaIndex (0,2,7),true,(48611/500000)⟩, ⟨areaIndex (1,2,5),true,(101529/1000000)⟩, ⟨areaIndex (3,5,7),true,(308081/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 8,[18, 175, 182, 163, 190, 147, 119],⟨areaIndex (5,7,9),true,(137517/1000000)⟩⟩, .regular ⟨.polynomial 9,[24, 3, 167],⟨areaIndex (0,1,3),true,(82037/250000)⟩⟩,
   .regular ⟨.polynomial 30,[11, 177, 30],⟨areaIndex (0,2,9),true,(311251/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 159, 34],⟨areaIndex (2,3,4),true,(10821/31250)⟩⟩,
   .regular ⟨.polynomial 32,[11, 157, 34],⟨areaIndex (2,3,8),true,(309199/1000000)⟩⟩, .regular ⟨.polynomial 10,[160, 9, 149],⟨areaIndex (2,4,5),true,(304327/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[0],⟨areaIndex (2,4,9),false,(695673/1000000)⟩⟩, .regular ⟨.polynomial 15,[3],⟨areaIndex (2,4,5),false,(20429/31250)⟩⟩,
   .regular ⟨.polynomial 15,[2],⟨areaIndex (2,3,4),false,(695673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[128, 175, 11, 32, 6, 178, 167],⟨areaIndex (2,7,9),true,(121151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[149, 0, 185, 19, 193, 6, 160],⟨areaIndex (3,4,7),true,(159409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[150, 1, 186, 20, 192, 6, 30],⟨areaIndex (3,7,8),true,(122269/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(122269/1000000)⟩, ⟨areaIndex (3,4,7),true,(159409/1000000)⟩, ⟨areaIndex (2,7,9),true,(121151/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(695673/1000000)⟩, ⟨areaIndex (2,4,5),false,(20429/31250)⟩, ⟨areaIndex (2,4,9),false,(695673/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(304327/1000000)⟩, ⟨areaIndex (2,3,8),true,(309199/1000000)⟩, ⟨areaIndex (2,3,4),true,(10821/31250)⟩,
   ⟨areaIndex (0,2,9),true,(311251/1000000)⟩, ⟨areaIndex (0,1,3),true,(82037/250000)⟩, ⟨areaIndex (5,7,9),true,(137517/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[150, 160, 188, 193, 187, 159, 11],⟨areaIndex (7,8,9),true,(97703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[150, 155, 187, 191, 152, 6],⟨areaIndex (2,8,9),false,(155497/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 3, 170, 21, 175, 8],⟨areaIndex (2,5,7),true,(33487/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 4, 171, 22, 131, 166],⟨areaIndex (3,5,7),false,(650459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 5, 172, 23, 8, 131],⟨areaIndex (4,5,7),false,(1297/2500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, false⟩,[10, 20, 7, 173, 33, 14],⟨areaIndex (0,2,7),true,(97399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[4, 5, 8, 171, 209, 40, 35],⟨areaIndex (0,1,7),true,(5379/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 160, 7, 167, 17, 209, 0],⟨areaIndex (0,1,8),true,(2651/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 161, 8, 168, 181, 5],⟨areaIndex (2,5,8),true,(14797/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 162, 164, 165, 37, 26, 3],⟨areaIndex (0,2,8),true,(135051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[5, 163, 165, 166, 172, 28, 169],⟨areaIndex (3,8,9),true,(4759/50000)⟩⟩, .regular ⟨.polynomial 38,[23, 164],⟨areaIndex (1,3,5),true,(43389/62500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(43389/62500)⟩, ⟨areaIndex (3,8,9),true,(4759/50000)⟩, ⟨areaIndex (0,2,8),true,(135051/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(14797/125000)⟩, ⟨areaIndex (0,1,8),true,(2651/20000)⟩, ⟨areaIndex (0,1,7),true,(5379/40000)⟩,
   ⟨areaIndex (0,2,7),true,(97399/1000000)⟩, ⟨areaIndex (4,5,7),false,(1297/2500)⟩, ⟨areaIndex (3,5,7),false,(650459/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(33487/250000)⟩, ⟨areaIndex (2,8,9),false,(155497/250000)⟩, ⟨areaIndex (7,8,9),true,(97703/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 17,[5, 199, 187],⟨areaIndex (0,1,9),true,(12819/40000)⟩⟩, .regular ⟨.polynomial 18,[3, 203, 180],⟨areaIndex (0,2,4),true,(321051/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 201, 16],⟨areaIndex (0,2,9),true,(6231/20000)⟩⟩, .regular ⟨.polynomial 19,[193, 28, 16],⟨areaIndex (1,3,4),true,(74001/200000)⟩⟩,
   .regular ⟨.polynomial 20,[35, 184, 17],⟨areaIndex (2,3,4),true,(346527/1000000)⟩⟩, .regular ⟨.polynomial 21,[184, 8, 173],⟨areaIndex (2,4,5),true,(38047/125000)⟩⟩,
   .regular ⟨.polynomial 22,[178, 18, 171],⟨areaIndex (3,5,7),true,(308269/1000000)⟩⟩, .regular ⟨.polynomial 23,[222, 7, 221, 204, 150],⟨areaIndex (1,2,5),true,(50771/500000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 22, 5, 188, 25],⟨areaIndex (0,2,7),true,(97559/1000000)⟩⟩, .regular ⟨.polynomial 1,[194, 189, 40, 3, 24],⟨areaIndex (2,5,7),true,(26791/200000)⟩⟩,
   .regular ⟨.polynomial 24,[207, 3, 200, 195, 169],⟨areaIndex (2,3,7),true,(11767/125000)⟩⟩, .regular ⟨.polynomial 25,[196, 185, 193, 186, 26],⟨areaIndex (3,5,9),true,(13151/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(13151/125000)⟩, ⟨areaIndex (2,3,7),true,(11767/125000)⟩, ⟨areaIndex (2,5,7),true,(26791/200000)⟩,
   ⟨areaIndex (0,2,7),true,(97559/1000000)⟩, ⟨areaIndex (1,2,5),true,(50771/500000)⟩, ⟨areaIndex (3,5,7),true,(308269/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(38047/125000)⟩, ⟨areaIndex (2,3,4),true,(346527/1000000)⟩, ⟨areaIndex (1,3,4),true,(74001/200000)⟩,
   ⟨areaIndex (0,2,9),true,(6231/20000)⟩, ⟨areaIndex (0,2,4),true,(321051/1000000)⟩, ⟨areaIndex (0,1,9),true,(12819/40000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 26,[226, 197, 218, 4, 171],⟨areaIndex (0,2,5),true,(46897/500000)⟩⟩, .regular ⟨.polynomial 2,[198, 178, 3, 185, 21],⟨areaIndex (2,5,8),true,(118377/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[217, 203, 213, 10, 215, 204, 157],⟨areaIndex (4,7,9),true,(119701/1000000)⟩⟩, .regular ⟨.polynomial 28,[186, 13, 214, 10, 219, 195, 32],⟨areaIndex (0,3,7),true,(25419/250000)⟩⟩,
   .regular ⟨.polynomial 29,[213, 185, 16, 196, 8, 29, 156],⟨areaIndex (1,4,7),true,(29409/250000)⟩⟩, .regular ⟨.polynomial 37,[214, 182, 17, 194, 9, 29, 157],⟨areaIndex (1,7,8),true,(94407/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[18, 217, 224, 205, 232, 189, 161],⟨areaIndex (5,7,9),true,(137529/1000000)⟩⟩, .regular ⟨.polynomial 9,[24, 3, 209],⟨areaIndex (0,1,3),true,(329151/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[11, 219, 34],⟨areaIndex (0,2,9),true,(31171/100000)⟩⟩, .regular ⟨.polynomial 31,[10, 201, 34],⟨areaIndex (2,3,4),true,(69309/200000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 199, 34],⟨areaIndex (2,3,8),true,(61881/200000)⟩⟩, .regular ⟨.polynomial 10,[202, 9, 191],⟨areaIndex (2,4,5),true,(304377/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(304377/1000000)⟩, ⟨areaIndex (2,3,8),true,(61881/200000)⟩, ⟨areaIndex (2,3,4),true,(69309/200000)⟩,
   ⟨areaIndex (0,2,9),true,(31171/100000)⟩, ⟨areaIndex (0,1,3),true,(329151/1000000)⟩, ⟨areaIndex (5,7,9),true,(137529/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(94407/1000000)⟩, ⟨areaIndex (1,4,7),true,(29409/250000)⟩, ⟨areaIndex (0,3,7),true,(25419/250000)⟩,
   ⟨areaIndex (4,7,9),true,(119701/1000000)⟩, ⟨areaIndex (2,5,8),true,(118377/1000000)⟩, ⟨areaIndex (0,2,5),true,(46897/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 13,[0],⟨areaIndex (2,4,9),false,(695623/1000000)⟩⟩, .regular ⟨.polynomial 15,[3],⟨areaIndex (2,4,5),false,(130691/200000)⟩⟩,
   .regular ⟨.polynomial 15,[2],⟨areaIndex (2,3,4),false,(695623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[170, 217, 11, 32, 6, 220, 209],⟨areaIndex (2,7,9),true,(12121/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[191, 0, 227, 19, 235, 6, 202],⟨areaIndex (3,4,7),true,(79731/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[192, 1, 228, 20, 234, 6, 30],⟨areaIndex (3,7,8),true,(24461/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[192, 202, 230, 235, 229, 201, 11],⟨areaIndex (7,8,9),true,(19541/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[192, 197, 229, 233, 194, 6],⟨areaIndex (2,8,9),false,(621949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 3, 212, 21, 217, 8],⟨areaIndex (2,5,7),true,(133973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 4, 213, 22, 173, 208],⟨areaIndex (3,5,7),false,(130083/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 5, 214, 23, 8, 173],⟨areaIndex (4,5,7),false,(259287/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, false⟩,[10, 20, 7, 215, 33, 14],⟨areaIndex (0,2,7),true,(19523/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(19523/200000)⟩, ⟨areaIndex (4,5,7),false,(259287/500000)⟩, ⟨areaIndex (3,5,7),false,(130083/200000)⟩,
   ⟨areaIndex (2,5,7),true,(133973/1000000)⟩, ⟨areaIndex (2,8,9),false,(621949/1000000)⟩, ⟨areaIndex (7,8,9),true,(19541/200000)⟩,
   ⟨areaIndex (3,7,8),true,(24461/200000)⟩, ⟨areaIndex (3,4,7),true,(79731/500000)⟩, ⟨areaIndex (2,7,9),true,(12121/100000)⟩,
   ⟨areaIndex (2,3,4),false,(695623/1000000)⟩, ⟨areaIndex (2,4,5),false,(130691/200000)⟩, ⟨areaIndex (2,4,9),false,(695623/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[4, 5, 8, 213, 251, 40, 35],⟨areaIndex (0,1,7),true,(67361/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 202, 7, 209, 17, 251, 0],⟨areaIndex (0,1,8),true,(132731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 203, 8, 210, 223, 5],⟨areaIndex (2,5,8),true,(29597/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 204, 206, 207, 37, 26, 3],⟨areaIndex (0,2,8),true,(27047/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[5, 205, 207, 208, 214, 28, 211],⟨areaIndex (3,8,9),true,(95189/1000000)⟩⟩, .regular ⟨.polynomial 38,[23, 206],⟨areaIndex (1,3,5),true,(694257/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 241, 229],⟨areaIndex (0,1,9),true,(160361/500000)⟩⟩, .regular ⟨.polynomial 18,[3, 245, 222],⟨areaIndex (0,2,4),true,(64247/200000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 243, 16],⟨areaIndex (0,2,9),true,(12473/40000)⟩⟩, .regular ⟨.polynomial 19,[235, 28, 16],⟨areaIndex (1,3,4),true,(185049/500000)⟩⟩,
   .regular ⟨.polynomial 20,[35, 226, 17],⟨areaIndex (2,3,4),true,(173299/500000)⟩⟩, .regular ⟨.polynomial 21,[226, 8, 215],⟨areaIndex (2,4,5),true,(76097/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(76097/250000)⟩, ⟨areaIndex (2,3,4),true,(173299/500000)⟩, ⟨areaIndex (1,3,4),true,(185049/500000)⟩,
   ⟨areaIndex (0,2,9),true,(12473/40000)⟩, ⟨areaIndex (0,2,4),true,(64247/200000)⟩, ⟨areaIndex (0,1,9),true,(160361/500000)⟩,
   ⟨areaIndex (1,3,5),true,(694257/1000000)⟩, ⟨areaIndex (3,8,9),true,(95189/1000000)⟩, ⟨areaIndex (0,2,8),true,(27047/200000)⟩,
   ⟨areaIndex (2,5,8),true,(29597/250000)⟩, ⟨areaIndex (0,1,8),true,(132731/1000000)⟩, ⟨areaIndex (0,1,7),true,(67361/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 22,[220, 18, 213],⟨areaIndex (3,5,7),true,(61661/200000)⟩⟩, .regular ⟨.polynomial 23,[264, 7, 263, 246, 192],⟨areaIndex (1,2,5),true,(50773/500000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 22, 5, 230, 25],⟨areaIndex (0,2,7),true,(48831/500000)⟩⟩, .regular ⟨.polynomial 24,[248, 2, 241, 236, 210],⟨areaIndex (2,3,7),true,(94139/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[237, 226, 234, 227, 25],⟨areaIndex (3,5,9),true,(1644/15625)⟩⟩, .regular ⟨.polynomial 26,[267, 238, 259, 3, 212],⟨areaIndex (0,2,5),true,(18759/200000)⟩⟩,
   .regular ⟨.polynomial 3,[257, 243, 253, 8, 255, 244, 197],⟨areaIndex (4,7,9),true,(119713/1000000)⟩⟩, .regular ⟨.polynomial 28,[226, 11, 254, 8, 259, 235, 30],⟨areaIndex (0,3,7),true,(50859/500000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 255, 28],⟨areaIndex (0,2,9),true,(4873/15625)⟩⟩, .regular ⟨.polynomial 31,[5, 237, 28],⟨areaIndex (2,3,4),true,(346601/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 235, 28],⟨areaIndex (2,3,8),true,(77361/250000)⟩⟩, .regular ⟨.polynomial 13,[11],⟨areaIndex (2,4,9),false,(173903/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(173903/250000)⟩, ⟨areaIndex (2,3,8),true,(77361/250000)⟩, ⟨areaIndex (2,3,4),true,(346601/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(4873/15625)⟩, ⟨areaIndex (0,3,7),true,(50859/500000)⟩, ⟨areaIndex (4,7,9),true,(119713/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(18759/200000)⟩, ⟨areaIndex (3,5,9),true,(1644/15625)⟩, ⟨areaIndex (2,3,7),true,(94139/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(48831/500000)⟩, ⟨areaIndex (1,2,5),true,(50773/500000)⟩, ⟨areaIndex (3,5,7),true,(61661/200000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 15,[2],⟨areaIndex (2,4,5),false,(653399/1000000)⟩⟩, .regular ⟨.polynomial 15,[13],⟨areaIndex (2,3,4),false,(173903/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[205, 252, 6, 25, 5, 255, 244],⟨areaIndex (2,7,9),true,(121231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[226, 0, 262, 12, 270, 5, 237],⟨areaIndex (3,4,7),true,(6379/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[227, 1, 263, 13, 269, 5, 23],⟨areaIndex (3,7,8),true,(15289/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[226, 231, 263, 267, 228, 5],⟨areaIndex (2,8,9),false,(31097/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[4, 2, 246, 14, 5, 205],⟨areaIndex (4,5,7),false,(8102/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, false⟩,[7, 12, 4, 247, 23, 10],⟨areaIndex (0,2,7),true,(1221/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[2, 37, 5, 245, 283, 30, 25],⟨areaIndex (0,1,7),true,(33699/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 234, 236, 237, 25, 15, 1],⟨areaIndex (0,2,8),true,(33821/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 235, 237, 238, 244, 17, 241],⟨areaIndex (3,8,9),true,(9519/100000)⟩⟩, .regular ⟨.polynomial 18,[1, 273, 250],⟨areaIndex (0,2,4),true,(80321/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(80321/250000)⟩, ⟨areaIndex (3,8,9),true,(9519/100000)⟩, ⟨areaIndex (0,2,8),true,(33821/250000)⟩,
   ⟨areaIndex (0,1,7),true,(33699/250000)⟩, ⟨areaIndex (0,2,7),true,(1221/12500)⟩, ⟨areaIndex (4,5,7),false,(8102/15625)⟩,
   ⟨areaIndex (2,8,9),false,(31097/50000)⟩, ⟨areaIndex (3,7,8),true,(15289/125000)⟩, ⟨areaIndex (3,4,7),true,(6379/40000)⟩,
   ⟨areaIndex (2,7,9),true,(121231/1000000)⟩, ⟨areaIndex (2,3,4),false,(173903/250000)⟩, ⟨areaIndex (2,4,5),false,(653399/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 35,[4, 271, 9],⟨areaIndex (0,2,9),true,(311911/1000000)⟩⟩, .regular ⟨.polynomial 20,[21, 253, 9],⟨areaIndex (2,3,4),true,(173307/500000)⟩⟩,
   .regular ⟨.polynomial 22,[246, 9, 239],⟨areaIndex (3,5,7),true,(38539/125000)⟩⟩, .regular ⟨.polynomial 36,[3, 12, 2, 255, 15],⟨areaIndex (0,2,7),true,(48847/500000)⟩⟩,
   .regular ⟨.polynomial 24,[273, 1, 266, 261, 235],⟨areaIndex (2,3,7),true,(4707/50000)⟩⟩, .regular ⟨.polynomial 28,[248, 5, 276, 3, 281, 257, 17],⟨areaIndex (0,3,7),true,(3179/31250)⟩⟩,
   .regular ⟨.polynomial 30,[2, 277, 15],⟨areaIndex (0,2,9),true,(12477/40000)⟩⟩, .regular ⟨.polynomial 32,[2, 256, 14],⟨areaIndex (2,3,8),true,(77363/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[223, 270, 2, 11, 1, 273, 262],⟨areaIndex (2,7,9),true,(60619/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[244, 0, 280, 5, 286, 1, 10],⟨areaIndex (3,7,8),true,(61157/500000)⟩⟩,
   .regular ⟨.polynomial 22,[254, 0, 247],⟨areaIndex (3,5,7),true,(154157/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(154157/500000)⟩, ⟨areaIndex (3,7,8),true,(61157/500000)⟩, ⟨areaIndex (2,7,9),true,(60619/500000)⟩,
   ⟨areaIndex (2,3,8),true,(77363/250000)⟩, ⟨areaIndex (0,2,9),true,(12477/40000)⟩, ⟨areaIndex (0,3,7),true,(3179/31250)⟩,
   ⟨areaIndex (2,3,7),true,(4707/50000)⟩, ⟨areaIndex (0,2,7),true,(48847/500000)⟩, ⟨areaIndex (3,5,7),true,(38539/125000)⟩,
   ⟨areaIndex (2,3,4),true,(173307/500000)⟩, ⟨areaIndex (0,2,9),true,(311911/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(154157/500000)⟩]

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
  have hsub : exported.all (state19.contains) = true := by decide +kernel
  intro e he
  exact hb20 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmpppStage0
