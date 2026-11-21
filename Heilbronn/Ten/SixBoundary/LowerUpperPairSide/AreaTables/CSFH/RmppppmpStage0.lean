module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppppmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(589857/1000000)), ((45169/100000),(881577/1000000)), ((83193/200000),(907/1000)), ((45169/100000),(881577/1000000)), ((436341/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((170457/1000000),(788577/1000000)), ((119863/1000000),(188523/250000)), ((21133/200000),(580613/1000000)), ((10339/31250),(907/1000)), ((71/100),(1)), ((119863/1000000),(184347/250000))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) false,
   Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(72702751619/125000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(95799283/100000000)⟩,
   ⟨areaIndex (2,3,4),false,(54831/100000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,8),false,(162232369/200000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,3),false,(407671031323/500000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(52297248381/125000000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(53040259221/125000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(45169/100000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (72702751619/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (95799283/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (54831/100000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (162232369/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (407671031323/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (52297248381/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (53040259221/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (45169/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 7 3 4 5 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 3 8 0 2 4 5

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 9 0 2 4 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 7 9 2 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (2,4,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,5,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (3,4,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (4,5,8,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def terms18 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (0,1,3) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,2,9) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,3,8) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,4,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,5,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (2,8,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨9,2,3,4,8⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 0 7 2 3 4 5

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 0 7 2 3 4 9

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 0 9 2 3 4 5

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 1 7 2 3 5 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 2 4 0 5 7 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 2 5 0 3 4 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 2 7 3 4 5 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 2 8 0 1 3 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 3 5 2 4 7 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 4 7 2 3 5 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 4 8 2 3 5 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 5 7 2 3 4 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 5 8 2 3 4 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (0,1,3,7)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,2,7,9)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (2,3,5,7)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (2,3,7,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (2,4,7,8)

def clause61 : Clause := [(relation61.index facts false).getD []]

def terms62 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms63 : SignedPoly := [((1),[(5,7,9),(5,7,8)]), ((-1023/1000),[(5,7,9)]), ((-1023/1000),[(7,8,9)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 9) (c := 3) (d := 8) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation64 : Relation := .fan (0,1,9) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (0,4,5) 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (2,3,5) 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨2,0,7,8,9⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨3,2,4,8,9⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨5,0,2,4,7⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨7,0,3,8,9⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 1 7 2 3 8 9

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 2 8 0 1 7 9

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 2 8 3 4 5 9

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 3 7 0 2 4 5

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 5 8 0 3 4 9

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 5 9 2 4 7 8

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .six 7 8 2 3 4 9

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .six 7 9 2 3 5 8

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (2,7,8,9)

def clause84 : Clause := [(relation84.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   clause18_holds S hbox hs,
   clause19_holds S hbox hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   clause62_holds S hbox hs,
   clause63_holds S hs,
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 21],⟨areaIndex (5,7,8),false,(281727/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 23, 14],⟨areaIndex (2,5,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 18, 15],⟨areaIndex (3,4,8),false,(395623/1000000)⟩⟩, .regular ⟨.polynomial 3,[31, 20, 28, 21, 6],⟨areaIndex (3,5,9),true,(118283/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[56, 28, 48, 42, 8],⟨areaIndex (0,2,5),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 5,[0, 23, 49, 33, 6],⟨areaIndex (0,3,5),true,(41223/250000)⟩⟩,
   .regular ⟨.polynomial 6,[40, 19, 38, 22, 6],⟨areaIndex (1,5,8),true,(112459/1000000)⟩⟩, .regular ⟨.polynomial 7,[35, 20, 31, 23, 7],⟨areaIndex (2,5,8),true,(88933/500000)⟩⟩,
   .regular ⟨.polynomial 8,[34, 21, 30, 24, 6],⟨areaIndex (3,4,8),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 9,[31, 20, 28, 22, 7],⟨areaIndex (4,8,9),true,(101837/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[28, 31, 23, 37, 26, 33, 7],⟨areaIndex (2,5,7),true,(27327/250000)⟩⟩, .regular ⟨.polynomial 11,[59, 27, 55, 37, 6, 2, 12],⟨areaIndex (0,3,8),true,(36951/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(36951/250000)⟩, ⟨areaIndex (2,5,7),true,(27327/250000)⟩, ⟨areaIndex (4,8,9),true,(101837/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(101837/1000000)⟩, ⟨areaIndex (2,5,8),true,(88933/500000)⟩, ⟨areaIndex (1,5,8),true,(112459/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(41223/250000)⟩, ⟨areaIndex (0,2,5),true,(25661/250000)⟩, ⟨areaIndex (3,5,9),true,(118283/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(395623/1000000)⟩, ⟨areaIndex (2,5,8),false,(509577/1000000)⟩, ⟨areaIndex (5,7,8),false,(281727/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[36, 53, 56, 32, 7, 24, 21],⟨areaIndex (5,7,9),true,(1773/15625)⟩⟩, .regular ⟨.polynomial 13,[42, 0, 31, 33, 37, 28, 15],⟨areaIndex (4,7,9),true,(108483/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[15, 6, 27],⟨areaIndex (2,4,8),false,(610711/1000000)⟩⟩, .regular ⟨.polynomial 15,[4, 35, 2],⟨areaIndex (2,5,9),true,(15789/50000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 32, 29],⟨areaIndex (3,4,5),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 17,[30, 7, 28],⟨areaIndex (4,5,9),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[42],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 19,[1],⟨areaIndex (2,5,9),false,(712163/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4],⟨areaIndex (4,5,9),false,(34211/50000)⟩⟩, .regular ⟨.polynomial 20,[65],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (2,3,5),false,(712163/1000000)⟩⟩, .regular ⟨.polynomial 22,[47],⟨areaIndex (2,3,4),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(712163/1000000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (4,5,9),false,(34211/50000)⟩, ⟨areaIndex (2,5,9),false,(712163/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (4,5,9),true,(287837/1000000)⟩, ⟨areaIndex (3,4,5),true,(287837/1000000)⟩, ⟨areaIndex (2,5,9),true,(15789/50000)⟩,
   ⟨areaIndex (2,4,8),false,(610711/1000000)⟩, ⟨areaIndex (4,7,9),true,(108483/1000000)⟩, ⟨areaIndex (5,7,9),true,(1773/15625)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[34, 57, 69, 75, 70, 59, 49],⟨areaIndex (2,7,9),true,(22843/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[33, 0, 66, 72, 19, 53, 21],⟨areaIndex (3,5,7),true,(20771/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[34, 1, 67, 73, 14, 52, 40],⟨areaIndex (3,7,8),true,(3967/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[35, 2, 68, 74, 71, 51, 9],⟨areaIndex (4,5,7),true,(83949/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[36, 3, 69, 75, 71, 50, 18],⟨areaIndex (4,7,8),true,(119109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[37, 4, 70, 76, 71, 21, 40],⟨areaIndex (5,7,8),true,(26093/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[35, 3, 60, 63, 65, 55, 49],⟨areaIndex (2,7,9),true,(28581/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, true⟩,[35, 44, 24, 62, 38, 7, 8],⟨areaIndex (2,3,8),false,(131687/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[0, 5, 53, 59, 70, 66, 25],⟨areaIndex (1,5,7),true,(28509/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[34, 5, 22, 56, 58, 50, 29],⟨areaIndex (3,7,9),true,(95667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[35, 47, 26, 56, 63, 17],⟨areaIndex (3,4,8),true,(51793/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,5, true⟩,[20, 6, 56, 58, 13, 79, 77],⟨areaIndex (0,5,7),true,(197/1250)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(197/1250)⟩, ⟨areaIndex (3,4,8),true,(51793/500000)⟩, ⟨areaIndex (3,7,9),true,(95667/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(28509/200000)⟩, ⟨areaIndex (2,3,8),false,(131687/200000)⟩, ⟨areaIndex (2,7,9),true,(28581/250000)⟩,
   ⟨areaIndex (5,7,8),true,(26093/250000)⟩, ⟨areaIndex (4,7,8),true,(119109/1000000)⟩, ⟨areaIndex (4,5,7),true,(83949/250000)⟩,
   ⟨areaIndex (3,7,8),true,(3967/31250)⟩, ⟨areaIndex (3,5,7),true,(20771/125000)⟩, ⟨areaIndex (2,7,9),true,(22843/200000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[21, 7, 57, 59, 60, 28],⟨areaIndex (2,5,7),true,(132769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[17, 24, 6, 0, 90, 89, 87],⟨areaIndex (0,1,7),true,(31919/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,2, false⟩,[18, 25, 7, 1, 16, 84],⟨areaIndex (0,2,7),true,(48401/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[19, 26, 8, 2, 68, 22, 56],⟨areaIndex (3,4,7),true,(16041/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[40, 53, 56, 5, 89, 88, 18],⟨areaIndex (0,2,8),true,(76653/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[41, 54, 57, 6, 17, 18],⟨areaIndex (2,3,8),false,(266673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[42, 55, 58, 7, 71, 43],⟨areaIndex (2,4,8),false,(290359/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[43, 56, 59, 8, 9, 29, 30],⟨areaIndex (7,8,9),true,(100887/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[65, 14],⟨areaIndex (2,4,5),true,(352111/500000)⟩⟩, .regular ⟨.polynomial 23,[7, 90, 78],⟨areaIndex (0,1,3),true,(78419/250000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 87, 15],⟨areaIndex (0,2,9),true,(152063/500000)⟩⟩, .regular ⟨.polynomial 25,[74, 68, 20],⟨areaIndex (2,3,8),true,(19559/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(19559/62500)⟩, ⟨areaIndex (0,2,9),true,(152063/500000)⟩, ⟨areaIndex (0,1,3),true,(78419/250000)⟩,
   ⟨areaIndex (2,4,5),true,(352111/500000)⟩, ⟨areaIndex (7,8,9),true,(100887/1000000)⟩, ⟨areaIndex (2,4,8),false,(290359/500000)⟩,
   ⟨areaIndex (2,3,8),false,(266673/500000)⟩, ⟨areaIndex (0,2,8),true,(76653/250000)⟩, ⟨areaIndex (3,4,7),true,(16041/125000)⟩,
   ⟨areaIndex (0,2,7),true,(48401/500000)⟩, ⟨areaIndex (0,1,7),true,(31919/250000)⟩, ⟨areaIndex (2,5,7),true,(132769/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[71, 69, 19],⟨areaIndex (2,4,8),true,(305109/1000000)⟩⟩, .regular ⟨.polynomial 27,[12, 18, 36],⟨areaIndex (2,5,9),true,(72113/200000)⟩⟩,
   .regular ⟨.polynomial 28,[71, 19, 6],⟨areaIndex (2,8,9),true,(308211/1000000)⟩⟩, .regular ⟨.polynomial 2,[16, 67, 64],⟨areaIndex (3,4,5),true,(144793/500000)⟩⟩,
   .regular ⟨.polynomial 29,[105, 7, 30, 91, 61],⟨areaIndex (1,2,5),true,(51861/500000)⟩⟩, .regular ⟨.polynomial 30,[101, 74, 12, 76, 10],⟨areaIndex (0,2,7),true,(121439/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[94, 9, 1, 83, 31],⟨areaIndex (1,2,4),true,(10921/100000)⟩⟩, .regular ⟨.polynomial 32,[84, 5, 80, 10, 32],⟨areaIndex (2,4,9),true,(1899/12500)⟩⟩,
   .regular ⟨.polynomial 33,[11, 77, 79, 48, 13],⟨areaIndex (2,5,7),true,(141263/1000000)⟩⟩, .regular ⟨.polynomial 3,[85, 74, 82, 5, 33],⟨areaIndex (3,5,9),true,(43033/200000)⟩⟩,
   .regular ⟨.polynomial 34,[106, 6, 102, 87, 59],⟨areaIndex (0,3,4),true,(46463/250000)⟩⟩, .regular ⟨.polynomial 35,[107, 76, 0, 3, 35],⟨areaIndex (0,4,9),true,(57387/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(57387/250000)⟩, ⟨areaIndex (0,3,4),true,(46463/250000)⟩, ⟨areaIndex (3,5,9),true,(43033/200000)⟩,
   ⟨areaIndex (2,5,7),true,(141263/1000000)⟩, ⟨areaIndex (2,4,9),true,(1899/12500)⟩, ⟨areaIndex (1,2,4),true,(10921/100000)⟩,
   ⟨areaIndex (0,2,7),true,(121439/1000000)⟩, ⟨areaIndex (1,2,5),true,(51861/500000)⟩, ⟨areaIndex (3,4,5),true,(144793/500000)⟩,
   ⟨areaIndex (2,8,9),true,(308211/1000000)⟩, ⟨areaIndex (2,5,9),true,(72113/200000)⟩, ⟨areaIndex (2,4,8),true,(305109/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[89, 73, 11, 8, 61],⟨areaIndex (3,4,8),true,(28179/250000)⟩⟩, .regular ⟨.polynomial 37,[16, 78, 5, 9, 40],⟨areaIndex (2,3,4),true,(10001/62500)⟩⟩,
   .regular ⟨.polynomial 37,[17, 79, 6, 10, 38],⟨areaIndex (4,5,9),true,(357799/1000000)⟩⟩, .regular ⟨.polynomial 38,[14, 80, 7, 2, 39],⟨areaIndex (4,8,9),true,(148689/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[42, 12, 108, 92, 65],⟨areaIndex (0,3,5),true,(44811/200000)⟩⟩, .regular ⟨.polynomial 39,[43, 2, 109, 15, 66],⟨areaIndex (0,5,9),true,(113673/500000)⟩⟩,
   .regular ⟨.polynomial 7,[94, 79, 21, 82, 66],⟨areaIndex (2,5,8),true,(179501/1000000)⟩⟩, .regular ⟨.polynomial 40,[22, 9, 17, 15, 44],⟨areaIndex (4,5,9),true,(359381/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[20, 81, 19, 84, 66],⟨areaIndex (3,4,8),true,(112797/1000000)⟩⟩, .regular ⟨.polynomial 41,[22, 86, 9, 94, 50],⟨areaIndex (0,3,9),true,(32439/200000)⟩⟩,
   .regular ⟨.polynomial 42,[95, 2, 20, 87, 51],⟨areaIndex (3,5,9),true,(218807/1000000)⟩⟩, .regular ⟨.polynomial 43,[96, 7, 20, 88, 52],⟨areaIndex (3,8,9),true,(138861/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(138861/1000000)⟩, ⟨areaIndex (3,5,9),true,(218807/1000000)⟩, ⟨areaIndex (0,3,9),true,(32439/200000)⟩,
   ⟨areaIndex (3,4,8),true,(112797/1000000)⟩, ⟨areaIndex (4,5,9),true,(359381/1000000)⟩, ⟨areaIndex (2,5,8),true,(179501/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(113673/500000)⟩, ⟨areaIndex (0,3,5),true,(44811/200000)⟩, ⟨areaIndex (4,8,9),true,(148689/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(357799/1000000)⟩, ⟨areaIndex (2,3,4),true,(10001/62500)⟩, ⟨areaIndex (3,4,8),true,(28179/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[10, 36, 20, 18, 27, 117, 49],⟨areaIndex (0,4,7),true,(88377/500000)⟩⟩, .regular ⟨.polynomial 45,[11, 114, 90, 19, 98, 0, 54],⟨areaIndex (0,3,7),true,(139259/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 8, 22, 27, 29, 4, 51],⟨areaIndex (0,4,9),true,(67027/200000)⟩⟩, .regular ⟨.polynomial 47,[4, 112, 25, 108, 100, 42, 52],⟨areaIndex (1,7,9),true,(94273/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[40, 20, 117, 31, 10, 99, 85],⟨areaIndex (5,7,9),true,(15679/125000)⟩⟩, .regular ⟨.polynomial 49,[18, 20, 37, 55, 3, 32, 54],⟨areaIndex (0,4,7),true,(44969/200000)⟩⟩,
   .regular ⟨.polynomial 50,[26, 47, 7, 101, 95, 21, 57],⟨areaIndex (2,3,7),true,(97327/1000000)⟩⟩, .regular ⟨.polynomial 51,[33, 100, 112, 38, 5, 115, 37],⟨areaIndex (0,1,7),true,(66221/500000)⟩⟩,
   .regular ⟨.polynomial 52,[103, 96, 101, 28, 31, 54, 57],⟨areaIndex (4,7,8),true,(121151/1000000)⟩⟩, .regular ⟨.polynomial 11,[129, 97, 125, 33, 59, 12, 82],⟨areaIndex (0,3,8),true,(182387/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[11, 105, 32, 42, 107, 54, 59],⟨areaIndex (4,7,9),true,(34349/250000)⟩⟩, .regular ⟨.polynomial 54,[12, 34, 33, 14, 108, 96, 60],⟨areaIndex (4,8,9),true,(32599/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(32599/200000)⟩, ⟨areaIndex (4,7,9),true,(34349/250000)⟩, ⟨areaIndex (0,3,8),true,(182387/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(121151/1000000)⟩, ⟨areaIndex (0,1,7),true,(66221/500000)⟩, ⟨areaIndex (2,3,7),true,(97327/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(44969/200000)⟩, ⟨areaIndex (5,7,9),true,(15679/125000)⟩, ⟨areaIndex (1,7,9),true,(94273/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(67027/200000)⟩, ⟨areaIndex (0,3,7),true,(139259/1000000)⟩, ⟨areaIndex (0,4,7),true,(88377/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 55,[22, 7, 101, 27, 109, 56, 65],⟨areaIndex (3,5,7),true,(10529/50000)⟩⟩, .regular ⟨.polynomial 56,[102, 18, 29, 101, 110, 98, 61],⟨areaIndex (5,8,9),true,(12899/100000)⟩⟩,
   .regular ⟨.polynomial 12,[41, 127, 130, 55, 64, 3, 95],⟨areaIndex (5,7,9),true,(76977/500000)⟩⟩, .regular ⟨.polynomial 13,[25, 0, 35, 56, 42, 53, 64],⟨areaIndex (4,7,9),true,(175679/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[8, 14, 121],⟨areaIndex (0,1,3),true,(364701/1000000)⟩⟩, .regular ⟨.polynomial 58,[35, 130, 58],⟨areaIndex (0,2,9),true,(328763/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 33, 5],⟨areaIndex (2,3,5),true,(44917/100000)⟩⟩, .regular ⟨.polynomial 60,[12, 112, 64],⟨areaIndex (2,3,8),true,(317271/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[115, 113, 11],⟨areaIndex (2,4,8),true,(307151/1000000)⟩⟩, .regular ⟨.polynomial 15,[36, 62, 6],⟨areaIndex (2,5,9),true,(409541/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[25, 110, 107],⟨areaIndex (3,4,5),true,(298797/1000000)⟩⟩, .regular ⟨.polynomial 17,[108, 11, 9],⟨areaIndex (4,5,9),true,(76997/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(76997/200000)⟩, ⟨areaIndex (3,4,5),true,(298797/1000000)⟩, ⟨areaIndex (2,5,9),true,(409541/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(307151/1000000)⟩, ⟨areaIndex (2,3,8),true,(317271/1000000)⟩, ⟨areaIndex (2,3,5),true,(44917/100000)⟩,
   ⟨areaIndex (0,2,9),true,(328763/1000000)⟩, ⟨areaIndex (0,1,3),true,(364701/1000000)⟩, ⟨areaIndex (4,7,9),true,(175679/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(76977/500000)⟩, ⟨areaIndex (5,8,9),true,(12899/100000)⟩, ⟨areaIndex (3,5,7),true,(10529/50000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 62,[37],⟨areaIndex (0,1,3),false,(203537/250000)⟩⟩, .regular ⟨.polynomial 18,[52],⟨areaIndex (2,4,9),false,(147889/500000)⟩⟩,
   .regular ⟨.polynomial 19,[2],⟨areaIndex (2,5,9),false,(123003/200000)⟩⟩, .regular ⟨.polynomial 19,[5],⟨areaIndex (4,5,9),false,(590459/1000000)⟩⟩,
   .support 63 ⟨areaIndex (5,7,9), areaIndex (5,7,8), areaIndex (7,8,9), (1023/1000)⟩ [13, 99] ⟨areaIndex (7,8,9),true,(27889/250000)⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (2,3,5),false,(701203/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[11],⟨areaIndex (3,4,5),false,(55083/100000)⟩⟩, .regular ⟨.polynomial 22,[41],⟨areaIndex (2,4,5),false,(52499/62500)⟩⟩,
   .regular ⟨.polynomial 22,[59],⟨areaIndex (2,3,4),false,(147889/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[8, 138, 31, 25, 15, 140, 130],⟨areaIndex (2,7,9),true,(119931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[114, 0, 147, 52, 41, 15, 35],⟨areaIndex (3,5,7),true,(250583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[115, 1, 148, 53, 25, 15, 35],⟨areaIndex (3,7,8),true,(17029/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(17029/100000)⟩, ⟨areaIndex (3,5,7),true,(250583/1000000)⟩, ⟨areaIndex (2,7,9),true,(119931/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(147889/500000)⟩, ⟨areaIndex (2,4,5),false,(52499/62500)⟩, ⟨areaIndex (3,4,5),false,(55083/100000)⟩,
   ⟨areaIndex (2,3,5),false,(701203/1000000)⟩, ⟨areaIndex (7,8,9),true,(27889/250000)⟩, ⟨areaIndex (4,5,9),false,(590459/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(123003/200000)⟩, ⟨areaIndex (2,4,9),false,(147889/500000)⟩, ⟨areaIndex (0,1,3),false,(203537/250000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[116, 2, 149, 54, 152, 63, 12],⟨areaIndex (4,5,7),true,(354527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[117, 3, 150, 55, 152, 16, 25],⟨areaIndex (4,7,8),true,(26789/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[118, 4, 151, 56, 152, 43, 24],⟨areaIndex (5,7,8),true,(110889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[117, 4, 78, 144, 146, 136, 17],⟨areaIndex (2,7,9),true,(12273/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 5, 55, 33, 165, 23, 164],⟨areaIndex (0,1,7),true,(18467/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[71, 5, 134, 34, 91, 48, 155],⟨areaIndex (0,5,7),true,(175239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 5, 57, 137, 139, 131, 43],⟨areaIndex (3,7,9),true,(6683/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[11, 128, 48, 22, 11],⟨areaIndex (2,4,8),false,(567483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[12, 129, 49, 23, 12],⟨areaIndex (2,5,8),false,(439833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[13, 130, 50, 24, 19, 18],⟨areaIndex (2,8,9),false,(29919/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[14, 131, 51, 25, 56, 23],⟨areaIndex (3,4,8),true,(5079/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,5,9, true⟩,[15, 132, 52, 26, 25, 19],⟨areaIndex (5,8,9),false,(131917/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(131917/500000)⟩, ⟨areaIndex (3,4,8),true,(5079/40000)⟩, ⟨areaIndex (2,8,9),false,(29919/62500)⟩,
   ⟨areaIndex (2,5,8),false,(439833/1000000)⟩, ⟨areaIndex (2,4,8),false,(567483/1000000)⟩, ⟨areaIndex (3,7,9),true,(6683/62500)⟩,
   ⟨areaIndex (0,5,7),true,(175239/1000000)⟩, ⟨areaIndex (0,1,7),true,(18467/125000)⟩, ⟨areaIndex (2,7,9),true,(12273/100000)⟩,
   ⟨areaIndex (5,7,8),true,(110889/1000000)⟩, ⟨areaIndex (4,7,8),true,(26789/200000)⟩, ⟨areaIndex (4,5,7),true,(354527/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[4, 10, 141, 143, 75, 53],⟨areaIndex (2,5,7),true,(5793/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[5, 11, 142, 144, 19, 26, 137],⟨areaIndex (3,5,7),false,(407167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[23, 35, 10, 1, 60, 27, 139],⟨areaIndex (3,4,7),true,(150843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,2, false⟩,[5, 22, 11, 144, 82, 33],⟨areaIndex (0,2,7),true,(142479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[21, 137, 140, 5, 50, 46, 10],⟨areaIndex (0,7,8),true,(81001/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[22, 138, 141, 6, 10, 37, 38],⟨areaIndex (7,8,9),true,(207/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[26, 40, 42, 139, 174, 104, 36],⟨areaIndex (0,2,8),true,(324563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[27, 41, 43, 140, 171, 61],⟨areaIndex (0,5,8),true,(96757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[28, 42, 44, 141, 73, 75, 163],⟨areaIndex (1,2,8),true,(199/2000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,3, true⟩,[29, 43, 45, 142, 24, 27, 154],⟨areaIndex (2,3,8),false,(97509/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[30, 44, 46, 143, 26, 74],⟨areaIndex (2,4,8),false,(100051/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[31, 45, 47, 144, 86, 37],⟨areaIndex (2,5,8),true,(109173/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(109173/500000)⟩, ⟨areaIndex (2,4,8),false,(100051/200000)⟩, ⟨areaIndex (2,3,8),false,(97509/200000)⟩,
   ⟨areaIndex (1,2,8),true,(199/2000)⟩, ⟨areaIndex (0,5,8),true,(96757/1000000)⟩, ⟨areaIndex (0,2,8),true,(324563/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(207/1600)⟩, ⟨areaIndex (0,7,8),true,(81001/500000)⟩, ⟨areaIndex (0,2,7),true,(142479/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(150843/1000000)⟩, ⟨areaIndex (3,5,7),false,(407167/1000000)⟩, ⟨areaIndex (2,5,7),true,(5793/40000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[32, 46, 48, 145, 34, 33],⟨areaIndex (2,8,9),false,(56051/125000)⟩⟩, .regular ⟨.polynomial 0,[154, 22],⟨areaIndex (2,4,5),true,(710739/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[21, 175, 58],⟨areaIndex (0,1,9),true,(335009/1000000)⟩⟩, .regular ⟨.polynomial 24,[11, 176, 23],⟨areaIndex (0,2,9),true,(358209/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[179, 8, 149],⟨areaIndex (0,4,5),true,(282757/1000000)⟩⟩, .regular ⟨.polynomial 66,[58, 16, 30],⟨areaIndex (2,3,5),true,(98547/200000)⟩⟩,
   .regular ⟨.polynomial 25,[59, 159, 30],⟨areaIndex (2,3,8),true,(360617/1000000)⟩⟩, .regular ⟨.polynomial 25,[9, 160, 31],⟨areaIndex (2,3,7),false,(44851/200000)⟩⟩,
   .regular ⟨.polynomial 26,[163, 161, 30],⟨areaIndex (2,4,8),true,(63989/200000)⟩⟩, .regular ⟨.polynomial 27,[20, 29, 54],⟨areaIndex (2,5,9),true,(421509/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[163, 30, 16],⟨areaIndex (2,8,9),true,(69021/200000)⟩⟩, .regular ⟨.polynomial 28,[10, 164, 31],⟨areaIndex (7,8,9),false,(116339/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(116339/500000)⟩, ⟨areaIndex (2,8,9),true,(69021/200000)⟩, ⟨areaIndex (2,5,9),true,(421509/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(63989/200000)⟩, ⟨areaIndex (2,3,7),false,(44851/200000)⟩, ⟨areaIndex (2,3,8),true,(360617/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(98547/200000)⟩, ⟨areaIndex (0,4,5),true,(282757/1000000)⟩, ⟨areaIndex (0,2,9),true,(358209/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(335009/1000000)⟩, ⟨areaIndex (2,4,5),true,(710739/1000000)⟩, ⟨areaIndex (2,8,9),false,(56051/125000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 2,[25, 160, 157],⟨areaIndex (3,4,5),true,(12519/40000)⟩⟩, .regular ⟨.polynomial 67,[18, 33, 9, 166, 12],⟨areaIndex (0,2,7),true,(81563/500000)⟩⟩,
   .regular ⟨.polynomial 32,[84, 4, 171, 12, 44],⟨areaIndex (2,4,9),true,(190453/1000000)⟩⟩, .regular ⟨.polynomial 33,[13, 168, 170, 15, 16],⟨areaIndex (2,5,7),true,(172721/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[10, 165, 173, 3, 43],⟨areaIndex (3,5,9),true,(50667/200000)⟩⟩, .regular ⟨.polynomial 68,[10, 166, 174, 30, 44],⟨areaIndex (3,8,9),true,(153311/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 167, 3, 5, 50],⟨areaIndex (2,3,4),true,(106447/500000)⟩⟩, .regular ⟨.polynomial 37,[17, 168, 4, 6, 46],⟨areaIndex (4,5,9),true,(17/40)⟩⟩,
   .regular ⟨.polynomial 69,[130, 43, 15, 4, 48],⟨areaIndex (0,5,7),true,(175897/1000000)⟩⟩, .regular ⟨.polynomial 39,[131, 1, 16, 11, 49],⟨areaIndex (0,5,9),true,(70763/250000)⟩⟩,
   .regular ⟨.polynomial 70,[17, 68, 0, 167, 54],⟨areaIndex (0,5,8),true,(6647/62500)⟩⟩, .regular ⟨.polynomial 40,[21, 6, 13, 10, 53],⟨areaIndex (4,5,9),true,(111229/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(111229/250000)⟩, ⟨areaIndex (0,5,8),true,(6647/62500)⟩, ⟨areaIndex (0,5,9),true,(70763/250000)⟩,
   ⟨areaIndex (0,5,7),true,(175897/1000000)⟩, ⟨areaIndex (4,5,9),true,(17/40)⟩, ⟨areaIndex (2,3,4),true,(106447/500000)⟩,
   ⟨areaIndex (3,8,9),true,(153311/1000000)⟩, ⟨areaIndex (3,5,9),true,(50667/200000)⟩, ⟨areaIndex (2,5,7),true,(172721/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(190453/1000000)⟩, ⟨areaIndex (0,2,7),true,(81563/500000)⟩, ⟨areaIndex (3,4,5),true,(12519/40000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 40,[54, 56, 14, 11, 22],⟨areaIndex (3,5,9),false,(15877/40000)⟩⟩, .regular ⟨.polynomial 71,[25, 8, 15, 173, 55],⟨areaIndex (5,8,9),true,(134789/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[24, 0, 16, 171, 58],⟨areaIndex (2,5,8),true,(45727/200000)⟩⟩, .regular ⟨.polynomial 73,[34, 44, 200, 51, 15],⟨areaIndex (0,3,7),true,(8907/62500)⟩⟩,
   .regular ⟨.polynomial 74,[197, 52, 193, 181, 20],⟨areaIndex (1,7,8),true,(27297/250000)⟩⟩, .regular ⟨.polynomial 8,[22, 174, 20, 177, 44],⟨areaIndex (3,4,8),true,(1439/10000)⟩⟩,
   .regular ⟨.polynomial 75,[21, 12, 19, 0, 32],⟨areaIndex (4,8,9),true,(101233/500000)⟩⟩, .regular ⟨.polynomial 41,[27, 180, 88, 188, 65],⟨areaIndex (0,3,9),true,(54501/250000)⟩⟩,
   .regular ⟨.polynomial 42,[189, 8, 22, 181, 7],⟨areaIndex (2,4,9),true,(50751/250000)⟩⟩, .regular ⟨.polynomial 42,[190, 9, 23, 182, 67],⟨areaIndex (3,5,9),true,(10897/40000)⟩⟩,
   .regular ⟨.polynomial 43,[191, 3, 23, 183, 68],⟨areaIndex (3,8,9),true,(17217/100000)⟩⟩, .regular ⟨.polynomial 44,[16, 14, 22, 21, 33, 7, 65],⟨areaIndex (0,4,7),true,(33833/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(33833/125000)⟩, ⟨areaIndex (3,8,9),true,(17217/100000)⟩, ⟨areaIndex (3,5,9),true,(10897/40000)⟩,
   ⟨areaIndex (2,4,9),true,(50751/250000)⟩, ⟨areaIndex (0,3,9),true,(54501/250000)⟩, ⟨areaIndex (4,8,9),true,(101233/500000)⟩,
   ⟨areaIndex (3,4,8),true,(1439/10000)⟩, ⟨areaIndex (1,7,8),true,(27297/250000)⟩, ⟨areaIndex (0,3,7),true,(8907/62500)⟩,
   ⟨areaIndex (2,5,8),true,(45727/200000)⟩, ⟨areaIndex (5,8,9),true,(134789/1000000)⟩, ⟨areaIndex (3,5,9),false,(15877/40000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 45,[17, 209, 185, 22, 193, 0, 70],⟨areaIndex (0,3,7),true,(203333/1000000)⟩⟩, .regular ⟨.polynomial 46,[18, 15, 24, 33, 35, 5, 67],⟨areaIndex (0,4,9),true,(466789/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[3, 207, 27, 203, 195, 9, 40],⟨areaIndex (1,7,9),true,(59749/500000)⟩⟩, .regular ⟨.polynomial 50,[26, 59, 5, 194, 188, 23, 71],⟨areaIndex (2,3,7),true,(67583/500000)⟩⟩,
   .regular ⟨.polynomial 77,[1, 45, 213, 43, 37, 193, 39],⟨areaIndex (0,1,7),true,(176611/1000000)⟩⟩, .regular ⟨.polynomial 78,[28, 30, 7, 32, 190, 14, 73],⟨areaIndex (2,3,8),true,(7331/20000)⟩⟩,
   .regular ⟨.polynomial 79,[40, 5, 37, 2, 152, 51, 52],⟨areaIndex (0,2,4),true,(552159/1000000)⟩⟩, .regular ⟨.polynomial 11,[0, 191, 38, 1, 153, 13, 71],⟨areaIndex (0,3,8),true,(116159/500000)⟩⟩,
   .regular ⟨.polynomial 54,[10, 35, 34, 14, 201, 189, 74],⟨areaIndex (4,8,9),true,(111569/500000)⟩⟩, .regular ⟨.polynomial 80,[194, 22, 7, 193, 13, 190, 57],⟨areaIndex (0,3,4),true,(139437/500000)⟩⟩,
   .regular ⟨.polynomial 56,[195, 19, 13, 194, 203, 191, 73],⟨areaIndex (5,8,9),true,(164959/1000000)⟩⟩, .regular ⟨.polynomial 81,[202, 0, 200, 23, 38, 92, 80],⟨areaIndex (4,7,8),true,(172313/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(172313/1000000)⟩, ⟨areaIndex (5,8,9),true,(164959/1000000)⟩, ⟨areaIndex (0,3,4),true,(139437/500000)⟩,
   ⟨areaIndex (4,8,9),true,(111569/500000)⟩, ⟨areaIndex (0,3,8),true,(116159/500000)⟩, ⟨areaIndex (0,2,4),true,(552159/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(7331/20000)⟩, ⟨areaIndex (0,1,7),true,(176611/1000000)⟩, ⟨areaIndex (2,3,7),true,(67583/500000)⟩,
   ⟨areaIndex (1,7,9),true,(59749/500000)⟩, ⟨areaIndex (0,4,9),true,(466789/1000000)⟩, ⟨areaIndex (0,3,7),true,(203333/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 82,[29, 54, 197, 201, 205, 0, 82],⟨areaIndex (3,7,8),true,(88271/500000)⟩⟩, .regular ⟨.polynomial 12,[47, 222, 44, 69, 159, 93, 190],⟨areaIndex (5,7,9),true,(8497/50000)⟩⟩,
   .regular ⟨.polynomial 83,[198, 70, 23, 67, 8, 0, 80],⟨areaIndex (7,8,9),true,(139977/1000000)⟩⟩, .regular ⟨.polynomial 58,[37, 224, 71],⟨areaIndex (0,2,9),true,(47357/125000)⟩⟩,
   .regular ⟨.polynomial 60,[12, 205, 3],⟨areaIndex (2,3,8),true,(101177/250000)⟩⟩, .regular ⟨.polynomial 61,[208, 206, 5],⟨areaIndex (2,4,8),true,(358313/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[207, 74, 3],⟨areaIndex (2,8,9),true,(355707/1000000)⟩⟩, .regular ⟨.polynomial 17,[200, 10, 8],⟨areaIndex (4,5,9),true,(481097/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[10],⟨areaIndex (0,1,3),false,(360563/500000)⟩⟩, .regular ⟨.polynomial 18,[55],⟨areaIndex (2,4,9),false,(289261/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[2],⟨areaIndex (2,5,9),false,(518903/1000000)⟩⟩, .regular ⟨.polynomial 22,[40],⟨areaIndex (2,4,5),false,(393553/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(393553/500000)⟩, ⟨areaIndex (2,5,9),false,(518903/1000000)⟩, ⟨areaIndex (2,4,9),false,(289261/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(360563/500000)⟩, ⟨areaIndex (4,5,9),true,(481097/1000000)⟩, ⟨areaIndex (2,8,9),true,(355707/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(358313/1000000)⟩, ⟨areaIndex (2,3,8),true,(101177/250000)⟩, ⟨areaIndex (0,2,9),true,(47357/125000)⟩,
   ⟨areaIndex (7,8,9),true,(139977/1000000)⟩, ⟨areaIndex (5,7,9),true,(8497/50000)⟩, ⟨areaIndex (3,7,8),true,(88271/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[3, 225, 23, 19, 8, 227, 217],⟨areaIndex (2,7,9),true,(25973/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[201, 0, 234, 47, 17, 8, 26],⟨areaIndex (3,7,8),true,(107293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,8, false⟩,[64, 0, 215, 22, 8, 32],⟨areaIndex (4,7,8),true,(37031/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[3, 208, 36, 9, 3],⟨areaIndex (2,4,8),false,(465471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[4, 209, 37, 10, 6, 5],⟨areaIndex (2,8,9),false,(390887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[1, 2, 218, 220, 63, 38],⟨areaIndex (2,5,7),true,(46921/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,8,9, true⟩,[7, 16, 5, 0, 11, 19],⟨areaIndex (7,8,9),true,(157777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, false⟩,[2, 0, 6, 220, 8, 20],⟨areaIndex (5,7,9),false,(33649/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(33649/200000)⟩, ⟨areaIndex (7,8,9),true,(157777/1000000)⟩, ⟨areaIndex (2,5,7),true,(46921/250000)⟩,
   ⟨areaIndex (2,8,9),false,(390887/1000000)⟩, ⟨areaIndex (2,4,8),false,(465471/1000000)⟩, ⟨areaIndex (4,7,8),true,(37031/200000)⟩,
   ⟨areaIndex (3,7,8),true,(107293/500000)⟩, ⟨areaIndex (2,7,9),true,(25973/200000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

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
  exact false_of_endpoints (l := 18) (u := 0)
    (index := areaIndex (5,7,9)) (low := (8497/50000))
    (high := (33649/200000)) hb17
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppppmpStage0
