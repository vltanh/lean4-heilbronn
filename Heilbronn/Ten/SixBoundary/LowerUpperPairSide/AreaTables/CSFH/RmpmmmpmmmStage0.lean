module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((12129/100000),(73547/100000)), ((52917/500000),(5673/15625)), ((469133/1000000),(872549/1000000)), ((606149/1000000),(170193/200000)), ((143869/1000000),(410661/500000)), ((606149/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((389937/1000000),(854399/1000000)), ((16637/100000),(76049/125000)), ((200443/1000000),(330813/500000)), ((699149/1000000),(907/1000)), ((358273/500000),(1)), ((12129/100000),(538959/1000000))]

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
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(393851/1000000)⟩, ⟨areaIndex (1,4,9),false,(17791054697/20000000000)⟩, ⟨areaIndex (1,4,5),false,(410661/500000)⟩,
   ⟨areaIndex (1,3,5),false,(98422702981/100000000000)⟩, ⟨areaIndex (1,3,4),false,(174222224557/200000000000)⟩, ⟨areaIndex (1,2,4),false,(153343/200000)⟩,
   ⟨areaIndex (1,2,3),false,(26097905199/40000000000)⟩, ⟨areaIndex (0,4,9),false,(87871/100000)⟩, ⟨areaIndex (0,1,4),false,(280040451/400000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(606149/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(76097862727/500000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606149/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(2208945303/20000000000)⟩,
   ⟨areaIndex (0,1,3),true,(86302283703/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (393851/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (17791054697/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (410661/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (98422702981/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (174222224557/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (153343/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (26097905199/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (87871/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (280040451/400000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (606149/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (76097862727/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606149/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (2208945303/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (86302283703/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 3 5 0 4 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 3 5 1 2 4 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 3 5 1 4 7 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,4,7,8)

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (1,2,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,4,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (1,7,8,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (2,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,4,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def terms20 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (1,2,3) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,3,4) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,4,5) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 7 8 1 3 4 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,3,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 7 9 1 2 4 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (1,2,3,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨4,0,1,2,9⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def terms37 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 4 9 0 1 3 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,3,7,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 2 4 0 3 5 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (0,3,4,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (1,4,7,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def terms44 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   clause20_holds S hbox hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   clause37_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   clause44_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 41, 10],⟨areaIndex (0,8,9),false,(69271/100000)⟩⟩, .regular ⟨.polynomial 1,[6, 31, 22],⟨areaIndex (1,2,8),false,(116143/200000)⟩⟩,
   .regular ⟨.polynomial 2,[35, 32, 18],⟨areaIndex (1,3,4),true,(67639/200000)⟩⟩, .regular ⟨.polynomial 3,[49, 43, 48, 46, 11],⟨areaIndex (0,5,9),true,(104543/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[39, 30, 38, 31, 10],⟨areaIndex (3,5,7),true,(172801/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 19, 40, 21, 5],⟨areaIndex (1,3,8),true,(222987/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[36, 26, 35, 27, 11],⟨areaIndex (4,8,9),true,(118021/1000000)⟩⟩, .regular ⟨.polynomial 7,[53, 24, 50, 42, 9],⟨areaIndex (0,3,5),true,(100227/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[35, 20, 31, 22, 8],⟨areaIndex (2,5,8),true,(20901/100000)⟩⟩, .regular ⟨.polynomial 9,[49, 18, 48, 2, 8],⟨areaIndex (4,7,9),true,(54509/500000)⟩⟩,
   .regular ⟨.polynomial 10,[52, 24, 21, 2, 51, 5, 10],⟨areaIndex (0,7,8),true,(2607/20000)⟩⟩, .regular ⟨.polynomial 11,[48, 25, 32, 46, 41, 38, 11],⟨areaIndex (1,2,8),true,(17607/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(17607/50000)⟩, ⟨areaIndex (0,7,8),true,(2607/20000)⟩, ⟨areaIndex (4,7,9),true,(54509/500000)⟩,
   ⟨areaIndex (2,5,8),true,(20901/100000)⟩, ⟨areaIndex (0,3,5),true,(100227/1000000)⟩, ⟨areaIndex (4,8,9),true,(118021/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(222987/1000000)⟩, ⟨areaIndex (3,5,7),true,(172801/1000000)⟩, ⟨areaIndex (0,5,9),true,(104543/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(67639/200000)⟩, ⟨areaIndex (1,2,8),false,(116143/200000)⟩, ⟨areaIndex (0,8,9),false,(69271/100000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[43, 26, 23, 47, 42, 7, 12],⟨areaIndex (1,7,8),true,(249813/1000000)⟩⟩, .regular ⟨.polynomial 13,[54, 2, 24],⟨areaIndex (0,4,7),true,(6327/20000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 44, 35],⟨areaIndex (1,2,4),true,(26907/50000)⟩⟩, .regular ⟨.polynomial 15,[9, 45, 31],⟨areaIndex (1,3,4),true,(408987/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[46, 3, 27],⟨areaIndex (1,4,7),true,(435813/1000000)⟩⟩, .regular ⟨.polynomial 17,[4, 45, 26],⟨areaIndex (1,8,9),true,(435813/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[39, 9, 30],⟨areaIndex (2,4,5),true,(39501/100000)⟩⟩, .regular ⟨.polynomial 19,[41, 37, 9],⟨areaIndex (2,4,9),true,(147509/500000)⟩⟩,
   .regular ⟨.polynomial 20,[0],⟨areaIndex (2,4,5),false,(352491/500000)⟩⟩, .regular ⟨.polynomial 21,[59],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 22,[39],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[30, 13, 62, 9, 72, 8, 59],⟨areaIndex (1,2,7),true,(8757/62500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(8757/62500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),false,(352491/500000)⟩, ⟨areaIndex (2,4,9),true,(147509/500000)⟩, ⟨areaIndex (2,4,5),true,(39501/100000)⟩,
   ⟨areaIndex (1,8,9),true,(435813/1000000)⟩, ⟨areaIndex (1,4,7),true,(435813/1000000)⟩, ⟨areaIndex (1,3,4),true,(408987/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(26907/50000)⟩, ⟨areaIndex (0,4,7),true,(6327/20000)⟩, ⟨areaIndex (1,7,8),true,(249813/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,1,9, true⟩,[29, 45, 54, 12, 60, 25],⟨areaIndex (1,8,9),false,(662473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[30, 46, 55, 13, 3, 4],⟨areaIndex (2,5,8),false,(500117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[31, 47, 56, 14, 55, 6],⟨areaIndex (4,8,9),true,(29991/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[28, 0, 9, 57, 73, 70, 23],⟨areaIndex (0,5,8),true,(47103/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[3, 37, 56, 15, 12, 44, 43],⟨areaIndex (3,4,7),true,(137359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[29, 41, 43, 45, 13, 64],⟨areaIndex (1,3,8),true,(239703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[30, 42, 44, 46, 57, 11],⟨areaIndex (2,5,8),true,(236403/1000000)⟩⟩, .regular ⟨.polynomial 23,[7, 65, 57],⟨areaIndex (1,2,3),true,(10191/31250)⟩⟩,
   .regular ⟨.polynomial 2,[2, 62, 48],⟨areaIndex (1,3,4),true,(425703/1000000)⟩⟩, .regular ⟨.polynomial 24,[59, 55, 4],⟨areaIndex (2,3,4),true,(323359/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[55, 3, 46],⟨areaIndex (2,4,5),true,(422403/1000000)⟩⟩, .regular ⟨.polynomial 26,[3, 49, 70, 60, 12],⟨areaIndex (1,3,8),true,(276621/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(276621/1000000)⟩, ⟨areaIndex (2,4,5),true,(422403/1000000)⟩, ⟨areaIndex (2,3,4),true,(323359/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(425703/1000000)⟩, ⟨areaIndex (1,2,3),true,(10191/31250)⟩, ⟨areaIndex (2,5,8),true,(236403/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(239703/1000000)⟩, ⟨areaIndex (3,4,7),true,(137359/1000000)⟩, ⟨areaIndex (0,5,8),true,(47103/500000)⟩,
   ⟨areaIndex (4,8,9),true,(29991/250000)⟩, ⟨areaIndex (2,5,8),false,(500117/1000000)⟩, ⟨areaIndex (1,8,9),false,(662473/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 27,[80, 50, 8, 63, 10],⟨areaIndex (0,3,5),true,(8217/62500)⟩⟩, .regular ⟨.polynomial 8,[64, 49, 2, 51, 37],⟨areaIndex (2,5,8),true,(242871/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[23, 52, 59, 73, 68, 65, 38],⟨areaIndex (1,2,8),true,(41333/100000)⟩⟩, .regular ⟨.polynomial 11,[24, 53, 60, 74, 69, 66, 37],⟨areaIndex (3,4,5),true,(35041/125000)⟩⟩,
   .regular ⟨.polynomial 12,[23, 54, 51, 75, 70, 35, 40],⟨areaIndex (1,7,8),true,(286841/1000000)⟩⟩, .regular ⟨.polynomial 28,[8, 50, 56, 0, 73, 52, 42],⟨areaIndex (3,7,8),true,(51831/500000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 72, 63],⟨areaIndex (1,2,4),true,(59933/100000)⟩⟩, .regular ⟨.polynomial 15,[7, 73, 59],⟨areaIndex (1,3,4),true,(462621/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[74, 3, 55],⟨areaIndex (1,4,7),true,(472841/1000000)⟩⟩, .regular ⟨.polynomial 29,[71, 64, 3],⟨areaIndex (2,3,8),true,(144831/500000)⟩⟩,
   .regular ⟨.polynomial 18,[67, 8, 58],⟨areaIndex (2,4,5),true,(428871/1000000)⟩⟩, .regular ⟨.polynomial 21,[15],⟨areaIndex (1,2,5),true,(10191/31250)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(10191/31250)⟩, ⟨areaIndex (2,4,5),true,(428871/1000000)⟩, ⟨areaIndex (2,3,8),true,(144831/500000)⟩,
   ⟨areaIndex (1,4,7),true,(472841/1000000)⟩, ⟨areaIndex (1,3,4),true,(462621/1000000)⟩, ⟨areaIndex (1,2,4),true,(59933/100000)⟩,
   ⟨areaIndex (3,7,8),true,(51831/500000)⟩, ⟨areaIndex (1,7,8),true,(286841/1000000)⟩, ⟨areaIndex (3,4,5),true,(35041/125000)⟩,
   ⟨areaIndex (1,2,8),true,(41333/100000)⟩, ⟨areaIndex (2,5,8),true,(242871/1000000)⟩, ⟨areaIndex (0,3,5),true,(8217/62500)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 22,[8],⟨areaIndex (2,3,5),false,(89959/125000)⟩⟩, .regular ⟨.polynomial 30,[15],⟨areaIndex (2,4,5),false,(676641/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[3],⟨areaIndex (2,3,4),false,(571129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[56, 72, 81, 12, 3, 1],⟨areaIndex (2,5,8),false,(472937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[57, 73, 82, 13, 8, 18],⟨areaIndex (3,4,8),true,(11917/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[57, 0, 83, 17, 99, 16, 96],⟨areaIndex (0,5,8),true,(97107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[29, 63, 82, 13, 10, 1, 69],⟨areaIndex (3,4,7),true,(2269/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[4, 0, 77, 81, 23, 12],⟨areaIndex (1,2,7),true,(75347/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[56, 68, 70, 3, 83, 9],⟨areaIndex (2,5,8),true,(244399/1000000)⟩⟩, .regular ⟨.polynomial 23,[1, 91, 83],⟨areaIndex (1,2,3),true,(168347/500000)⟩⟩,
   .regular ⟨.polynomial 2,[22, 88, 5],⟨areaIndex (1,3,4),true,(464957/1000000)⟩⟩, .regular ⟨.polynomial 24,[85, 81, 4],⟨areaIndex (2,3,4),true,(20701/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(20701/62500)⟩, ⟨areaIndex (1,3,4),true,(464957/1000000)⟩, ⟨areaIndex (1,2,3),true,(168347/500000)⟩,
   ⟨areaIndex (2,5,8),true,(244399/1000000)⟩, ⟨areaIndex (1,2,7),true,(75347/500000)⟩, ⟨areaIndex (3,4,7),true,(2269/15625)⟩,
   ⟨areaIndex (0,5,8),true,(97107/1000000)⟩, ⟨areaIndex (3,4,8),true,(11917/125000)⟩, ⟨areaIndex (2,5,8),false,(472937/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(571129/1000000)⟩, ⟨areaIndex (2,4,5),false,(676641/1000000)⟩, ⟨areaIndex (2,3,5),false,(89959/125000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 25,[81, 3, 72],⟨areaIndex (2,4,5),true,(430399/1000000)⟩⟩, .regular ⟨.polynomial 31,[3, 83, 18, 87, 10],⟨areaIndex (1,2,7),true,(152417/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 76, 97, 16, 13],⟨areaIndex (1,3,8),true,(287479/1000000)⟩⟩, .regular ⟨.polynomial 32,[4, 84, 93, 3, 68],⟨areaIndex (3,4,8),true,(96573/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[110, 91, 27, 16, 67],⟨areaIndex (0,2,5),true,(25209/250000)⟩⟩, .regular ⟨.polynomial 27,[0, 79, 11, 92, 13],⟨areaIndex (0,3,5),true,(144287/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[93, 78, 5, 80, 66],⟨areaIndex (2,5,8),true,(244759/1000000)⟩⟩, .regular ⟨.polynomial 11,[24, 81, 88, 102, 97, 94, 67],⟨areaIndex (1,2,8),true,(427779/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[25, 82, 89, 103, 98, 95, 66],⟨areaIndex (3,4,5),true,(290127/1000000)⟩⟩, .regular ⟨.polynomial 12,[24, 83, 80, 104, 99, 64, 69],⟨areaIndex (1,7,8),true,(59117/200000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 79, 85, 0, 102, 81, 71],⟨areaIndex (3,7,8),true,(2717/25000)⟩⟩, .regular ⟨.polynomial 34,[28, 80, 92, 99, 101, 89, 69],⟨areaIndex (4,7,9),true,(15721/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(15721/125000)⟩, ⟨areaIndex (3,7,8),true,(2717/25000)⟩, ⟨areaIndex (1,7,8),true,(59117/200000)⟩,
   ⟨areaIndex (3,4,5),true,(290127/1000000)⟩, ⟨areaIndex (1,2,8),true,(427779/1000000)⟩, ⟨areaIndex (2,5,8),true,(244759/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(144287/1000000)⟩, ⟨areaIndex (0,2,5),true,(25209/250000)⟩, ⟨areaIndex (3,4,8),true,(96573/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(287479/1000000)⟩, ⟨areaIndex (1,2,7),true,(152417/1000000)⟩, ⟨areaIndex (2,4,5),true,(430399/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 35,[10, 106, 98],⟨areaIndex (1,2,3),true,(338417/1000000)⟩⟩, .regular ⟨.polynomial 14,[5, 103, 94],⟨areaIndex (1,2,4),true,(613779/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[11, 104, 10],⟨areaIndex (1,3,4),true,(119263/250000)⟩⟩, .regular ⟨.polynomial 16,[105, 5, 86],⟨areaIndex (1,4,7),true,(96317/200000)⟩⟩,
   .regular ⟨.polynomial 29,[102, 95, 5],⟨areaIndex (2,3,8),true,(7367/25000)⟩⟩, .regular ⟨.polynomial 18,[98, 10, 89],⟨areaIndex (2,4,5),true,(430759/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[100, 96, 6],⟨areaIndex (2,4,9),true,(38971/125000)⟩⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (1,2,5),true,(338417/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[11],⟨areaIndex (2,3,5),false,(709873/1000000)⟩⟩, .regular ⟨.polynomial 30,[21],⟨areaIndex (2,4,5),false,(41799/62500)⟩⟩,
   .regular ⟨.polynomial 30,[4],⟨areaIndex (2,3,4),false,(569241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[88, 104, 113, 15, 3, 1],⟨areaIndex (2,5,8),false,(465493/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(465493/1000000)⟩, ⟨areaIndex (2,3,4),false,(569241/1000000)⟩, ⟨areaIndex (2,4,5),false,(41799/62500)⟩,
   ⟨areaIndex (2,3,5),false,(709873/1000000)⟩, ⟨areaIndex (1,2,5),true,(338417/1000000)⟩, ⟨areaIndex (2,4,9),true,(38971/125000)⟩,
   ⟨areaIndex (2,4,5),true,(430759/1000000)⟩, ⟨areaIndex (2,3,8),true,(7367/25000)⟩, ⟨areaIndex (1,4,7),true,(96317/200000)⟩,
   ⟨areaIndex (1,3,4),true,(119263/250000)⟩, ⟨areaIndex (1,2,4),true,(613779/1000000)⟩, ⟨areaIndex (1,2,3),true,(338417/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[89, 105, 114, 16, 9, 24],⟨areaIndex (3,4,8),true,(2451/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[89, 0, 115, 22, 131, 19, 128],⟨areaIndex (0,5,8),true,(3939/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[61, 95, 114, 16, 11, 1, 101],⟨areaIndex (3,4,7),true,(147621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[4, 0, 109, 113, 14, 13],⟨areaIndex (1,2,7),true,(31113/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[88, 100, 102, 3, 115, 10],⟨areaIndex (2,5,8),true,(61211/250000)⟩⟩, .regular ⟨.polynomial 23,[1, 123, 115],⟨areaIndex (1,2,3),true,(68313/200000)⟩⟩,
   .regular ⟨.polynomial 2,[27, 120, 5],⟨areaIndex (1,3,4),true,(478519/1000000)⟩⟩, .regular ⟨.polynomial 24,[117, 113, 4],⟨areaIndex (2,3,4),true,(333621/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[113, 3, 104],⟨areaIndex (2,4,5),true,(107711/250000)⟩⟩, .regular ⟨.polynomial 31,[3, 115, 19, 119, 10],⟨areaIndex (1,2,7),true,(156079/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 108, 129, 17, 13],⟨areaIndex (1,3,8),true,(29637/100000)⟩⟩, .regular ⟨.polynomial 36,[142, 16, 135, 21, 96],⟨areaIndex (0,2,4),true,(517559/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(517559/1000000)⟩, ⟨areaIndex (1,3,8),true,(29637/100000)⟩, ⟨areaIndex (1,2,7),true,(156079/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(107711/250000)⟩, ⟨areaIndex (2,3,4),true,(333621/1000000)⟩, ⟨areaIndex (1,3,4),true,(478519/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(68313/200000)⟩, ⟨areaIndex (2,5,8),true,(61211/250000)⟩, ⟨areaIndex (1,2,7),true,(31113/200000)⟩,
   ⟨areaIndex (3,4,7),true,(147621/1000000)⟩, ⟨areaIndex (0,5,8),true,(3939/40000)⟩, ⟨areaIndex (3,4,8),true,(2451/25000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 32,[5, 117, 126, 4, 101],⟨areaIndex (3,4,8),true,(98509/1000000)⟩⟩, .regular ⟨.polynomial 33,[143, 124, 31, 17, 100],⟨areaIndex (0,2,5),true,(53443/500000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 112, 12, 125, 14],⟨areaIndex (0,3,5),true,(29917/200000)⟩⟩, .regular ⟨.polynomial 8,[126, 111, 6, 113, 99],⟨areaIndex (2,5,8),true,(48973/200000)⟩⟩,
   .regular ⟨.polynomial 11,[26, 114, 121, 135, 130, 127, 100],⟨areaIndex (1,2,8),true,(431191/1000000)⟩⟩, .regular ⟨.polynomial 11,[27, 115, 122, 136, 131, 128, 99],⟨areaIndex (3,4,5),true,(292441/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[26, 116, 113, 137, 132, 97, 102],⟨areaIndex (1,7,8),true,(5953/20000)⟩⟩, .regular ⟨.polynomial 28,[12, 112, 118, 0, 135, 114, 104],⟨areaIndex (3,7,8),true,(55157/500000)⟩⟩,
   .regular ⟨.polynomial 34,[30, 113, 125, 132, 134, 122, 102],⟨areaIndex (4,7,9),true,(64041/500000)⟩⟩, .regular ⟨.polynomial 35,[11, 139, 131],⟨areaIndex (1,2,3),true,(342079/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 136, 127],⟨areaIndex (1,2,4),true,(617191/1000000)⟩⟩, .regular ⟨.polynomial 15,[12, 137, 10],⟨areaIndex (1,3,4),true,(487879/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(487879/1000000)⟩, ⟨areaIndex (1,2,4),true,(617191/1000000)⟩, ⟨areaIndex (1,2,3),true,(342079/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(64041/500000)⟩, ⟨areaIndex (3,7,8),true,(55157/500000)⟩, ⟨areaIndex (1,7,8),true,(5953/20000)⟩,
   ⟨areaIndex (3,4,5),true,(292441/1000000)⟩, ⟨areaIndex (1,2,8),true,(431191/1000000)⟩, ⟨areaIndex (2,5,8),true,(48973/200000)⟩,
   ⟨areaIndex (0,3,5),true,(29917/200000)⟩, ⟨areaIndex (0,2,5),true,(53443/500000)⟩, ⟨areaIndex (3,4,8),true,(98509/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 16,[138, 5, 119],⟨areaIndex (1,4,7),true,(9673/20000)⟩⟩, .regular ⟨.polynomial 29,[135, 128, 5],⟨areaIndex (2,3,8),true,(148157/500000)⟩⟩,
   .regular ⟨.polynomial 18,[131, 10, 122],⟨areaIndex (2,4,5),true,(86173/200000)⟩⟩, .regular ⟨.polynomial 19,[133, 129, 6],⟨areaIndex (2,4,9),true,(157041/500000)⟩⟩,
   .regular ⟨.polynomial 37,[4],⟨areaIndex (0,1,4),false,(512121/1000000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (1,2,5),true,(342079/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[12],⟨areaIndex (2,3,5),false,(707559/1000000)⟩⟩, .regular ⟨.polynomial 30,[23],⟨areaIndex (2,4,5),false,(666379/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[5],⟨areaIndex (2,3,4),false,(113827/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[122, 138, 147, 16, 3, 1],⟨areaIndex (2,5,8),false,(463227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[123, 139, 148, 17, 10, 26],⟨areaIndex (3,4,8),true,(19929/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[123, 0, 149, 24, 165, 20, 162],⟨areaIndex (0,5,8),true,(99041/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(99041/1000000)⟩, ⟨areaIndex (3,4,8),true,(19929/200000)⟩, ⟨areaIndex (2,5,8),false,(463227/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(113827/200000)⟩, ⟨areaIndex (2,4,5),false,(666379/1000000)⟩, ⟨areaIndex (2,3,5),false,(707559/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(342079/1000000)⟩, ⟨areaIndex (0,1,4),false,(512121/1000000)⟩, ⟨areaIndex (2,4,9),true,(157041/500000)⟩,
   ⟨areaIndex (2,4,5),true,(86173/200000)⟩, ⟨areaIndex (2,3,8),true,(148157/500000)⟩, ⟨areaIndex (1,4,7),true,(9673/20000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[95, 129, 148, 17, 12, 1, 135],⟨areaIndex (3,4,7),true,(149367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[4, 0, 143, 147, 15, 14],⟨areaIndex (1,2,7),true,(627/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[122, 134, 136, 3, 149, 11],⟨areaIndex (2,5,8),true,(24487/100000)⟩⟩, .regular ⟨.polynomial 23,[1, 157, 149],⟨areaIndex (1,2,3),true,(1371/4000)⟩⟩,
   .regular ⟨.polynomial 2,[29, 154, 5],⟨areaIndex (1,3,4),true,(97803/200000)⟩⟩, .regular ⟨.polynomial 24,[151, 147, 4],⟨areaIndex (2,3,4),true,(335367/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[147, 3, 138],⟨areaIndex (2,4,5),true,(43087/100000)⟩⟩, .regular ⟨.polynomial 38,[176, 170, 173, 31, 14],⟨areaIndex (0,2,5),true,(27719/250000)⟩⟩,
   .regular ⟨.polynomial 31,[4, 150, 21, 154, 11],⟨areaIndex (1,2,7),true,(156859/1000000)⟩⟩, .regular ⟨.polynomial 26,[5, 143, 164, 19, 14],⟨areaIndex (1,3,8),true,(59779/200000)⟩⟩,
   .regular ⟨.polynomial 36,[177, 18, 170, 23, 131],⟨areaIndex (0,2,4),true,(130127/250000)⟩⟩, .regular ⟨.polynomial 32,[6, 152, 161, 5, 136],⟨areaIndex (3,4,8),true,(49997/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(49997/500000)⟩, ⟨areaIndex (0,2,4),true,(130127/250000)⟩, ⟨areaIndex (1,3,8),true,(59779/200000)⟩,
   ⟨areaIndex (1,2,7),true,(156859/1000000)⟩, ⟨areaIndex (0,2,5),true,(27719/250000)⟩, ⟨areaIndex (2,4,5),true,(43087/100000)⟩,
   ⟨areaIndex (2,3,4),true,(335367/1000000)⟩, ⟨areaIndex (1,3,4),true,(97803/200000)⟩, ⟨areaIndex (1,2,3),true,(1371/4000)⟩,
   ⟨areaIndex (2,5,8),true,(24487/100000)⟩, ⟨areaIndex (1,2,7),true,(627/4000)⟩, ⟨areaIndex (3,4,7),true,(149367/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 27,[4, 146, 12, 159, 14],⟨areaIndex (0,3,5),true,(75929/500000)⟩⟩, .regular ⟨.polynomial 8,[160, 145, 6, 147, 133],⟨areaIndex (2,5,8),true,(244871/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[27, 148, 155, 169, 164, 161, 134],⟨areaIndex (1,2,8),true,(431997/1000000)⟩⟩, .regular ⟨.polynomial 11,[28, 149, 156, 170, 165, 162, 133],⟨areaIndex (3,4,5),true,(292987/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[27, 150, 147, 171, 166, 131, 136],⟨areaIndex (1,7,8),true,(298137/1000000)⟩⟩, .regular ⟨.polynomial 28,[12, 146, 152, 0, 169, 148, 138],⟨areaIndex (3,7,8),true,(55731/500000)⟩⟩,
   .regular ⟨.polynomial 34,[31, 147, 159, 166, 168, 156, 136],⟨areaIndex (4,7,9),true,(32157/250000)⟩⟩, .regular ⟨.polynomial 35,[10, 173, 165],⟨areaIndex (1,2,3),true,(342859/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 170, 161],⟨areaIndex (1,2,4),true,(617997/1000000)⟩⟩, .regular ⟨.polynomial 15,[11, 171, 9],⟨areaIndex (1,3,4),true,(491889/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[172, 5, 153],⟨areaIndex (1,4,7),true,(484137/1000000)⟩⟩, .regular ⟨.polynomial 29,[169, 162, 5],⟨areaIndex (2,3,8),true,(148731/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(148731/500000)⟩, ⟨areaIndex (1,4,7),true,(484137/1000000)⟩, ⟨areaIndex (1,3,4),true,(491889/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(617997/1000000)⟩, ⟨areaIndex (1,2,3),true,(342859/1000000)⟩, ⟨areaIndex (4,7,9),true,(32157/250000)⟩,
   ⟨areaIndex (3,7,8),true,(55731/500000)⟩, ⟨areaIndex (1,7,8),true,(298137/1000000)⟩, ⟨areaIndex (3,4,5),true,(292987/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(431997/1000000)⟩, ⟨areaIndex (2,5,8),true,(244871/1000000)⟩, ⟨areaIndex (0,3,5),true,(75929/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 18,[165, 10, 156],⟨areaIndex (2,4,5),true,(430871/1000000)⟩⟩, .regular ⟨.polynomial 19,[167, 163, 6],⟨areaIndex (2,4,9),true,(78657/250000)⟩⟩,
   .regular ⟨.polynomial 37,[4],⟨areaIndex (0,1,4),false,(508111/1000000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (1,2,5),true,(342859/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[12],⟨areaIndex (2,3,5),false,(707013/1000000)⟩⟩, .regular ⟨.polynomial 30,[23],⟨areaIndex (2,4,5),false,(664633/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[5],⟨areaIndex (2,3,4),false,(569129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[156, 172, 181, 16, 3, 1],⟨areaIndex (2,5,8),false,(46181/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[157, 173, 182, 17, 10, 26],⟨areaIndex (3,4,8),true,(100343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[157, 0, 183, 23, 199, 20, 196],⟨areaIndex (0,5,8),true,(99283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[129, 163, 182, 17, 12, 1, 169],⟨areaIndex (3,4,7),true,(37507/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[4, 0, 177, 181, 15, 14],⟨areaIndex (1,2,7),true,(157011/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(157011/1000000)⟩, ⟨areaIndex (3,4,7),true,(37507/250000)⟩, ⟨areaIndex (0,5,8),true,(99283/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(100343/1000000)⟩, ⟨areaIndex (2,5,8),false,(46181/100000)⟩, ⟨areaIndex (2,3,4),false,(569129/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(664633/1000000)⟩, ⟨areaIndex (2,3,5),false,(707013/1000000)⟩, ⟨areaIndex (1,2,5),true,(342859/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(508111/1000000)⟩, ⟨areaIndex (2,4,9),true,(78657/250000)⟩, ⟨areaIndex (2,4,5),true,(430871/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 1, 178, 182, 183, 11],⟨areaIndex (2,5,7),true,(10591/62500)⟩⟩, .regular ⟨.polynomial 23,[1, 191, 183],⟨areaIndex (1,2,3),true,(343011/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[28, 188, 5],⟨areaIndex (1,3,4),true,(246119/500000)⟩⟩, .regular ⟨.polynomial 24,[185, 181, 4],⟨areaIndex (2,3,4),true,(84007/250000)⟩⟩,
   .regular ⟨.polynomial 38,[209, 203, 206, 29, 13],⟨areaIndex (0,2,5),true,(11229/100000)⟩⟩, .regular ⟨.polynomial 31,[3, 183, 20, 187, 10],⟨areaIndex (1,2,7),true,(39259/250000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 176, 197, 18, 13],⟨areaIndex (1,3,8),true,(18759/62500)⟩⟩, .regular ⟨.polynomial 36,[210, 17, 203, 22, 164],⟨areaIndex (0,2,4),true,(104241/200000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 185, 194, 4, 169],⟨areaIndex (3,4,8),true,(20093/200000)⟩⟩, .regular ⟨.polynomial 27,[4, 179, 11, 192, 13],⟨areaIndex (0,3,5),true,(152927/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[25, 180, 187, 201, 196, 193, 166],⟨areaIndex (1,2,8),true,(432187/1000000)⟩⟩, .regular ⟨.polynomial 11,[26, 181, 188, 202, 197, 194, 165],⟨areaIndex (3,4,5),true,(73279/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(73279/250000)⟩, ⟨areaIndex (1,2,8),true,(432187/1000000)⟩, ⟨areaIndex (0,3,5),true,(152927/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(20093/200000)⟩, ⟨areaIndex (0,2,4),true,(104241/200000)⟩, ⟨areaIndex (1,3,8),true,(18759/62500)⟩,
   ⟨areaIndex (1,2,7),true,(39259/250000)⟩, ⟨areaIndex (0,2,5),true,(11229/100000)⟩, ⟨areaIndex (2,3,4),true,(84007/250000)⟩,
   ⟨areaIndex (1,3,4),true,(246119/500000)⟩, ⟨areaIndex (1,2,3),true,(343011/1000000)⟩, ⟨areaIndex (2,5,7),true,(10591/62500)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 12,[25, 182, 179, 203, 198, 163, 168],⟨areaIndex (1,7,8),true,(74563/250000)⟩⟩, .regular ⟨.polynomial 28,[10, 178, 184, 0, 201, 180, 170],⟨areaIndex (3,7,8),true,(111811/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[29, 179, 191, 198, 200, 188, 168],⟨areaIndex (4,7,9),true,(64379/500000)⟩⟩, .regular ⟨.polynomial 35,[9, 205, 197],⟨areaIndex (1,2,3),true,(85759/250000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 202, 193],⟨areaIndex (1,2,4),true,(618187/1000000)⟩⟩, .regular ⟨.polynomial 15,[10, 203, 8],⟨areaIndex (1,3,4),true,(493609/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[204, 5, 185],⟨areaIndex (1,4,7),true,(121063/250000)⟩⟩, .regular ⟨.polynomial 29,[201, 194, 5],⟨areaIndex (2,3,8),true,(297811/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[198, 194, 5],⟨areaIndex (2,4,9),true,(157379/500000)⟩⟩, .regular ⟨.polynomial 37,[3],⟨areaIndex (0,1,4),false,(506391/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (1,2,5),true,(85759/250000)⟩⟩, .regular ⟨.polynomial 22,[11],⟨areaIndex (2,3,5),false,(176721/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(176721/250000)⟩, ⟨areaIndex (1,2,5),true,(85759/250000)⟩, ⟨areaIndex (0,1,4),false,(506391/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(157379/500000)⟩, ⟨areaIndex (2,3,8),true,(297811/1000000)⟩, ⟨areaIndex (1,4,7),true,(121063/250000)⟩,
   ⟨areaIndex (1,3,4),true,(493609/1000000)⟩, ⟨areaIndex (1,2,4),true,(618187/1000000)⟩, ⟨areaIndex (1,2,3),true,(85759/250000)⟩,
   ⟨areaIndex (4,7,9),true,(64379/500000)⟩, ⟨areaIndex (3,7,8),true,(111811/1000000)⟩, ⟨areaIndex (1,7,8),true,(74563/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 30,[20],⟨areaIndex (2,4,5),false,(165993/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[186, 202, 211, 14, 2, 0],⟨areaIndex (2,5,8),false,(57661/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[187, 203, 212, 15, 8, 22],⟨areaIndex (3,4,8),true,(12579/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[187, 0, 213, 20, 229, 17, 226],⟨areaIndex (0,5,8),true,(99397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[159, 193, 212, 15, 10, 1, 199],⟨areaIndex (3,4,7),true,(15031/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[34, 0, 207, 211, 13, 12],⟨areaIndex (1,2,7),true,(157071/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[0, 220, 212],⟨areaIndex (1,2,3),true,(343071/1000000)⟩⟩, .regular ⟨.polynomial 2,[24, 217, 4],⟨areaIndex (1,3,4),true,(30861/62500)⟩⟩,
   .regular ⟨.polynomial 24,[214, 210, 3],⟨areaIndex (2,3,4),true,(33631/100000)⟩⟩, .regular ⟨.polynomial 38,[238, 232, 235, 25, 11],⟨areaIndex (0,2,5),true,(141/1250)⟩⟩,
   .regular ⟨.polynomial 31,[3, 212, 17, 216, 39],⟨areaIndex (1,2,7),true,(39269/250000)⟩⟩, .regular ⟨.polynomial 26,[4, 205, 226, 15, 11],⟨areaIndex (1,3,8),true,(150253/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(150253/500000)⟩, ⟨areaIndex (1,2,7),true,(39269/250000)⟩, ⟨areaIndex (0,2,5),true,(141/1250)⟩,
   ⟨areaIndex (2,3,4),true,(33631/100000)⟩, ⟨areaIndex (1,3,4),true,(30861/62500)⟩, ⟨areaIndex (1,2,3),true,(343071/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(157071/1000000)⟩, ⟨areaIndex (3,4,7),true,(15031/100000)⟩, ⟨areaIndex (0,5,8),true,(99397/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(12579/125000)⟩, ⟨areaIndex (2,5,8),false,(57661/125000)⟩, ⟨areaIndex (2,4,5),false,(165993/250000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 36,[239, 15, 232, 19, 193],⟨areaIndex (0,2,4),true,(521369/1000000)⟩⟩, .regular ⟨.polynomial 32,[5, 214, 223, 4, 198],⟨areaIndex (3,4,8),true,(50343/500000)⟩⟩,
   .regular ⟨.polynomial 27,[4, 208, 10, 221, 12],⟨areaIndex (0,3,5),true,(19169/125000)⟩⟩, .regular ⟨.polynomial 11,[22, 209, 216, 230, 225, 222, 195],⟨areaIndex (1,2,8),true,(54029/125000)⟩⟩,
   .regular ⟨.polynomial 11,[23, 210, 217, 231, 226, 223, 194],⟨areaIndex (3,4,5),true,(293147/1000000)⟩⟩, .regular ⟨.polynomial 12,[22, 211, 208, 232, 227, 192, 197],⟨areaIndex (1,7,8),true,(298279/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 207, 213, 0, 230, 209, 199],⟨areaIndex (3,7,8),true,(4479/40000)⟩⟩, .regular ⟨.polynomial 34,[26, 208, 220, 227, 229, 217, 197],⟨areaIndex (4,7,9),true,(32197/250000)⟩⟩,
   .regular ⟨.polynomial 35,[9, 234, 226],⟨areaIndex (1,2,3),true,(85769/250000)⟩⟩, .regular ⟨.polynomial 14,[5, 231, 222],⟨areaIndex (1,2,4),true,(77279/125000)⟩⟩,
   .regular ⟨.polynomial 15,[10, 232, 8],⟨areaIndex (1,3,4),true,(30887/62500)⟩⟩, .regular ⟨.polynomial 16,[233, 5, 214],⟨areaIndex (1,4,7),true,(484279/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(484279/1000000)⟩, ⟨areaIndex (1,3,4),true,(30887/62500)⟩, ⟨areaIndex (1,2,4),true,(77279/125000)⟩,
   ⟨areaIndex (1,2,3),true,(85769/250000)⟩, ⟨areaIndex (4,7,9),true,(32197/250000)⟩, ⟨areaIndex (3,7,8),true,(4479/40000)⟩,
   ⟨areaIndex (1,7,8),true,(298279/1000000)⟩, ⟨areaIndex (3,4,5),true,(293147/1000000)⟩, ⟨areaIndex (1,2,8),true,(54029/125000)⟩,
   ⟨areaIndex (0,3,5),true,(19169/125000)⟩, ⟨areaIndex (3,4,8),true,(50343/500000)⟩, ⟨areaIndex (0,2,4),true,(521369/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 29,[230, 223, 5],⟨areaIndex (2,3,8),true,(11919/40000)⟩⟩, .regular ⟨.polynomial 19,[227, 223, 5],⟨areaIndex (2,4,9),true,(78697/250000)⟩⟩,
   .regular ⟨.polynomial 37,[3],⟨areaIndex (0,1,4),false,(31613/62500)⟩⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (1,2,5),true,(85769/250000)⟩⟩,
   .regular ⟨.polynomial 22,[11],⟨areaIndex (2,3,5),false,(706853/1000000)⟩⟩, .regular ⟨.polynomial 30,[20],⟨areaIndex (2,4,5),false,(66369/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[215, 231, 240, 14, 2, 0],⟨areaIndex (2,5,8),false,(46107/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[216, 232, 241, 15, 8, 22],⟨areaIndex (3,4,8),true,(100737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[216, 0, 242, 20, 258, 17, 255],⟨areaIndex (0,5,8),true,(99443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[188, 222, 241, 15, 10, 1, 228],⟨areaIndex (3,4,7),true,(75203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[63, 0, 236, 240, 13, 12],⟨areaIndex (1,2,7),true,(31417/200000)⟩⟩, .regular ⟨.polynomial 23,[0, 249, 241],⟨areaIndex (1,2,3),true,(68617/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(68617/200000)⟩, ⟨areaIndex (1,2,7),true,(31417/200000)⟩, ⟨areaIndex (3,4,7),true,(75203/500000)⟩,
   ⟨areaIndex (0,5,8),true,(99443/1000000)⟩, ⟨areaIndex (3,4,8),true,(100737/1000000)⟩, ⟨areaIndex (2,5,8),false,(46107/100000)⟩,
   ⟨areaIndex (2,4,5),false,(66369/100000)⟩, ⟨areaIndex (2,3,5),false,(706853/1000000)⟩, ⟨areaIndex (1,2,5),true,(85769/250000)⟩,
   ⟨areaIndex (0,1,4),false,(31613/62500)⟩, ⟨areaIndex (2,4,9),true,(78697/250000)⟩, ⟨areaIndex (2,3,8),true,(11919/40000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 2,[24, 246, 4],⟨areaIndex (1,3,4),true,(494243/1000000)⟩⟩, .regular ⟨.polynomial 24,[243, 239, 3],⟨areaIndex (2,3,4),true,(168203/500000)⟩⟩,
   .regular ⟨.polynomial 38,[267, 261, 264, 25, 11],⟨areaIndex (0,2,5),true,(353/3125)⟩⟩, .regular ⟨.polynomial 31,[3, 241, 17, 245, 68],⟨areaIndex (1,2,7),true,(78543/500000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 234, 255, 15, 11],⟨areaIndex (1,3,8),true,(150331/500000)⟩⟩, .regular ⟨.polynomial 36,[268, 15, 261, 19, 222],⟨areaIndex (0,2,4),true,(8147/15625)⟩⟩,
   .regular ⟨.polynomial 32,[5, 243, 252, 4, 227],⟨areaIndex (3,4,8),true,(50377/500000)⟩⟩, .regular ⟨.polynomial 27,[4, 237, 10, 250, 12],⟨areaIndex (0,3,5),true,(76759/500000)⟩⟩,
   .regular ⟨.polynomial 11,[22, 238, 245, 259, 254, 251, 224],⟨areaIndex (1,2,8),true,(216121/500000)⟩⟩, .regular ⟨.polynomial 11,[23, 239, 246, 260, 255, 252, 223],⟨areaIndex (3,4,5),true,(146577/500000)⟩⟩,
   .regular ⟨.polynomial 12,[22, 240, 237, 261, 256, 221, 226],⟨areaIndex (1,7,8),true,(149143/500000)⟩⟩, .regular ⟨.polynomial 28,[10, 236, 242, 0, 259, 238, 228],⟨areaIndex (3,7,8),true,(4481/40000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(4481/40000)⟩, ⟨areaIndex (1,7,8),true,(149143/500000)⟩, ⟨areaIndex (3,4,5),true,(146577/500000)⟩,
   ⟨areaIndex (1,2,8),true,(216121/500000)⟩, ⟨areaIndex (0,3,5),true,(76759/500000)⟩, ⟨areaIndex (3,4,8),true,(50377/500000)⟩,
   ⟨areaIndex (0,2,4),true,(8147/15625)⟩, ⟨areaIndex (1,3,8),true,(150331/500000)⟩, ⟨areaIndex (1,2,7),true,(78543/500000)⟩,
   ⟨areaIndex (0,2,5),true,(353/3125)⟩, ⟨areaIndex (2,3,4),true,(168203/500000)⟩, ⟨areaIndex (1,3,4),true,(494243/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 34,[26, 237, 249, 256, 258, 246, 226],⟨areaIndex (4,7,9),true,(25759/200000)⟩⟩, .regular ⟨.polynomial 35,[9, 263, 255],⟨areaIndex (1,2,3),true,(171543/500000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 260, 251],⟨areaIndex (1,2,4),true,(309121/500000)⟩⟩, .regular ⟨.polynomial 15,[10, 261, 8],⟨areaIndex (1,3,4),true,(30901/62500)⟩⟩,
   .regular ⟨.polynomial 16,[262, 5, 243],⟨areaIndex (1,4,7),true,(242143/500000)⟩⟩, .regular ⟨.polynomial 29,[259, 252, 5],⟨areaIndex (2,3,8),true,(11921/40000)⟩⟩,
   .regular ⟨.polynomial 19,[256, 252, 5],⟨areaIndex (2,4,9),true,(62959/200000)⟩⟩, .regular ⟨.polynomial 37,[3],⟨areaIndex (0,1,4),false,(31599/62500)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (1,2,5),true,(171543/500000)⟩⟩, .regular ⟨.polynomial 22,[11],⟨areaIndex (2,3,5),false,(353423/500000)⟩⟩,
   .regular ⟨.polynomial 30,[20],⟨areaIndex (2,4,5),false,(331797/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[244, 260, 269, 14, 2, 0],⟨areaIndex (2,5,8),false,(115249/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(115249/250000)⟩, ⟨areaIndex (2,4,5),false,(331797/500000)⟩, ⟨areaIndex (2,3,5),false,(353423/500000)⟩,
   ⟨areaIndex (1,2,5),true,(171543/500000)⟩, ⟨areaIndex (0,1,4),false,(31599/62500)⟩, ⟨areaIndex (2,4,9),true,(62959/200000)⟩,
   ⟨areaIndex (2,3,8),true,(11921/40000)⟩, ⟨areaIndex (1,4,7),true,(242143/500000)⟩, ⟨areaIndex (1,3,4),true,(30901/62500)⟩,
   ⟨areaIndex (1,2,4),true,(309121/500000)⟩, ⟨areaIndex (1,2,3),true,(171543/500000)⟩, ⟨areaIndex (4,7,9),true,(25759/200000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[245, 261, 270, 15, 8, 22],⟨areaIndex (3,4,8),true,(4031/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[245, 0, 271, 20, 287, 17, 284],⟨areaIndex (0,5,8),true,(4973/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[217, 251, 270, 15, 10, 1, 257],⟨areaIndex (3,4,7),true,(150443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[92, 0, 265, 269, 13, 12],⟨areaIndex (1,2,7),true,(4909/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[6, 239, 87, 270, 293, 292, 290],⟨areaIndex (0,1,7),true,(28021/250000)⟩⟩, .regular ⟨.polynomial 23,[1, 279, 271],⟨areaIndex (1,2,3),true,(21443/62500)⟩⟩,
   .regular ⟨.polynomial 2,[25, 276, 5],⟨areaIndex (1,3,4),true,(494437/1000000)⟩⟩, .regular ⟨.polynomial 24,[273, 269, 4],⟨areaIndex (2,3,4),true,(336443/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[297, 291, 294, 26, 12],⟨areaIndex (0,2,5),true,(113017/1000000)⟩⟩, .regular ⟨.polynomial 26,[3, 263, 284, 15, 11],⟨areaIndex (1,3,8),true,(75177/250000)⟩⟩,
   .regular ⟨.polynomial 36,[297, 15, 290, 19, 251],⟨areaIndex (0,2,4),true,(521417/1000000)⟩⟩, .regular ⟨.polynomial 32,[4, 272, 281, 3, 256],⟨areaIndex (3,4,8),true,(100783/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(100783/1000000)⟩, ⟨areaIndex (0,2,4),true,(521417/1000000)⟩, ⟨areaIndex (1,3,8),true,(75177/250000)⟩,
   ⟨areaIndex (0,2,5),true,(113017/1000000)⟩, ⟨areaIndex (2,3,4),true,(336443/1000000)⟩, ⟨areaIndex (1,3,4),true,(494437/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(21443/62500)⟩, ⟨areaIndex (0,1,7),true,(28021/250000)⟩, ⟨areaIndex (1,2,7),true,(4909/31250)⟩,
   ⟨areaIndex (3,4,7),true,(150443/1000000)⟩, ⟨areaIndex (0,5,8),true,(4973/50000)⟩, ⟨areaIndex (3,4,8),true,(4031/40000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 27,[3, 266, 10, 279, 12],⟨areaIndex (0,3,5),true,(19197/125000)⟩⟩, .regular ⟨.polynomial 11,[22, 267, 274, 288, 283, 280, 253],⟨areaIndex (1,2,8),true,(86449/200000)⟩⟩,
   .regular ⟨.polynomial 11,[23, 268, 275, 289, 284, 281, 252],⟨areaIndex (3,4,5),true,(73289/250000)⟩⟩, .regular ⟨.polynomial 12,[22, 269, 266, 290, 285, 250, 255],⟨areaIndex (1,7,8),true,(298287/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[304, 27, 290, 296, 11, 271, 257],⟨areaIndex (0,3,7),true,(6829/62500)⟩⟩, .regular ⟨.polynomial 28,[10, 266, 272, 1, 289, 268, 258],⟨areaIndex (3,7,8),true,(22409/200000)⟩⟩,
   .regular ⟨.polynomial 34,[27, 267, 279, 286, 288, 276, 256],⟨areaIndex (4,7,9),true,(128797/1000000)⟩⟩, .regular ⟨.polynomial 40,[2, 298, 272],⟨areaIndex (0,3,9),true,(9227/31250)⟩⟩,
   .regular ⟨.polynomial 14,[6, 290, 281],⟨areaIndex (1,2,4),true,(123649/200000)⟩⟩, .regular ⟨.polynomial 15,[11, 291, 9],⟨areaIndex (1,3,4),true,(494491/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[292, 6, 273],⟨areaIndex (1,4,7),true,(484287/1000000)⟩⟩, .regular ⟨.polynomial 29,[289, 282, 5],⟨areaIndex (2,3,8),true,(59609/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(59609/200000)⟩, ⟨areaIndex (1,4,7),true,(484287/1000000)⟩, ⟨areaIndex (1,3,4),true,(494491/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(123649/200000)⟩, ⟨areaIndex (0,3,9),true,(9227/31250)⟩, ⟨areaIndex (4,7,9),true,(128797/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(22409/200000)⟩, ⟨areaIndex (0,3,7),true,(6829/62500)⟩, ⟨areaIndex (1,7,8),true,(298287/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(73289/250000)⟩, ⟨areaIndex (1,2,8),true,(86449/200000)⟩, ⟨areaIndex (0,3,5),true,(19197/125000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 19,[286, 282, 5],⟨areaIndex (2,4,9),true,(314797/1000000)⟩⟩, .regular ⟨.polynomial 37,[3],⟨areaIndex (0,1,4),false,(505509/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[20],⟨areaIndex (1,2,5),true,(21443/62500)⟩⟩, .regular ⟨.polynomial 22,[12],⟨areaIndex (2,3,5),false,(176711/250000)⟩⟩,
   .regular ⟨.polynomial 30,[20],⟨areaIndex (2,4,5),false,(663557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[274, 290, 299, 15, 2, 0],⟨areaIndex (2,5,8),false,(57621/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[275, 291, 300, 16, 8, 22],⟨areaIndex (3,4,8),true,(100789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[275, 0, 301, 21, 317, 18, 314],⟨areaIndex (0,5,8),true,(99467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[247, 281, 300, 16, 10, 1, 287],⟨areaIndex (3,4,7),true,(30091/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[122, 0, 295, 299, 27, 12],⟨areaIndex (1,2,7),true,(157089/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[0, 308, 300],⟨areaIndex (1,2,3),true,(343089/1000000)⟩⟩, .regular ⟨.polynomial 2,[25, 305, 4],⟨areaIndex (1,3,4),true,(494497/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(494497/1000000)⟩, ⟨areaIndex (1,2,3),true,(343089/1000000)⟩, ⟨areaIndex (1,2,7),true,(157089/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(30091/200000)⟩, ⟨areaIndex (0,5,8),true,(99467/1000000)⟩, ⟨areaIndex (3,4,8),true,(100789/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(57621/125000)⟩, ⟨areaIndex (2,4,5),false,(663557/1000000)⟩, ⟨areaIndex (2,3,5),false,(176711/250000)⟩,
   ⟨areaIndex (1,2,5),true,(21443/62500)⟩, ⟨areaIndex (0,1,4),false,(505509/1000000)⟩, ⟨areaIndex (2,4,9),true,(314797/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 24,[302, 298, 3],⟨areaIndex (2,3,4),true,(67291/200000)⟩⟩, .regular ⟨.polynomial 38,[326, 320, 323, 26, 11],⟨areaIndex (0,2,5),true,(28259/250000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 292, 313, 14, 10],⟨areaIndex (1,3,8),true,(150363/500000)⟩⟩, .regular ⟨.polynomial 36,[326, 14, 319, 18, 280],⟨areaIndex (0,2,4),true,(521419/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 301, 310, 3, 285],⟨areaIndex (3,4,8),true,(100791/1000000)⟩⟩, .regular ⟨.polynomial 27,[3, 295, 9, 308, 11],⟨areaIndex (0,3,5),true,(76799/500000)⟩⟩,
   .regular ⟨.polynomial 41,[0, 303, 296, 2, 10, 5, 13],⟨areaIndex (0,3,8),true,(1813/12500)⟩⟩, .regular ⟨.polynomial 12,[20, 297, 294, 318, 313, 278, 283],⟨areaIndex (1,7,8),true,(18643/62500)⟩⟩,
   .regular ⟨.polynomial 28,[8, 293, 299, 0, 316, 295, 285],⟨areaIndex (3,7,8),true,(112051/1000000)⟩⟩, .regular ⟨.polynomial 42,[2, 326, 4],⟨areaIndex (0,3,4),true,(338831/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 316, 5],⟨areaIndex (1,3,4),true,(494517/1000000)⟩⟩, .regular ⟨.polynomial 16,[317, 3, 298],⟨areaIndex (1,4,7),true,(7567/15625)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(7567/15625)⟩, ⟨areaIndex (1,3,4),true,(494517/1000000)⟩, ⟨areaIndex (0,3,4),true,(338831/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(112051/1000000)⟩, ⟨areaIndex (1,7,8),true,(18643/62500)⟩, ⟨areaIndex (0,3,8),true,(1813/12500)⟩,
   ⟨areaIndex (0,3,5),true,(76799/500000)⟩, ⟨areaIndex (3,4,8),true,(100791/1000000)⟩, ⟨areaIndex (0,2,4),true,(521419/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(150363/500000)⟩, ⟨areaIndex (0,2,5),true,(28259/250000)⟩, ⟨areaIndex (2,3,4),true,(67291/200000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 43,[0, 316, 29],⟨areaIndex (1,4,9),true,(141217/200000)⟩⟩, .regular ⟨.polynomial 29,[315, 308, 4],⟨areaIndex (2,3,8),true,(298051/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[4],⟨areaIndex (0,1,3),false,(661169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,3, true⟩,[292, 32, 319, 3, 297, 140, 315],⟨areaIndex (2,3,7),false,(237903/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(237903/1000000)⟩, ⟨areaIndex (0,1,3),false,(661169/1000000)⟩, ⟨areaIndex (2,3,8),true,(298051/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(141217/200000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),false,(661169/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(9227/31250)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(343089/1000000)⟩, ⟨areaIndex (1,2,4),true,(123649/200000)⟩,
   ⟨areaIndex (1,2,7),true,(157089/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(494517/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(7567/15625)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(141217/200000)⟩, ⟨areaIndex (1,7,8),true,(18643/62500)⟩,
   ⟨areaIndex (2,3,4),false,(569129/1000000)⟩, ⟨areaIndex (2,3,5),false,(176711/250000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),false,(237903/1000000)⟩, ⟨areaIndex (2,3,8),true,(298051/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(314797/1000000)⟩, ⟨areaIndex (3,4,5),true,(73289/250000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpmmmStage0
