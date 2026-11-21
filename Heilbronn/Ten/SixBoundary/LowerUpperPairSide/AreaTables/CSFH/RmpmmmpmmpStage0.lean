module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpmmpStage0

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
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(396038181799/500000000000)⟩, ⟨areaIndex (3,4,5),false,(393851/1000000)⟩, ⟨areaIndex (2,3,5),false,(186016552669/200000000000)⟩,
   ⟨areaIndex (1,4,9),false,(17791054697/20000000000)⟩, ⟨areaIndex (1,4,5),false,(410661/500000)⟩, ⟨areaIndex (1,3,9),false,(13049011521/20000000000)⟩,
   ⟨areaIndex (1,3,5),false,(98422702981/100000000000)⟩, ⟨areaIndex (1,3,4),false,(174222224557/200000000000)⟩, ⟨areaIndex (1,2,3),false,(26097905199/40000000000)⟩,
   ⟨areaIndex (0,4,9),false,(87871/100000)⟩, ⟨areaIndex (0,3,9),false,(29187/40000)⟩, ⟨areaIndex (0,3,4),false,(808953820529/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(86633567717/100000000000)⟩, ⟨areaIndex (0,1,9),false,(357336227413/500000000000)⟩, ⟨areaIndex (0,1,4),false,(280040451/400000000)⟩,
   ⟨areaIndex (0,1,3),false,(2429384377/3125000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(606149/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606149/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(115727960981/1000000000000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (396038181799/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (393851/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (186016552669/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (13049011521/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (29187/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (808953820529/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (86633567717/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (357336227413/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (2429384377/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (606149/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606149/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (115727960981/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,3,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 7 1 3 4 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 5 0 1 4 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 5 0 2 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 5 0 4 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 3 7 0 1 4 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 4 7 1 2 3 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 4 8 1 2 3 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 4 9 0 3 5 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 5 8 0 3 4 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,1,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,2,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,3,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,4,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,4,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,4,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,4,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (4,5,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def terms29 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((87871/100000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[(0,1,4),(0,3,4)]), ((-1156/625),[(0,1,4)]), ((1156/625),[(0,1,3)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 3) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms37 : SignedPoly := [((-1),[(0,1,4),(0,4,9)]), ((-20164/15625),[(0,1,4)]), ((20164/15625),[(0,1,9)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 9) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (1,2,3) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,3,4) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,4,5) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,4,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (4,5,7) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (4,5,9) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨4,0,1,2,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 1 7 2 3 5 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 4 9 1 2 3 5

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 5 8 1 3 4 9

def clause53 : Clause := [(relation53.index facts false).getD []]

def terms54 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms55 : SignedPoly := [((-1),[(0,1,8),(0,8,9)]), ((-20164/15625),[(0,1,8)]), ((20164/15625),[(0,1,9)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 9) (e := 8) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,8,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 8) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation56 : Relation := .fan (0,3,4) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (1,4,9) 7

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (3,4,5) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨8,0,1,2,4⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 2 4 0 3 5 8

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 2 7 0 1 3 4

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 5 8 1 2 3 4

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 7 9 0 1 2 8

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 7 9 0 1 4 8

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (1,2,3,7)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (1,3,7,9)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (3,4,5,8)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 0 4 2 3 5 8

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 0 8 1 2 3 4

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 1 7 2 3 4 5

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 3 7 0 1 2 4

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (0,2,3,7)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .fan (0,8,9) 7

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨7,2,3,4,9⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .six 0 4 1 2 3 5

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 2 4 0 7 8 9

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .six 3 7 1 2 4 5

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .affine (0,1,4,9)

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .affine (2,3,5,7)

def clause90 : Clause := [(relation90.index facts true).getD []]

def terms91 : SignedPoly := [((-1),[(2,4,9),(2,3,4)]), ((2697/5000),[(2,4,9)]), ((-2697/5000),[(2,3,9)])]

def clause91 : Clause := [(terms91.index facts).getD []]

theorem clause91_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause91).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms91 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 2) (b := 4) (c := 3) (d := 9) (sg := false) (ps := [7]) (i := 0) (by decide +kernel)
  norm_num [terms91,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation92 : Relation := .fan (2,3,5) 7

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   clause29_holds S hbox hs,
   clause30_holds S hbox hs,
   clause31_holds S hbox hs,
   clause32_holds S hbox hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   clause54_holds S hbox hs,
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   clause91_holds S hs,
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[52, 47, 28],⟨areaIndex (0,2,4),true,(301727/1000000)⟩⟩, .regular ⟨.polynomial 1,[10, 48, 18],⟨areaIndex (0,8,9),false,(69271/100000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 38, 21],⟨areaIndex (1,5,8),false,(317661/500000)⟩⟩, .regular ⟨.polynomial 3,[59, 49, 58, 54, 15],⟨areaIndex (0,1,9),true,(2089/20000)⟩⟩,
   .regular ⟨.polynomial 4,[58, 50, 0, 53, 18],⟨areaIndex (0,5,9),true,(6629/62500)⟩⟩, .regular ⟨.polynomial 5,[61, 45, 59, 48, 20],⟨areaIndex (1,2,5),true,(105889/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[46, 37, 45, 38, 14],⟨areaIndex (3,5,7),true,(172801/1000000)⟩⟩, .regular ⟨.polynomial 7,[54, 42, 53, 43, 21],⟨areaIndex (4,8,9),true,(129251/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[62, 30, 53, 48, 5],⟨areaIndex (0,3,5),true,(102343/1000000)⟩⟩, .regular ⟨.polynomial 9,[49, 28, 46, 31, 10],⟨areaIndex (1,5,8),true,(20901/100000)⟩⟩,
   .regular ⟨.polynomial 10,[42, 29, 40, 32, 11],⟨areaIndex (2,5,8),true,(20901/100000)⟩⟩, .regular ⟨.polynomial 11,[57, 27, 55, 3, 9],⟨areaIndex (4,7,9),true,(4421/40000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(4421/40000)⟩, ⟨areaIndex (2,5,8),true,(20901/100000)⟩, ⟨areaIndex (1,5,8),true,(20901/100000)⟩,
   ⟨areaIndex (0,3,5),true,(102343/1000000)⟩, ⟨areaIndex (4,8,9),true,(129251/1000000)⟩, ⟨areaIndex (3,5,7),true,(172801/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(105889/1000000)⟩, ⟨areaIndex (0,5,9),true,(6629/62500)⟩, ⟨areaIndex (0,1,9),true,(2089/20000)⟩,
   ⟨areaIndex (1,5,8),false,(317661/500000)⟩, ⟨areaIndex (0,8,9),false,(69271/100000)⟩, ⟨areaIndex (0,2,4),true,(301727/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[38, 54, 49, 43, 52, 41, 19],⟨areaIndex (2,5,7),true,(31071/250000)⟩⟩, .regular ⟨.polynomial 13,[68, 35, 49, 4, 60, 53, 14],⟨areaIndex (0,1,8),true,(29147/125000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 36, 42, 5, 61, 46, 15],⟨areaIndex (0,2,8),true,(119271/500000)⟩⟩, .regular ⟨.polynomial 15,[63, 37, 33, 6, 62, 8, 16],⟨areaIndex (0,7,8),true,(130849/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[71, 37, 62, 55, 12, 41, 19],⟨areaIndex (0,3,7),true,(28161/250000)⟩⟩, .regular ⟨.polynomial 17,[60, 37, 57, 46, 11, 42, 19],⟨areaIndex (1,4,7),true,(15489/100000)⟩⟩,
   .regular ⟨.polynomial 18,[61, 37, 50, 54, 12, 42, 24],⟨areaIndex (2,4,8),true,(93643/1000000)⟩⟩, .regular ⟨.polynomial 19,[10, 11, 41, 65, 64, 42, 19],⟨areaIndex (0,3,8),true,(6819/62500)⟩⟩,
   .regular ⟨.polynomial 20,[43, 65, 66, 42, 70, 39, 31],⟨areaIndex (5,8,9),true,(2451/20000)⟩⟩, .regular ⟨.polynomial 21,[7, 68, 57],⟨areaIndex (0,1,4),true,(52397/125000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 69, 3],⟨areaIndex (0,2,4),true,(85037/200000)⟩⟩, .regular ⟨.polynomial 23,[3, 70, 47],⟨areaIndex (0,3,4),true,(4611/15625)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(4611/15625)⟩, ⟨areaIndex (0,2,4),true,(85037/200000)⟩, ⟨areaIndex (0,1,4),true,(52397/125000)⟩,
   ⟨areaIndex (5,8,9),true,(2451/20000)⟩, ⟨areaIndex (0,3,8),true,(6819/62500)⟩, ⟨areaIndex (2,4,8),true,(93643/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(15489/100000)⟩, ⟨areaIndex (0,3,7),true,(28161/250000)⟩, ⟨areaIndex (0,7,8),true,(130849/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(119271/500000)⟩, ⟨areaIndex (0,1,8),true,(29147/125000)⟩, ⟨areaIndex (2,5,7),true,(31071/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[60, 14, 43],⟨areaIndex (1,4,5),true,(39501/100000)⟩⟩, .regular ⟨.polynomial 25,[7, 59, 13],⟨areaIndex (1,4,9),true,(71683/200000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 15, 45],⟨areaIndex (2,4,5),true,(395653/1000000)⟩⟩, .regular ⟨.polynomial 27,[56, 54, 15],⟨areaIndex (2,4,9),true,(11861/40000)⟩⟩,
   .regular ⟨.polynomial 28,[47, 20, 7],⟨areaIndex (4,5,9),true,(344801/1000000)⟩⟩, .regular ⟨.polynomial 29,[7],⟨areaIndex (1,3,4),false,(72603/125000)⟩⟩,
   .regular ⟨.polynomial 30,[3],⟨areaIndex (2,4,9),false,(604347/1000000)⟩⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (2,4,5),false,(28139/40000)⟩⟩,
   .regular ⟨.polynomial 31,[3],⟨areaIndex (2,5,9),false,(655199/1000000)⟩⟩, .regular ⟨.polynomial 32,[56],⟨areaIndex (4,5,9),false,(78571/100000)⟩⟩,
   .regular ⟨.polynomial 33,[77],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 34,[61],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (4,5,9),false,(78571/100000)⟩,
   ⟨areaIndex (2,5,9),false,(655199/1000000)⟩, ⟨areaIndex (2,4,5),false,(28139/40000)⟩, ⟨areaIndex (2,4,9),false,(604347/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(72603/125000)⟩, ⟨areaIndex (4,5,9),true,(344801/1000000)⟩, ⟨areaIndex (2,4,9),true,(11861/40000)⟩,
   ⟨areaIndex (2,4,5),true,(395653/1000000)⟩, ⟨areaIndex (1,4,9),true,(71683/200000)⟩, ⟨areaIndex (1,4,5),true,(39501/100000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[9],⟨areaIndex (2,3,4),false,(604347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[51, 73, 84, 23, 33, 46],⟨areaIndex (0,8,9),false,(78923/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[52, 74, 85, 24, 91, 3, 6],⟨areaIndex (2,5,8),false,(467163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[53, 75, 86, 25, 85, 13],⟨areaIndex (4,8,9),true,(699/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[50, 61, 84, 23, 96, 83, 81],⟨areaIndex (1,2,7),true,(58353/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[3, 57, 85, 25, 17, 65, 64],⟨areaIndex (3,4,7),true,(122769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[4, 58, 86, 26, 88, 2],⟨areaIndex (4,7,9),true,(61407/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[51, 74, 82, 2, 33, 32, 65],⟨areaIndex (5,7,8),true,(15759/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[49, 65, 78, 83, 22, 20, 90],⟨areaIndex (0,4,7),true,(369647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[50, 66, 79, 84, 99, 36, 40],⟨areaIndex (0,5,7),true,(96193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[51, 67, 80, 85, 82, 70, 6],⟨areaIndex (4,7,8),true,(9967/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[51, 66, 37, 83, 90, 80, 79],⟨areaIndex (2,3,8),true,(316043/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(316043/1000000)⟩, ⟨areaIndex (4,7,8),true,(9967/100000)⟩, ⟨areaIndex (0,5,7),true,(96193/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(369647/1000000)⟩, ⟨areaIndex (5,7,8),true,(15759/125000)⟩, ⟨areaIndex (4,7,9),true,(61407/500000)⟩,
   ⟨areaIndex (3,4,7),true,(122769/1000000)⟩, ⟨areaIndex (1,2,7),true,(58353/500000)⟩, ⟨areaIndex (4,8,9),true,(699/5000)⟩,
   ⟨areaIndex (2,5,8),false,(467163/1000000)⟩, ⟨areaIndex (0,8,9),false,(78923/125000)⟩, ⟨areaIndex (2,3,4),false,(604347/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[52, 67, 38, 84, 7, 77, 35],⟨areaIndex (2,7,8),true,(49613/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[12, 7, 78, 80, 14, 89, 24],⟨areaIndex (1,5,7),true,(69439/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[18, 69, 39, 31, 19, 17],⟨areaIndex (2,8,9),false,(553473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 67, 78, 2, 84, 75, 74],⟨areaIndex (3,4,7),true,(124253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[53, 71, 74, 76, 35, 7, 6],⟨areaIndex (0,7,8),true,(20581/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[54, 72, 75, 77, 93, 28],⟨areaIndex (1,5,8),true,(236403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[55, 73, 76, 78, 86, 27],⟨areaIndex (2,5,8),true,(47311/200000)⟩⟩, .support 36 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [33, 66] ⟨areaIndex (0,1,3),true,(117921/500000)⟩,
   .support 37 ⟨areaIndex (0,1,4), areaIndex (0,4,9), areaIndex (0,1,9), (20164/15625)⟩ [34, 65] ⟨areaIndex (0,1,9),true,(26751/200000)⟩, .regular ⟨.polynomial 38,[10, 73],⟨areaIndex (0,4,9),true,(2186/3125)⟩⟩,
   .regular ⟨.polynomial 39,[17, 97, 89],⟨areaIndex (1,2,3),true,(151353/500000)⟩⟩, .regular ⟨.polynomial 2,[95, 5, 78],⟨areaIndex (1,4,5),true,(422403/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(422403/1000000)⟩, ⟨areaIndex (1,2,3),true,(151353/500000)⟩, ⟨areaIndex (0,4,9),true,(2186/3125)⟩,
   ⟨areaIndex (0,1,9),true,(26751/200000)⟩, ⟨areaIndex (0,1,3),true,(117921/500000)⟩, ⟨areaIndex (2,5,8),true,(47311/200000)⟩,
   ⟨areaIndex (1,5,8),true,(236403/1000000)⟩, ⟨areaIndex (0,7,8),true,(20581/125000)⟩, ⟨areaIndex (3,4,7),true,(124253/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(553473/1000000)⟩, ⟨areaIndex (1,5,7),true,(69439/200000)⟩, ⟨areaIndex (2,7,8),true,(49613/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[91, 89, 8],⟨areaIndex (2,3,4),true,(310253/1000000)⟩⟩, .regular ⟨.polynomial 41,[42, 6, 80],⟨areaIndex (2,4,5),true,(211599/500000)⟩⟩,
   .regular ⟨.polynomial 42,[91, 89, 19],⟨areaIndex (2,4,9),true,(154407/500000)⟩⟩, .regular ⟨.polynomial 43,[82, 16, 19],⟨areaIndex (4,5,7),true,(159371/500000)⟩⟩,
   .regular ⟨.polynomial 44,[83, 24, 43],⟨areaIndex (4,5,9),true,(7107/20000)⟩⟩, .regular ⟨.polynomial 45,[6, 3, 30, 4, 29],⟨areaIndex (1,2,4),true,(74433/250000)⟩⟩,
   .regular ⟨.polynomial 46,[7, 92, 106, 5, 30],⟨areaIndex (1,3,4),true,(377967/1000000)⟩⟩, .regular ⟨.polynomial 46,[37, 31, 8, 93, 107],⟨areaIndex (2,3,4),false,(551547/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[108, 16, 107, 94, 38],⟨areaIndex (3,5,7),true,(174343/1000000)⟩⟩, .regular ⟨.polynomial 48,[47, 6, 11, 3, 81],⟨areaIndex (1,4,9),true,(194911/500000)⟩⟩,
   .regular ⟨.polynomial 7,[117, 0, 12, 106, 84],⟨areaIndex (4,8,9),true,(28941/200000)⟩⟩, .regular ⟨.polynomial 49,[5, 95, 107, 10, 41],⟨areaIndex (2,4,8),true,(24337/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(24337/250000)⟩, ⟨areaIndex (4,8,9),true,(28941/200000)⟩, ⟨areaIndex (1,4,9),true,(194911/500000)⟩,
   ⟨areaIndex (3,5,7),true,(174343/1000000)⟩, ⟨areaIndex (2,3,4),false,(551547/1000000)⟩, ⟨areaIndex (1,3,4),true,(377967/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(74433/250000)⟩, ⟨areaIndex (4,5,9),true,(7107/20000)⟩, ⟨areaIndex (4,5,7),true,(159371/500000)⟩,
   ⟨areaIndex (2,4,9),true,(154407/500000)⟩, ⟨areaIndex (2,4,5),true,(211599/500000)⟩, ⟨areaIndex (2,3,4),true,(310253/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 50,[125, 94, 117, 104, 33],⟨areaIndex (0,3,5),true,(69591/500000)⟩⟩, .regular ⟨.polynomial 9,[113, 92, 13, 95, 74],⟨areaIndex (1,5,8),true,(242871/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[106, 93, 12, 96, 75],⟨areaIndex (2,5,8),true,(243059/1000000)⟩⟩, .regular ⟨.polynomial 11,[17, 91, 119, 4, 37],⟨areaIndex (4,7,9),true,(2487/20000)⟩⟩,
   .regular ⟨.polynomial 51,[98, 35, 1, 115, 28, 26, 40],⟨areaIndex (1,7,8),true,(99297/500000)⟩⟩, .regular ⟨.polynomial 12,[103, 36, 17, 108, 117, 106, 47],⟨areaIndex (2,5,7),true,(55187/250000)⟩⟩,
   .regular ⟨.polynomial 13,[56, 100, 114, 5, 125, 118, 79],⟨areaIndex (0,1,8),true,(137487/500000)⟩⟩, .regular ⟨.polynomial 14,[56, 101, 7, 6, 126, 111, 80],⟨areaIndex (0,2,8),true,(27793/100000)⟩⟩,
   .regular ⟨.polynomial 16,[58, 101, 22, 119, 23, 28, 83],⟨areaIndex (0,3,7),true,(135639/1000000)⟩⟩, .regular ⟨.polynomial 17,[22, 17, 121, 110, 46, 29, 45],⟨areaIndex (1,4,7),true,(32511/125000)⟩⟩,
   .regular ⟨.polynomial 18,[23, 101, 114, 118, 47, 106, 88],⟨areaIndex (2,4,8),true,(1403/12500)⟩⟩, .regular ⟨.polynomial 19,[10, 12, 105, 25, 128, 106, 49],⟨areaIndex (0,3,8),true,(119439/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(119439/1000000)⟩, ⟨areaIndex (2,4,8),true,(1403/12500)⟩, ⟨areaIndex (1,4,7),true,(32511/125000)⟩,
   ⟨areaIndex (0,3,7),true,(135639/1000000)⟩, ⟨areaIndex (0,2,8),true,(27793/100000)⟩, ⟨areaIndex (0,1,8),true,(137487/500000)⟩,
   ⟨areaIndex (2,5,7),true,(55187/250000)⟩, ⟨areaIndex (1,7,8),true,(99297/500000)⟩, ⟨areaIndex (4,7,9),true,(2487/20000)⟩,
   ⟨areaIndex (2,5,8),true,(243059/1000000)⟩, ⟨areaIndex (1,5,8),true,(242871/1000000)⟩, ⟨areaIndex (0,3,5),true,(69591/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 52,[25, 19, 124, 21, 49, 107, 48],⟨areaIndex (1,4,9),true,(278/625)⟩⟩, .regular ⟨.polynomial 53,[108, 11, 0, 107, 123, 104, 55],⟨areaIndex (5,8,9),true,(7739/50000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 133, 122],⟨areaIndex (0,1,4),true,(230487/500000)⟩⟩, .regular ⟨.polynomial 22,[7, 134, 4],⟨areaIndex (0,2,4),true,(48317/100000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 135, 112],⟨areaIndex (0,3,4),true,(305439/1000000)⟩⟩, .regular ⟨.polynomial 24,[125, 15, 108],⟨areaIndex (1,4,5),true,(428871/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 124, 14],⟨areaIndex (1,4,9),true,(238719/500000)⟩⟩, .regular ⟨.polynomial 26,[8, 16, 110],⟨areaIndex (2,4,5),true,(448299/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[121, 119, 16],⟨areaIndex (2,4,9),true,(6207/20000)⟩⟩, .regular ⟨.polynomial 28,[112, 22, 7],⟨areaIndex (4,5,9),true,(78497/200000)⟩⟩,
   .regular ⟨.polynomial 54,[38],⟨areaIndex (0,3,4),false,(382079/500000)⟩⟩, .regular ⟨.polynomial 29,[28],⟨areaIndex (0,1,4),false,(622033/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(622033/1000000)⟩, ⟨areaIndex (0,3,4),false,(382079/500000)⟩, ⟨areaIndex (4,5,9),true,(78497/200000)⟩,
   ⟨areaIndex (2,4,9),true,(6207/20000)⟩, ⟨areaIndex (2,4,5),true,(448299/1000000)⟩, ⟨areaIndex (1,4,9),true,(238719/500000)⟩,
   ⟨areaIndex (1,4,5),true,(428871/1000000)⟩, ⟨areaIndex (0,3,4),true,(305439/1000000)⟩, ⟨areaIndex (0,2,4),true,(48317/100000)⟩,
   ⟨areaIndex (0,1,4),true,(230487/500000)⟩, ⟨areaIndex (5,8,9),true,(7739/50000)⟩, ⟨areaIndex (1,4,9),true,(278/625)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 29,[9],⟨areaIndex (1,3,4),false,(269513/500000)⟩⟩, .regular ⟨.polynomial 30,[5],⟨areaIndex (2,4,9),false,(551701/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[5],⟨areaIndex (2,4,5),false,(13793/20000)⟩⟩, .regular ⟨.polynomial 31,[5],⟨areaIndex (2,5,9),false,(121503/200000)⟩⟩,
   .regular ⟨.polynomial 33,[41],⟨areaIndex (1,2,5),true,(151353/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[5, 137, 148, 22, 5],⟨areaIndex (0,1,8),false,(436033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[6, 138, 149, 23, 158, 114],⟨areaIndex (0,2,8),false,(593381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[7, 139, 150, 24, 46, 112],⟨areaIndex (0,8,9),false,(595961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[8, 140, 151, 25, 117, 107],⟨areaIndex (1,8,9),false,(73041/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[9, 141, 152, 26, 17, 39],⟨areaIndex (2,4,8),true,(7297/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[10, 142, 153, 27, 159, 5, 7],⟨areaIndex (2,5,8),false,(42427/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[11, 143, 154, 28, 18, 40],⟨areaIndex (3,4,8),true,(4087/40000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(4087/40000)⟩, ⟨areaIndex (2,5,8),false,(42427/100000)⟩, ⟨areaIndex (2,4,8),true,(7297/62500)⟩,
   ⟨areaIndex (1,8,9),false,(73041/100000)⟩, ⟨areaIndex (0,8,9),false,(595961/1000000)⟩, ⟨areaIndex (0,2,8),false,(593381/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(436033/1000000)⟩, ⟨areaIndex (1,2,5),true,(151353/500000)⟩, ⟨areaIndex (2,5,9),false,(121503/200000)⟩,
   ⟨areaIndex (2,4,5),false,(13793/20000)⟩, ⟨areaIndex (2,4,9),false,(551701/1000000)⟩, ⟨areaIndex (1,3,4),false,(269513/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[12, 144, 155, 29, 50, 17],⟨areaIndex (4,8,9),true,(87983/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[119, 130, 153, 28, 165, 50, 150],⟨areaIndex (1,2,7),true,(119727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[6, 126, 154, 57, 52, 1],⟨areaIndex (4,7,9),true,(6831/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[119, 142, 150, 1, 37, 36, 133],⟨areaIndex (5,7,8),true,(16969/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[117, 133, 146, 151, 25, 23, 54],⟨areaIndex (0,4,7),true,(383781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[118, 134, 147, 152, 149, 5, 4],⟨areaIndex (4,7,8),true,(106133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[118, 133, 40, 150, 55, 53, 146],⟨areaIndex (2,3,8),true,(339297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[119, 134, 41, 151, 5, 144, 37],⟨areaIndex (2,7,8),true,(110491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[11, 132, 150, 39, 49, 8, 139],⟨areaIndex (3,4,7),true,(130451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[49, 0, 146, 148, 16, 157, 27],⟨areaIndex (1,5,7),true,(75029/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[82, 49, 40, 149, 59, 17],⟨areaIndex (1,2,7),true,(32931/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[20, 138, 44, 13, 21, 19],⟨areaIndex (2,8,9),false,(505921/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(505921/1000000)⟩, ⟨areaIndex (1,2,7),true,(32931/250000)⟩, ⟨areaIndex (1,5,7),true,(75029/200000)⟩,
   ⟨areaIndex (3,4,7),true,(130451/1000000)⟩, ⟨areaIndex (2,7,8),true,(110491/1000000)⟩, ⟨areaIndex (2,3,8),true,(339297/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(106133/1000000)⟩, ⟨areaIndex (0,4,7),true,(383781/1000000)⟩, ⟨areaIndex (5,7,8),true,(16969/125000)⟩,
   ⟨areaIndex (4,7,9),true,(6831/50000)⟩, ⟨areaIndex (1,2,7),true,(119727/1000000)⟩, ⟨areaIndex (4,8,9),true,(87983/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 136, 147, 4, 59, 12, 143],⟨areaIndex (3,4,7),true,(67311/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[122, 140, 143, 13, 62, 55, 20],⟨areaIndex (1,2,8),true,(75049/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[123, 141, 144, 14, 162, 32],⟨areaIndex (1,5,8),true,(244399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[124, 142, 145, 15, 155, 31],⟨areaIndex (2,5,8),true,(124493/500000)⟩⟩,
   .support 36 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [37, 29] ⟨areaIndex (0,1,3),true,(270523/1000000)⟩, .support 55 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (20164/15625)⟩ [46, 21] ⟨areaIndex (0,1,9),true,(36997/250000)⟩,
   .regular ⟨.polynomial 38,[12, 142],⟨areaIndex (0,4,9),true,(705983/1000000)⟩⟩, .regular ⟨.polynomial 0,[47, 174, 21],⟨areaIndex (0,2,4),true,(243841/500000)⟩⟩,
   .regular ⟨.polynomial 56,[44, 175, 20],⟨areaIndex (0,3,4),true,(157307/500000)⟩⟩, .regular ⟨.polynomial 39,[10, 168, 160],⟨areaIndex (1,2,3),true,(79431/250000)⟩⟩,
   .regular ⟨.polynomial 2,[166, 7, 149],⟨areaIndex (1,4,5),true,(430399/1000000)⟩⟩, .regular ⟨.polynomial 57,[49, 165, 20],⟨areaIndex (1,4,9),true,(122427/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(122427/250000)⟩, ⟨areaIndex (1,4,5),true,(430399/1000000)⟩, ⟨areaIndex (1,2,3),true,(79431/250000)⟩,
   ⟨areaIndex (0,3,4),true,(157307/500000)⟩, ⟨areaIndex (0,2,4),true,(243841/500000)⟩, ⟨areaIndex (0,4,9),true,(705983/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(36997/250000)⟩, ⟨areaIndex (0,1,3),true,(270523/1000000)⟩, ⟨areaIndex (2,5,8),true,(124493/500000)⟩,
   ⟨areaIndex (1,5,8),true,(244399/1000000)⟩, ⟨areaIndex (1,2,8),true,(75049/250000)⟩, ⟨areaIndex (3,4,7),true,(67311/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 40,[163, 161, 11],⟨areaIndex (2,3,4),true,(160311/500000)⟩⟩, .regular ⟨.polynomial 41,[27, 9, 152],⟨areaIndex (2,4,5),true,(229369/500000)⟩⟩,
   .regular ⟨.polynomial 42,[163, 161, 23],⟨areaIndex (2,4,9),true,(16131/50000)⟩⟩, .regular ⟨.polynomial 58,[27, 157, 154],⟨areaIndex (3,4,5),true,(11527/40000)⟩⟩,
   .regular ⟨.polynomial 43,[155, 22, 24],⟨areaIndex (4,5,7),true,(66977/200000)⟩⟩, .regular ⟨.polynomial 44,[156, 28, 51],⟨areaIndex (4,5,9),true,(211873/500000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 4, 37, 5, 102],⟨areaIndex (1,2,4),true,(336763/1000000)⟩⟩, .regular ⟨.polynomial 59,[9, 61, 38, 170, 103],⟨areaIndex (1,2,7),true,(68161/500000)⟩⟩,
   .regular ⟨.polynomial 46,[10, 4, 180, 7, 104],⟨areaIndex (1,3,4),true,(396539/1000000)⟩⟩, .regular ⟨.polynomial 46,[44, 105, 11, 5, 8],⟨areaIndex (1,3,5),false,(926567/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[45, 106, 12, 6, 182],⟨areaIndex (2,3,4),false,(490107/1000000)⟩⟩, .regular ⟨.polynomial 47,[183, 22, 182, 7, 46],⟨areaIndex (3,5,7),true,(40221/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(40221/200000)⟩, ⟨areaIndex (2,3,4),false,(490107/1000000)⟩, ⟨areaIndex (1,3,5),false,(926567/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(396539/1000000)⟩, ⟨areaIndex (1,2,7),true,(68161/500000)⟩, ⟨areaIndex (1,2,4),true,(336763/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(211873/500000)⟩, ⟨areaIndex (4,5,7),true,(66977/200000)⟩, ⟨areaIndex (3,4,5),true,(11527/40000)⟩,
   ⟨areaIndex (2,4,9),true,(16131/50000)⟩, ⟨areaIndex (2,4,5),true,(229369/500000)⟩, ⟨areaIndex (2,3,4),true,(160311/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 60,[15, 180, 191, 3, 48],⟨areaIndex (3,4,8),true,(26581/250000)⟩⟩, .regular ⟨.polynomial 7,[192, 13, 18, 181, 49],⟨areaIndex (4,8,9),true,(178767/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[200, 178, 73, 45, 4],⟨areaIndex (0,2,5),true,(106309/1000000)⟩⟩, .regular ⟨.polynomial 50,[0, 169, 192, 179, 40],⟨areaIndex (0,3,5),true,(15617/100000)⟩⟩,
   .regular ⟨.polynomial 9,[188, 167, 17, 170, 149],⟨areaIndex (1,5,8),true,(244759/1000000)⟩⟩, .regular ⟨.polynomial 10,[181, 168, 15, 171, 150],⟨areaIndex (2,5,8),true,(251451/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[70, 186, 197, 28, 48],⟨areaIndex (2,4,8),true,(61653/500000)⟩⟩, .regular ⟨.polynomial 51,[173, 11, 1, 190, 36, 33, 115],⟨areaIndex (1,7,8),true,(113279/500000)⟩⟩,
   .regular ⟨.polynomial 63,[4, 1, 174, 24, 197, 19, 53],⟨areaIndex (0,3,8),true,(136923/1000000)⟩⟩, .regular ⟨.polynomial 64,[28, 182, 24, 13, 66, 184, 56],⟨areaIndex (0,2,7),true,(102887/500000)⟩⟩,
   .regular ⟨.polynomial 12,[18, 14, 23, 185, 194, 183, 57],⟨areaIndex (2,5,7),true,(251719/1000000)⟩⟩, .regular ⟨.polynomial 13,[68, 177, 191, 7, 202, 195, 156],⟨areaIndex (0,1,8),true,(36107/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(36107/125000)⟩, ⟨areaIndex (2,5,7),true,(251719/1000000)⟩, ⟨areaIndex (0,2,7),true,(102887/500000)⟩,
   ⟨areaIndex (0,3,8),true,(136923/1000000)⟩, ⟨areaIndex (1,7,8),true,(113279/500000)⟩, ⟨areaIndex (2,4,8),true,(61653/500000)⟩,
   ⟨areaIndex (2,5,8),true,(251451/1000000)⟩, ⟨areaIndex (1,5,8),true,(244759/1000000)⟩, ⟨areaIndex (0,3,5),true,(15617/100000)⟩,
   ⟨areaIndex (0,2,5),true,(106309/1000000)⟩, ⟨areaIndex (4,8,9),true,(178767/1000000)⟩, ⟨areaIndex (3,4,8),true,(26581/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 14,[28, 178, 5, 8, 203, 188, 157],⟨areaIndex (0,2,8),true,(307179/1000000)⟩⟩, .regular ⟨.polynomial 15,[44, 179, 43, 9, 204, 13, 158],⟨areaIndex (0,7,8),true,(5631/31250)⟩⟩,
   .regular ⟨.polynomial 17,[28, 21, 198, 187, 57, 37, 122],⟨areaIndex (1,4,7),true,(282279/1000000)⟩⟩, .regular ⟨.polynomial 18,[29, 178, 191, 195, 58, 14, 17],⟨areaIndex (2,4,8),true,(25493/200000)⟩⟩,
   .regular ⟨.polynomial 52,[30, 22, 200, 25, 59, 183, 124],⟨areaIndex (1,4,9),true,(248503/500000)⟩⟩, .regular ⟨.polynomial 65,[31, 180, 28, 12, 22, 183, 64],⟨areaIndex (2,5,8),true,(258507/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[185, 13, 1, 184, 200, 181, 65],⟨areaIndex (5,8,9),true,(44029/250000)⟩⟩, .regular ⟨.polynomial 66,[219, 179, 41, 207, 7, 190, 60],⟨areaIndex (1,7,9),true,(106897/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[77, 180, 200, 208, 211, 0, 62],⟨areaIndex (4,7,9),true,(70477/500000)⟩⟩, .regular ⟨.polynomial 21,[9, 212, 201],⟨areaIndex (0,1,4),true,(59357/125000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 213, 6],⟨areaIndex (0,2,4),true,(131911/250000)⟩⟩, .regular ⟨.polynomial 23,[14, 214, 22],⟨areaIndex (0,3,4),true,(336247/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(336247/1000000)⟩, ⟨areaIndex (0,2,4),true,(131911/250000)⟩, ⟨areaIndex (0,1,4),true,(59357/125000)⟩,
   ⟨areaIndex (4,7,9),true,(70477/500000)⟩, ⟨areaIndex (1,7,9),true,(106897/1000000)⟩, ⟨areaIndex (5,8,9),true,(44029/250000)⟩,
   ⟨areaIndex (2,5,8),true,(258507/1000000)⟩, ⟨areaIndex (1,4,9),true,(248503/500000)⟩, ⟨areaIndex (2,4,8),true,(25493/200000)⟩,
   ⟨areaIndex (1,4,7),true,(282279/1000000)⟩, ⟨areaIndex (0,7,8),true,(5631/31250)⟩, ⟨areaIndex (0,2,8),true,(307179/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 68,[28, 207, 199],⟨areaIndex (1,2,3),true,(161161/500000)⟩⟩, .regular ⟨.polynomial 69,[208, 5, 190],⟨areaIndex (1,3,9),true,(292897/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[206, 21, 189],⟨areaIndex (1,4,5),true,(430759/1000000)⟩⟩, .regular ⟨.polynomial 25,[12, 7, 6],⟨areaIndex (1,4,9),true,(53013/100000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 10, 191],⟨areaIndex (2,4,5),true,(119743/250000)⟩⟩, .regular ⟨.polynomial 27,[202, 200, 8],⟨areaIndex (2,4,9),true,(163477/500000)⟩⟩,
   .regular ⟨.polynomial 70,[29, 196, 193],⟨areaIndex (3,4,5),true,(73081/250000)⟩⟩, .regular ⟨.polynomial 28,[194, 29, 12],⟨areaIndex (4,5,9),true,(447883/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[51],⟨areaIndex (0,3,4),false,(729477/1000000)⟩⟩, .regular ⟨.polynomial 29,[36],⟨areaIndex (0,1,4),false,(603461/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[12],⟨areaIndex (1,3,4),false,(65643/125000)⟩⟩, .regular ⟨.polynomial 30,[6],⟨areaIndex (2,4,9),false,(130257/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(130257/250000)⟩, ⟨areaIndex (1,3,4),false,(65643/125000)⟩, ⟨areaIndex (0,1,4),false,(603461/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(729477/1000000)⟩, ⟨areaIndex (4,5,9),true,(447883/1000000)⟩, ⟨areaIndex (3,4,5),true,(73081/250000)⟩,
   ⟨areaIndex (2,4,9),true,(163477/500000)⟩, ⟨areaIndex (2,4,5),true,(119743/250000)⟩, ⟨areaIndex (1,4,9),true,(53013/100000)⟩,
   ⟨areaIndex (1,4,5),true,(430759/1000000)⟩, ⟨areaIndex (1,3,9),true,(292897/1000000)⟩, ⟨areaIndex (1,2,3),true,(161161/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 30,[6],⟨areaIndex (2,4,5),false,(336523/500000)⟩⟩, .regular ⟨.polynomial 31,[5],⟨areaIndex (2,5,9),false,(552117/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[13],⟨areaIndex (1,2,5),true,(161161/500000)⟩⟩, .regular ⟨.polynomial 34,[8],⟨areaIndex (2,3,5),false,(176919/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[6, 220, 231, 28, 6],⟨areaIndex (0,1,8),false,(417461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[7, 221, 232, 29, 241, 197],⟨areaIndex (0,2,8),false,(29249/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[8, 222, 233, 30, 60, 195],⟨areaIndex (0,8,9),false,(292533/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[9, 223, 234, 31, 200, 190],⟨areaIndex (1,8,9),false,(90689/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[10, 224, 235, 32, 21, 49],⟨areaIndex (2,4,8),true,(66607/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[11, 225, 236, 33, 42, 6, 8],⟨areaIndex (2,5,8),false,(199771/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[12, 226, 237, 34, 36, 50, 219],⟨areaIndex (2,7,8),true,(1829/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[13, 227, 238, 35, 23, 50],⟨areaIndex (3,4,8),true,(11293/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(11293/100000)⟩, ⟨areaIndex (2,7,8),true,(1829/15625)⟩, ⟨areaIndex (2,5,8),false,(199771/500000)⟩,
   ⟨areaIndex (2,4,8),true,(66607/500000)⟩, ⟨areaIndex (1,8,9),false,(90689/125000)⟩, ⟨areaIndex (0,8,9),false,(292533/500000)⟩,
   ⟨areaIndex (0,2,8),false,(29249/50000)⟩, ⟨areaIndex (0,1,8),false,(417461/1000000)⟩, ⟨areaIndex (2,3,5),false,(176919/250000)⟩,
   ⟨areaIndex (1,2,5),true,(161161/500000)⟩, ⟨areaIndex (2,5,9),false,(552117/1000000)⟩, ⟨areaIndex (2,4,5),false,(336523/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[14, 228, 239, 36, 65, 20],⟨areaIndex (4,8,9),true,(95249/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[6, 209, 237, 35, 66, 0],⟨areaIndex (4,7,9),true,(142501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[199, 215, 30, 233, 28, 26, 67],⟨areaIndex (0,4,7),true,(204353/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[200, 216, 31, 234, 231, 3, 2],⟨areaIndex (4,7,8),true,(55081/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[200, 215, 47, 232, 27, 63, 228],⟨areaIndex (2,3,8),true,(70629/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[9, 213, 33, 45, 56, 5, 220],⟨areaIndex (3,4,7),true,(26969/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[55, 0, 227, 229, 15, 238, 27],⟨areaIndex (1,5,7),true,(79351/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[15, 55, 44, 230, 30, 16],⟨areaIndex (1,2,7),true,(157007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[16, 56, 45, 231, 16],⟨areaIndex (3,5,7),false,(362957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[20, 220, 39, 12, 21, 19],⟨areaIndex (2,8,9),false,(231943/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 218, 229, 11, 69, 10, 225],⟨areaIndex (3,4,7),true,(142629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[204, 222, 225, 11, 34, 64, 20],⟨areaIndex (1,2,8),true,(325731/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(325731/1000000)⟩, ⟨areaIndex (3,4,7),true,(142629/1000000)⟩, ⟨areaIndex (2,8,9),false,(231943/500000)⟩,
   ⟨areaIndex (3,5,7),false,(362957/1000000)⟩, ⟨areaIndex (1,2,7),true,(157007/1000000)⟩, ⟨areaIndex (1,5,7),true,(79351/200000)⟩,
   ⟨areaIndex (3,4,7),true,(26969/200000)⟩, ⟨areaIndex (2,3,8),true,(70629/200000)⟩, ⟨areaIndex (4,7,8),true,(55081/500000)⟩,
   ⟨areaIndex (0,4,7),true,(204353/500000)⟩, ⟨areaIndex (4,7,9),true,(142501/1000000)⟩, ⟨areaIndex (4,8,9),true,(95249/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[205, 223, 226, 12, 244, 33],⟨areaIndex (1,5,8),true,(61211/250000)⟩⟩, .support 36 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [39, 28] ⟨areaIndex (0,1,3),true,(143787/500000)⟩,
   .support 55 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (20164/15625)⟩ [50, 19] ⟨areaIndex (0,1,9),true,(78949/500000)⟩, .regular ⟨.polynomial 38,[11, 223],⟨areaIndex (0,4,9),true,(177503/250000)⟩⟩,
   .regular ⟨.polynomial 56,[55, 255, 16],⟨areaIndex (0,3,4),true,(342853/1000000)⟩⟩, .regular ⟨.polynomial 39,[9, 248, 240],⟨areaIndex (1,2,3),true,(343007/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[246, 5, 229],⟨areaIndex (1,4,5),true,(107711/250000)⟩⟩, .regular ⟨.polynomial 57,[52, 47, 17],⟨areaIndex (1,4,9),true,(531677/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[243, 241, 9],⟨areaIndex (2,3,4),true,(328629/1000000)⟩⟩, .regular ⟨.polynomial 41,[24, 51, 232],⟨areaIndex (2,4,5),true,(484721/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[243, 241, 20],⟨areaIndex (2,4,9),true,(328501/1000000)⟩⟩, .regular ⟨.polynomial 58,[23, 237, 234],⟨areaIndex (3,4,5),true,(29893/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(29893/100000)⟩, ⟨areaIndex (2,4,9),true,(328501/1000000)⟩, ⟨areaIndex (2,4,5),true,(484721/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(328629/1000000)⟩, ⟨areaIndex (1,4,9),true,(531677/1000000)⟩, ⟨areaIndex (1,4,5),true,(107711/250000)⟩,
   ⟨areaIndex (1,2,3),true,(343007/1000000)⟩, ⟨areaIndex (0,3,4),true,(342853/1000000)⟩, ⟨areaIndex (0,4,9),true,(177503/250000)⟩,
   ⟨areaIndex (0,1,9),true,(78949/500000)⟩, ⟨areaIndex (0,1,3),true,(143787/500000)⟩, ⟨areaIndex (1,5,8),true,(61211/250000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 44,[235, 23, 53],⟨areaIndex (4,5,9),true,(229807/500000)⟩⟩, .regular ⟨.polynomial 45,[7, 3, 34, 4, 33],⟨areaIndex (1,2,4),true,(384621/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 2, 258, 5, 34],⟨areaIndex (1,3,4),true,(426371/1000000)⟩⟩, .regular ⟨.polynomial 46,[40, 35, 259, 6, 3],⟨areaIndex (1,2,3),false,(576837/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[41, 36, 10, 4, 7],⟨areaIndex (1,3,5),false,(818847/1000000)⟩⟩, .regular ⟨.polynomial 46,[42, 37, 11, 5, 261],⟨areaIndex (2,3,4),false,(88789/200000)⟩⟩,
   .regular ⟨.polynomial 47,[262, 19, 261, 6, 43],⟨areaIndex (3,5,7),true,(6799/31250)⟩⟩, .regular ⟨.polynomial 71,[57, 10, 14, 5, 44],⟨areaIndex (0,2,4),true,(137067/250000)⟩⟩,
   .regular ⟨.polynomial 60,[15, 260, 271, 5, 46],⟨areaIndex (3,4,8),true,(23709/200000)⟩⟩, .regular ⟨.polynomial 7,[272, 13, 17, 261, 47],⟨areaIndex (4,8,9),true,(191357/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[8, 10, 15, 13, 47],⟨areaIndex (2,4,5),true,(122139/250000)⟩⟩, .regular ⟨.polynomial 72,[48, 46, 16, 14, 11],⟨areaIndex (1,2,4),false,(354361/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(354361/500000)⟩, ⟨areaIndex (2,4,5),true,(122139/250000)⟩, ⟨areaIndex (4,8,9),true,(191357/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(23709/200000)⟩, ⟨areaIndex (0,2,4),true,(137067/250000)⟩, ⟨areaIndex (3,5,7),true,(6799/31250)⟩,
   ⟨areaIndex (2,3,4),false,(88789/200000)⟩, ⟨areaIndex (1,3,5),false,(818847/1000000)⟩, ⟨areaIndex (1,2,3),false,(576837/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(426371/1000000)⟩, ⟨areaIndex (1,2,4),true,(384621/1000000)⟩, ⟨areaIndex (4,5,9),true,(229807/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 72,[49, 47, 10, 12, 15],⟨areaIndex (1,4,5),false,(90707/125000)⟩⟩, .regular ⟨.polynomial 49,[11, 4, 265, 16, 50],⟨areaIndex (2,4,8),true,(145021/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[284, 262, 82, 47, 9],⟨areaIndex (0,2,5),true,(32579/250000)⟩⟩, .regular ⟨.polynomial 50,[0, 253, 276, 263, 41],⟨areaIndex (0,3,5),true,(5357/31250)⟩⟩,
   .regular ⟨.polynomial 9,[272, 251, 21, 254, 233],⟨areaIndex (1,5,8),true,(48973/200000)⟩⟩, .regular ⟨.polynomial 73,[272, 78, 34, 264, 32],⟨areaIndex (1,2,7),true,(166157/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[77, 256, 279, 37, 44],⟨areaIndex (0,3,8),true,(153701/1000000)⟩⟩, .regular ⟨.polynomial 75,[267, 282, 257, 11, 38, 284, 45],⟨areaIndex (0,3,4),true,(350909/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[26, 283, 23, 80, 18, 1, 57],⟨areaIndex (0,2,8),true,(354079/1000000)⟩⟩, .regular ⟨.polynomial 77,[24, 38, 21, 3, 10, 276, 53],⟨areaIndex (1,4,7),true,(159317/500000)⟩⟩,
   .regular ⟨.polynomial 63,[6, 8, 260, 14, 283, 25, 57],⟨areaIndex (0,3,8),true,(19763/125000)⟩⟩, .regular ⟨.polynomial 64,[33, 268, 3, 5, 73, 270, 60],⟨areaIndex (0,2,7),true,(4921/20000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(4921/20000)⟩, ⟨areaIndex (0,3,8),true,(19763/125000)⟩, ⟨areaIndex (1,4,7),true,(159317/500000)⟩,
   ⟨areaIndex (0,2,8),true,(354079/1000000)⟩, ⟨areaIndex (0,3,4),true,(350909/1000000)⟩, ⟨areaIndex (0,3,8),true,(153701/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(166157/1000000)⟩, ⟨areaIndex (1,5,8),true,(48973/200000)⟩, ⟨areaIndex (0,3,5),true,(5357/31250)⟩,
   ⟨areaIndex (0,2,5),true,(32579/250000)⟩, ⟨areaIndex (2,4,8),true,(145021/1000000)⟩, ⟨areaIndex (1,4,5),false,(90707/125000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 12,[24, 6, 29, 271, 280, 269, 61],⟨areaIndex (2,5,7),true,(278227/1000000)⟩⟩, .regular ⟨.polynomial 13,[75, 263, 277, 9, 288, 281, 242],⟨areaIndex (0,1,8),true,(59147/200000)⟩⟩,
   .regular ⟨.polynomial 15,[47, 264, 46, 10, 289, 19, 243],⟨areaIndex (0,7,8),true,(19583/100000)⟩⟩, .regular ⟨.polynomial 78,[299, 40, 19, 282, 77, 274, 15],⟨areaIndex (0,3,7),true,(38243/250000)⟩⟩,
   .regular ⟨.polynomial 18,[34, 263, 276, 280, 61, 19, 23],⟨areaIndex (2,4,8),true,(77231/500000)⟩⟩, .regular ⟨.polynomial 52,[35, 28, 285, 30, 62, 268, 61],⟨areaIndex (1,4,9),true,(546503/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[36, 265, 33, 13, 28, 268, 67],⟨areaIndex (2,5,8),true,(70523/250000)⟩⟩, .regular ⟨.polynomial 53,[270, 14, 1, 269, 77, 266, 68],⟨areaIndex (5,8,9),true,(192017/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[304, 264, 44, 292, 6, 275, 62],⟨areaIndex (1,7,9),true,(22717/200000)⟩⟩, .regular ⟨.polynomial 67,[83, 265, 285, 293, 296, 0, 64],⟨areaIndex (4,7,9),true,(2372/15625)⟩⟩,
   .regular ⟨.polynomial 21,[8, 297, 286],⟨areaIndex (0,1,4),true,(96347/200000)⟩⟩, .regular ⟨.polynomial 79,[11, 7, 282],⟨areaIndex (0,2,3),true,(246011/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(246011/500000)⟩, ⟨areaIndex (0,1,4),true,(96347/200000)⟩, ⟨areaIndex (4,7,9),true,(2372/15625)⟩,
   ⟨areaIndex (1,7,9),true,(22717/200000)⟩, ⟨areaIndex (5,8,9),true,(192017/1000000)⟩, ⟨areaIndex (2,5,8),true,(70523/250000)⟩,
   ⟨areaIndex (1,4,9),true,(546503/1000000)⟩, ⟨areaIndex (2,4,8),true,(77231/500000)⟩, ⟨areaIndex (0,3,7),true,(38243/250000)⟩,
   ⟨areaIndex (0,7,8),true,(19583/100000)⟩, ⟨areaIndex (0,1,8),true,(59147/200000)⟩, ⟨areaIndex (2,5,7),true,(278227/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 22,[15, 299, 7],⟨areaIndex (0,2,4),true,(601541/1000000)⟩⟩, .regular ⟨.polynomial 23,[14, 300, 28],⟨areaIndex (0,3,4),true,(369649/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[20, 293, 285],⟨areaIndex (1,2,3),true,(352157/1000000)⟩⟩, .regular ⟨.polynomial 69,[294, 6, 276],⟨areaIndex (1,3,9),true,(59917/200000)⟩⟩,
   .regular ⟨.polynomial 24,[292, 23, 275],⟨areaIndex (1,4,5),true,(86173/200000)⟩⟩, .regular ⟨.polynomial 25,[19, 8, 7],⟨areaIndex (1,4,9),true,(584027/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 11, 277],⟨areaIndex (2,4,5),true,(264777/500000)⟩⟩, .regular ⟨.polynomial 27,[288, 286, 9],⟨areaIndex (2,4,9),true,(21113/62500)⟩⟩,
   .regular ⟨.polynomial 70,[35, 282, 279],⟨areaIndex (3,4,5),true,(60909/200000)⟩⟩, .regular ⟨.polynomial 28,[280, 35, 13],⟨areaIndex (4,5,9),true,(238187/500000)⟩⟩,
   .regular ⟨.polynomial 29,[43],⟨areaIndex (0,1,4),false,(573629/1000000)⟩⟩, .regular ⟨.polynomial 29,[12],⟨areaIndex (1,3,4),false,(103653/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(103653/200000)⟩, ⟨areaIndex (0,1,4),false,(573629/1000000)⟩, ⟨areaIndex (4,5,9),true,(238187/500000)⟩,
   ⟨areaIndex (3,4,5),true,(60909/200000)⟩, ⟨areaIndex (2,4,9),true,(21113/62500)⟩, ⟨areaIndex (2,4,5),true,(264777/500000)⟩,
   ⟨areaIndex (1,4,9),true,(584027/1000000)⟩, ⟨areaIndex (1,4,5),true,(86173/200000)⟩, ⟨areaIndex (1,3,9),true,(59917/200000)⟩,
   ⟨areaIndex (1,2,3),true,(352157/1000000)⟩, ⟨areaIndex (0,3,4),true,(369649/1000000)⟩, ⟨areaIndex (0,2,4),true,(601541/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 30,[5],⟨areaIndex (2,4,9),false,(235223/500000)⟩⟩, .regular ⟨.polynomial 30,[5],⟨areaIndex (2,4,5),false,(41387/62500)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (2,5,9),false,(261813/500000)⟩⟩, .regular ⟨.polynomial 33,[12],⟨areaIndex (1,2,5),true,(352157/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[7],⟨areaIndex (2,3,5),false,(139091/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[6, 305, 316, 27, 6],⟨areaIndex (0,1,8),false,(387629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[7, 306, 317, 28, 326, 282],⟨areaIndex (0,2,8),false,(142587/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[8, 307, 318, 29, 64, 280],⟨areaIndex (0,8,9),false,(142047/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[9, 308, 319, 30, 19, 54],⟨areaIndex (2,4,8),true,(79941/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[10, 309, 320, 31, 42, 5, 7],⟨areaIndex (2,5,8),false,(73851/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[11, 310, 321, 32, 34, 40, 303],⟨areaIndex (2,7,8),true,(129673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[12, 311, 322, 33, 21, 56],⟨areaIndex (3,4,8),true,(25811/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(25811/200000)⟩, ⟨areaIndex (2,7,8),true,(129673/1000000)⟩, ⟨areaIndex (2,5,8),false,(73851/200000)⟩,
   ⟨areaIndex (2,4,8),true,(79941/500000)⟩, ⟨areaIndex (0,8,9),false,(142047/250000)⟩, ⟨areaIndex (0,2,8),false,(142587/250000)⟩,
   ⟨areaIndex (0,1,8),false,(387629/1000000)⟩, ⟨areaIndex (2,3,5),false,(139091/200000)⟩, ⟨areaIndex (1,2,5),true,(352157/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(261813/500000)⟩, ⟨areaIndex (2,4,5),false,(41387/62500)⟩, ⟨areaIndex (2,4,9),false,(235223/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,4,7, true⟩,[13, 312, 323, 34, 81, 38],⟨areaIndex (4,7,8),true,(737/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[14, 313, 324, 35, 69, 19],⟨areaIndex (4,8,9),true,(52449/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[6, 294, 322, 35, 24, 2, 301],⟨areaIndex (3,4,7),true,(72091/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[59, 310, 318, 45, 37, 42, 40],⟨areaIndex (0,7,8),true,(211889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[51, 299, 47, 316, 25, 67, 312],⟨areaIndex (2,3,8),true,(367211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[59, 2, 310, 312, 13, 321, 24],⟨areaIndex (1,5,7),true,(105463/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[13, 59, 41, 313, 27, 14],⟨areaIndex (1,2,7),true,(187977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[14, 60, 42, 314, 14],⟨areaIndex (3,5,7),false,(81057/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[18, 303, 37, 11, 19, 17],⟨areaIndex (2,8,9),false,(427433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 301, 312, 10, 72, 9, 308],⟨areaIndex (3,4,7),true,(9507/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[287, 305, 308, 10, 31, 68, 18],⟨areaIndex (1,2,8),true,(179911/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[288, 306, 309, 11, 327, 30],⟨areaIndex (1,5,8),true,(24487/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(24487/100000)⟩, ⟨areaIndex (1,2,8),true,(179911/500000)⟩, ⟨areaIndex (3,4,7),true,(9507/62500)⟩,
   ⟨areaIndex (2,8,9),false,(427433/1000000)⟩, ⟨areaIndex (3,5,7),false,(81057/250000)⟩, ⟨areaIndex (1,2,7),true,(187977/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(105463/250000)⟩, ⟨areaIndex (2,3,8),true,(367211/1000000)⟩, ⟨areaIndex (0,7,8),true,(211889/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(72091/500000)⟩, ⟨areaIndex (4,8,9),true,(52449/250000)⟩, ⟨areaIndex (4,7,8),true,(737/6250)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 38,[11, 304],⟨areaIndex (0,4,9),true,(71777/100000)⟩⟩, .regular ⟨.polynomial 56,[50, 336, 13],⟨areaIndex (0,3,4),true,(380159/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[10, 334, 306],⟨areaIndex (0,8,9),true,(397889/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 330, 322],⟨areaIndex (1,2,3),true,(373977/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[328, 4, 311],⟨areaIndex (1,4,5),true,(43087/100000)⟩⟩, .regular ⟨.polynomial 40,[324, 322, 7],⟨areaIndex (2,3,4),true,(5283/15625)⟩⟩,
   .regular ⟨.polynomial 41,[21, 47, 313],⟨areaIndex (2,4,5),true,(267487/500000)⟩⟩, .regular ⟨.polynomial 58,[19, 317, 314],⟨areaIndex (3,4,5),true,(63011/200000)⟩⟩,
   .regular ⟨.polynomial 44,[315, 18, 48],⟨areaIndex (4,5,9),true,(494813/1000000)⟩⟩, .regular ⟨.polynomial 81,[353, 7, 46, 45, 309],⟨areaIndex (0,1,3),true,(314403/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 3, 30, 4, 29],⟨areaIndex (1,2,4),true,(57361/125000)⟩⟩, .regular ⟨.polynomial 46,[7, 3, 339, 5, 30],⟨areaIndex (1,3,4),true,(29007/62500)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(29007/62500)⟩, ⟨areaIndex (1,2,4),true,(57361/125000)⟩, ⟨areaIndex (0,1,3),true,(314403/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(494813/1000000)⟩, ⟨areaIndex (3,4,5),true,(63011/200000)⟩, ⟨areaIndex (2,4,5),true,(267487/500000)⟩,
   ⟨areaIndex (2,3,4),true,(5283/15625)⟩, ⟨areaIndex (1,4,5),true,(43087/100000)⟩, ⟨areaIndex (1,2,3),true,(373977/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(397889/1000000)⟩, ⟨areaIndex (0,3,4),true,(380159/1000000)⟩, ⟨areaIndex (0,4,9),true,(71777/100000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 46,[8, 4, 340, 6, 36],⟨areaIndex (2,3,5),true,(155697/250000)⟩⟩, .regular ⟨.polynomial 46,[37, 32, 9, 5, 7],⟨areaIndex (1,3,5),false,(358767/500000)⟩⟩,
   .regular ⟨.polynomial 46,[38, 33, 10, 6, 342],⟨areaIndex (2,3,4),false,(400243/1000000)⟩⟩, .regular ⟨.polynomial 47,[343, 17, 342, 7, 39],⟨areaIndex (3,5,7),true,(234441/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[40, 20, 343, 8, 344],⟨areaIndex (3,4,7),false,(228881/1000000)⟩⟩, .regular ⟨.polynomial 82,[345, 328, 49, 9, 41],⟨areaIndex (3,5,9),true,(290889/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[12, 2, 337, 10, 37],⟨areaIndex (3,4,7),true,(156109/1000000)⟩⟩, .regular ⟨.polynomial 60,[17, 343, 354, 7, 44],⟨areaIndex (3,4,8),true,(68439/500000)⟩⟩,
   .regular ⟨.polynomial 7,[355, 50, 19, 344, 45],⟨areaIndex (4,8,9),true,(105527/500000)⟩⟩, .regular ⟨.polynomial 72,[10, 13, 16, 15, 45],⟨areaIndex (2,4,5),true,(112011/200000)⟩⟩,
   .regular ⟨.polynomial 72,[46, 44, 17, 16, 14],⟨areaIndex (1,2,4),false,(626903/1000000)⟩⟩, .regular ⟨.polynomial 49,[12, 3, 347, 17, 47],⟨areaIndex (2,4,8),true,(45467/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(45467/250000)⟩, ⟨areaIndex (1,2,4),false,(626903/1000000)⟩, ⟨areaIndex (2,4,5),true,(112011/200000)⟩,
   ⟨areaIndex (4,8,9),true,(105527/500000)⟩, ⟨areaIndex (3,4,8),true,(68439/500000)⟩, ⟨areaIndex (3,4,7),true,(156109/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(290889/1000000)⟩, ⟨areaIndex (3,4,7),false,(228881/1000000)⟩, ⟨areaIndex (3,5,7),true,(234441/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(400243/1000000)⟩, ⟨areaIndex (1,3,5),false,(358767/500000)⟩, ⟨areaIndex (2,3,5),true,(155697/250000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 61,[366, 11, 80, 44, 10],⟨areaIndex (0,2,5),true,(41213/250000)⟩⟩, .regular ⟨.polynomial 50,[0, 335, 358, 12, 39],⟨areaIndex (0,3,5),true,(198373/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[354, 333, 21, 336, 315],⟨areaIndex (1,5,8),true,(244871/1000000)⟩⟩, .regular ⟨.polynomial 73,[354, 74, 33, 346, 31],⟨areaIndex (1,2,7),true,(200807/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[347, 66, 345, 337, 11],⟨areaIndex (2,7,9),true,(99471/1000000)⟩⟩, .regular ⟨.polynomial 74,[80, 339, 362, 36, 43],⟨areaIndex (0,3,8),true,(90831/500000)⟩⟩,
   .regular ⟨.polynomial 85,[37, 337, 6, 340, 44],⟨areaIndex (3,4,8),true,(13829/100000)⟩⟩, .regular ⟨.polynomial 86,[27, 368, 18, 68, 51, 29, 17],⟨areaIndex (0,2,4),true,(653173/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[19, 367, 342, 0, 39, 369, 46],⟨areaIndex (0,3,4),true,(206923/500000)⟩⟩, .regular ⟨.polynomial 76,[29, 368, 27, 79, 22, 3, 57],⟨areaIndex (0,2,8),true,(105223/250000)⟩⟩,
   .regular ⟨.polynomial 63,[8, 10, 344, 2, 367, 28, 56],⟨areaIndex (0,3,8),true,(1937/10000)⟩⟩, .regular ⟨.polynomial 87,[339, 3, 32, 352, 367, 11, 58],⟨areaIndex (0,7,8),true,(243731/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(243731/1000000)⟩, ⟨areaIndex (0,3,8),true,(1937/10000)⟩, ⟨areaIndex (0,2,8),true,(105223/250000)⟩,
   ⟨areaIndex (0,3,4),true,(206923/500000)⟩, ⟨areaIndex (0,2,4),true,(653173/1000000)⟩, ⟨areaIndex (3,4,8),true,(13829/100000)⟩,
   ⟨areaIndex (0,3,8),true,(90831/500000)⟩, ⟨areaIndex (2,7,9),true,(99471/1000000)⟩, ⟨areaIndex (1,2,7),true,(200807/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(244871/1000000)⟩, ⟨areaIndex (0,3,5),true,(198373/1000000)⟩, ⟨areaIndex (0,2,5),true,(41213/250000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 64,[26, 353, 3, 8, 73, 355, 60],⟨areaIndex (0,2,7),true,(303211/1000000)⟩⟩, .regular ⟨.polynomial 12,[29, 9, 32, 356, 365, 354, 61],⟨areaIndex (2,5,7),true,(154079/500000)⟩⟩,
   .regular ⟨.polynomial 13,[75, 348, 362, 12, 373, 366, 327],⟨areaIndex (0,1,8),true,(303723/1000000)⟩⟩, .regular ⟨.polynomial 88,[17, 366, 34, 358, 59, 20, 16],⟨areaIndex (3,5,7),true,(117347/500000)⟩⟩,
   .regular ⟨.polynomial 18,[36, 347, 27, 364, 60, 9, 26],⟨areaIndex (2,4,8),true,(98531/500000)⟩⟩, .regular ⟨.polynomial 52,[37, 32, 369, 69, 61, 352, 60],⟨areaIndex (1,4,9),true,(151901/250000)⟩⟩,
   .regular ⟨.polynomial 65,[38, 349, 36, 15, 31, 352, 66],⟨areaIndex (2,5,8),true,(61841/200000)⟩⟩, .regular ⟨.polynomial 53,[354, 16, 1, 353, 75, 350, 67],⟨areaIndex (5,8,9),true,(206731/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[388, 348, 45, 376, 5, 15, 61],⟨areaIndex (1,7,9),true,(63403/500000)⟩⟩, .regular ⟨.polynomial 67,[82, 349, 369, 377, 380, 0, 63],⟨areaIndex (4,7,9),true,(168313/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 381, 370],⟨areaIndex (0,1,4),true,(489723/1000000)⟩⟩, .regular ⟨.polynomial 89,[0, 344, 5],⟨areaIndex (0,1,9),true,(218617/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(218617/1000000)⟩, ⟨areaIndex (0,1,4),true,(489723/1000000)⟩, ⟨areaIndex (4,7,9),true,(168313/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(63403/500000)⟩, ⟨areaIndex (5,8,9),true,(206731/1000000)⟩, ⟨areaIndex (2,5,8),true,(61841/200000)⟩,
   ⟨areaIndex (1,4,9),true,(151901/250000)⟩, ⟨areaIndex (2,4,8),true,(98531/500000)⟩, ⟨areaIndex (3,5,7),true,(117347/500000)⟩,
   ⟨areaIndex (0,1,8),true,(303723/1000000)⟩, ⟨areaIndex (2,5,7),true,(154079/500000)⟩, ⟨areaIndex (0,2,7),true,(303211/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 22,[14, 383, 7],⟨areaIndex (0,2,4),true,(355477/500000)⟩⟩, .regular ⟨.polynomial 23,[14, 384, 18],⟨areaIndex (0,3,4),true,(42499/100000)⟩⟩,
   .regular ⟨.polynomial 68,[22, 377, 369],⟨areaIndex (1,2,3),true,(386807/1000000)⟩⟩, .regular ⟨.polynomial 90,[370, 13, 11],⟨areaIndex (2,3,5),true,(158963/250000)⟩⟩,
   .regular ⟨.polynomial 26,[11, 9, 359],⟨areaIndex (2,4,5),true,(599267/1000000)⟩⟩, .regular ⟨.polynomial 27,[370, 24, 7],⟨areaIndex (2,4,9),true,(22549/62500)⟩⟩,
   .regular ⟨.polynomial 70,[23, 364, 361],⟨areaIndex (3,4,5),true,(32429/100000)⟩⟩, .regular ⟨.polynomial 28,[362, 34, 11],⟨areaIndex (4,5,9),true,(102157/200000)⟩⟩,
   .support 91 ⟨areaIndex (2,4,9), areaIndex (2,3,4), areaIndex (2,3,9), (2697/5000)⟩ [2, 41] ⟨areaIndex (2,3,9),true,(23269/250000)⟩, .regular ⟨.polynomial 29,[45],⟨areaIndex (0,1,4),false,(33493/62500)⟩⟩,
   .regular ⟨.polynomial 29,[11],⟨areaIndex (1,3,4),false,(510277/1000000)⟩⟩, .regular ⟨.polynomial 30,[6],⟨areaIndex (2,4,9),false,(400733/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(400733/1000000)⟩, ⟨areaIndex (1,3,4),false,(510277/1000000)⟩, ⟨areaIndex (0,1,4),false,(33493/62500)⟩,
   ⟨areaIndex (2,3,9),true,(23269/250000)⟩, ⟨areaIndex (4,5,9),true,(102157/200000)⟩, ⟨areaIndex (3,4,5),true,(32429/100000)⟩,
   ⟨areaIndex (2,4,9),true,(22549/62500)⟩, ⟨areaIndex (2,4,5),true,(599267/1000000)⟩, ⟨areaIndex (2,3,5),true,(158963/250000)⟩,
   ⟨areaIndex (1,2,3),true,(386807/1000000)⟩, ⟨areaIndex (0,3,4),true,(42499/100000)⟩, ⟨areaIndex (0,2,4),true,(355477/500000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 30,[6],⟨areaIndex (2,4,5),false,(39951/62500)⟩⟩, .regular ⟨.polynomial 31,[5],⟨areaIndex (2,5,9),false,(97843/200000)⟩⟩,
   .regular ⟨.polynomial 33,[11],⟨areaIndex (1,2,5),true,(386807/1000000)⟩⟩, .regular ⟨.polynomial 34,[8],⟨areaIndex (2,3,5),false,(67571/100000)⟩⟩,
   .regular ⟨.polynomial 34,[12],⟨areaIndex (3,4,5),false,(91037/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[7, 389, 400, 26, 17, 362],⟨areaIndex (0,8,9),false,(267891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[8, 390, 401, 27, 17, 55],⟨areaIndex (2,4,8),true,(101509/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[9, 391, 402, 28, 42, 4, 6],⟨areaIndex (2,5,8),false,(20101/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[10, 392, 403, 29, 31, 40, 385],⟨areaIndex (2,7,8),true,(14819/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[11, 393, 404, 30, 19, 57],⟨areaIndex (3,4,8),true,(77149/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,5, false⟩,[12, 394, 405, 31, 44, 398, 5],⟨areaIndex (3,5,8),false,(49069/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[5, 375, 403, 35, 21, 1, 382],⟨areaIndex (3,4,7),true,(80633/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(80633/500000)⟩, ⟨areaIndex (3,5,8),false,(49069/500000)⟩, ⟨areaIndex (3,4,8),true,(77149/500000)⟩,
   ⟨areaIndex (2,7,8),true,(14819/100000)⟩, ⟨areaIndex (2,5,8),false,(20101/62500)⟩, ⟨areaIndex (2,4,8),true,(101509/500000)⟩,
   ⟨areaIndex (0,8,9),false,(267891/500000)⟩, ⟨areaIndex (3,4,5),false,(91037/250000)⟩, ⟨areaIndex (2,3,5),false,(67571/100000)⟩,
   ⟨areaIndex (1,2,5),true,(386807/1000000)⟩, ⟨areaIndex (2,5,9),false,(97843/200000)⟩, ⟨areaIndex (2,4,5),false,(39951/62500)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[57, 0, 389, 391, 15, 18],⟨areaIndex (2,7,9),true,(52729/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[9, 33, 35, 392, 22, 10],⟨areaIndex (1,2,7),true,(229641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[13, 381, 31, 7, 14, 12],⟨areaIndex (2,8,9),false,(187619/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, false⟩,[0, 379, 2, 6, 7, 13],⟨areaIndex (2,5,7),false,(64173/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 380, 3, 7, 24, 5, 58],⟨areaIndex (3,5,7),true,(237411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[12, 384, 387, 7, 25, 24],⟨areaIndex (2,5,8),true,(315437/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 405, 397],⟨areaIndex (1,2,3),true,(415641/1000000)⟩⟩, .regular ⟨.polynomial 92,[398, 41, 2],⟨areaIndex (2,3,5),true,(638569/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 2, 387],⟨areaIndex (2,4,5),true,(122291/200000)⟩⟩, .regular ⟨.polynomial 58,[11, 391, 388],⟨areaIndex (3,4,5),true,(170149/500000)⟩⟩,
   .regular ⟨.polynomial 93,[2, 399, 401, 1, 6],⟨areaIndex (2,3,4),true,(90577/250000)⟩⟩, .regular ⟨.polynomial 46,[4, 1, 411, 0, 19],⟨areaIndex (1,3,4),true,(534333/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(534333/1000000)⟩, ⟨areaIndex (2,3,4),true,(90577/250000)⟩, ⟨areaIndex (3,4,5),true,(170149/500000)⟩,
   ⟨areaIndex (2,4,5),true,(122291/200000)⟩, ⟨areaIndex (2,3,5),true,(638569/1000000)⟩, ⟨areaIndex (1,2,3),true,(415641/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(315437/1000000)⟩, ⟨areaIndex (3,5,7),true,(237411/1000000)⟩, ⟨areaIndex (2,5,7),false,(64173/200000)⟩,
   ⟨areaIndex (2,8,9),false,(187619/500000)⟩, ⟨areaIndex (1,2,7),true,(229641/1000000)⟩, ⟨areaIndex (2,7,9),true,(52729/500000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 25)
    (index := areaIndex (1,3,4)) (low := (534333/1000000))
    (high := (510277/1000000)) hb31
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpmmpStage0
