module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmpmppppp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmpppppStage2

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((15321/125000),(28119/40000)), ((105991/1000000),(589857/1000000)), ((93/250),(864713/1000000)), ((416103/1000000),(907/1000)), ((147213/500000),(304733/500000)), ((732933/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105453/250000),(864713/1000000)), ((15321/125000),(556619/1000000)), ((36401/250000),(128481/250000)), ((175059/500000),(27189/31250)), ((804039/1000000),(1)), ((8783/40000),(746213/1000000))]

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
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(226397809/250000000)⟩, ⟨areaIndex (2,4,9),false,(342943363631/500000000000)⟩, ⟨areaIndex (2,3,9),false,(4317029/10000000)⟩,
   ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(349179809/500000000)⟩, ⟨areaIndex (1,5,9),false,(973100862083/1000000000000)⟩,
   ⟨areaIndex (1,4,5),false,(304733/500000)⟩, ⟨areaIndex (1,3,5),false,(990142837/1000000000)⟩, ⟨areaIndex (1,3,4),false,(163120126239/200000000000)⟩,
   ⟨areaIndex (0,3,5),false,(109679/125000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,1,4),false,(24145665471/40000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(147213/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(392357637/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(6349348347/20000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (226397809/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (342943363631/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (4317029/10000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (349179809/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (973100862083/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (304733/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990142837/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (163120126239/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (109679/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (24145665471/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (147213/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (392357637/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (6349348347/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 3 0 2 4 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 3 2 4 5 7

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 3 4 5 7 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 4 2 3 5 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 4 3 5 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 4 5 7 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 4 0 1 7 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 4 1 5 7 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 5 0 3 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 9 1 3 5 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 4 7 1 2 5 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 5 8 1 3 4 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 5 9 1 2 3 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 7 8 1 2 5 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,1,7,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,2,7,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,3,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,3,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (1,4,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,4,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,7,8,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (2,3,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (2,4,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,5,7,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,5,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (5,7,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def terms33 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[(4,5,7),(5,7,9)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(4,5,9)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 4) (c := 3) (d := 9) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .fan (0,1,3) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (0,1,4) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,2,4) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (0,3,4) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (1,3,4) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,4,5) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (2,4,9) 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (3,5,7) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (5,7,9) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨5,1,7,8,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 1 7 2 3 5 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 2 7 0 1 3 4

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 3 7 1 2 5 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 4 7 1 2 3 5

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 7 9 2 3 4 5

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (2,3,4,7)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (2,4,5,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (2,7,8,9)

def clause62 : Clause := [(relation62.index facts false).getD []]

def terms63 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation64 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 2 3 4 5 7 9

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 2 4 5 7 8 9

def clause67 : Clause := [(relation67.index facts true).getD []]

def terms68 : SignedPoly := [((1),[(5,7,9),(4,5,7)]), ((-1023/1000),[(5,7,9)]), ((1023/1000),[(4,7,9)])]

def clause68 : Clause := [(terms68.index facts).getD []]

theorem clause68_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause68).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms68 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 9) (c := 3) (d := 4) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms68,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation69 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 2 4 3 5 7 8

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 5 9 1 2 4 7

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (0,3,5,8)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (1,3,4,7)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 5 7 0 1 4 8

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 5 9 1 2 4 8

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (0,1,4,8)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .fan (1,4,5) 8

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .fan (1,4,9) 7

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 0 8 1 3 4 9

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .affine (0,5,8,9)

def clause84 : Clause := [(relation84.index facts true).getD []]

def terms85 : SignedPoly := [((1),[(1,2,9),(1,2,7)]), ((-1023/1000),[(1,2,9)]), ((-1023/1000),[(2,7,9)])]

def clause85 : Clause := [(terms85.index facts).getD []]

theorem clause85_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause85).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms85 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 7) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms85,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   clause33_holds S hbox hs,
   clause34_holds S hbox hs,
   clause35_holds S hbox hs,
   clause36_holds S hbox hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   clause63_holds S hs,
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   clause68_holds S hs,
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   clause85_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 30, 27],⟨areaIndex (3,4,7),false,(12809/25000)⟩⟩, .regular ⟨.polynomial 1,[60, 26, 54, 42, 11],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 2,[33, 24, 31, 25, 6],⟨areaIndex (3,5,9),true,(26201/250000)⟩⟩, .regular ⟨.polynomial 3,[55, 37, 51, 43, 14],⟨areaIndex (3,4,8),true,(12929/125000)⟩⟩,
   .regular ⟨.polynomial 4,[60, 29, 50, 2, 9],⟨areaIndex (0,2,5),true,(96563/1000000)⟩⟩, .regular ⟨.polynomial 5,[33, 2, 30, 28, 8],⟨areaIndex (4,5,9),true,(98817/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[35, 0, 31, 28, 7],⟨areaIndex (3,5,9),true,(53749/500000)⟩⟩, .regular ⟨.polynomial 7,[61, 45, 34, 65, 56, 51, 15],⟨areaIndex (0,2,7),true,(49913/500000)⟩⟩,
   .regular ⟨.polynomial 8,[36, 46, 25, 52, 35, 47, 16],⟨areaIndex (2,5,7),true,(3613/25000)⟩⟩, .regular ⟨.polynomial 9,[26, 46, 22, 49, 3, 47, 16],⟨areaIndex (4,7,9),true,(36511/250000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 53, 35, 50, 39, 46, 13],⟨areaIndex (1,4,9),true,(159643/500000)⟩⟩, .regular ⟨.polynomial 11,[32, 45, 25, 51, 31, 46, 17],⟨areaIndex (3,7,8),true,(23327/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(23327/200000)⟩, ⟨areaIndex (1,4,9),true,(159643/500000)⟩, ⟨areaIndex (4,7,9),true,(36511/250000)⟩,
   ⟨areaIndex (2,5,7),true,(3613/25000)⟩, ⟨areaIndex (0,2,7),true,(49913/500000)⟩, ⟨areaIndex (3,5,9),true,(53749/500000)⟩,
   ⟨areaIndex (4,5,9),true,(98817/1000000)⟩, ⟨areaIndex (0,2,5),true,(96563/1000000)⟩, ⟨areaIndex (3,4,8),true,(12929/125000)⟩,
   ⟨areaIndex (3,5,9),true,(26201/250000)⟩, ⟨areaIndex (1,2,5),true,(52731/500000)⟩, ⟨areaIndex (3,4,7),false,(12809/25000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[26, 1, 24, 47, 25, 46, 18],⟨areaIndex (7,8,9),true,(21097/200000)⟩⟩, .regular ⟨.polynomial 13,[45, 67, 58, 56, 68, 40, 14],⟨areaIndex (0,1,7),true,(18697/200000)⟩⟩,
   .regular ⟨.polynomial 14,[27, 57, 46, 42, 47, 41, 15],⟨areaIndex (1,5,7),true,(171851/1000000)⟩⟩, .regular ⟨.polynomial 15,[34, 10, 60, 46, 65, 6, 15],⟨areaIndex (0,3,7),true,(24007/250000)⟩⟩,
   .regular ⟨.polynomial 16,[37, 57, 1, 45, 54, 41, 23],⟨areaIndex (2,7,9),true,(107531/1000000)⟩⟩, .regular ⟨.polynomial 17,[15, 7, 50, 44, 58, 34, 17],⟨areaIndex (1,4,7),true,(11693/100000)⟩⟩,
   .regular ⟨.polynomial 18,[58, 32, 0, 38, 56, 34, 17],⟨areaIndex (1,5,8),true,(109323/1000000)⟩⟩, .regular ⟨.polynomial 19,[63, 32, 57, 44, 61, 12, 24],⟨areaIndex (2,3,7),true,(3227/31250)⟩⟩,
   .regular ⟨.polynomial 20,[18, 7, 53, 44, 61, 34, 20],⟨areaIndex (1,7,8),true,(18621/200000)⟩⟩, .regular ⟨.polynomial 21,[7, 66, 53],⟨areaIndex (0,1,9),true,(55897/200000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 67, 5],⟨areaIndex (0,2,9),true,(300357/1000000)⟩⟩, .regular ⟨.polynomial 23,[74, 71, 19],⟨areaIndex (0,3,4),true,(36179/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(36179/125000)⟩, ⟨areaIndex (0,2,9),true,(300357/1000000)⟩, ⟨areaIndex (0,1,9),true,(55897/200000)⟩,
   ⟨areaIndex (1,7,8),true,(18621/200000)⟩, ⟨areaIndex (2,3,7),true,(3227/31250)⟩, ⟨areaIndex (1,5,8),true,(109323/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(11693/100000)⟩, ⟨areaIndex (2,7,9),true,(107531/1000000)⟩, ⟨areaIndex (0,3,7),true,(24007/250000)⟩,
   ⟨areaIndex (1,5,7),true,(171851/1000000)⟩, ⟨areaIndex (0,1,7),true,(18697/200000)⟩, ⟨areaIndex (7,8,9),true,(21097/200000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[62, 3, 12],⟨areaIndex (1,3,8),true,(15137/50000)⟩⟩, .regular ⟨.polynomial 25,[59, 6, 41],⟨areaIndex (1,4,5),true,(295323/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 58, 16],⟨areaIndex (1,4,9),true,(177987/500000)⟩⟩, .regular ⟨.polynomial 27,[6, 59, 14],⟨areaIndex (1,8,9),true,(29159/100000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 52, 16],⟨areaIndex (2,3,8),true,(312899/1000000)⟩⟩, .regular ⟨.polynomial 29,[56, 12, 19],⟨areaIndex (2,4,9),true,(13863/40000)⟩⟩,
   .regular ⟨.polynomial 30,[21, 30, 13],⟨areaIndex (5,7,9),false,(653541/1000000)⟩⟩, .regular ⟨.polynomial 31,[51, 19, 45],⟨areaIndex (3,5,7),true,(60527/200000)⟩⟩,
   .regular ⟨.polynomial 32,[46, 44, 19],⟨areaIndex (5,7,9),true,(58297/200000)⟩⟩, .regular ⟨.polynomial 33,[9],⟨areaIndex (0,1,3),false,(88821/125000)⟩⟩,
   .regular ⟨.polynomial 34,[91],⟨areaIndex (1,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 35,[5],⟨areaIndex (2,4,5),false,(26137/40000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(26137/40000)⟩, ⟨areaIndex (1,3,4),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(88821/125000)⟩,
   ⟨areaIndex (5,7,9),true,(58297/200000)⟩, ⟨areaIndex (3,5,7),true,(60527/200000)⟩, ⟨areaIndex (5,7,9),false,(653541/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(13863/40000)⟩, ⟨areaIndex (2,3,8),true,(312899/1000000)⟩, ⟨areaIndex (1,8,9),true,(29159/100000)⟩,
   ⟨areaIndex (1,4,9),true,(177987/500000)⟩, ⟨areaIndex (1,4,5),true,(295323/1000000)⟩, ⟨areaIndex (1,3,8),true,(15137/50000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[30],⟨areaIndex (2,5,9),false,(901183/1000000)⟩⟩, .regular ⟨.polynomial 36,[62],⟨areaIndex (4,5,9),false,(153/500)⟩⟩,
   .support 37 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [55, 7] ⟨areaIndex (4,5,9),true,(100761/1000000)⟩, .regular ⟨.polynomial 38,[62],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[6, 78, 24, 26, 17, 81, 69],⟨areaIndex (2,7,9),true,(120139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[51, 0, 86, 33, 92, 12, 59],⟨areaIndex (3,7,8),true,(122467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[51, 62, 89, 93, 101, 86, 40],⟨areaIndex (1,2,8),true,(1179/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[52, 63, 90, 94, 88, 62, 10],⟨areaIndex (7,8,9),true,(114037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[51, 12, 29, 82, 85, 73, 69],⟨areaIndex (2,7,9),true,(149449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[51, 61, 26, 79, 87, 72, 36],⟨areaIndex (2,7,8),true,(100861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[51, 13, 78, 31, 86, 69, 68],⟨areaIndex (3,4,7),true,(18267/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[52, 59, 19, 28, 87, 70, 69],⟨areaIndex (3,4,8),true,(121609/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(121609/1000000)⟩, ⟨areaIndex (3,4,7),true,(18267/100000)⟩, ⟨areaIndex (2,7,8),true,(100861/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(149449/1000000)⟩, ⟨areaIndex (7,8,9),true,(114037/1000000)⟩, ⟨areaIndex (1,2,8),true,(1179/12500)⟩,
   ⟨areaIndex (3,7,8),true,(122467/1000000)⟩, ⟨areaIndex (2,7,9),true,(120139/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (4,5,9),true,(100761/1000000)⟩, ⟨areaIndex (4,5,9),false,(153/500)⟩, ⟨areaIndex (2,5,9),false,(901183/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[52, 1, 75, 28, 5, 23, 82],⟨areaIndex (1,7,8),true,(30319/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[50, 39, 4, 76, 108, 106, 27],⟨areaIndex (0,1,7),true,(158813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, false⟩,[51, 40, 5, 77, 104, 27],⟨areaIndex (0,2,7),true,(109899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[52, 41, 6, 78, 49, 25, 84],⟨areaIndex (1,5,7),true,(226631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[53, 42, 7, 79, 80, 77],⟨areaIndex (2,5,7),true,(158253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[54, 43, 8, 80, 17, 15],⟨areaIndex (4,5,7),false,(231971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[55, 44, 9, 81, 17, 15],⟨areaIndex (5,7,9),false,(140169/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[1, 69, 70, 71, 112, 111, 5],⟨areaIndex (0,1,8),true,(143477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 70, 71, 72, 110, 51, 5],⟨areaIndex (0,2,8),true,(143517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 71, 72, 73, 79, 50, 76],⟨areaIndex (3,8,9),true,(47953/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,1,2, false⟩,[3, 14, 70, 72, 56, 100, 99],⟨areaIndex (1,2,8),true,(47767/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[4, 15, 71, 73, 6, 84],⟨areaIndex (2,5,8),true,(35341/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(35341/250000)⟩, ⟨areaIndex (1,2,8),true,(47767/500000)⟩, ⟨areaIndex (3,8,9),true,(47953/500000)⟩,
   ⟨areaIndex (0,2,8),true,(143517/1000000)⟩, ⟨areaIndex (0,1,8),true,(143477/1000000)⟩, ⟨areaIndex (5,7,9),false,(140169/250000)⟩,
   ⟨areaIndex (4,5,7),false,(231971/500000)⟩, ⟨areaIndex (2,5,7),true,(158253/1000000)⟩, ⟨areaIndex (1,5,7),true,(226631/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(109899/1000000)⟩, ⟨areaIndex (0,1,7),true,(158813/1000000)⟩, ⟨areaIndex (1,7,8),true,(30319/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[11, 74],⟨areaIndex (1,3,5),true,(360563/500000)⟩⟩, .regular ⟨.polynomial 40,[12, 75],⟨areaIndex (1,5,9),true,(360563/500000)⟩⟩,
   .regular ⟨.polynomial 41,[16, 76],⟨areaIndex (2,5,9),true,(700711/1000000)⟩⟩, .regular ⟨.polynomial 42,[13, 47, 101],⟨areaIndex (0,1,3),true,(347841/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[8, 112, 98],⟨areaIndex (0,1,4),true,(329477/1000000)⟩⟩, .regular ⟨.polynomial 44,[8, 113, 91],⟨areaIndex (0,2,4),true,(329517/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[117, 114, 18],⟨areaIndex (0,3,4),true,(307609/1000000)⟩⟩, .regular ⟨.polynomial 46,[105, 49, 20],⟨areaIndex (1,3,4),true,(1963/5000)⟩⟩,
   .regular ⟨.polynomial 0,[48, 95, 21],⟨areaIndex (2,3,4),true,(189467/500000)⟩⟩, .regular ⟨.polynomial 47,[95, 9, 85],⟨areaIndex (2,4,5),true,(81841/250000)⟩⟩,
   .regular ⟨.polynomial 48,[97, 25, 60],⟨areaIndex (2,4,9),true,(388493/1000000)⟩⟩, .regular ⟨.polynomial 49,[91, 29, 85],⟨areaIndex (3,5,7),true,(308467/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(308467/1000000)⟩, ⟨areaIndex (2,4,9),true,(388493/1000000)⟩, ⟨areaIndex (2,4,5),true,(81841/250000)⟩,
   ⟨areaIndex (2,3,4),true,(189467/500000)⟩, ⟨areaIndex (1,3,4),true,(1963/5000)⟩, ⟨areaIndex (0,3,4),true,(307609/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(329517/1000000)⟩, ⟨areaIndex (0,1,4),true,(329477/1000000)⟩, ⟨areaIndex (0,1,3),true,(347841/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(700711/1000000)⟩, ⟨areaIndex (1,5,9),true,(360563/500000)⟩, ⟨areaIndex (1,3,5),true,(360563/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 50,[86, 84, 28],⟨areaIndex (5,7,9),true,(300037/1000000)⟩⟩, .regular ⟨.polynomial 51,[132, 2, 7, 114, 83],⟨areaIndex (1,2,4),true,(96217/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[133, 11, 69, 115, 84],⟨areaIndex (1,2,5),true,(106839/1000000)⟩⟩, .regular ⟨.polynomial 52,[5, 30, 102, 12, 76],⟨areaIndex (2,5,7),true,(166339/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[24, 88, 14, 90, 21],⟨areaIndex (1,5,8),true,(31441/200000)⟩⟩, .regular ⟨.polynomial 5,[7, 70, 14, 100, 37],⟨areaIndex (4,5,9),true,(110647/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[2, 90, 15, 92, 23],⟨areaIndex (2,5,8),true,(71909/500000)⟩⟩, .regular ⟨.polynomial 6,[108, 1, 16, 101, 80],⟨areaIndex (3,5,9),true,(27503/250000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 118, 97, 124, 107, 19, 45],⟨areaIndex (2,5,7),true,(171229/1000000)⟩⟩, .regular ⟨.polynomial 11,[9, 115, 95, 13, 101, 63, 87],⟨areaIndex (3,7,8),true,(6241/50000)⟩⟩,
   .regular ⟨.polynomial 12,[96, 55, 94, 64, 9, 116, 88],⟨areaIndex (7,8,9),true,(23589/200000)⟩⟩, .regular ⟨.polynomial 55,[3, 125, 20, 121, 112, 31, 43],⟨areaIndex (1,7,9),true,(21273/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(21273/200000)⟩, ⟨areaIndex (7,8,9),true,(23589/200000)⟩, ⟨areaIndex (3,7,8),true,(6241/50000)⟩,
   ⟨areaIndex (2,5,7),true,(171229/1000000)⟩, ⟨areaIndex (3,5,9),true,(27503/250000)⟩, ⟨areaIndex (2,5,8),true,(71909/500000)⟩,
   ⟨areaIndex (4,5,9),true,(110647/1000000)⟩, ⟨areaIndex (1,5,8),true,(31441/200000)⟩, ⟨areaIndex (2,5,7),true,(166339/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(106839/1000000)⟩, ⟨areaIndex (1,2,4),true,(96217/1000000)⟩, ⟨areaIndex (5,7,9),true,(300037/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 56,[20, 111, 17, 126, 19, 64, 49],⟨areaIndex (0,2,7),true,(131733/1000000)⟩⟩, .regular ⟨.polynomial 57,[10, 104, 22, 123, 126, 13, 90],⟨areaIndex (2,3,7),true,(53329/500000)⟩⟩,
   .regular ⟨.polynomial 58,[130, 103, 25, 113, 11, 39, 46],⟨areaIndex (1,4,7),true,(62033/500000)⟩⟩, .regular ⟨.polynomial 59,[18, 14, 110, 42, 17, 106, 47],⟨areaIndex (4,7,9),true,(87121/500000)⟩⟩,
   .regular ⟨.polynomial 21,[38, 133, 4],⟨areaIndex (0,1,9),true,(179089/500000)⟩⟩, .regular ⟨.polynomial 25,[123, 12, 105],⟨areaIndex (1,4,5),true,(68641/200000)⟩⟩,
   .regular ⟨.polynomial 27,[41, 6, 7],⟨areaIndex (1,8,9),true,(172793/500000)⟩⟩, .regular ⟨.polynomial 60,[5, 118, 44],⟨areaIndex (2,3,4),true,(47791/125000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 46, 10],⟨areaIndex (2,3,8),true,(332339/1000000)⟩⟩, .regular ⟨.polynomial 61,[119, 14, 109],⟨areaIndex (2,4,5),true,(164909/500000)⟩⟩,
   .regular ⟨.polynomial 29,[121, 49, 6],⟨areaIndex (2,4,9),true,(416691/1000000)⟩⟩, .regular ⟨.polynomial 62,[49, 50, 12],⟨areaIndex (2,8,9),true,(73651/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(73651/200000)⟩, ⟨areaIndex (2,4,9),true,(416691/1000000)⟩, ⟨areaIndex (2,4,5),true,(164909/500000)⟩,
   ⟨areaIndex (2,3,8),true,(332339/1000000)⟩, ⟨areaIndex (2,3,4),true,(47791/125000)⟩, ⟨areaIndex (1,8,9),true,(172793/500000)⟩,
   ⟨areaIndex (1,4,5),true,(68641/200000)⟩, ⟨areaIndex (0,1,9),true,(179089/500000)⟩, ⟨areaIndex (4,7,9),true,(87121/500000)⟩,
   ⟨areaIndex (1,4,7),true,(62033/500000)⟩, ⟨areaIndex (2,3,7),true,(53329/500000)⟩, ⟨areaIndex (0,2,7),true,(131733/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 31,[116, 14, 110],⟨areaIndex (3,5,7),true,(15541/50000)⟩⟩, .regular ⟨.polynomial 32,[111, 109, 14],⟨areaIndex (5,7,9),true,(60789/200000)⟩⟩,
   .regular ⟨.polynomial 33,[31],⟨areaIndex (0,1,3),false,(692391/1000000)⟩⟩, .regular ⟨.polynomial 34,[34],⟨areaIndex (1,3,4),false,(670523/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[6],⟨areaIndex (2,4,9),false,(335091/500000)⟩⟩, .regular ⟨.polynomial 35,[6],⟨areaIndex (2,4,5),false,(583309/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[24],⟨areaIndex (2,5,9),false,(889353/1000000)⟩⟩, .regular ⟨.polynomial 36,[40],⟨areaIndex (4,5,9),false,(299289/1000000)⟩⟩,
   .support 37 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [121, 49] ⟨areaIndex (4,5,9),true,(15761/125000)⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[115, 60, 150, 20, 156, 12, 47],⟨areaIndex (3,7,8),true,(15703/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[113, 9, 54, 144, 147, 135, 43],⟨areaIndex (2,7,9),true,(150079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[113, 123, 30, 141, 149, 134, 26],⟨areaIndex (2,7,8),true,(104937/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(104937/1000000)⟩, ⟨areaIndex (2,7,9),true,(150079/1000000)⟩, ⟨areaIndex (3,7,8),true,(15703/125000)⟩,
   ⟨areaIndex (4,5,9),true,(15761/125000)⟩, ⟨areaIndex (4,5,9),false,(299289/1000000)⟩, ⟨areaIndex (2,5,9),false,(889353/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(583309/1000000)⟩, ⟨areaIndex (2,4,9),false,(335091/500000)⟩, ⟨areaIndex (1,3,4),false,(670523/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(692391/1000000)⟩, ⟨areaIndex (5,7,9),true,(60789/200000)⟩, ⟨areaIndex (3,5,7),true,(15541/50000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[7, 20, 1, 135, 167, 43, 19],⟨areaIndex (0,1,7),true,(91377/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[8, 21, 2, 136, 34, 19, 47],⟨areaIndex (1,5,7),true,(245013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[9, 22, 3, 137, 51, 144, 19],⟨areaIndex (1,7,8),true,(128709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[10, 23, 4, 138, 9, 7],⟨areaIndex (4,5,7),false,(51659/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[11, 24, 5, 139, 9, 7],⟨areaIndex (5,7,9),false,(33659/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[10, 15, 6, 32, 21, 136, 135],⟨areaIndex (3,4,7),true,(4797/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[11, 126, 18, 35, 22, 137, 136],⟨areaIndex (3,4,8),true,(24651/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 129, 130, 131, 50, 171, 6],⟨areaIndex (0,1,8),true,(41603/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 130, 131, 132, 42, 41, 158],⟨areaIndex (1,2,8),true,(48419/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[4, 34, 129, 131, 36, 54],⟨areaIndex (2,5,8),true,(150573/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 132],⟨areaIndex (1,3,5),true,(728559/1000000)⟩⟩, .regular ⟨.polynomial 40,[8, 133],⟨areaIndex (1,5,9),true,(728559/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(728559/1000000)⟩, ⟨areaIndex (1,3,5),true,(728559/1000000)⟩, ⟨areaIndex (2,5,8),true,(150573/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(48419/500000)⟩, ⟨areaIndex (0,1,8),true,(41603/250000)⟩, ⟨areaIndex (3,4,8),true,(24651/200000)⟩,
   ⟨areaIndex (3,4,7),true,(4797/25000)⟩, ⟨areaIndex (5,7,9),false,(33659/62500)⟩, ⟨areaIndex (4,5,7),false,(51659/125000)⟩,
   ⟨areaIndex (1,7,8),true,(128709/1000000)⟩, ⟨areaIndex (1,5,7),true,(245013/1000000)⟩, ⟨areaIndex (0,1,7),true,(91377/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 63,[12, 134],⟨areaIndex (2,3,5),true,(704787/1000000)⟩⟩, .regular ⟨.polynomial 41,[13, 135],⟨areaIndex (2,5,9),true,(704787/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 170, 156],⟨areaIndex (0,1,4),true,(88103/250000)⟩⟩, .regular ⟨.polynomial 45,[174, 171, 8],⟨areaIndex (0,3,4),true,(61851/200000)⟩⟩,
   .regular ⟨.polynomial 46,[162, 37, 10],⟨areaIndex (1,3,4),true,(204473/500000)⟩⟩, .regular ⟨.polynomial 0,[39, 152, 11],⟨areaIndex (2,3,4),true,(195769/500000)⟩⟩,
   .regular ⟨.polynomial 47,[152, 8, 142],⟨areaIndex (2,4,5),true,(336573/1000000)⟩⟩, .regular ⟨.polynomial 48,[154, 20, 39],⟨areaIndex (2,4,9),true,(417321/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[148, 22, 142],⟨areaIndex (3,5,7),true,(38953/125000)⟩⟩, .regular ⟨.polynomial 64,[188, 4, 6, 173, 30],⟨areaIndex (1,2,4),true,(102263/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[189, 11, 186, 174, 31],⟨areaIndex (1,2,5),true,(110349/1000000)⟩⟩, .regular ⟨.polynomial 52,[4, 24, 158, 9, 30],⟨areaIndex (2,5,7),true,(173173/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(173173/1000000)⟩, ⟨areaIndex (1,2,5),true,(110349/1000000)⟩, ⟨areaIndex (1,2,4),true,(102263/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(38953/125000)⟩, ⟨areaIndex (2,4,9),true,(417321/1000000)⟩, ⟨areaIndex (2,4,5),true,(336573/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(195769/500000)⟩, ⟨areaIndex (1,3,4),true,(204473/500000)⟩, ⟨areaIndex (0,3,4),true,(61851/200000)⟩,
   ⟨areaIndex (0,1,4),true,(88103/250000)⟩, ⟨areaIndex (2,5,9),true,(704787/1000000)⟩, ⟨areaIndex (2,3,5),true,(704787/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 53,[22, 144, 12, 146, 19],⟨areaIndex (1,5,8),true,(42031/250000)⟩⟩, .regular ⟨.polynomial 54,[1, 145, 11, 147, 20],⟨areaIndex (2,5,8),true,(151613/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[163, 29, 12, 156, 33],⟨areaIndex (3,5,9),true,(115299/1000000)⟩⟩, .regular ⟨.polynomial 8,[8, 173, 152, 179, 162, 16, 35],⟨areaIndex (2,5,7),true,(46607/250000)⟩⟩,
   .regular ⟨.polynomial 11,[7, 170, 150, 11, 156, 49, 142],⟨areaIndex (3,7,8),true,(25777/200000)⟩⟩, .regular ⟨.polynomial 55,[2, 179, 15, 175, 166, 27, 97],⟨areaIndex (1,7,9),true,(10921/100000)⟩⟩,
   .regular ⟨.polynomial 66,[155, 167, 40, 12, 33, 52, 98],⟨areaIndex (4,7,9),true,(174643/1000000)⟩⟩, .regular ⟨.polynomial 67,[153, 11, 151, 166, 41, 165, 37],⟨areaIndex (7,8,9),true,(64911/500000)⟩⟩,
   .regular ⟨.polynomial 57,[9, 159, 18, 178, 181, 11, 145],⟨areaIndex (2,3,7),true,(21537/200000)⟩⟩, .regular ⟨.polynomial 17,[10, 2, 21, 168, 182, 158, 38],⟨areaIndex (1,4,7),true,(12703/100000)⟩⟩,
   .regular ⟨.polynomial 59,[16, 44, 165, 35, 15, 161, 102],⟨areaIndex (4,7,9),true,(181107/1000000)⟩⟩, .regular ⟨.polynomial 21,[34, 188, 5],⟨areaIndex (0,1,9),true,(96241/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(96241/250000)⟩, ⟨areaIndex (4,7,9),true,(181107/1000000)⟩, ⟨areaIndex (1,4,7),true,(12703/100000)⟩,
   ⟨areaIndex (2,3,7),true,(21537/200000)⟩, ⟨areaIndex (7,8,9),true,(64911/500000)⟩, ⟨areaIndex (4,7,9),true,(174643/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(10921/100000)⟩, ⟨areaIndex (3,7,8),true,(25777/200000)⟩, ⟨areaIndex (2,5,7),true,(46607/250000)⟩,
   ⟨areaIndex (3,5,9),true,(115299/1000000)⟩, ⟨areaIndex (2,5,8),true,(151613/1000000)⟩, ⟨areaIndex (1,5,8),true,(42031/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 25,[178, 11, 160],⟨areaIndex (1,4,5),true,(88531/250000)⟩⟩, .regular ⟨.polynomial 27,[34, 7, 5],⟨areaIndex (1,8,9),true,(367741/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[5, 173, 32],⟨areaIndex (2,3,4),true,(78513/200000)⟩⟩, .regular ⟨.polynomial 61,[173, 13, 163],⟨areaIndex (2,4,5),true,(337613/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[175, 41, 5],⟨areaIndex (2,4,9),true,(212093/500000)⟩⟩, .regular ⟨.polynomial 62,[41, 42, 9],⟨areaIndex (2,8,9),true,(192419/500000)⟩⟩,
   .regular ⟨.polynomial 31,[170, 13, 164],⟨areaIndex (3,5,7),true,(62977/200000)⟩⟩, .regular ⟨.polynomial 32,[165, 163, 11],⟨areaIndex (5,7,9),true,(157911/500000)⟩⟩,
   .regular ⟨.polynomial 33,[28],⟨areaIndex (0,1,3),false,(138149/200000)⟩⟩, .regular ⟨.polynomial 34,[30],⟨areaIndex (1,3,4),false,(161897/250000)⟩⟩,
   .regular ⟨.polynomial 35,[6],⟨areaIndex (2,4,9),false,(662387/1000000)⟩⟩, .regular ⟨.polynomial 35,[6],⟨areaIndex (2,4,5),false,(287907/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(287907/500000)⟩, ⟨areaIndex (2,4,9),false,(662387/1000000)⟩, ⟨areaIndex (1,3,4),false,(161897/250000)⟩,
   ⟨areaIndex (0,1,3),false,(138149/200000)⟩, ⟨areaIndex (5,7,9),true,(157911/500000)⟩, ⟨areaIndex (3,5,7),true,(62977/200000)⟩,
   ⟨areaIndex (2,8,9),true,(192419/500000)⟩, ⟨areaIndex (2,4,9),true,(212093/500000)⟩, ⟨areaIndex (2,4,5),true,(337613/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(78513/200000)⟩, ⟨areaIndex (1,8,9),true,(367741/1000000)⟩, ⟨areaIndex (1,4,5),true,(88531/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 36,[51],⟨areaIndex (2,5,9),false,(109239/125000)⟩⟩, .regular ⟨.polynomial 36,[35],⟨areaIndex (4,5,9),false,(295213/1000000)⟩⟩,
   .support 68 ⟨areaIndex (5,7,9), areaIndex (4,5,7), areaIndex (4,7,9), (1023/1000)⟩ [6, 46] ⟨areaIndex (4,7,9),true,(47059/250000)⟩, .support 37 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [176, 46] ⟨areaIndex (4,5,9),true,(33031/250000)⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[167, 9, 50, 198, 201, 189, 38],⟨areaIndex (2,7,9),true,(75231/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[167, 177, 28, 195, 203, 188, 25],⟨areaIndex (2,7,8),true,(13407/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[7, 3, 1, 189, 221, 39, 18],⟨areaIndex (0,1,7),true,(192917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[8, 4, 2, 190, 32, 18, 43],⟨areaIndex (1,5,7),true,(6313/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[9, 5, 3, 191, 47, 198, 18],⟨areaIndex (1,7,8),true,(16583/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[10, 6, 4, 192, 9, 7],⟨areaIndex (4,5,7),false,(405621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[11, 7, 5, 193, 9, 6],⟨areaIndex (5,7,9),false,(130673/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[10, 15, 6, 31, 20, 190, 189],⟨areaIndex (3,4,7),true,(201259/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(201259/1000000)⟩, ⟨areaIndex (5,7,9),false,(130673/250000)⟩, ⟨areaIndex (4,5,7),false,(405621/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(16583/125000)⟩, ⟨areaIndex (1,5,7),true,(6313/25000)⟩, ⟨areaIndex (0,1,7),true,(192917/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(13407/125000)⟩, ⟨areaIndex (2,7,9),true,(75231/500000)⟩, ⟨areaIndex (4,5,9),true,(33031/250000)⟩,
   ⟨areaIndex (4,7,9),true,(47059/250000)⟩, ⟨areaIndex (4,5,9),false,(295213/1000000)⟩, ⟨areaIndex (2,5,9),false,(109239/125000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[11, 180, 18, 34, 21, 191, 190],⟨areaIndex (3,4,8),true,(124879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[12, 181, 19, 35, 48, 34],⟨areaIndex (3,5,8),true,(19001/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[4, 184, 185, 186, 47, 226, 7],⟨areaIndex (0,1,8),true,(87693/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 185, 186, 187, 41, 40, 213],⟨areaIndex (1,2,8),true,(99101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[5, 32, 184, 186, 36, 50],⟨areaIndex (2,5,8),true,(158569/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 187],⟨areaIndex (1,3,5),true,(366257/500000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 188],⟨areaIndex (1,5,9),true,(366257/500000)⟩⟩, .regular ⟨.polynomial 63,[13, 189],⟨areaIndex (2,3,5),true,(353553/500000)⟩⟩,
   .regular ⟨.polynomial 41,[14, 190],⟨areaIndex (2,5,9),true,(353553/500000)⟩⟩, .regular ⟨.polynomial 43,[6, 225, 211],⟨areaIndex (0,1,4),true,(180693/500000)⟩⟩,
   .regular ⟨.polynomial 45,[229, 226, 9],⟨areaIndex (0,3,4),true,(310879/1000000)⟩⟩, .regular ⟨.polynomial 46,[217, 37, 11],⟨areaIndex (1,3,4),true,(421289/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(421289/1000000)⟩, ⟨areaIndex (0,3,4),true,(310879/1000000)⟩, ⟨areaIndex (0,1,4),true,(180693/500000)⟩,
   ⟨areaIndex (2,5,9),true,(353553/500000)⟩, ⟨areaIndex (2,3,5),true,(353553/500000)⟩, ⟨areaIndex (1,5,9),true,(366257/500000)⟩,
   ⟨areaIndex (1,3,5),true,(366257/500000)⟩, ⟨areaIndex (2,5,8),true,(158569/1000000)⟩, ⟨areaIndex (1,2,8),true,(99101/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(87693/500000)⟩, ⟨areaIndex (3,5,8),true,(19001/200000)⟩, ⟨areaIndex (3,4,8),true,(124879/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 0,[39, 207, 12],⟨areaIndex (2,3,4),true,(50243/125000)⟩⟩, .regular ⟨.polynomial 47,[207, 8, 197],⟨areaIndex (2,4,5),true,(344569/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[209, 21, 23],⟨areaIndex (2,4,9),true,(215849/500000)⟩⟩, .regular ⟨.polynomial 49,[13, 46, 197],⟨areaIndex (3,5,7),true,(31689/100000)⟩⟩,
   .regular ⟨.polynomial 64,[243, 4, 6, 228, 31],⟨areaIndex (1,2,4),true,(105377/1000000)⟩⟩, .regular ⟨.polynomial 65,[244, 11, 241, 229, 32],⟨areaIndex (1,2,5),true,(13893/125000)⟩⟩,
   .regular ⟨.polynomial 69,[12, 208, 223, 209, 32],⟨areaIndex (3,5,9),true,(118551/1000000)⟩⟩, .regular ⟨.polynomial 53,[23, 199, 12, 201, 20],⟨areaIndex (1,5,8),true,(87631/500000)⟩⟩,
   .regular ⟨.polynomial 70,[12, 200, 15, 1, 31],⟨areaIndex (3,5,8),true,(96759/1000000)⟩⟩, .regular ⟨.polynomial 54,[53, 201, 12, 203, 22],⟨areaIndex (2,5,8),true,(79491/500000)⟩⟩,
   .regular ⟨.polynomial 8,[8, 228, 207, 234, 217, 16, 36],⟨areaIndex (2,5,7),true,(97373/500000)⟩⟩, .regular ⟨.polynomial 11,[7, 225, 205, 11, 2, 49, 197],⟨areaIndex (3,7,8),true,(132807/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(132807/1000000)⟩, ⟨areaIndex (2,5,7),true,(97373/500000)⟩, ⟨areaIndex (2,5,8),true,(79491/500000)⟩,
   ⟨areaIndex (3,5,8),true,(96759/1000000)⟩, ⟨areaIndex (1,5,8),true,(87631/500000)⟩, ⟨areaIndex (3,5,9),true,(118551/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(13893/125000)⟩, ⟨areaIndex (1,2,4),true,(105377/1000000)⟩, ⟨areaIndex (3,5,7),true,(31689/100000)⟩,
   ⟨areaIndex (2,4,9),true,(215849/500000)⟩, ⟨areaIndex (2,4,5),true,(344569/1000000)⟩, ⟨areaIndex (2,3,4),true,(50243/125000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 55,[5, 234, 15, 230, 221, 28, 152],⟨areaIndex (1,7,9),true,(110551/1000000)⟩⟩, .regular ⟨.polynomial 67,[207, 10, 205, 220, 41, 219, 37],⟨areaIndex (7,8,9),true,(16969/125000)⟩⟩,
   .regular ⟨.polynomial 19,[238, 42, 232, 17, 236, 7, 199],⟨areaIndex (2,3,7),true,(27273/250000)⟩⟩, .regular ⟨.polynomial 59,[14, 43, 218, 34, 13, 214, 155],⟨areaIndex (4,7,9),true,(190717/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[33, 241, 3],⟨areaIndex (0,1,9),true,(99117/250000)⟩⟩, .regular ⟨.polynomial 25,[231, 9, 213],⟨areaIndex (1,4,5),true,(180631/500000)⟩⟩,
   .regular ⟨.polynomial 27,[33, 5, 4],⟨areaIndex (1,8,9),true,(378967/1000000)⟩⟩, .regular ⟨.polynomial 60,[4, 226, 31],⟨areaIndex (2,3,4),true,(403351/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[226, 10, 216],⟨areaIndex (2,4,5),true,(172491/500000)⟩⟩, .regular ⟨.polynomial 29,[228, 40, 5],⟨areaIndex (2,4,9),true,(434179/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[40, 41, 8],⟨areaIndex (2,8,9),true,(39347/100000)⟩⟩, .regular ⟨.polynomial 31,[14, 11, 217],⟨areaIndex (3,5,7),true,(161283/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(161283/500000)⟩, ⟨areaIndex (2,8,9),true,(39347/100000)⟩, ⟨areaIndex (2,4,9),true,(434179/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(172491/500000)⟩, ⟨areaIndex (2,3,4),true,(403351/1000000)⟩, ⟨areaIndex (1,8,9),true,(378967/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(180631/500000)⟩, ⟨areaIndex (0,1,9),true,(99117/250000)⟩, ⟨areaIndex (4,7,9),true,(190717/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(27273/250000)⟩, ⟨areaIndex (7,8,9),true,(16969/125000)⟩, ⟨areaIndex (1,7,9),true,(110551/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 32,[218, 216, 10],⟨areaIndex (5,7,9),true,(40219/125000)⟩⟩, .regular ⟨.polynomial 33,[26],⟨areaIndex (0,1,3),false,(689121/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[28],⟨areaIndex (1,3,4),false,(319307/500000)⟩⟩, .regular ⟨.polynomial 35,[6],⟨areaIndex (2,4,9),false,(327509/500000)⟩⟩,
   .regular ⟨.polynomial 35,[6],⟨areaIndex (2,4,5),false,(565821/1000000)⟩⟩, .regular ⟨.polynomial 36,[49],⟨areaIndex (2,5,9),false,(216969/250000)⟩⟩,
   .regular ⟨.polynomial 36,[33],⟨areaIndex (4,5,9),false,(146447/500000)⟩⟩, .support 68 ⟨areaIndex (5,7,9), areaIndex (4,5,7), areaIndex (4,7,9), (1023/1000)⟩ [6, 45] ⟨areaIndex (4,7,9),true,(3034/15625)⟩,
   .support 37 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [229, 45] ⟨areaIndex (4,5,9),true,(136447/1000000)⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[220, 9, 49, 251, 254, 242, 36],⟨areaIndex (2,7,9),true,(3767/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[220, 230, 26, 248, 256, 241, 23],⟨areaIndex (2,7,8),true,(4341/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[7, 3, 1, 242, 274, 37, 18],⟨areaIndex (0,1,7),true,(98913/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(98913/500000)⟩, ⟨areaIndex (2,7,8),true,(4341/40000)⟩, ⟨areaIndex (2,7,9),true,(3767/25000)⟩,
   ⟨areaIndex (4,5,9),true,(136447/1000000)⟩, ⟨areaIndex (4,7,9),true,(3034/15625)⟩, ⟨areaIndex (4,5,9),false,(146447/500000)⟩,
   ⟨areaIndex (2,5,9),false,(216969/250000)⟩, ⟨areaIndex (2,4,5),false,(565821/1000000)⟩, ⟨areaIndex (2,4,9),false,(327509/500000)⟩,
   ⟨areaIndex (1,3,4),false,(319307/500000)⟩, ⟨areaIndex (0,1,3),false,(689121/1000000)⟩, ⟨areaIndex (5,7,9),true,(40219/125000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[8, 4, 2, 243, 30, 18, 41],⟨areaIndex (1,5,7),true,(256903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[9, 5, 3, 244, 45, 251, 18],⟨areaIndex (1,7,8),true,(13541/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[10, 6, 4, 245, 9, 7],⟨areaIndex (4,5,7),false,(39691/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[11, 7, 5, 246, 9, 6],⟨areaIndex (5,7,9),false,(513621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[10, 15, 6, 29, 10],⟨areaIndex (2,5,7),false,(98861/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[11, 16, 7, 30, 21, 244, 243],⟨areaIndex (3,4,7),true,(208057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[12, 234, 19, 32, 22, 245, 244],⟨areaIndex (3,4,8),true,(7891/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[13, 235, 20, 33, 47, 36],⟨areaIndex (3,5,8),true,(6093/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[5, 238, 239, 240, 46, 280, 8],⟨areaIndex (0,1,8),true,(180447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[6, 239, 240, 241, 40, 39, 267],⟨areaIndex (1,2,8),true,(100151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[6, 32, 238, 240, 35, 49],⟨areaIndex (2,5,8),true,(32659/200000)⟩⟩, .regular ⟨.polynomial 39,[9, 241],⟨areaIndex (1,3,5),true,(36763/50000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(36763/50000)⟩, ⟨areaIndex (2,5,8),true,(32659/200000)⟩, ⟨areaIndex (1,2,8),true,(100151/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(180447/1000000)⟩, ⟨areaIndex (3,5,8),true,(6093/62500)⟩, ⟨areaIndex (3,4,8),true,(7891/62500)⟩,
   ⟨areaIndex (3,4,7),true,(208057/1000000)⟩, ⟨areaIndex (2,5,7),false,(98861/250000)⟩, ⟨areaIndex (5,7,9),false,(513621/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(39691/100000)⟩, ⟨areaIndex (1,7,8),true,(13541/100000)⟩, ⟨areaIndex (1,5,7),true,(256903/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 40,[10, 242],⟨areaIndex (1,5,9),true,(36763/50000)⟩⟩, .regular ⟨.polynomial 63,[14, 243],⟨areaIndex (2,3,5),true,(5667/8000)⟩⟩,
   .regular ⟨.polynomial 41,[15, 244],⟨areaIndex (2,5,9),true,(5667/8000)⟩⟩, .regular ⟨.polynomial 43,[6, 279, 265],⟨areaIndex (0,1,4),true,(366447/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[283, 280, 9],⟨areaIndex (0,3,4),true,(4879/15625)⟩⟩, .regular ⟨.polynomial 0,[38, 260, 11],⟨areaIndex (2,3,4),true,(410149/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[260, 7, 250],⟨areaIndex (2,4,5),true,(69859/200000)⟩⟩, .regular ⟨.polynomial 48,[262, 21, 23],⟨areaIndex (2,4,9),true,(13683/31250)⟩⟩,
   .regular ⟨.polynomial 49,[12, 44, 250],⟨areaIndex (3,5,7),true,(64659/200000)⟩⟩, .regular ⟨.polynomial 65,[296, 9, 293, 281, 31],⟨areaIndex (1,2,5),true,(111777/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[0, 265, 280, 3, 17],⟨areaIndex (1,2,4),true,(54217/500000)⟩⟩, .regular ⟨.polynomial 69,[11, 261, 276, 262, 32],⟨areaIndex (3,5,9),true,(120617/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(120617/1000000)⟩, ⟨areaIndex (1,2,4),true,(54217/500000)⟩, ⟨areaIndex (1,2,5),true,(111777/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(64659/200000)⟩, ⟨areaIndex (2,4,9),true,(13683/31250)⟩, ⟨areaIndex (2,4,5),true,(69859/200000)⟩,
   ⟨areaIndex (2,3,4),true,(410149/1000000)⟩, ⟨areaIndex (0,3,4),true,(4879/15625)⟩, ⟨areaIndex (0,1,4),true,(366447/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(5667/8000)⟩, ⟨areaIndex (2,3,5),true,(5667/8000)⟩, ⟨areaIndex (1,5,9),true,(36763/50000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 53,[23, 252, 11, 254, 20],⟨areaIndex (1,5,8),true,(2807/15625)⟩⟩, .regular ⟨.polynomial 70,[11, 253, 14, 1, 31],⟨areaIndex (3,5,8),true,(49301/500000)⟩⟩,
   .regular ⟨.polynomial 54,[51, 254, 11, 256, 22],⟨areaIndex (2,5,8),true,(6541/40000)⟩⟩, .regular ⟨.polynomial 8,[8, 281, 260, 287, 270, 15, 36],⟨areaIndex (2,5,7),true,(198571/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[4, 286, 13, 282, 273, 27, 204],⟨areaIndex (1,7,9),true,(111343/1000000)⟩⟩, .regular ⟨.polynomial 72,[8, 271, 259, 11, 3, 272, 36],⟨areaIndex (3,7,8),true,(136757/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[260, 10, 258, 273, 41, 272, 37],⟨areaIndex (7,8,9),true,(140137/1000000)⟩⟩, .regular ⟨.polynomial 19,[291, 42, 285, 16, 289, 7, 252],⟨areaIndex (2,3,7),true,(109977/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[14, 43, 271, 34, 13, 267, 208],⟨areaIndex (4,7,9),true,(98381/500000)⟩⟩, .regular ⟨.polynomial 21,[33, 294, 4],⟨areaIndex (0,1,9),true,(402169/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[284, 9, 266],⟨areaIndex (1,4,5),true,(22853/62500)⟩⟩, .regular ⟨.polynomial 27,[33, 6, 4],⟨areaIndex (1,8,9),true,(38689/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(38689/100000)⟩, ⟨areaIndex (1,4,5),true,(22853/62500)⟩, ⟨areaIndex (0,1,9),true,(402169/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(98381/500000)⟩, ⟨areaIndex (2,3,7),true,(109977/1000000)⟩, ⟨areaIndex (7,8,9),true,(140137/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(136757/1000000)⟩, ⟨areaIndex (1,7,9),true,(111343/1000000)⟩, ⟨areaIndex (2,5,7),true,(198571/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(6541/40000)⟩, ⟨areaIndex (3,5,8),true,(49301/500000)⟩, ⟨areaIndex (1,5,8),true,(2807/15625)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 60,[4, 279, 30],⟨areaIndex (2,3,4),true,(205517/500000)⟩⟩, .regular ⟨.polynomial 61,[279, 10, 269],⟨areaIndex (2,4,5),true,(13981/40000)⟩⟩,
   .regular ⟨.polynomial 29,[281, 40, 5],⟨areaIndex (2,4,9),true,(220221/500000)⟩⟩, .regular ⟨.polynomial 62,[40, 41, 8],⟨areaIndex (2,8,9),true,(199671/500000)⟩⟩,
   .regular ⟨.polynomial 31,[14, 10, 270],⟨areaIndex (3,5,7),true,(328359/1000000)⟩⟩, .regular ⟨.polynomial 32,[271, 269, 10],⟨areaIndex (5,7,9),true,(326137/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[25],⟨areaIndex (0,1,3),false,(10746/15625)⟩⟩, .regular ⟨.polynomial 34,[27],⟨areaIndex (1,3,4),false,(633553/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[6],⟨areaIndex (2,4,9),false,(26019/40000)⟩⟩, .regular ⟨.polynomial 35,[6],⟨areaIndex (2,4,5),false,(279779/500000)⟩⟩,
   .regular ⟨.polynomial 36,[49],⟨areaIndex (2,5,9),false,(863553/1000000)⟩⟩, .regular ⟨.polynomial 36,[32],⟨areaIndex (4,5,9),false,(2333/8000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(2333/8000)⟩, ⟨areaIndex (2,5,9),false,(863553/1000000)⟩, ⟨areaIndex (2,4,5),false,(279779/500000)⟩,
   ⟨areaIndex (2,4,9),false,(26019/40000)⟩, ⟨areaIndex (1,3,4),false,(633553/1000000)⟩, ⟨areaIndex (0,1,3),false,(10746/15625)⟩,
   ⟨areaIndex (5,7,9),true,(326137/1000000)⟩, ⟨areaIndex (3,5,7),true,(328359/1000000)⟩, ⟨areaIndex (2,8,9),true,(199671/500000)⟩,
   ⟨areaIndex (2,4,9),true,(220221/500000)⟩, ⟨areaIndex (2,4,5),true,(13981/40000)⟩, ⟨areaIndex (2,3,4),true,(205517/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.support 68 ⟨areaIndex (5,7,9), areaIndex (4,5,7), areaIndex (4,7,9), (1023/1000)⟩ [6, 45] ⟨areaIndex (4,7,9),true,(499/2500)⟩, .support 37 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [282, 45] ⟨areaIndex (4,5,9),true,(138921/1000000)⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[273, 9, 49, 304, 307, 295, 35],⟨areaIndex (2,7,9),true,(150799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[273, 283, 26, 301, 309, 294, 23],⟨areaIndex (2,7,8),true,(109109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[7, 3, 1, 295, 327, 36, 18],⟨areaIndex (0,1,7),true,(40119/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[8, 4, 2, 296, 31, 18, 40],⟨areaIndex (1,5,7),true,(64943/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[9, 5, 3, 297, 44, 304, 18],⟨areaIndex (1,7,8),true,(34303/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[10, 6, 4, 298, 9, 7],⟨areaIndex (4,5,7),false,(39153/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[11, 7, 5, 299, 9, 6],⟨areaIndex (5,7,9),false,(507687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[10, 15, 6, 29, 10],⟨areaIndex (2,5,7),false,(386617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[11, 16, 7, 30, 21, 297, 296],⟨areaIndex (3,4,7),true,(213111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[12, 287, 19, 32, 22, 298, 297],⟨areaIndex (3,4,8),true,(509/4000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(509/4000)⟩, ⟨areaIndex (3,4,7),true,(213111/1000000)⟩, ⟨areaIndex (2,5,7),false,(386617/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(507687/1000000)⟩, ⟨areaIndex (4,5,7),false,(39153/100000)⟩, ⟨areaIndex (1,7,8),true,(34303/250000)⟩,
   ⟨areaIndex (1,5,7),true,(64943/250000)⟩, ⟨areaIndex (0,1,7),true,(40119/200000)⟩, ⟨areaIndex (2,7,8),true,(109109/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(150799/1000000)⟩, ⟨areaIndex (4,5,9),true,(138921/1000000)⟩, ⟨areaIndex (4,7,9),true,(499/2500)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[13, 288, 20, 33, 46, 36],⟨areaIndex (3,5,8),true,(12391/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[5, 291, 292, 293, 45, 333, 8],⟨areaIndex (0,1,8),true,(45877/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[6, 292, 293, 294, 39, 40, 320],⟨areaIndex (1,2,8),true,(50563/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[6, 32, 291, 293, 35, 48],⟨areaIndex (2,5,8),true,(166137/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 294],⟨areaIndex (1,3,5),true,(368531/500000)⟩⟩, .regular ⟨.polynomial 40,[10, 295],⟨areaIndex (1,5,9),true,(368531/500000)⟩⟩,
   .regular ⟨.polynomial 63,[14, 296],⟨areaIndex (2,3,5),true,(708959/1000000)⟩⟩, .regular ⟨.polynomial 41,[15, 297],⟨areaIndex (2,5,9),true,(708959/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 332, 318],⟨areaIndex (0,1,4),true,(92377/250000)⟩⟩, .regular ⟨.polynomial 45,[336, 333, 9],⟨areaIndex (0,3,4),true,(1253/4000)⟩⟩,
   .regular ⟨.polynomial 0,[38, 313, 11],⟨areaIndex (2,3,4),true,(52011/125000)⟩⟩, .regular ⟨.polynomial 47,[313, 7, 303],⟨areaIndex (2,4,5),true,(352137/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(352137/1000000)⟩, ⟨areaIndex (2,3,4),true,(52011/125000)⟩, ⟨areaIndex (0,3,4),true,(1253/4000)⟩,
   ⟨areaIndex (0,1,4),true,(92377/250000)⟩, ⟨areaIndex (2,5,9),true,(708959/1000000)⟩, ⟨areaIndex (2,3,5),true,(708959/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(368531/500000)⟩, ⟨areaIndex (1,3,5),true,(368531/500000)⟩, ⟨areaIndex (2,5,8),true,(166137/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(50563/500000)⟩, ⟨areaIndex (0,1,8),true,(45877/250000)⟩, ⟨areaIndex (3,5,8),true,(12391/125000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 48,[315, 21, 23],⟨areaIndex (2,4,9),true,(443399/1000000)⟩⟩, .regular ⟨.polynomial 49,[12, 43, 303],⟨areaIndex (3,5,7),true,(65777/200000)⟩⟩,
   .regular ⟨.polynomial 65,[349, 9, 346, 334, 31],⟨areaIndex (1,2,5),true,(28061/250000)⟩⟩, .regular ⟨.polynomial 71,[0, 318, 333, 3, 17],⟨areaIndex (1,2,4),true,(22341/200000)⟩⟩,
   .regular ⟨.polynomial 69,[11, 314, 329, 315, 32],⟨areaIndex (3,5,9),true,(24369/200000)⟩⟩, .regular ⟨.polynomial 53,[23, 305, 11, 307, 20],⟨areaIndex (1,5,8),true,(182603/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[11, 306, 14, 1, 31],⟨areaIndex (3,5,8),true,(6237/62500)⟩⟩, .regular ⟨.polynomial 54,[51, 307, 11, 309, 22],⟨areaIndex (2,5,8),true,(41561/250000)⟩⟩,
   .regular ⟨.polynomial 8,[8, 334, 313, 340, 323, 15, 36],⟨areaIndex (2,5,7),true,(200839/1000000)⟩⟩, .regular ⟨.polynomial 55,[4, 339, 13, 335, 326, 27, 257],⟨areaIndex (1,7,9),true,(111823/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[8, 324, 312, 11, 3, 325, 36],⟨areaIndex (3,7,8),true,(70201/500000)⟩⟩, .regular ⟨.polynomial 67,[313, 10, 311, 326, 41, 325, 37],⟨areaIndex (7,8,9),true,(28671/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(28671/200000)⟩, ⟨areaIndex (3,7,8),true,(70201/500000)⟩, ⟨areaIndex (1,7,9),true,(111823/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(200839/1000000)⟩, ⟨areaIndex (2,5,8),true,(41561/250000)⟩, ⟨areaIndex (3,5,8),true,(6237/62500)⟩,
   ⟨areaIndex (1,5,8),true,(182603/1000000)⟩, ⟨areaIndex (3,5,9),true,(24369/200000)⟩, ⟨areaIndex (1,2,4),true,(22341/200000)⟩,
   ⟨areaIndex (1,2,5),true,(28061/250000)⟩, ⟨areaIndex (3,5,7),true,(65777/200000)⟩, ⟨areaIndex (2,4,9),true,(443399/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 19,[344, 42, 338, 16, 342, 7, 305],⟨areaIndex (2,3,7),true,(110569/1000000)⟩⟩, .regular ⟨.polynomial 73,[9, 43, 328, 19, 343, 35, 38],⟨areaIndex (1,4,7),true,(68263/500000)⟩⟩,
   .regular ⟨.polynomial 59,[15, 44, 325, 35, 14, 321, 262],⟨areaIndex (4,7,9),true,(6287/31250)⟩⟩, .regular ⟨.polynomial 21,[34, 348, 5],⟨areaIndex (0,1,9),true,(202709/500000)⟩⟩,
   .regular ⟨.polynomial 74,[355, 351, 9],⟨areaIndex (0,3,5),true,(8931/31250)⟩⟩, .regular ⟨.polynomial 75,[343, 3, 30],⟨areaIndex (1,3,4),true,(442637/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[340, 12, 322],⟨areaIndex (1,4,5),true,(368603/1000000)⟩⟩, .regular ⟨.polynomial 27,[36, 9, 7],⟨areaIndex (1,8,9),true,(39239/100000)⟩⟩,
   .regular ⟨.polynomial 60,[7, 335, 33],⟨areaIndex (2,3,4),true,(10417/25000)⟩⟩, .regular ⟨.polynomial 61,[335, 13, 325],⟨areaIndex (2,4,5),true,(88061/250000)⟩⟩,
   .regular ⟨.polynomial 29,[337, 43, 7],⟨areaIndex (2,4,9),true,(444983/1000000)⟩⟩, .regular ⟨.polynomial 62,[43, 44, 11],⟨areaIndex (2,8,9),true,(403263/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(403263/1000000)⟩, ⟨areaIndex (2,4,9),true,(444983/1000000)⟩, ⟨areaIndex (2,4,5),true,(88061/250000)⟩,
   ⟨areaIndex (2,3,4),true,(10417/25000)⟩, ⟨areaIndex (1,8,9),true,(39239/100000)⟩, ⟨areaIndex (1,4,5),true,(368603/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(442637/1000000)⟩, ⟨areaIndex (0,3,5),true,(8931/31250)⟩, ⟨areaIndex (0,1,9),true,(202709/500000)⟩,
   ⟨areaIndex (4,7,9),true,(6287/31250)⟩, ⟨areaIndex (1,4,7),true,(68263/500000)⟩, ⟨areaIndex (2,3,7),true,(110569/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 31,[17, 13, 326],⟨areaIndex (3,5,7),true,(166597/500000)⟩⟩, .regular ⟨.polynomial 32,[327, 325, 13],⟨areaIndex (5,7,9),true,(65871/200000)⟩⟩,
   .regular ⟨.polynomial 33,[28],⟨areaIndex (0,1,3),false,(2747/4000)⟩⟩, .regular ⟨.polynomial 34,[9],⟨areaIndex (0,1,4),false,(557363/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[31],⟨areaIndex (1,3,4),false,(157623/250000)⟩⟩, .regular ⟨.polynomial 35,[7],⟨areaIndex (2,4,9),false,(161939/250000)⟩⟩,
   .regular ⟨.polynomial 35,[7],⟨areaIndex (2,4,5),false,(555017/1000000)⟩⟩, .regular ⟨.polynomial 36,[53],⟨areaIndex (2,5,9),false,(861079/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[36],⟨areaIndex (4,5,9),false,(291041/1000000)⟩⟩, .support 68 ⟨areaIndex (5,7,9), areaIndex (4,5,7), areaIndex (4,7,9), (1023/1000)⟩ [7, 49] ⟨areaIndex (4,7,9),true,(203301/1000000)⟩,
   .support 37 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [339, 49] ⟨areaIndex (4,5,9),true,(140539/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[7, 357, 371, 45, 8, 6],⟨areaIndex (1,3,8),false,(553639/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(553639/1000000)⟩, ⟨areaIndex (4,5,9),true,(140539/1000000)⟩, ⟨areaIndex (4,7,9),true,(203301/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(291041/1000000)⟩, ⟨areaIndex (2,5,9),false,(861079/1000000)⟩, ⟨areaIndex (2,4,5),false,(555017/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(161939/250000)⟩, ⟨areaIndex (1,3,4),false,(157623/250000)⟩, ⟨areaIndex (0,1,4),false,(557363/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(2747/4000)⟩, ⟨areaIndex (5,7,9),true,(65871/200000)⟩, ⟨areaIndex (3,5,7),true,(166597/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[331, 11, 54, 362, 365, 353, 40],⟨areaIndex (2,7,9),true,(75427/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[1, 26, 54, 363, 381, 20, 372],⟨areaIndex (0,5,7),true,(7039/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[332, 342, 32, 360, 368, 353, 29],⟨areaIndex (2,7,8),true,(21891/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[9, 5, 2, 354, 386, 42, 23],⟨areaIndex (0,1,7),true,(202249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[10, 6, 3, 355, 37, 21, 46],⟨areaIndex (1,5,7),true,(261653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[11, 7, 4, 356, 50, 363, 21],⟨areaIndex (1,7,8),true,(69267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[12, 8, 5, 357, 11, 9],⟨areaIndex (4,5,7),false,(387861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[13, 9, 6, 358, 11, 8],⟨areaIndex (5,7,9),false,(126047/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[12, 18, 7, 35, 12],⟨areaIndex (2,5,7),false,(38087/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[13, 19, 8, 36, 24, 356, 355],⟨areaIndex (3,4,7),true,(54201/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[14, 346, 22, 38, 25, 357, 356],⟨areaIndex (3,4,8),true,(63979/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[15, 347, 23, 39, 52, 42],⟨areaIndex (3,5,8),true,(50047/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(50047/500000)⟩, ⟨areaIndex (3,4,8),true,(63979/500000)⟩, ⟨areaIndex (3,4,7),true,(54201/250000)⟩,
   ⟨areaIndex (2,5,7),false,(38087/100000)⟩, ⟨areaIndex (5,7,9),false,(126047/250000)⟩, ⟨areaIndex (4,5,7),false,(387861/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(69267/500000)⟩, ⟨areaIndex (1,5,7),true,(261653/1000000)⟩, ⟨areaIndex (0,1,7),true,(202249/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(21891/200000)⟩, ⟨areaIndex (0,5,7),true,(7039/50000)⟩, ⟨areaIndex (2,7,9),true,(75427/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[5, 350, 351, 352, 51, 392, 8],⟨areaIndex (0,1,8),true,(37099/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[6, 351, 352, 353, 45, 46, 379],⟨areaIndex (1,2,8),true,(102099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[6, 38, 350, 352, 41, 54],⟨areaIndex (2,5,8),true,(20977/125000)⟩⟩, .regular ⟨.polynomial 39,[9, 353],⟨areaIndex (1,3,5),true,(46149/62500)⟩⟩,
   .regular ⟨.polynomial 40,[10, 354],⟨areaIndex (1,5,9),true,(46149/62500)⟩⟩, .regular ⟨.polynomial 63,[14, 355],⟨areaIndex (2,3,5),true,(141861/200000)⟩⟩,
   .regular ⟨.polynomial 41,[15, 356],⟨areaIndex (2,5,9),true,(141861/200000)⟩⟩, .regular ⟨.polynomial 43,[6, 391, 377],⟨areaIndex (0,1,4),true,(74299/200000)⟩⟩,
   .regular ⟨.polynomial 45,[395, 392, 9],⟨areaIndex (0,3,4),true,(156979/500000)⟩⟩, .regular ⟨.polynomial 0,[44, 372, 11],⟨areaIndex (2,3,4),true,(420373/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[372, 7, 362],⟨areaIndex (2,4,5),true,(44227/125000)⟩⟩, .regular ⟨.polynomial 48,[374, 22, 25],⟨areaIndex (2,4,9),true,(89431/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(89431/200000)⟩, ⟨areaIndex (2,4,5),true,(44227/125000)⟩, ⟨areaIndex (2,3,4),true,(420373/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(156979/500000)⟩, ⟨areaIndex (0,1,4),true,(74299/200000)⟩, ⟨areaIndex (2,5,9),true,(141861/200000)⟩,
   ⟨areaIndex (2,3,5),true,(141861/200000)⟩, ⟨areaIndex (1,5,9),true,(46149/62500)⟩, ⟨areaIndex (1,3,5),true,(46149/62500)⟩,
   ⟨areaIndex (2,5,8),true,(20977/125000)⟩, ⟨areaIndex (1,2,8),true,(102099/1000000)⟩, ⟨areaIndex (0,1,8),true,(37099/200000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 49,[12, 49, 362],⟨areaIndex (3,5,7),true,(41687/125000)⟩⟩, .regular ⟨.polynomial 65,[408, 9, 405, 393, 34],⟨areaIndex (1,2,5),true,(56293/500000)⟩⟩,
   .regular ⟨.polynomial 71,[0, 377, 392, 3, 17],⟨areaIndex (1,2,4),true,(22777/200000)⟩⟩, .regular ⟨.polynomial 69,[11, 373, 388, 374, 34],⟨areaIndex (3,5,9),true,(15329/125000)⟩⟩,
   .regular ⟨.polynomial 53,[23, 364, 11, 366, 20],⟨areaIndex (1,5,8),true,(184461/1000000)⟩⟩, .regular ⟨.polynomial 70,[11, 365, 14, 1, 33],⟨areaIndex (3,5,8),true,(100507/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[57, 366, 11, 368, 22],⟨areaIndex (2,5,8),true,(4197/25000)⟩⟩, .regular ⟨.polynomial 8,[8, 393, 372, 399, 382, 15, 38],⟨areaIndex (2,5,7),true,(202257/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[4, 398, 13, 394, 385, 27, 316],⟨areaIndex (1,7,9),true,(28033/250000)⟩⟩, .regular ⟨.polynomial 72,[8, 383, 371, 11, 3, 384, 38],⟨areaIndex (3,7,8),true,(143161/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[372, 10, 370, 385, 44, 384, 39],⟨areaIndex (7,8,9),true,(145697/1000000)⟩⟩, .regular ⟨.polynomial 76,[15, 373, 393, 33, 407, 30, 28],⟨areaIndex (0,1,8),true,(185569/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(185569/1000000)⟩, ⟨areaIndex (7,8,9),true,(145697/1000000)⟩, ⟨areaIndex (3,7,8),true,(143161/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(28033/250000)⟩, ⟨areaIndex (2,5,7),true,(202257/1000000)⟩, ⟨areaIndex (2,5,8),true,(4197/25000)⟩,
   ⟨areaIndex (3,5,8),true,(100507/1000000)⟩, ⟨areaIndex (1,5,8),true,(184461/1000000)⟩, ⟨areaIndex (3,5,9),true,(15329/125000)⟩,
   ⟨areaIndex (1,2,4),true,(22777/200000)⟩, ⟨areaIndex (1,2,5),true,(56293/500000)⟩, ⟨areaIndex (3,5,7),true,(41687/125000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 19,[404, 46, 398, 17, 402, 8, 365],⟨areaIndex (2,3,7),true,(22197/200000)⟩⟩, .regular ⟨.polynomial 73,[10, 47, 388, 20, 403, 38, 41],⟨areaIndex (1,4,7),true,(138487/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[11, 374, 396, 19, 24, 39, 367],⟨areaIndex (2,4,8),true,(46709/500000)⟩⟩, .regular ⟨.polynomial 59,[17, 49, 386, 38, 16, 382, 323],⟨areaIndex (4,7,9),true,(102197/500000)⟩⟩,
   .regular ⟨.polynomial 78,[4, 412, 398],⟨areaIndex (0,1,4),true,(371569/1000000)⟩⟩, .regular ⟨.polynomial 21,[37, 410, 8],⟨areaIndex (0,1,9),true,(407381/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[417, 413, 12],⟨areaIndex (0,3,5),true,(286507/1000000)⟩⟩, .regular ⟨.polynomial 75,[405, 5, 33],⟨areaIndex (1,3,4),true,(448291/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[402, 15, 384],⟨areaIndex (1,4,5),true,(370461/1000000)⟩⟩, .regular ⟨.polynomial 27,[39, 12, 10],⟨areaIndex (1,8,9),true,(396363/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[9, 397, 36],⟨areaIndex (2,3,4),true,(420789/1000000)⟩⟩, .regular ⟨.polynomial 61,[8, 16, 387],⟨areaIndex (2,4,5),true,(177149/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(177149/500000)⟩, ⟨areaIndex (2,3,4),true,(420789/1000000)⟩, ⟨areaIndex (1,8,9),true,(396363/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(370461/1000000)⟩, ⟨areaIndex (1,3,4),true,(448291/1000000)⟩, ⟨areaIndex (0,3,5),true,(286507/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(407381/1000000)⟩, ⟨areaIndex (0,1,4),true,(371569/1000000)⟩, ⟨areaIndex (4,7,9),true,(102197/500000)⟩,
   ⟨areaIndex (2,4,8),true,(46709/500000)⟩, ⟨areaIndex (1,4,7),true,(138487/1000000)⟩, ⟨areaIndex (2,3,7),true,(22197/200000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 29,[399, 47, 8],⟨areaIndex (2,4,9),true,(56031/125000)⟩⟩, .regular ⟨.polynomial 62,[46, 48, 14],⟨areaIndex (2,8,9),true,(203003/500000)⟩⟩,
   .regular ⟨.polynomial 31,[20, 16, 388],⟨areaIndex (3,5,7),true,(84167/250000)⟩⟩, .regular ⟨.polynomial 32,[389, 387, 16],⟨areaIndex (5,7,9),true,(331697/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[31],⟨areaIndex (0,1,3),false,(343021/500000)⟩⟩, .regular ⟨.polynomial 34,[9],⟨areaIndex (0,1,4),false,(551709/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[13],⟨areaIndex (1,3,4),false,(628431/1000000)⟩⟩, .regular ⟨.polynomial 35,[7],⟨areaIndex (2,4,9),false,(322851/500000)⟩⟩,
   .regular ⟨.polynomial 35,[7],⟨areaIndex (2,4,5),false,(68969/125000)⟩⟩, .regular ⟨.polynomial 36,[58],⟨areaIndex (2,5,9),false,(859461/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[39],⟨areaIndex (4,5,9),false,(58139/200000)⟩⟩, .support 68 ⟨areaIndex (5,7,9), areaIndex (4,5,7), areaIndex (4,7,9), (1023/1000)⟩ [7, 52] ⟨areaIndex (4,7,9),true,(205937/1000000)⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(205937/1000000)⟩, ⟨areaIndex (4,5,9),false,(58139/200000)⟩, ⟨areaIndex (2,5,9),false,(859461/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(68969/125000)⟩, ⟨areaIndex (2,4,9),false,(322851/500000)⟩, ⟨areaIndex (1,3,4),false,(628431/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(551709/1000000)⟩, ⟨areaIndex (0,1,3),false,(343021/500000)⟩, ⟨areaIndex (5,7,9),true,(331697/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(84167/250000)⟩, ⟨areaIndex (2,8,9),true,(203003/500000)⟩, ⟨areaIndex (2,4,9),true,(56031/125000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.support 37 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [401, 52] ⟨areaIndex (4,5,9),true,(70747/500000)⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[7, 419, 433, 25, 8, 6],⟨areaIndex (1,3,8),false,(551021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[8, 420, 434, 26, 41, 18],⟨areaIndex (3,4,8),true,(12849/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[394, 12, 58, 425, 428, 416, 44],⟨areaIndex (2,7,9),true,(75443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[2, 30, 58, 426, 444, 21, 435],⟨areaIndex (0,5,7),true,(2833/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[395, 405, 36, 423, 431, 416, 33],⟨areaIndex (2,7,8),true,(109671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[10, 6, 2, 417, 449, 25, 24],⟨areaIndex (0,1,7),true,(1627/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[11, 7, 3, 418, 41, 22, 50],⟨areaIndex (1,5,7),true,(131489/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[12, 8, 4, 419, 54, 426, 22],⟨areaIndex (1,7,8),true,(27919/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[13, 9, 5, 420, 12, 10],⟨areaIndex (4,5,7),false,(385221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[14, 10, 6, 421, 12, 9],⟨areaIndex (5,7,9),false,(501773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[13, 19, 7, 39, 13],⟨areaIndex (2,5,7),false,(188439/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(188439/500000)⟩, ⟨areaIndex (5,7,9),false,(501773/1000000)⟩, ⟨areaIndex (4,5,7),false,(385221/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(27919/200000)⟩, ⟨areaIndex (1,5,7),true,(131489/500000)⟩, ⟨areaIndex (0,1,7),true,(1627/8000)⟩,
   ⟨areaIndex (2,7,8),true,(109671/1000000)⟩, ⟨areaIndex (0,5,7),true,(2833/20000)⟩, ⟨areaIndex (2,7,9),true,(75443/500000)⟩,
   ⟨areaIndex (3,4,8),true,(12849/100000)⟩, ⟨areaIndex (1,3,8),false,(551021/1000000)⟩, ⟨areaIndex (4,5,9),true,(70747/500000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[14, 20, 8, 40, 25, 419, 418],⟨areaIndex (3,4,7),true,(43901/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[15, 409, 23, 42, 55, 45],⟨areaIndex (3,5,8),true,(20141/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[4, 412, 413, 414, 33, 454, 7],⟨areaIndex (0,1,8),true,(93449/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 413, 414, 415, 48, 49, 441],⟨areaIndex (1,2,8),true,(10277/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[5, 41, 412, 414, 44, 57],⟨areaIndex (2,5,8),true,(168951/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 415],⟨areaIndex (1,3,5),true,(147889/200000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 416],⟨areaIndex (1,5,9),true,(147889/200000)⟩⟩, .regular ⟨.polynomial 63,[13, 417],⟨areaIndex (2,3,5),true,(709521/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[14, 418],⟨areaIndex (2,5,9),true,(709521/1000000)⟩⟩, .regular ⟨.polynomial 43,[6, 453, 439],⟨areaIndex (0,1,4),true,(186449/500000)⟩⟩,
   .regular ⟨.polynomial 45,[457, 454, 19],⟨areaIndex (0,3,4),true,(31449/100000)⟩⟩, .regular ⟨.polynomial 46,[445, 45, 10],⟨areaIndex (1,3,4),true,(28187/62500)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(28187/62500)⟩, ⟨areaIndex (0,3,4),true,(31449/100000)⟩, ⟨areaIndex (0,1,4),true,(186449/500000)⟩,
   ⟨areaIndex (2,5,9),true,(709521/1000000)⟩, ⟨areaIndex (2,3,5),true,(709521/1000000)⟩, ⟨areaIndex (1,5,9),true,(147889/200000)⟩,
   ⟨areaIndex (1,3,5),true,(147889/200000)⟩, ⟨areaIndex (2,5,8),true,(168951/1000000)⟩, ⟨areaIndex (1,2,8),true,(10277/100000)⟩,
   ⟨areaIndex (0,1,8),true,(93449/500000)⟩, ⟨areaIndex (3,5,8),true,(20141/200000)⟩, ⟨areaIndex (3,4,7),true,(43901/200000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 0,[47, 435, 11],⟨areaIndex (2,3,4),true,(42349/100000)⟩⟩, .regular ⟨.polynomial 47,[46, 8, 425],⟨areaIndex (2,4,5),true,(355369/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[437, 22, 26],⟨areaIndex (2,4,9),true,(449823/1000000)⟩⟩, .regular ⟨.polynomial 49,[13, 53, 425],⟨areaIndex (3,5,7),true,(168433/500000)⟩⟩,
   .regular ⟨.polynomial 65,[471, 10, 468, 456, 35],⟨areaIndex (1,2,5),true,(56423/500000)⟩⟩, .regular ⟨.polynomial 71,[0, 440, 455, 3, 17],⟨areaIndex (1,2,4),true,(57769/500000)⟩⟩,
   .regular ⟨.polynomial 69,[12, 436, 451, 437, 35],⟨areaIndex (3,5,9),true,(123191/1000000)⟩⟩, .regular ⟨.polynomial 3,[8, 449, 463, 7, 37],⟨areaIndex (3,4,8),true,(25807/200000)⟩⟩,
   .regular ⟨.polynomial 53,[24, 428, 13, 430, 21],⟨areaIndex (1,5,8),true,(185791/1000000)⟩⟩, .regular ⟨.polynomial 70,[13, 429, 16, 2, 35],⟨areaIndex (3,5,8),true,(1578/15625)⟩⟩,
   .regular ⟨.polynomial 54,[62, 430, 13, 432, 23],⟨areaIndex (2,5,8),true,(168991/1000000)⟩⟩, .regular ⟨.polynomial 79,[460, 4, 16, 448, 37],⟨areaIndex (1,3,9),true,(93343/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(93343/1000000)⟩, ⟨areaIndex (2,5,8),true,(168991/1000000)⟩, ⟨areaIndex (3,5,8),true,(1578/15625)⟩,
   ⟨areaIndex (1,5,8),true,(185791/1000000)⟩, ⟨areaIndex (3,4,8),true,(25807/200000)⟩, ⟨areaIndex (3,5,9),true,(123191/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(57769/500000)⟩, ⟨areaIndex (1,2,5),true,(56423/500000)⟩, ⟨areaIndex (3,5,7),true,(168433/500000)⟩,
   ⟨areaIndex (2,4,9),true,(449823/1000000)⟩, ⟨areaIndex (2,4,5),true,(355369/1000000)⟩, ⟨areaIndex (2,3,4),true,(42349/100000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 8,[10, 458, 437, 464, 447, 18, 41],⟨areaIndex (2,5,7),true,(203307/1000000)⟩⟩, .regular ⟨.polynomial 55,[6, 463, 16, 459, 450, 29, 381],⟨areaIndex (1,7,9),true,(112347/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[10, 59, 436, 13, 4, 449, 41],⟨areaIndex (3,7,8),true,(72719/500000)⟩⟩, .regular ⟨.polynomial 67,[437, 12, 435, 450, 47, 60, 42],⟨areaIndex (7,8,9),true,(29531/200000)⟩⟩,
   .regular ⟨.polynomial 76,[18, 438, 458, 35, 472, 32, 30],⟨areaIndex (0,1,8),true,(18771/100000)⟩⟩, .regular ⟨.polynomial 19,[469, 49, 463, 20, 467, 10, 430],⟨areaIndex (2,3,7),true,(111283/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[12, 50, 453, 23, 468, 41, 44],⟨areaIndex (1,4,7),true,(69957/500000)⟩⟩, .regular ⟨.polynomial 77,[13, 439, 461, 22, 27, 42, 432],⟨areaIndex (2,4,8),true,(46897/500000)⟩⟩,
   .regular ⟨.polynomial 59,[19, 52, 451, 40, 18, 447, 388],⟨areaIndex (4,7,9),true,(103391/500000)⟩⟩, .regular ⟨.polynomial 78,[4, 477, 463],⟨areaIndex (0,1,4),true,(37371/100000)⟩⟩,
   .regular ⟨.polynomial 21,[39, 475, 8],⟨areaIndex (0,1,9),true,(204361/500000)⟩⟩, .regular ⟨.polynomial 23,[482, 479, 15],⟨areaIndex (0,3,4),true,(63007/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(63007/200000)⟩, ⟨areaIndex (0,1,9),true,(204361/500000)⟩, ⟨areaIndex (0,1,4),true,(37371/100000)⟩,
   ⟨areaIndex (4,7,9),true,(103391/500000)⟩, ⟨areaIndex (2,4,8),true,(46897/500000)⟩, ⟨areaIndex (1,4,7),true,(69957/500000)⟩,
   ⟨areaIndex (2,3,7),true,(111283/1000000)⟩, ⟨areaIndex (0,1,8),true,(18771/100000)⟩, ⟨areaIndex (7,8,9),true,(29531/200000)⟩,
   ⟨areaIndex (3,7,8),true,(72719/500000)⟩, ⟨areaIndex (1,7,9),true,(112347/1000000)⟩, ⟨areaIndex (2,5,7),true,(203307/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 74,[483, 479, 14],⟨areaIndex (0,3,5),true,(17937/62500)⟩⟩, .regular ⟨.polynomial 75,[471, 6, 36],⟨areaIndex (1,3,4),true,(452419/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[468, 17, 450],⟨areaIndex (1,4,5),true,(371791/1000000)⟩⟩, .regular ⟨.polynomial 27,[42, 13, 11],⟨areaIndex (1,8,9),true,(399597/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[10, 463, 39],⟨areaIndex (2,3,4),true,(105947/250000)⟩⟩, .regular ⟨.polynomial 61,[9, 18, 453],⟨areaIndex (2,4,5),true,(71157/200000)⟩⟩,
   .regular ⟨.polynomial 29,[465, 50, 9],⟨areaIndex (2,4,9),true,(112667/250000)⟩⟩, .regular ⟨.polynomial 62,[49, 51, 15],⟨areaIndex (2,8,9),true,(102053/250000)⟩⟩,
   .regular ⟨.polynomial 31,[22, 17, 454],⟨areaIndex (3,5,7),true,(33943/100000)⟩⟩, .regular ⟨.polynomial 32,[455, 453, 17],⟨areaIndex (5,7,9),true,(66731/200000)⟩⟩,
   .regular ⟨.polynomial 33,[10],⟨areaIndex (0,1,3),false,(136993/200000)⟩⟩, .regular ⟨.polynomial 34,[9],⟨areaIndex (0,1,4),false,(547581/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(547581/1000000)⟩, ⟨areaIndex (0,1,3),false,(136993/200000)⟩, ⟨areaIndex (5,7,9),true,(66731/200000)⟩,
   ⟨areaIndex (3,5,7),true,(33943/100000)⟩, ⟨areaIndex (2,8,9),true,(102053/250000)⟩, ⟨areaIndex (2,4,9),true,(112667/250000)⟩,
   ⟨areaIndex (2,4,5),true,(71157/200000)⟩, ⟨areaIndex (2,3,4),true,(105947/250000)⟩, ⟨areaIndex (1,8,9),true,(399597/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(371791/1000000)⟩, ⟨areaIndex (1,3,4),true,(452419/1000000)⟩, ⟨areaIndex (0,3,5),true,(17937/62500)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 34,[14],⟨areaIndex (1,3,4),false,(62629/100000)⟩⟩, .regular ⟨.polynomial 35,[7],⟨areaIndex (2,4,9),false,(128843/200000)⟩⟩,
   .regular ⟨.polynomial 35,[7],⟨areaIndex (2,4,5),false,(137333/250000)⟩⟩, .regular ⟨.polynomial 36,[62],⟨areaIndex (2,5,9),false,(429253/500000)⟩⟩,
   .regular ⟨.polynomial 36,[43],⟨areaIndex (4,5,9),false,(290479/1000000)⟩⟩, .support 68 ⟨areaIndex (5,7,9), areaIndex (4,5,7), areaIndex (4,7,9), (1023/1000)⟩ [7, 55] ⟨areaIndex (4,7,9),true,(208013/1000000)⟩,
   .support 37 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [467, 55] ⟨areaIndex (4,5,9),true,(17769/125000)⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[7, 485, 499, 26, 8, 6],⟨areaIndex (1,3,8),false,(548519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[8, 486, 500, 27, 20, 18],⟨areaIndex (3,4,8),true,(65171/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[460, 12, 61, 491, 494, 482, 48],⟨areaIndex (2,7,9),true,(150907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[2, 31, 61, 492, 510, 21, 501],⟨areaIndex (0,5,7),true,(142369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[461, 471, 38, 489, 497, 482, 34],⟨areaIndex (2,7,8),true,(13729/125000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(13729/125000)⟩, ⟨areaIndex (0,5,7),true,(142369/1000000)⟩, ⟨areaIndex (2,7,9),true,(150907/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(65171/500000)⟩, ⟨areaIndex (1,3,8),false,(548519/1000000)⟩, ⟨areaIndex (4,5,9),true,(17769/125000)⟩,
   ⟨areaIndex (4,7,9),true,(208013/1000000)⟩, ⟨areaIndex (4,5,9),false,(290479/1000000)⟩, ⟨areaIndex (2,5,9),false,(429253/500000)⟩,
   ⟨areaIndex (2,4,5),false,(137333/250000)⟩, ⟨areaIndex (2,4,9),false,(128843/200000)⟩, ⟨areaIndex (1,3,4),false,(62629/100000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[10, 6, 2, 483, 515, 26, 25],⟨areaIndex (0,1,7),true,(102167/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[11, 7, 3, 484, 44, 22, 54],⟨areaIndex (1,5,7),true,(6599/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[12, 8, 4, 485, 58, 492, 22],⟨areaIndex (1,7,8),true,(28083/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[13, 9, 5, 486, 12, 10],⟨areaIndex (4,5,7),false,(383283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[14, 10, 6, 487, 12, 9],⟨areaIndex (5,7,9),false,(62521/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[13, 19, 7, 40, 13],⟨areaIndex (2,5,7),false,(46743/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[14, 20, 8, 41, 25, 485, 484],⟨areaIndex (3,4,7),true,(221559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[15, 475, 23, 44, 59, 48],⟨areaIndex (3,5,8),true,(10111/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[4, 478, 479, 480, 34, 520, 7],⟨areaIndex (0,1,8),true,(301/1600)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 479, 480, 481, 51, 52, 507],⟨areaIndex (1,2,8),true,(25821/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,1,5, true⟩,[5, 42, 478, 480, 8, 63],⟨areaIndex (1,5,8),true,(18657/100000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[6, 43, 479, 481, 46, 62],⟨areaIndex (2,5,8),true,(2652/15625)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(2652/15625)⟩, ⟨areaIndex (1,5,8),true,(18657/100000)⟩, ⟨areaIndex (1,2,8),true,(25821/250000)⟩,
   ⟨areaIndex (0,1,8),true,(301/1600)⟩, ⟨areaIndex (3,5,8),true,(10111/100000)⟩, ⟨areaIndex (3,4,7),true,(221559/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(46743/125000)⟩, ⟨areaIndex (5,7,9),false,(62521/125000)⟩, ⟨areaIndex (4,5,7),false,(383283/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(28083/200000)⟩, ⟨areaIndex (1,5,7),true,(6599/25000)⟩, ⟨areaIndex (0,1,7),true,(102167/500000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 39,[9, 482],⟨areaIndex (1,3,5),true,(148053/200000)⟩⟩, .regular ⟨.polynomial 40,[10, 483],⟨areaIndex (1,5,9),true,(148053/200000)⟩⟩,
   .regular ⟨.polynomial 63,[14, 484],⟨areaIndex (2,3,5),true,(354841/500000)⟩⟩, .regular ⟨.polynomial 41,[15, 485],⟨areaIndex (2,5,9),true,(354841/500000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 520, 506],⟨areaIndex (0,1,4),true,(2993/8000)⟩⟩, .regular ⟨.polynomial 45,[524, 521, 20],⟨areaIndex (0,3,4),true,(158171/500000)⟩⟩,
   .regular ⟨.polynomial 46,[512, 47, 11],⟨areaIndex (1,3,4),true,(454473/1000000)⟩⟩, .regular ⟨.polynomial 46,[30, 513, 12],⟨areaIndex (1,4,7),false,(311731/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[510, 9, 492],⟨areaIndex (1,4,5),true,(37257/100000)⟩⟩, .regular ⟨.polynomial 0,[51, 504, 14],⟨areaIndex (2,3,4),true,(212921/500000)⟩⟩,
   .regular ⟨.polynomial 47,[50, 10, 494],⟨areaIndex (2,4,5),true,(178261/500000)⟩⟩, .regular ⟨.polynomial 48,[506, 25, 29],⟨areaIndex (2,4,9),true,(5649/12500)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(5649/12500)⟩, ⟨areaIndex (2,4,5),true,(178261/500000)⟩, ⟨areaIndex (2,3,4),true,(212921/500000)⟩,
   ⟨areaIndex (1,4,5),true,(37257/100000)⟩, ⟨areaIndex (1,4,7),false,(311731/1000000)⟩, ⟨areaIndex (1,3,4),true,(454473/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(158171/500000)⟩, ⟨areaIndex (0,1,4),true,(2993/8000)⟩, ⟨areaIndex (2,5,9),true,(354841/500000)⟩,
   ⟨areaIndex (2,3,5),true,(354841/500000)⟩, ⟨areaIndex (1,5,9),true,(148053/200000)⟩, ⟨areaIndex (1,3,5),true,(148053/200000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 49,[16, 57, 494],⟨areaIndex (3,5,7),true,(84887/250000)⟩⟩, .regular ⟨.polynomial 65,[540, 12, 537, 525, 38],⟨areaIndex (1,2,5),true,(22627/200000)⟩⟩,
   .regular ⟨.polynomial 71,[0, 509, 524, 3, 20],⟨areaIndex (1,2,4),true,(116803/1000000)⟩⟩, .regular ⟨.polynomial 69,[14, 505, 63, 506, 38],⟨areaIndex (3,5,9),true,(24757/200000)⟩⟩,
   .regular ⟨.polynomial 3,[10, 518, 532, 9, 40],⟨areaIndex (3,4,8),true,(130913/1000000)⟩⟩, .regular ⟨.polynomial 81,[9, 38, 8, 512, 502],⟨areaIndex (1,2,4),false,(122397/250000)⟩⟩,
   .regular ⟨.polynomial 53,[28, 498, 16, 500, 25],⟨areaIndex (1,5,8),true,(186723/1000000)⟩⟩, .regular ⟨.polynomial 70,[16, 499, 19, 3, 39],⟨areaIndex (3,5,8),true,(2027/20000)⟩⟩,
   .regular ⟨.polynomial 54,[67, 500, 16, 502, 27],⟨areaIndex (2,5,8),true,(84879/500000)⟩⟩, .regular ⟨.polynomial 79,[530, 5, 19, 518, 41],⟨areaIndex (1,3,9),true,(117/1250)⟩⟩,
   .regular ⟨.polynomial 8,[28, 45, 11, 528, 517, 21, 507],⟨areaIndex (1,2,3),false,(236911/500000)⟩⟩, .regular ⟨.polynomial 8,[12, 529, 508, 535, 518, 22, 46],⟨areaIndex (2,5,7),true,(40859/200000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(40859/200000)⟩, ⟨areaIndex (1,2,3),false,(236911/500000)⟩, ⟨areaIndex (1,3,9),true,(117/1250)⟩,
   ⟨areaIndex (2,5,8),true,(84879/500000)⟩, ⟨areaIndex (3,5,8),true,(2027/20000)⟩, ⟨areaIndex (1,5,8),true,(186723/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(122397/250000)⟩, ⟨areaIndex (3,4,8),true,(130913/1000000)⟩, ⟨areaIndex (3,5,9),true,(24757/200000)⟩,
   ⟨areaIndex (1,2,4),true,(116803/1000000)⟩, ⟨areaIndex (1,2,5),true,(22627/200000)⟩, ⟨areaIndex (3,5,7),true,(84887/250000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 55,[8, 534, 20, 530, 521, 34, 452],⟨areaIndex (1,7,9),true,(4501/40000)⟩⟩, .regular ⟨.polynomial 72,[12, 65, 507, 15, 5, 520, 46],⟨areaIndex (3,7,8),true,(73613/500000)⟩⟩,
   .regular ⟨.polynomial 67,[508, 14, 506, 521, 52, 66, 47],⟨areaIndex (7,8,9),true,(149221/1000000)⟩⟩, .regular ⟨.polynomial 76,[22, 509, 529, 40, 543, 37, 35],⟨areaIndex (0,1,8),true,(189369/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[540, 54, 534, 24, 538, 12, 501],⟨areaIndex (2,3,7),true,(55771/500000)⟩⟩, .regular ⟨.polynomial 73,[14, 55, 524, 27, 539, 46, 49],⟨areaIndex (1,4,7),true,(28197/200000)⟩⟩,
   .regular ⟨.polynomial 77,[15, 510, 532, 26, 32, 47, 503],⟨areaIndex (2,4,8),true,(3763/40000)⟩⟩, .regular ⟨.polynomial 59,[21, 57, 522, 45, 20, 518, 459],⟨areaIndex (4,7,9),true,(104341/500000)⟩⟩,
   .regular ⟨.polynomial 78,[4, 548, 534],⟨areaIndex (0,1,4),true,(375369/1000000)⟩⟩, .regular ⟨.polynomial 23,[552, 549, 16],⟨areaIndex (0,3,4),true,(316913/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[553, 549, 14],⟨areaIndex (0,3,5),true,(5747/20000)⟩⟩, .regular ⟨.polynomial 75,[541, 5, 40],⟨areaIndex (1,3,4),true,(56943/125000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(56943/125000)⟩, ⟨areaIndex (0,3,5),true,(5747/20000)⟩, ⟨areaIndex (0,3,4),true,(316913/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(375369/1000000)⟩, ⟨areaIndex (4,7,9),true,(104341/500000)⟩, ⟨areaIndex (2,4,8),true,(3763/40000)⟩,
   ⟨areaIndex (1,4,7),true,(28197/200000)⟩, ⟨areaIndex (2,3,7),true,(55771/500000)⟩, ⟨areaIndex (0,1,8),true,(189369/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(149221/1000000)⟩, ⟨areaIndex (3,7,8),true,(73613/500000)⟩, ⟨areaIndex (1,7,9),true,(4501/40000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 25,[538, 17, 520],⟨areaIndex (1,4,5),true,(372723/1000000)⟩⟩, .regular ⟨.polynomial 27,[46, 12, 10],⟨areaIndex (1,8,9),true,(402161/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[9, 533, 43],⟨areaIndex (2,3,4),true,(426101/1000000)⟩⟩, .regular ⟨.polynomial 61,[8, 18, 523],⟨areaIndex (2,4,5),true,(356833/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[535, 54, 8],⟨areaIndex (2,4,9),true,(452589/1000000)⟩⟩, .regular ⟨.polynomial 62,[53, 55, 14],⟨areaIndex (2,8,9),true,(10249/25000)⟩⟩,
   .regular ⟨.polynomial 31,[22, 16, 524],⟨areaIndex (3,5,7),true,(42697/125000)⟩⟩, .regular ⟨.polynomial 32,[525, 523, 16],⟨areaIndex (5,7,9),true,(335221/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[10],⟨areaIndex (0,1,3),false,(683087/1000000)⟩⟩, .regular ⟨.polynomial 34,[9],⟨areaIndex (0,1,4),false,(68057/125000)⟩⟩,
   .regular ⟨.polynomial 34,[13],⟨areaIndex (1,3,4),false,(624631/1000000)⟩⟩, .regular ⟨.polynomial 35,[7],⟨areaIndex (2,4,9),false,(643167/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(643167/1000000)⟩, ⟨areaIndex (1,3,4),false,(624631/1000000)⟩, ⟨areaIndex (0,1,4),false,(68057/125000)⟩,
   ⟨areaIndex (0,1,3),false,(683087/1000000)⟩, ⟨areaIndex (5,7,9),true,(335221/1000000)⟩, ⟨areaIndex (3,5,7),true,(42697/125000)⟩,
   ⟨areaIndex (2,8,9),true,(10249/25000)⟩, ⟨areaIndex (2,4,9),true,(452589/1000000)⟩, ⟨areaIndex (2,4,5),true,(356833/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(426101/1000000)⟩, ⟨areaIndex (1,8,9),true,(402161/1000000)⟩, ⟨areaIndex (1,4,5),true,(372723/1000000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 35,[7],⟨areaIndex (2,4,5),false,(547411/1000000)⟩⟩, .regular ⟨.polynomial 36,[66],⟨areaIndex (2,5,9),false,(107231/125000)⟩⟩,
   .regular ⟨.polynomial 36,[46],⟨areaIndex (4,5,9),false,(145159/500000)⟩⟩, .support 68 ⟨areaIndex (5,7,9), areaIndex (4,5,7), areaIndex (4,7,9), (1023/1000)⟩ [7, 59] ⟨areaIndex (4,7,9),true,(1677/8000)⟩,
   .support 37 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [537, 59] ⟨areaIndex (4,5,9),true,(14259/100000)⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[7, 555, 569, 25, 8, 6],⟨areaIndex (1,3,8),false,(136519/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[8, 556, 570, 26, 20, 18],⟨areaIndex (3,4,8),true,(26389/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,2, true⟩,[8, 60, 25, 561, 32, 37],⟨areaIndex (1,2,7),false,(312371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[531, 13, 66, 562, 565, 553, 52],⟨areaIndex (2,7,9),true,(75461/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[3, 31, 66, 563, 581, 22, 572],⟨areaIndex (0,5,7),true,(71487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[532, 542, 39, 560, 568, 553, 34],⟨areaIndex (2,7,8),true,(54991/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[11, 7, 2, 554, 45, 22, 57],⟨areaIndex (1,5,7),true,(264729/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(264729/1000000)⟩, ⟨areaIndex (2,7,8),true,(54991/500000)⟩, ⟨areaIndex (0,5,7),true,(71487/500000)⟩,
   ⟨areaIndex (2,7,9),true,(75461/500000)⟩, ⟨areaIndex (1,2,7),false,(312371/1000000)⟩, ⟨areaIndex (3,4,8),true,(26389/200000)⟩,
   ⟨areaIndex (1,3,8),false,(136519/250000)⟩, ⟨areaIndex (4,5,9),true,(14259/100000)⟩, ⟨areaIndex (4,7,9),true,(1677/8000)⟩,
   ⟨areaIndex (4,5,9),false,(145159/500000)⟩, ⟨areaIndex (2,5,9),false,(107231/125000)⟩, ⟨areaIndex (2,4,5),false,(547411/1000000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[12, 8, 3, 555, 62, 562, 22],⟨areaIndex (1,7,8),true,(28211/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[13, 9, 4, 556, 12, 10],⟨areaIndex (4,5,7),false,(47723/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[14, 10, 5, 557, 12, 9],⟨areaIndex (5,7,9),false,(499049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[13, 19, 6, 39, 13],⟨areaIndex (2,5,7),false,(74341/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[14, 20, 7, 40, 25, 555, 554],⟨areaIndex (3,4,7),true,(44633/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[15, 545, 23, 44, 62, 49],⟨areaIndex (3,5,8),true,(12679/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 548, 549, 550, 51, 52, 576],⟨areaIndex (1,2,8),true,(51851/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[4, 40, 547, 549, 43, 63],⟨areaIndex (2,5,8),true,(170323/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 550],⟨areaIndex (1,3,5),true,(148181/200000)⟩⟩, .regular ⟨.polynomial 40,[8, 551],⟨areaIndex (1,5,9),true,(148181/200000)⟩⟩,
   .regular ⟨.polynomial 63,[11, 552],⟨areaIndex (2,3,5),true,(88729/125000)⟩⟩, .regular ⟨.polynomial 41,[12, 553],⟨areaIndex (2,5,9),true,(88729/125000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(88729/125000)⟩, ⟨areaIndex (2,3,5),true,(88729/125000)⟩, ⟨areaIndex (1,5,9),true,(148181/200000)⟩,
   ⟨areaIndex (1,3,5),true,(148181/200000)⟩, ⟨areaIndex (2,5,8),true,(170323/1000000)⟩, ⟨areaIndex (1,2,8),true,(51851/500000)⟩,
   ⟨areaIndex (3,5,8),true,(12679/125000)⟩, ⟨areaIndex (3,4,7),true,(44633/200000)⟩, ⟨areaIndex (2,5,7),false,(74341/200000)⟩,
   ⟨areaIndex (5,7,9),false,(499049/1000000)⟩, ⟨areaIndex (4,5,7),false,(47723/125000)⟩, ⟨areaIndex (1,7,8),true,(28211/200000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 45,[591, 588, 17],⟨areaIndex (0,3,4),true,(63589/200000)⟩⟩, .regular ⟨.polynomial 46,[579, 43, 8],⟨areaIndex (1,3,4),true,(9143/20000)⟩⟩,
   .regular ⟨.polynomial 82,[44, 49, 22],⟨areaIndex (1,4,9),true,(92627/200000)⟩⟩, .regular ⟨.polynomial 0,[46, 570, 10],⟨areaIndex (2,3,4),true,(427707/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[45, 8, 560],⟨areaIndex (2,4,5),true,(178699/500000)⟩⟩, .regular ⟨.polynomial 48,[572, 20, 25],⟨areaIndex (2,4,9),true,(453547/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 52, 560],⟨areaIndex (3,5,7),true,(170829/500000)⟩⟩, .regular ⟨.polynomial 65,[606, 10, 603, 591, 34],⟨areaIndex (1,2,5),true,(113533/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[0, 575, 590, 3, 16],⟨areaIndex (1,2,4),true,(58913/500000)⟩⟩, .regular ⟨.polynomial 69,[12, 571, 59, 572, 34],⟨areaIndex (3,5,9),true,(124247/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[9, 584, 598, 8, 36],⟨areaIndex (3,4,8),true,(33099/250000)⟩⟩, .regular ⟨.polynomial 53,[23, 563, 13, 565, 20],⟨areaIndex (1,5,8),true,(46851/250000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(46851/250000)⟩, ⟨areaIndex (3,4,8),true,(33099/250000)⟩, ⟨areaIndex (3,5,9),true,(124247/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(58913/500000)⟩, ⟨areaIndex (1,2,5),true,(113533/1000000)⟩, ⟨areaIndex (3,5,7),true,(170829/500000)⟩,
   ⟨areaIndex (2,4,9),true,(453547/1000000)⟩, ⟨areaIndex (2,4,5),true,(178699/500000)⟩, ⟨areaIndex (2,3,4),true,(427707/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(92627/200000)⟩, ⟨areaIndex (1,3,4),true,(9143/20000)⟩, ⟨areaIndex (0,3,4),true,(63589/200000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 70,[13, 564, 16, 2, 34],⟨areaIndex (3,5,8),true,(50811/500000)⟩⟩, .regular ⟨.polynomial 54,[61, 565, 13, 567, 22],⟨areaIndex (2,5,8),true,(170351/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[595, 4, 16, 583, 36],⟨areaIndex (1,3,9),true,(93791/1000000)⟩⟩, .regular ⟨.polynomial 83,[577, 59, 12, 606, 0, 603, 40],⟨areaIndex (0,8,9),true,(55557/500000)⟩⟩,
   .regular ⟨.polynomial 8,[24, 41, 11, 594, 583, 19, 573],⟨areaIndex (1,2,3),false,(2913/6250)⟩⟩, .regular ⟨.polynomial 8,[12, 595, 574, 601, 584, 20, 42],⟨areaIndex (2,5,7),true,(205063/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[8, 600, 18, 596, 587, 30, 518],⟨areaIndex (1,7,9),true,(112667/1000000)⟩⟩, .regular ⟨.polynomial 72,[12, 60, 573, 15, 6, 586, 42],⟨areaIndex (3,7,8),true,(148643/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[574, 14, 572, 587, 48, 61, 43],⟨areaIndex (7,8,9),true,(75231/500000)⟩⟩, .regular ⟨.polynomial 76,[60, 575, 595, 35, 609, 33, 31],⟨areaIndex (0,1,8),true,(190751/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[606, 50, 600, 22, 604, 12, 567],⟨areaIndex (2,3,7),true,(447/4000)⟩⟩, .regular ⟨.polynomial 73,[14, 51, 590, 25, 605, 42, 45],⟨areaIndex (1,4,7),true,(141823/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(141823/1000000)⟩, ⟨areaIndex (2,3,7),true,(447/4000)⟩, ⟨areaIndex (0,1,8),true,(190751/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(75231/500000)⟩, ⟨areaIndex (3,7,8),true,(148643/1000000)⟩, ⟨areaIndex (1,7,9),true,(112667/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(205063/1000000)⟩, ⟨areaIndex (1,2,3),false,(2913/6250)⟩, ⟨areaIndex (0,8,9),true,(55557/500000)⟩,
   ⟨areaIndex (1,3,9),true,(93791/1000000)⟩, ⟨areaIndex (2,5,8),true,(170351/1000000)⟩, ⟨areaIndex (3,5,8),true,(50811/500000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 77,[15, 576, 598, 24, 29, 43, 569],⟨areaIndex (2,4,8),true,(18859/200000)⟩⟩, .regular ⟨.polynomial 59,[21, 53, 588, 40, 20, 584, 525],⟨areaIndex (4,7,9),true,(105099/500000)⟩⟩,
   .regular ⟨.polynomial 78,[4, 614, 600],⟨areaIndex (0,1,4),true,(376751/1000000)⟩⟩, .regular ⟨.polynomial 23,[618, 615, 16],⟨areaIndex (0,3,4),true,(79599/250000)⟩⟩,
   .regular ⟨.polynomial 74,[619, 615, 15],⟨areaIndex (0,3,5),true,(143811/500000)⟩⟩, .regular ⟨.polynomial 84,[616, 13, 581],⟨areaIndex (0,5,9),true,(148557/500000)⟩⟩,
   .regular ⟨.polynomial 75,[608, 6, 37],⟨areaIndex (1,3,4),true,(114497/250000)⟩⟩, .regular ⟨.polynomial 24,[609, 42, 11],⟨areaIndex (1,3,8),true,(191349/500000)⟩⟩,
   .regular ⟨.polynomial 25,[606, 20, 588],⟨areaIndex (1,4,5),true,(93351/250000)⟩⟩, .regular ⟨.polynomial 26,[9, 14, 7],⟨areaIndex (1,4,9),true,(29043/62500)⟩⟩,
   .regular ⟨.polynomial 60,[11, 601, 41],⟨areaIndex (2,3,4),true,(85583/200000)⟩⟩, .regular ⟨.polynomial 61,[10, 21, 591],⟨areaIndex (2,4,5),true,(178823/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(178823/500000)⟩, ⟨areaIndex (2,3,4),true,(85583/200000)⟩, ⟨areaIndex (1,4,9),true,(29043/62500)⟩,
   ⟨areaIndex (1,4,5),true,(93351/250000)⟩, ⟨areaIndex (1,3,8),true,(191349/500000)⟩, ⟨areaIndex (1,3,4),true,(114497/250000)⟩,
   ⟨areaIndex (0,5,9),true,(148557/500000)⟩, ⟨areaIndex (0,3,5),true,(143811/500000)⟩, ⟨areaIndex (0,3,4),true,(79599/250000)⟩,
   ⟨areaIndex (0,1,4),true,(376751/1000000)⟩, ⟨areaIndex (4,7,9),true,(105099/500000)⟩, ⟨areaIndex (2,4,8),true,(18859/200000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 29,[603, 51, 10],⟨areaIndex (2,4,9),true,(11353/25000)⟩⟩, .regular ⟨.polynomial 30,[19, 59, 65],⟨areaIndex (2,7,9),false,(79391/250000)⟩⟩,
   .regular ⟨.polynomial 31,[25, 18, 592],⟨areaIndex (3,5,7),true,(68653/200000)⟩⟩, .regular ⟨.polynomial 32,[593, 591, 18],⟨areaIndex (5,7,9),true,(168231/500000)⟩⟩,
   .regular ⟨.polynomial 33,[12],⟨areaIndex (0,1,3),false,(170401/250000)⟩⟩, .regular ⟨.polynomial 34,[10],⟨areaIndex (0,1,4),false,(135503/250000)⟩⟩,
   .regular ⟨.polynomial 34,[15],⟨areaIndex (1,3,4),false,(623249/1000000)⟩⟩, .regular ⟨.polynomial 35,[7],⟨areaIndex (2,4,9),false,(321177/500000)⟩⟩,
   .regular ⟨.polynomial 35,[7],⟨areaIndex (2,4,5),false,(13647/25000)⟩⟩, .regular ⟨.polynomial 36,[64],⟨areaIndex (2,5,9),false,(85741/100000)⟩⟩,
   .regular ⟨.polynomial 36,[46],⟨areaIndex (4,5,9),false,(36271/125000)⟩⟩, .support 85 ⟨areaIndex (1,2,9), areaIndex (1,2,7), areaIndex (2,7,9), (1023/1000)⟩ [9, 63] ⟨areaIndex (1,2,9),false,(114289/250000)⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,2,9),false,(114289/250000)⟩, ⟨areaIndex (4,5,9),false,(36271/125000)⟩, ⟨areaIndex (2,5,9),false,(85741/100000)⟩,
   ⟨areaIndex (2,4,5),false,(13647/25000)⟩, ⟨areaIndex (2,4,9),false,(321177/500000)⟩, ⟨areaIndex (1,3,4),false,(623249/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(135503/250000)⟩, ⟨areaIndex (0,1,3),false,(170401/250000)⟩, ⟨areaIndex (5,7,9),true,(168231/500000)⟩,
   ⟨areaIndex (3,5,7),true,(68653/200000)⟩, ⟨areaIndex (2,7,9),false,(79391/250000)⟩, ⟨areaIndex (2,4,9),true,(11353/25000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.support 68 ⟨areaIndex (5,7,9), areaIndex (4,5,7), areaIndex (4,7,9), (1023/1000)⟩ [8, 58] ⟨areaIndex (4,7,9),true,(105447/500000)⟩, .support 37 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [606, 58] ⟨areaIndex (4,5,9),true,(28579/200000)⟩,
   .regular ⟨.polynomial 38,[51],⟨areaIndex (3,4,5),false,(36271/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[9, 625, 639, 29, 9],⟨areaIndex (0,1,8),false,(89003/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[10, 626, 640, 30, 11, 9],⟨areaIndex (1,3,8),false,(136029/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[11, 627, 641, 31, 25, 22],⟨areaIndex (3,4,8),true,(66607/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[11, 61, 30, 632, 11],⟨areaIndex (1,4,7),false,(76771/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[12, 62, 31, 633, 12],⟨areaIndex (3,4,7),false,(194213/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[603, 17, 68, 634, 637, 625, 56],⟨areaIndex (2,7,9),true,(18867/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[602, 17, 38, 69, 602],⟨areaIndex (1,5,7),false,(130993/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[14, 9, 1, 625, 50, 25, 60],⟨areaIndex (1,5,7),true,(132713/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[15, 10, 2, 626, 14, 12],⟨areaIndex (4,5,7),false,(380591/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(380591/1000000)⟩, ⟨areaIndex (1,5,7),true,(132713/500000)⟩, ⟨areaIndex (1,5,7),false,(130993/250000)⟩,
   ⟨areaIndex (2,7,9),true,(18867/125000)⟩, ⟨areaIndex (3,4,7),false,(194213/500000)⟩, ⟨areaIndex (1,4,7),false,(76771/250000)⟩,
   ⟨areaIndex (3,4,8),true,(66607/500000)⟩, ⟨areaIndex (1,3,8),false,(136029/250000)⟩, ⟨areaIndex (0,1,8),false,(89003/250000)⟩,
   ⟨areaIndex (3,4,5),false,(36271/125000)⟩, ⟨areaIndex (4,5,9),true,(28579/200000)⟩, ⟨areaIndex (4,7,9),true,(105447/500000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[16, 11, 3, 627, 16],⟨areaIndex (4,7,9),false,(199209/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[17, 12, 4, 628, 15, 11],⟨areaIndex (5,7,9),false,(49823/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,1,9, true⟩,[16, 22, 5, 44, 643, 607],⟨areaIndex (1,7,9),false,(322013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[17, 23, 6, 45, 17],⟨areaIndex (2,5,7),false,(92503/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[4, 618, 619, 620, 13, 8],⟨areaIndex (3,4,8),false,(134751/500000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(134751/500000)⟩, ⟨areaIndex (2,5,7),false,(92503/250000)⟩, ⟨areaIndex (1,7,9),false,(322013/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(49823/100000)⟩, ⟨areaIndex (4,7,9),false,(199209/500000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),false,(170401/250000)⟩, ⟨areaIndex (0,1,4),true,(376751/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(135503/250000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),false,(89003/250000)⟩,
   ⟨areaIndex (0,3,5),true,(143811/500000)⟩, ⟨areaIndex (0,3,5),false,(109679/125000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(148557/500000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (1,2,3),false,(2913/6250)⟩, ⟨areaIndex (1,2,4),true,(58913/500000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(114289/250000)⟩,
   ⟨areaIndex (1,3,4),true,(114497/250000)⟩, ⟨areaIndex (1,3,4),false,(623249/1000000)⟩, ⟨areaIndex (1,3,5),true,(148181/200000)⟩,
   ⟨areaIndex (1,3,5),false,(990142837/1000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(191349/500000)⟩,
   ⟨areaIndex (1,3,8),false,(136029/250000)⟩, ⟨areaIndex (1,4,5),true,(93351/250000)⟩, ⟨areaIndex (1,4,5),false,(304733/500000)⟩,
   ⟨areaIndex (1,4,7),true,(141823/1000000)⟩, ⟨areaIndex (1,4,7),false,(76771/250000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(29043/62500)⟩, ⟨areaIndex (1,5,7),true,(132713/500000)⟩, ⟨areaIndex (1,5,7),false,(130993/250000)⟩,
   ⟨areaIndex (1,5,9),true,(148181/200000)⟩, ⟨areaIndex (1,7,9),true,(112667/1000000)⟩, ⟨areaIndex (1,7,9),false,(322013/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(85583/200000)⟩, ⟨areaIndex (2,3,5),true,(88729/125000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(4317029/10000000)⟩, ⟨areaIndex (2,4,5),true,(178823/500000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(205063/1000000)⟩, ⟨areaIndex (2,5,7),false,(92503/250000)⟩,
   ⟨areaIndex (2,5,9),true,(88729/125000)⟩, ⟨areaIndex (2,5,9),false,(85741/100000)⟩, ⟨areaIndex (2,7,9),true,(18867/125000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(66607/500000)⟩, ⟨areaIndex (3,4,8),false,(134751/500000)⟩,
   ⟨areaIndex (3,5,7),true,(68653/200000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (4,5,7),false,(380591/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(28579/200000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(105447/500000)⟩, ⟨areaIndex (4,7,9),false,(199209/500000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(168231/500000)⟩, ⟨areaIndex (5,7,9),false,(49823/100000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(75231/500000)⟩]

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
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hb44 := replayFast_sound hs hx hr hb43 steps43_checked
  have hb45 := replayFast_sound hs hx hr hb44 steps44_checked
  have hb46 := replayFast_sound hs hx hr hb45 steps45_checked
  have hb47 := replayFast_sound hs hx hr hb46 steps46_checked
  have hb48 := replayFast_sound hs hx hr hb47 steps47_checked
  have hb49 := replayFast_sound hs hx hr hb48 steps48_checked
  have hb50 := replayFast_sound hs hx hr hb49 steps49_checked
  have hb51 := replayFast_sound hs hx hr hb50 steps50_checked
  have hsub : exported.all (state50.contains) = true := by decide +kernel
  intro e he
  exact hb51 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmpppppStage2
