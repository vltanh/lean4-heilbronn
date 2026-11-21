module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmmmmppmp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmppmpStage2

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((237381/1000000),(14441/25000)), ((11589/100000),(43643/200000)), ((340149/500000),(780743/1000000)), ((815793/1000000),(907/1000)), ((153417/500000),(139751/250000)), ((815793/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((652957/1000000),(741561/1000000)), ((53261/250000),(63041/200000)), ((324329/1000000),(260249/500000)), ((482299/1000000),(82009/125000)), ((953027/1000000),(1)), ((241421/500000),(570379/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,4,8) false, Bracket.fact (1,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (3,5,8) true, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(82556954559/200000000000)⟩, ⟨areaIndex (2,5,9),false,(353864846471/500000000000)⟩, ⟨areaIndex (2,5,7),false,(27569633109/100000000000)⟩,
   ⟨areaIndex (2,4,9),false,(66589752857/125000000000)⟩, ⟨areaIndex (2,3,9),false,(33901040229/250000000000)⟩, ⟨areaIndex (2,3,5),false,(468366143/500000000)⟩,
   ⟨areaIndex (1,5,9),false,(95021122231/100000000000)⟩, ⟨areaIndex (1,2,9),false,(379218189287/1000000000000)⟩, ⟨areaIndex (1,2,3),false,(603021671/1000000000)⟩,
   ⟨areaIndex (0,3,9),false,(212079/500000)⟩, ⟨areaIndex (0,3,7),false,(7610456637/12500000000)⟩, ⟨areaIndex (0,2,9),false,(286350178111/500000000000)⟩,
   ⟨areaIndex (0,2,7),false,(24982129041/100000000000)⟩, ⟨areaIndex (0,2,3),false,(10434818931/12500000000)⟩, ⟨areaIndex (0,1,3),false,(1623778231/2500000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(6595550247/62500000000)⟩, ⟨areaIndex (3,8,9),true,(51005645083/500000000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(122707/500000)⟩, ⟨areaIndex (3,5,7),true,(125147/250000)⟩, ⟨areaIndex (3,4,7),true,(268363578521/1000000000000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(153417/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(815793/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(352408926473/500000000000)⟩, ⟨areaIndex (1,5,7),true,(200574438433/500000000000)⟩, ⟨areaIndex (1,4,9),true,(540433110969/1000000000000)⟩,
   ⟨areaIndex (1,3,5),true,(815793/1000000)⟩, ⟨areaIndex (1,2,7),true,(24611002663/250000000000)⟩, ⟨areaIndex (1,2,5),true,(376964076819/1000000000000)⟩,
   ⟨areaIndex (1,2,4),true,(462083/1000000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(238153/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(744520133/3125000000)⟩, ⟨areaIndex (0,2,9),true,(78643425933/200000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(7610329167/25000000000)⟩, ⟨areaIndex (0,1,2),true,(109689724623/1000000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (82556954559/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (353864846471/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (27569633109/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (66589752857/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (33901040229/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (468366143/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (95021122231/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (379218189287/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (603021671/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (212079/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,7) false false
      [((-1),[9]), ((1),[0]), ((1),[3, 8]), ((-1),[0, 8])] (7610456637/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (286350178111/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (24982129041/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (10434818931/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (1623778231/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,8) true true
      [((1),[4, 11]), ((1),[5, 10]), ((-1),[4, 5]), ((-1),[10])] (6595550247/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,8,9) true true
      [((-1),[10, 13]), ((1),[3, 10]), ((1),[13]), ((1),[11, 12]), ((-1),[11]), ((-1),[3, 12])] (51005645083/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (122707/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,7) true true
      [((1),[9]), ((1),[5, 8]), ((-1),[5]), ((-1),[3, 8])] (125147/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (268363578521/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (153417/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (815793/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (352408926473/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (200574438433/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (540433110969/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (815793/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (24611002663/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (376964076819/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (462083/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (238153/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (744520133/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (78643425933/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (7610329167/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true true
      [((1),[0, 1]), ((-1),[0, 2])] (109689724623/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,2,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (4,5,7) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,2,3,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,3,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,1,4,7,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,5,7,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨7,1,2,5,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨7,1,2,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨8,0,2,3,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,1,2,4,7⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨9,1,2,5,7⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 3 2 5 7 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 3 4 5 7 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 7 2 3 5 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 9 2 3 4 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 7 0 3 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 0 2 3 5

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 7 9 0 1 2 3

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,1,3,5)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,2,3,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,2,7,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,3,8,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,2,3,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,3,4,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,3,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (2,4,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,5,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,7,8,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (4,5,7,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (5,7,8,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def terms36 : SignedPoly := [((154210829/159851000),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .fan (0,2,3) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,3,5) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,3,8) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨2,0,3,5,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨2,0,3,5,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨7,2,5,8,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   clause36_holds S hbox hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[46, 43, 19],⟨areaIndex (0,3,9),true,(288011/1000000)⟩⟩, .regular ⟨.polynomial 0,[10, 47, 44],⟨areaIndex (3,8,9),false,(119079/500000)⟩⟩,
   .regular ⟨.polynomial 1,[42, 37, 28],⟨areaIndex (1,2,9),true,(71111/250000)⟩⟩, .regular ⟨.polynomial 1,[10, 38, 29],⟨areaIndex (1,2,7),false,(193219/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[37, 34, 27],⟨areaIndex (2,3,4),true,(454363/1000000)⟩⟩, .regular ⟨.polynomial 3,[23, 22, 21],⟨areaIndex (4,5,7),true,(36441/125000)⟩⟩,
   .regular ⟨.polynomial 4,[56, 49, 55, 52, 15],⟨areaIndex (0,2,8),true,(11919/50000)⟩⟩, .regular ⟨.polynomial 5,[57, 34, 0, 40, 19],⟨areaIndex (2,3,8),true,(347093/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[50, 34, 5, 38, 11],⟨areaIndex (1,2,7),true,(65163/500000)⟩⟩, .regular ⟨.polynomial 7,[4, 37, 41, 40, 14],⟨areaIndex (2,4,9),true,(22943/62500)⟩⟩,
   .regular ⟨.polynomial 8,[39, 36, 38, 37, 10],⟨areaIndex (2,5,7),true,(17731/100000)⟩⟩, .regular ⟨.polynomial 9,[62, 39, 55, 52, 17],⟨areaIndex (0,2,5),true,(178607/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(178607/1000000)⟩, ⟨areaIndex (2,5,7),true,(17731/100000)⟩, ⟨areaIndex (2,4,9),true,(22943/62500)⟩,
   ⟨areaIndex (1,2,7),true,(65163/500000)⟩, ⟨areaIndex (2,3,8),true,(347093/1000000)⟩, ⟨areaIndex (0,2,8),true,(11919/50000)⟩,
   ⟨areaIndex (4,5,7),true,(36441/125000)⟩, ⟨areaIndex (2,3,4),true,(454363/1000000)⟩, ⟨areaIndex (1,2,7),false,(193219/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(71111/250000)⟩, ⟨areaIndex (3,8,9),false,(119079/500000)⟩, ⟨areaIndex (0,3,9),true,(288011/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[3, 28, 49, 39, 14],⟨areaIndex (1,7,8),true,(179281/1000000)⟩⟩, .regular ⟨.polynomial 11,[0, 39, 48, 40, 9],⟨areaIndex (7,8,9),true,(65527/500000)⟩⟩,
   .regular ⟨.polynomial 12,[47, 30, 41, 36, 16],⟨areaIndex (3,7,8),true,(200233/1000000)⟩⟩, .regular ⟨.polynomial 13,[61, 40, 58, 7, 13],⟨areaIndex (0,2,8),true,(244487/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 37, 52, 48, 17],⟨areaIndex (1,3,9),true,(191251/1000000)⟩⟩, .regular ⟨.polynomial 15,[55, 43, 52, 7, 24],⟨areaIndex (4,7,9),true,(222561/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[54, 44, 53, 46, 25],⟨areaIndex (5,7,9),true,(42881/125000)⟩⟩, .regular ⟨.polynomial 17,[8, 65, 35, 69, 46, 66, 29],⟨areaIndex (2,5,8),true,(16947/100000)⟩⟩,
   .regular ⟨.polynomial 18,[14, 66, 36, 68, 37, 67, 30],⟨areaIndex (4,5,8),true,(117301/1000000)⟩⟩, .regular ⟨.polynomial 19,[55, 56, 42, 12, 53, 58, 22],⟨areaIndex (1,3,7),true,(41021/200000)⟩⟩,
   .regular ⟨.polynomial 20,[17, 57, 52, 5, 55, 60, 29],⟨areaIndex (3,4,7),true,(290867/1000000)⟩⟩, .regular ⟨.polynomial 21,[69, 49, 66, 56, 22, 50, 35],⟨areaIndex (3,8,9),true,(88229/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(88229/500000)⟩, ⟨areaIndex (3,4,7),true,(290867/1000000)⟩, ⟨areaIndex (1,3,7),true,(41021/200000)⟩,
   ⟨areaIndex (4,5,8),true,(117301/1000000)⟩, ⟨areaIndex (2,5,8),true,(16947/100000)⟩, ⟨areaIndex (5,7,9),true,(42881/125000)⟩,
   ⟨areaIndex (4,7,9),true,(222561/1000000)⟩, ⟨areaIndex (1,3,9),true,(191251/1000000)⟩, ⟨areaIndex (0,2,8),true,(244487/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(200233/1000000)⟩, ⟨areaIndex (7,8,9),true,(65527/500000)⟩, ⟨areaIndex (1,7,8),true,(179281/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 21,[70, 50, 67, 57, 23, 51, 22],⟨areaIndex (0,2,7),true,(185099/1000000)⟩⟩, .regular ⟨.polynomial 22,[75, 41, 72, 52, 13, 10, 30],⟨areaIndex (0,7,8),true,(130723/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[79, 46, 76, 61, 78, 52, 34],⟨areaIndex (0,7,9),true,(34179/200000)⟩⟩, .regular ⟨.polynomial 24,[41, 78, 66],⟨areaIndex (0,3,5),true,(259281/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[41, 3, 61],⟨areaIndex (0,3,7),false,(556687/1000000)⟩⟩, .regular ⟨.polynomial 26,[4, 2, 55],⟨areaIndex (0,2,9),true,(224497/500000)⟩⟩,
   .regular ⟨.polynomial 27,[76, 73, 6],⟨areaIndex (0,3,9),true,(181229/500000)⟩⟩, .regular ⟨.polynomial 28,[22, 9, 64],⟨areaIndex (1,2,3),true,(428431/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[65, 62, 9],⟨areaIndex (2,3,4),true,(476867/1000000)⟩⟩, .regular ⟨.polynomial 30,[66, 60, 18],⟨areaIndex (2,3,8),true,(386233/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[64, 60, 16],⟨areaIndex (2,4,9),true,(408561/1000000)⟩⟩, .regular ⟨.polynomial 32,[24, 36, 61],⟨areaIndex (5,7,9),false,(21871/50000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(21871/50000)⟩, ⟨areaIndex (2,4,9),true,(408561/1000000)⟩, ⟨areaIndex (2,3,8),true,(386233/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(476867/1000000)⟩, ⟨areaIndex (1,2,3),true,(428431/1000000)⟩, ⟨areaIndex (0,3,9),true,(181229/500000)⟩,
   ⟨areaIndex (0,2,9),true,(224497/500000)⟩, ⟨areaIndex (0,3,7),false,(556687/1000000)⟩, ⟨areaIndex (0,3,5),true,(259281/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(34179/200000)⟩, ⟨areaIndex (0,7,8),true,(130723/1000000)⟩, ⟨areaIndex (0,2,7),true,(185099/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 33,[63, 62, 22],⟨areaIndex (2,8,9),true,(158527/500000)⟩⟩, .regular ⟨.polynomial 34,[16, 54, 53],⟨areaIndex (4,5,7),true,(303301/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[54, 2, 24],⟨areaIndex (5,8,9),false,(106683/500000)⟩⟩, .regular ⟨.polynomial 36,[67],⟨areaIndex (4,5,9),false,(270717/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[8],⟨areaIndex (1,2,5),true,(428431/1000000)⟩⟩, .regular ⟨.polynomial 38,[65],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 39,[9],⟨areaIndex (2,4,5),false,(523133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[56, 9, 89, 27, 56],⟨areaIndex (0,2,8),false,(355553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[57, 10, 90, 28, 16, 78],⟨areaIndex (3,5,8),true,(105423/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[58, 11, 91, 29, 14, 77],⟨areaIndex (3,8,9),true,(8903/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[17, 31, 20, 92, 91, 70, 8],⟨areaIndex (4,5,8),true,(32033/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,2, false⟩,[56, 1, 90, 93, 97, 17],⟨areaIndex (0,2,8),true,(25061/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(25061/100000)⟩, ⟨areaIndex (4,5,8),true,(32033/250000)⟩, ⟨areaIndex (3,8,9),true,(8903/50000)⟩,
   ⟨areaIndex (3,5,8),true,(105423/500000)⟩, ⟨areaIndex (0,2,8),false,(355553/1000000)⟩, ⟨areaIndex (2,4,5),false,(523133/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(428431/1000000)⟩, ⟨areaIndex (4,5,9),false,(270717/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(106683/500000)⟩, ⟨areaIndex (4,5,7),true,(303301/1000000)⟩, ⟨areaIndex (2,8,9),true,(158527/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[57, 2, 91, 94, 61, 80],⟨areaIndex (2,3,8),false,(56041/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[58, 3, 92, 95, 60, 53],⟨areaIndex (2,8,9),false,(70259/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,2,5, false⟩,[57, 76, 85, 41, 9, 51],⟨areaIndex (2,5,7),false,(63883/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[58, 77, 86, 42, 90, 85, 72],⟨areaIndex (3,5,7),true,(21007/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,9, true⟩,[59, 78, 87, 43, 90, 17],⟨areaIndex (4,7,9),true,(58183/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[11, 8, 33, 19, 11],⟨areaIndex (3,5,8),false,(351297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[5, 39, 81, 87, 104, 6],⟨areaIndex (0,2,7),true,(195947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,5, true⟩,[6, 40, 82, 88, 13, 1],⟨areaIndex (3,5,7),false,(603581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, true⟩,[57, 71, 19, 36, 13, 16],⟨areaIndex (4,5,8),false,(114167/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[7, 43, 83, 84, 37, 85],⟨areaIndex (2,5,7),true,(22859/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, true⟩,[8, 44, 84, 85, 15, 1, 18],⟨areaIndex (4,5,7),false,(378267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, false⟩,[9, 45, 85, 86, 60, 20],⟨areaIndex (5,7,9),false,(194747/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(194747/500000)⟩, ⟨areaIndex (4,5,7),false,(378267/1000000)⟩, ⟨areaIndex (2,5,7),true,(22859/100000)⟩,
   ⟨areaIndex (4,5,8),false,(114167/500000)⟩, ⟨areaIndex (3,5,7),false,(603581/1000000)⟩, ⟨areaIndex (0,2,7),true,(195947/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(351297/1000000)⟩, ⟨areaIndex (4,7,9),true,(58183/250000)⟩, ⟨areaIndex (3,5,7),true,(21007/40000)⟩,
   ⟨areaIndex (2,5,7),false,(63883/250000)⟩, ⟨areaIndex (2,8,9),false,(70259/200000)⟩, ⟨areaIndex (2,3,8),false,(56041/125000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,8,9, false⟩,[10, 46, 86, 87, 10],⟨areaIndex (7,8,9),false,(33059/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[5, 77, 46, 16, 111, 49, 6],⟨areaIndex (0,2,8),true,(66019/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,5, true⟩,[3, 78, 79, 15, 86, 6],⟨areaIndex (3,5,8),false,(141963/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,7, true⟩,[4, 79, 80, 16, 40, 11],⟨areaIndex (3,7,8),true,(20063/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,7,9, false⟩,[5, 80, 81, 17, 11, 45],⟨areaIndex (7,8,9),true,(3539/25000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[5, 0, 80, 81, 7, 93],⟨areaIndex (2,5,8),true,(3442/15625)⟩⟩,
   .regular ⟨.polynomial 40,[4, 112, 32],⟨areaIndex (0,2,3),true,(743309/1000000)⟩⟩, .regular ⟨.polynomial 0,[113, 110, 21],⟨areaIndex (0,3,9),true,(18203/50000)⟩⟩,
   .regular ⟨.polynomial 41,[101, 10, 16],⟨areaIndex (2,3,5),true,(169353/200000)⟩⟩, .regular ⟨.polynomial 42,[102, 96, 5],⟨areaIndex (2,3,8),true,(38663/100000)⟩⟩,
   .regular ⟨.polynomial 43,[26, 28, 3, 4, 0],⟨areaIndex (0,2,5),false,(205293/500000)⟩⟩, .regular ⟨.polynomial 44,[0, 75, 82, 29, 99],⟨areaIndex (0,2,3),false,(414349/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(414349/500000)⟩, ⟨areaIndex (0,2,5),false,(205293/500000)⟩, ⟨areaIndex (2,3,8),true,(38663/100000)⟩,
   ⟨areaIndex (2,3,5),true,(169353/200000)⟩, ⟨areaIndex (0,3,9),true,(18203/50000)⟩, ⟨areaIndex (0,2,3),true,(743309/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(3442/15625)⟩, ⟨areaIndex (7,8,9),true,(3539/25000)⟩, ⟨areaIndex (3,7,8),true,(20063/100000)⟩,
   ⟨areaIndex (3,5,8),false,(141963/500000)⟩, ⟨areaIndex (0,2,8),true,(66019/250000)⟩, ⟨areaIndex (7,8,9),false,(33059/200000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[3, 99, 105, 6, 21],⟨areaIndex (2,3,8),true,(7767/20000)⟩⟩, .regular ⟨.polynomial 46,[106, 101, 105, 15, 31],⟨areaIndex (2,7,9),true,(47299/500000)⟩⟩,
   .regular ⟨.polynomial 47,[2, 11, 120, 5, 1],⟨areaIndex (0,3,5),false,(40309/100000)⟩⟩, .regular ⟨.polynomial 48,[7, 6, 0, 79, 3],⟨areaIndex (3,5,9),true,(306037/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[35, 0, 115, 104, 34],⟨areaIndex (1,5,9),true,(768771/1000000)⟩⟩, .regular ⟨.polynomial 50,[26, 16, 3, 93, 104],⟨areaIndex (5,7,9),false,(44947/125000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 4, 113, 106, 0],⟨areaIndex (1,2,9),true,(23859/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,9),true,(23859/62500)⟩, ⟨areaIndex (5,7,9),false,(44947/125000)⟩, ⟨areaIndex (1,5,9),true,(768771/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(306037/1000000)⟩, ⟨areaIndex (0,3,5),false,(40309/100000)⟩, ⟨areaIndex (2,7,9),true,(47299/500000)⟩,
   ⟨areaIndex (2,3,8),true,(7767/20000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 86)
    (index := areaIndex (1,2,9)) (low := (23859/62500))
    (high := (379218189287/1000000000000)) hb7
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmppmpStage2
