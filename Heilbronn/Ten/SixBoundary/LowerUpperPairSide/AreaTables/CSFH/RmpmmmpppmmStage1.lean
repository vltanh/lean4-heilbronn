module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmpppmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpppmmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((138181/1000000),(699413/1000000)), ((107911/1000000),(201211/500000)), ((466619/1000000),(881577/1000000)), ((607567/1000000),(907/1000)), ((107911/1000000),(790587/1000000)), ((607523/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((423469/1000000),(213109/250000)), ((146761/1000000),(561887/1000000)), ((200911/1000000),(366441/500000)), ((359447/1000000),(444161/500000)), ((402841/500000),(1)), ((60103/500000),(594251/1000000))]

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
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(186635896927/250000000000)⟩, ⟨areaIndex (2,3,5),false,(956604433/1000000000)⟩, ⟨areaIndex (2,3,4),false,(214682289/250000000)⟩,
   ⟨areaIndex (1,5,9),false,(956215219661/1000000000000)⟩, ⟨areaIndex (1,4,9),false,(892089/1000000)⟩, ⟨areaIndex (1,3,9),false,(350945136333/500000000000)⟩,
   ⟨areaIndex (1,3,5),false,(989964277/1000000000)⟩, ⟨areaIndex (1,3,4),false,(892089/1000000)⟩, ⟨areaIndex (1,2,9),false,(229875897083/500000000000)⟩,
   ⟨areaIndex (1,2,4),false,(386833/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(35041192053/40000000000)⟩,
   ⟨areaIndex (0,2,9),false,(325171206361/500000000000)⟩, ⟨areaIndex (0,2,4),false,(86900391081/100000000000)⟩, ⟨areaIndex (0,1,9),false,(344032431709/500000000000)⟩,
   ⟨areaIndex (0,1,3),false,(391475287857/500000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(151881937021/250000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,3),true,(178602712967/500000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(107911/1000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (186635896927/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (956604433/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (214682289/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (956215219661/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (892089/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (350945136333/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (989964277/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (892089/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (229875897083/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (386833/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (35041192053/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (325171206361/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (86900391081/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (344032431709/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (391475287857/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (151881937021/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (178602712967/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (107911/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (2,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,1,2,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,0,1,3,4⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 8 1 2 3 5

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 8 1 3 4 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 9 2 3 4 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 4 0 1 7 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 3 8 0 1 4 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 8 1 2 3 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,1,7,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,4,8,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,2,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,4,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (2,3,4,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,4,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def terms24 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,1,9) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,2,4) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,3,5) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,4,7) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (1,2,4) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,3,4) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,3,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,4,5) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,4,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 1 9 0 2 4 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,2,4,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   clause24_holds S hbox hs,
   clause25_holds S hbox hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 42, 39],⟨areaIndex (4,8,9),false,(520089/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 37, 30],⟨areaIndex (3,5,7),false,(154121/200000)⟩⟩,
   .regular ⟨.polynomial 2,[67, 47, 65, 51, 17],⟨areaIndex (1,2,5),true,(105303/1000000)⟩⟩, .regular ⟨.polynomial 3,[66, 46, 64, 48, 6],⟨areaIndex (0,1,3),true,(51099/250000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 36, 40, 37, 6],⟨areaIndex (2,5,7),true,(843/8000)⟩⟩, .regular ⟨.polynomial 5,[47, 35, 46, 36, 14],⟨areaIndex (4,8,9),true,(116961/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[69, 43, 62, 3, 12],⟨areaIndex (0,2,5),true,(94873/1000000)⟩⟩, .regular ⟨.polynomial 7,[44, 23, 2, 29, 5],⟨areaIndex (2,5,8),true,(12059/125000)⟩⟩,
   .regular ⟨.polynomial 8,[50, 34, 47, 39, 7],⟨areaIndex (1,2,8),true,(99779/1000000)⟩⟩, .regular ⟨.polynomial 9,[70, 32, 61, 52, 13],⟨areaIndex (0,3,9),true,(58171/500000)⟩⟩,
   .regular ⟨.polynomial 10,[62, 50, 60, 51, 24],⟨areaIndex (4,7,9),true,(16439/125000)⟩⟩, .regular ⟨.polynomial 11,[60, 62, 48, 73, 8, 66, 17],⟨areaIndex (0,2,8),true,(50649/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(50649/500000)⟩, ⟨areaIndex (4,7,9),true,(16439/125000)⟩, ⟨areaIndex (0,3,9),true,(58171/500000)⟩,
   ⟨areaIndex (1,2,8),true,(99779/1000000)⟩, ⟨areaIndex (2,5,8),true,(12059/125000)⟩, ⟨areaIndex (0,2,5),true,(94873/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(116961/1000000)⟩, ⟨areaIndex (2,5,7),true,(843/8000)⟩, ⟨areaIndex (0,1,3),true,(51099/250000)⟩,
   ⟨areaIndex (1,2,5),true,(105303/1000000)⟩, ⟨areaIndex (3,5,7),false,(154121/200000)⟩, ⟨areaIndex (4,8,9),false,(520089/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[35, 74, 53, 67, 55, 65, 19],⟨areaIndex (0,8,9),true,(11113/100000)⟩⟩, .regular ⟨.polynomial 13,[51, 63, 45, 3, 49, 65, 25],⟨areaIndex (3,4,7),true,(96431/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[54, 73, 64, 62, 75, 46, 14],⟨areaIndex (0,1,7),true,(26067/250000)⟩⟩, .regular ⟨.polynomial 15,[79, 34, 56, 70, 76, 39, 26],⟨areaIndex (1,3,8),true,(459/4000)⟩⟩,
   .regular ⟨.polynomial 16,[65, 32, 61, 44, 13, 37, 17],⟨areaIndex (1,7,8),true,(12053/125000)⟩⟩, .regular ⟨.polynomial 17,[2, 67, 57],⟨areaIndex (0,1,9),true,(72567/250000)⟩⟩,
   .regular ⟨.polynomial 18,[71, 5, 12],⟨areaIndex (0,4,9),true,(321091/1000000)⟩⟩, .regular ⟨.polynomial 19,[10, 61, 50],⟨areaIndex (1,2,4),true,(285779/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[62, 3, 37],⟨areaIndex (1,4,7),true,(35303/125000)⟩⟩, .regular ⟨.polynomial 21,[57, 53, 7],⟨areaIndex (2,3,4),true,(282431/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[53, 14, 40],⟨areaIndex (2,4,5),true,(35309/125000)⟩⟩, .regular ⟨.polynomial 23,[55, 50, 12],⟨areaIndex (2,4,9),true,(39689/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(39689/125000)⟩, ⟨areaIndex (2,4,5),true,(35309/125000)⟩, ⟨areaIndex (2,3,4),true,(282431/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(35303/125000)⟩, ⟨areaIndex (1,2,4),true,(285779/1000000)⟩, ⟨areaIndex (0,4,9),true,(321091/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(72567/250000)⟩, ⟨areaIndex (1,7,8),true,(12053/125000)⟩, ⟨areaIndex (1,3,8),true,(459/4000)⟩,
   ⟨areaIndex (0,1,7),true,(26067/250000)⟩, ⟨areaIndex (3,4,7),true,(96431/1000000)⟩, ⟨areaIndex (0,8,9),true,(11113/100000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[20],⟨areaIndex (0,3,4),false,(198901/250000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,4,9),false,(89691/125000)⟩⟩,
   .regular ⟨.polynomial 25,[2],⟨areaIndex (2,4,5),false,(85311/125000)⟩⟩, .regular ⟨.polynomial 26,[76],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 27,[53],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 27,[66],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 28,[7],⟨areaIndex (2,3,4),false,(89691/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[45, 71, 81, 16, 95, 35],⟨areaIndex (1,4,7),false,(9943/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[46, 72, 82, 17, 13, 73],⟨areaIndex (4,7,9),true,(137201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[46, 64, 86, 21, 23, 67, 56],⟨areaIndex (3,8,9),true,(47749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[46, 61, 84, 92, 91, 12, 57],⟨areaIndex (3,4,7),true,(146687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[47, 62, 85, 93, 90, 70, 1],⟨areaIndex (3,7,8),true,(23991/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(23991/200000)⟩, ⟨areaIndex (3,4,7),true,(146687/1000000)⟩, ⟨areaIndex (3,8,9),true,(47749/500000)⟩,
   ⟨areaIndex (4,7,9),true,(137201/1000000)⟩, ⟨areaIndex (1,4,7),false,(9943/15625)⟩, ⟨areaIndex (2,3,4),false,(89691/125000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),false,(85311/125000)⟩, ⟨areaIndex (2,4,9),false,(89691/125000)⟩, ⟨areaIndex (0,3,4),false,(198901/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[11, 60, 89, 91, 101, 85, 16],⟨areaIndex (1,2,8),true,(34319/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[12, 61, 90, 92, 22, 81, 16],⟨areaIndex (1,7,8),true,(116459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[13, 62, 91, 93, 88, 58, 5],⟨areaIndex (7,8,9),true,(49083/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[48, 70, 81, 2, 47, 13],⟨areaIndex (2,8,9),false,(60029/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[47, 64, 82, 24, 103, 96, 94],⟨areaIndex (0,5,8),true,(11239/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[46, 61, 81, 85, 103, 96, 28],⟨areaIndex (0,7,8),true,(47701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,9, true⟩,[10, 59, 4, 84, 85, 65, 62],⟨areaIndex (3,8,9),true,(120183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[12, 8, 75, 79, 80, 20],⟨areaIndex (2,5,7),true,(63281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[13, 9, 76, 80, 15, 69],⟨areaIndex (3,5,7),false,(659831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[14, 10, 77, 81, 18, 15],⟨areaIndex (4,5,7),false,(545233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[17, 68, 38, 81, 111, 42, 109],⟨areaIndex (0,1,8),true,(6553/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[7, 8, 74, 75, 112, 0, 29],⟨areaIndex (0,1,7),true,(125397/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(125397/1000000)⟩, ⟨areaIndex (0,1,8),true,(6553/62500)⟩, ⟨areaIndex (4,5,7),false,(545233/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(659831/1000000)⟩, ⟨areaIndex (2,5,7),true,(63281/500000)⟩, ⟨areaIndex (3,8,9),true,(120183/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(47701/500000)⟩, ⟨areaIndex (0,5,8),true,(11239/100000)⟩, ⟨areaIndex (2,8,9),false,(60029/100000)⟩,
   ⟨areaIndex (7,8,9),true,(49083/500000)⟩, ⟨areaIndex (1,7,8),true,(116459/1000000)⟩, ⟨areaIndex (1,2,8),true,(34319/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 64, 12, 70, 44, 111, 0],⟨areaIndex (0,1,8),true,(56633/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[4, 65, 13, 71, 109, 42, 107],⟨areaIndex (0,2,8),true,(65289/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 66, 14, 72, 87, 6],⟨areaIndex (2,5,8),true,(57827/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 67, 68, 69, 31, 23, 98],⟨areaIndex (1,2,8),true,(19701/125000)⟩⟩,
   .regular ⟨.polynomial 29,[69, 13],⟨areaIndex (1,4,9),true,(21813/31250)⟩⟩, .regular ⟨.polynomial 30,[5, 103, 93],⟨areaIndex (0,1,9),true,(311397/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[4, 107, 85],⟨areaIndex (0,2,4),true,(158289/500000)⟩⟩, .regular ⟨.polynomial 32,[110, 14, 77],⟨areaIndex (0,3,5),true,(29839/100000)⟩⟩,
   .regular ⟨.polynomial 33,[109, 14, 73],⟨areaIndex (0,4,7),true,(140701/500000)⟩⟩, .regular ⟨.polynomial 34,[5, 99, 88],⟨areaIndex (1,2,4),true,(42951/125000)⟩⟩,
   .regular ⟨.polynomial 35,[94, 90, 23],⟨areaIndex (2,3,4),true,(332687/1000000)⟩⟩, .regular ⟨.polynomial 36,[95, 87, 23],⟨areaIndex (2,3,8),true,(61191/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(61191/200000)⟩, ⟨areaIndex (2,3,4),true,(332687/1000000)⟩, ⟨areaIndex (1,2,4),true,(42951/125000)⟩,
   ⟨areaIndex (0,4,7),true,(140701/500000)⟩, ⟨areaIndex (0,3,5),true,(29839/100000)⟩, ⟨areaIndex (0,2,4),true,(158289/500000)⟩,
   ⟨areaIndex (0,1,9),true,(311397/1000000)⟩, ⟨areaIndex (1,4,9),true,(21813/31250)⟩, ⟨areaIndex (1,2,8),true,(19701/125000)⟩,
   ⟨areaIndex (2,5,8),true,(57827/500000)⟩, ⟨areaIndex (0,2,8),true,(65289/500000)⟩, ⟨areaIndex (0,1,8),true,(56633/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[91, 9, 78],⟨areaIndex (2,4,5),true,(150827/500000)⟩⟩, .regular ⟨.polynomial 38,[93, 88, 28],⟨areaIndex (2,4,9),true,(323201/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[125, 105, 8, 107, 65],⟨areaIndex (0,1,3),true,(11249/50000)⟩⟩, .regular ⟨.polynomial 4,[100, 95, 99, 2, 32],⟨areaIndex (2,5,7),true,(16131/125000)⟩⟩,
   .regular ⟨.polynomial 5,[106, 2, 11, 95, 73],⟨areaIndex (4,8,9),true,(122757/1000000)⟩⟩, .regular ⟨.polynomial 6,[128, 102, 9, 37, 71],⟨areaIndex (0,2,5),true,(149291/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[103, 82, 2, 88, 21],⟨areaIndex (2,5,8),true,(29001/250000)⟩⟩, .regular ⟨.polynomial 11,[116, 26, 104, 18, 39, 122, 73],⟨areaIndex (0,2,8),true,(17161/125000)⟩⟩,
   .regular ⟨.polynomial 12,[91, 19, 15, 123, 111, 121, 75],⟨areaIndex (0,8,9),true,(113661/1000000)⟩⟩, .regular ⟨.polynomial 39,[14, 109, 101, 15, 12, 115, 73],⟨areaIndex (0,2,7),true,(47401/500000)⟩⟩,
   .regular ⟨.polynomial 14,[110, 15, 120, 12, 16, 102, 44],⟨areaIndex (0,1,7),true,(15741/125000)⟩⟩, .regular ⟨.polynomial 15,[135, 28, 18, 126, 17, 95, 82],⟨areaIndex (1,3,8),true,(30491/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(30491/250000)⟩, ⟨areaIndex (0,1,7),true,(15741/125000)⟩, ⟨areaIndex (0,2,7),true,(47401/500000)⟩,
   ⟨areaIndex (0,8,9),true,(113661/1000000)⟩, ⟨areaIndex (0,2,8),true,(17161/125000)⟩, ⟨areaIndex (2,5,8),true,(29001/250000)⟩,
   ⟨areaIndex (0,2,5),true,(149291/1000000)⟩, ⟨areaIndex (4,8,9),true,(122757/1000000)⟩, ⟨areaIndex (2,5,7),true,(16131/125000)⟩,
   ⟨areaIndex (0,1,3),true,(11249/50000)⟩, ⟨areaIndex (2,4,9),true,(323201/1000000)⟩, ⟨areaIndex (2,4,5),true,(150827/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 17,[1, 122, 112],⟨areaIndex (0,1,9),true,(38991/125000)⟩⟩, .regular ⟨.polynomial 40,[5, 126, 104],⟨areaIndex (0,2,4),true,(40411/125000)⟩⟩,
   .regular ⟨.polynomial 18,[127, 5, 9],⟨areaIndex (0,4,9),true,(164709/500000)⟩⟩, .regular ⟨.polynomial 22,[106, 8, 93],⟨areaIndex (2,4,5),true,(75501/250000)⟩⟩,
   .regular ⟨.polynomial 24,[13],⟨areaIndex (0,3,4),false,(38751/50000)⟩⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (2,4,9),false,(174499/250000)⟩⟩,
   .regular ⟨.polynomial 28,[19],⟨areaIndex (2,4,5),false,(667313/1000000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (2,3,4),false,(174499/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[94, 120, 130, 9, 5, 27],⟨areaIndex (4,7,9),true,(138869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[93, 108, 131, 11, 138, 22, 104],⟨areaIndex (3,4,7),true,(153873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[94, 109, 132, 12, 137, 22, 39],⟨areaIndex (3,7,8),true,(25483/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[6, 107, 136, 138, 133, 103, 2],⟨areaIndex (7,8,9),true,(12313/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(12313/125000)⟩, ⟨areaIndex (3,7,8),true,(25483/200000)⟩, ⟨areaIndex (3,4,7),true,(153873/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(138869/1000000)⟩, ⟨areaIndex (2,3,4),false,(174499/250000)⟩, ⟨areaIndex (2,4,5),false,(667313/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(174499/250000)⟩, ⟨areaIndex (0,3,4),false,(38751/50000)⟩, ⟨areaIndex (2,4,5),true,(75501/250000)⟩,
   ⟨areaIndex (0,4,9),true,(164709/500000)⟩, ⟨areaIndex (0,2,4),true,(40411/125000)⟩, ⟨areaIndex (0,1,9),true,(38991/125000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[94, 120, 128, 131, 35, 16, 139],⟨areaIndex (0,7,8),true,(2033/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[94, 116, 127, 33, 93, 7],⟨areaIndex (2,8,9),false,(292727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[93, 110, 128, 14, 149, 30, 140],⟨areaIndex (0,5,8),true,(114411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 5, 119, 123, 124, 11],⟨areaIndex (2,5,7),true,(66353/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 6, 120, 124, 59, 113],⟨areaIndex (3,5,7),false,(130583/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 7, 121, 125, 10, 59],⟨areaIndex (4,5,7),false,(530261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[4, 6, 117, 118, 155, 41, 17],⟨areaIndex (0,1,7),true,(32749/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 107, 8, 113, 28, 154, 0],⟨areaIndex (0,1,8),true,(117211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 108, 9, 114, 129, 4],⟨areaIndex (2,5,8),true,(58877/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 109, 110, 111, 19, 27, 23],⟨areaIndex (0,2,8),true,(144431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 110, 111, 112, 36, 66, 141],⟨areaIndex (1,2,8),true,(84787/500000)⟩⟩, .regular ⟨.polynomial 29,[112, 11],⟨areaIndex (1,4,9),true,(349177/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(349177/500000)⟩, ⟨areaIndex (1,2,8),true,(84787/500000)⟩, ⟨areaIndex (0,2,8),true,(144431/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(58877/500000)⟩, ⟨areaIndex (0,1,8),true,(117211/1000000)⟩, ⟨areaIndex (0,1,7),true,(32749/250000)⟩,
   ⟨areaIndex (4,5,7),false,(530261/1000000)⟩, ⟨areaIndex (3,5,7),false,(130583/200000)⟩, ⟨areaIndex (2,5,7),true,(66353/500000)⟩,
   ⟨areaIndex (0,5,8),true,(114411/1000000)⟩, ⟨areaIndex (2,8,9),false,(292727/500000)⟩, ⟨areaIndex (0,7,8),true,(2033/20000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 30,[5, 146, 136],⟨areaIndex (0,1,9),true,(79249/250000)⟩⟩, .regular ⟨.polynomial 31,[3, 150, 128],⟨areaIndex (0,2,4),true,(330431/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[153, 11, 120],⟨areaIndex (0,3,5),true,(300411/1000000)⟩⟩, .regular ⟨.polynomial 33,[152, 14, 116],⟨areaIndex (0,4,7),true,(5753/20000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 142, 131],⟨areaIndex (1,2,4),true,(177787/500000)⟩⟩, .regular ⟨.polynomial 35,[137, 133, 19],⟨areaIndex (2,3,4),true,(339873/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[138, 130, 19],⟨areaIndex (2,3,8),true,(62683/200000)⟩⟩, .regular ⟨.polynomial 37,[134, 10, 121],⟨areaIndex (2,4,5),true,(151877/500000)⟩⟩,
   .regular ⟨.polynomial 38,[136, 131, 23],⟨areaIndex (2,4,9),true,(324869/1000000)⟩⟩, .regular ⟨.polynomial 3,[168, 148, 8, 150, 108],⟨areaIndex (0,1,3),true,(228537/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[143, 138, 142, 2, 26],⟨areaIndex (2,5,7),true,(132939/1000000)⟩⟩, .regular ⟨.polynomial 5,[149, 2, 11, 138, 116],⟨areaIndex (4,8,9),true,(61499/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(61499/500000)⟩, ⟨areaIndex (2,5,7),true,(132939/1000000)⟩, ⟨areaIndex (0,1,3),true,(228537/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(324869/1000000)⟩, ⟨areaIndex (2,4,5),true,(151877/500000)⟩, ⟨areaIndex (2,3,8),true,(62683/200000)⟩,
   ⟨areaIndex (2,3,4),true,(339873/1000000)⟩, ⟨areaIndex (1,2,4),true,(177787/500000)⟩, ⟨areaIndex (0,4,7),true,(5753/20000)⟩,
   ⟨areaIndex (0,3,5),true,(300411/1000000)⟩, ⟨areaIndex (0,2,4),true,(330431/1000000)⟩, ⟨areaIndex (0,1,9),true,(79249/250000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 6,[171, 145, 9, 80, 114],⟨areaIndex (0,2,5),true,(7493/50000)⟩⟩, .regular ⟨.polynomial 7,[146, 125, 2, 131, 20],⟨areaIndex (2,5,8),true,(117787/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[133, 18, 14, 165, 153, 163, 117],⟨areaIndex (0,8,9),true,(28527/250000)⟩⟩, .regular ⟨.polynomial 39,[13, 151, 143, 14, 11, 157, 115],⟨areaIndex (0,2,7),true,(97481/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[152, 14, 162, 11, 15, 144, 34],⟨areaIndex (0,1,7),true,(66819/500000)⟩⟩, .regular ⟨.polynomial 15,[177, 70, 17, 168, 16, 137, 124],⟨areaIndex (1,3,8),true,(61297/500000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 164, 154],⟨areaIndex (0,1,9),true,(159819/500000)⟩⟩, .regular ⟨.polynomial 18,[168, 4, 7],⟨areaIndex (0,4,9),true,(165053/500000)⟩⟩,
   .regular ⟨.polynomial 22,[147, 6, 134],⟨areaIndex (2,4,5),true,(303787/1000000)⟩⟩, .regular ⟨.polynomial 24,[11],⟨areaIndex (0,3,4),false,(771463/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (2,4,9),false,(696213/1000000)⟩⟩, .regular ⟨.polynomial 28,[17],⟨areaIndex (2,4,5),false,(660127/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(660127/1000000)⟩, ⟨areaIndex (2,4,9),false,(696213/1000000)⟩, ⟨areaIndex (0,3,4),false,(771463/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(303787/1000000)⟩, ⟨areaIndex (0,4,9),true,(165053/500000)⟩, ⟨areaIndex (0,1,9),true,(159819/500000)⟩,
   ⟨areaIndex (1,3,8),true,(61297/500000)⟩, ⟨areaIndex (0,1,7),true,(66819/500000)⟩, ⟨areaIndex (0,2,7),true,(97481/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(28527/250000)⟩, ⟨areaIndex (2,5,8),true,(117787/1000000)⟩, ⟨areaIndex (0,2,5),true,(7493/50000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 28,[3],⟨areaIndex (2,3,4),false,(696213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[135, 161, 171, 8, 5, 25],⟨areaIndex (4,7,9),true,(2172/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[134, 149, 172, 10, 179, 20, 145],⟨areaIndex (3,4,7),true,(154901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[135, 150, 173, 11, 178, 20, 80],⟨areaIndex (3,7,8),true,(64297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[6, 148, 177, 179, 174, 144, 2],⟨areaIndex (7,8,9),true,(49273/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[135, 161, 169, 172, 33, 31, 180],⟨areaIndex (0,7,8),true,(3223/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[133, 150, 168, 12, 189, 27, 180],⟨areaIndex (0,5,8),true,(57311/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 4, 159, 163, 164, 10],⟨areaIndex (2,5,7),true,(33321/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 5, 160, 164, 99, 153],⟨areaIndex (3,5,7),false,(81533/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 6, 161, 165, 9, 99],⟨areaIndex (4,5,7),false,(131161/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 146, 6, 152, 24, 193, 17],⟨areaIndex (0,1,8),true,(118119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 147, 7, 153, 168, 3],⟨areaIndex (2,5,8),true,(58977/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(58977/500000)⟩, ⟨areaIndex (0,1,8),true,(118119/1000000)⟩, ⟨areaIndex (4,5,7),false,(131161/250000)⟩,
   ⟨areaIndex (3,5,7),false,(81533/125000)⟩, ⟨areaIndex (2,5,7),true,(33321/250000)⟩, ⟨areaIndex (0,5,8),true,(57311/500000)⟩,
   ⟨areaIndex (0,7,8),true,(3223/31250)⟩, ⟨areaIndex (7,8,9),true,(49273/500000)⟩, ⟨areaIndex (3,7,8),true,(64297/500000)⟩,
   ⟨areaIndex (3,4,7),true,(154901/1000000)⟩, ⟨areaIndex (4,7,9),true,(2172/15625)⟩, ⟨areaIndex (2,3,4),false,(696213/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 148, 149, 150, 34, 23, 20],⟨areaIndex (0,2,8),true,(148059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 149, 150, 151, 32, 105, 180],⟨areaIndex (1,2,8),true,(34503/200000)⟩⟩,
   .regular ⟨.polynomial 29,[151, 9],⟨areaIndex (1,4,9),true,(174599/250000)⟩⟩, .regular ⟨.polynomial 31,[2, 188, 166],⟨areaIndex (0,2,4),true,(334059/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[191, 9, 158],⟨areaIndex (0,3,5),true,(150311/500000)⟩⟩, .regular ⟨.polynomial 33,[190, 11, 154],⟨areaIndex (0,4,7),true,(18071/62500)⟩⟩,
   .regular ⟨.polynomial 34,[4, 180, 169],⟨areaIndex (1,2,4),true,(71703/200000)⟩⟩, .regular ⟨.polynomial 35,[175, 171, 16],⟨areaIndex (2,3,4),true,(340901/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[176, 168, 16],⟨areaIndex (2,3,8),true,(157297/500000)⟩⟩, .regular ⟨.polynomial 37,[172, 9, 159],⟨areaIndex (2,4,5),true,(151977/500000)⟩⟩,
   .regular ⟨.polynomial 38,[174, 169, 20],⟨areaIndex (2,4,9),true,(20313/62500)⟩⟩, .regular ⟨.polynomial 3,[206, 186, 28, 188, 146],⟨areaIndex (0,1,3),true,(46043/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(46043/200000)⟩, ⟨areaIndex (2,4,9),true,(20313/62500)⟩, ⟨areaIndex (2,4,5),true,(151977/500000)⟩,
   ⟨areaIndex (2,3,8),true,(157297/500000)⟩, ⟨areaIndex (2,3,4),true,(340901/1000000)⟩, ⟨areaIndex (1,2,4),true,(71703/200000)⟩,
   ⟨areaIndex (0,4,7),true,(18071/62500)⟩, ⟨areaIndex (0,3,5),true,(150311/500000)⟩, ⟨areaIndex (0,2,4),true,(334059/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(174599/250000)⟩, ⟨areaIndex (1,2,8),true,(34503/200000)⟩, ⟨areaIndex (0,2,8),true,(148059/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 4,[181, 176, 180, 2, 23],⟨areaIndex (2,5,7),true,(66653/500000)⟩⟩, .regular ⟨.polynomial 5,[187, 2, 10, 176, 154],⟨areaIndex (4,8,9),true,(6151/50000)⟩⟩,
   .regular ⟨.polynomial 6,[209, 183, 9, 118, 152],⟨areaIndex (0,2,5),true,(937/6250)⟩⟩, .regular ⟨.polynomial 7,[184, 163, 2, 169, 18],⟨areaIndex (2,5,8),true,(117957/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[171, 17, 13, 203, 191, 201, 155],⟨areaIndex (0,8,9),true,(114207/1000000)⟩⟩, .regular ⟨.polynomial 39,[13, 189, 181, 34, 11, 195, 153],⟨areaIndex (0,2,7),true,(9829/100000)⟩⟩,
   .regular ⟨.polynomial 14,[190, 14, 200, 11, 35, 182, 31],⟨areaIndex (0,1,7),true,(135211/1000000)⟩⟩, .regular ⟨.polynomial 15,[215, 108, 16, 206, 36, 175, 162],⟨areaIndex (1,3,8),true,(122879/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 202, 192],⟨areaIndex (0,1,9),true,(321211/1000000)⟩⟩, .regular ⟨.polynomial 18,[206, 4, 7],⟨areaIndex (0,4,9),true,(330227/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[185, 6, 172],⟨areaIndex (2,4,5),true,(303957/1000000)⟩⟩, .regular ⟨.polynomial 24,[11],⟨areaIndex (0,3,4),false,(153957/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(153957/200000)⟩, ⟨areaIndex (2,4,5),true,(303957/1000000)⟩, ⟨areaIndex (0,4,9),true,(330227/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(321211/1000000)⟩, ⟨areaIndex (1,3,8),true,(122879/1000000)⟩, ⟨areaIndex (0,1,7),true,(135211/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(9829/100000)⟩, ⟨areaIndex (0,8,9),true,(114207/1000000)⟩, ⟨areaIndex (2,5,8),true,(117957/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(937/6250)⟩, ⟨areaIndex (4,8,9),true,(6151/50000)⟩, ⟨areaIndex (2,5,7),true,(66653/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 25,[1],⟨areaIndex (2,4,9),false,(696043/1000000)⟩⟩, .regular ⟨.polynomial 28,[17],⟨areaIndex (2,4,5),false,(659099/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[3],⟨areaIndex (2,3,4),false,(696043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[173, 199, 209, 8, 5, 24],⟨areaIndex (4,7,9),true,(13903/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[172, 187, 210, 10, 217, 20, 183],⟨areaIndex (3,4,7),true,(19381/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[173, 188, 211, 11, 216, 20, 118],⟨areaIndex (3,7,8),true,(32199/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[6, 186, 215, 217, 212, 182, 2],⟨areaIndex (7,8,9),true,(98561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[173, 199, 207, 210, 32, 30, 218],⟨areaIndex (0,7,8),true,(1621/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[171, 188, 206, 12, 227, 27, 218],⟨areaIndex (0,5,8),true,(28661/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 4, 197, 201, 202, 10],⟨areaIndex (2,5,7),true,(133339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 5, 198, 202, 137, 191],⟨areaIndex (3,5,7),false,(326101/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 6, 199, 203, 9, 137],⟨areaIndex (4,5,7),false,(523857/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(523857/1000000)⟩, ⟨areaIndex (3,5,7),false,(326101/500000)⟩, ⟨areaIndex (2,5,7),true,(133339/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(28661/250000)⟩, ⟨areaIndex (0,7,8),true,(1621/15625)⟩, ⟨areaIndex (7,8,9),true,(98561/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(32199/250000)⟩, ⟨areaIndex (3,4,7),true,(19381/125000)⟩, ⟨areaIndex (4,7,9),true,(13903/100000)⟩,
   ⟨areaIndex (2,3,4),false,(696043/1000000)⟩, ⟨areaIndex (2,4,5),false,(659099/1000000)⟩, ⟨areaIndex (2,4,9),false,(696043/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 184, 6, 190, 24, 231, 17],⟨areaIndex (0,1,8),true,(23717/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 185, 7, 191, 206, 3],⟨areaIndex (2,5,8),true,(117973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 186, 187, 188, 34, 23, 20],⟨areaIndex (0,2,8),true,(149311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 187, 188, 189, 32, 143, 218],⟨areaIndex (1,2,8),true,(173157/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[189, 9],⟨areaIndex (1,4,9),true,(698411/1000000)⟩⟩, .regular ⟨.polynomial 31,[2, 226, 204],⟨areaIndex (0,2,4),true,(335311/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[229, 9, 196],⟨areaIndex (0,3,5),true,(75161/250000)⟩⟩, .regular ⟨.polynomial 33,[228, 11, 192],⟨areaIndex (0,4,7),true,(18109/62500)⟩⟩,
   .regular ⟨.polynomial 34,[4, 218, 207],⟨areaIndex (1,2,4),true,(359157/1000000)⟩⟩, .regular ⟨.polynomial 35,[213, 209, 16],⟨areaIndex (2,3,4),true,(42631/125000)⟩⟩,
   .regular ⟨.polynomial 36,[214, 206, 16],⟨areaIndex (2,3,8),true,(78699/250000)⟩⟩, .regular ⟨.polynomial 37,[210, 9, 197],⟨areaIndex (2,4,5),true,(303973/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(303973/1000000)⟩, ⟨areaIndex (2,3,8),true,(78699/250000)⟩, ⟨areaIndex (2,3,4),true,(42631/125000)⟩,
   ⟨areaIndex (1,2,4),true,(359157/1000000)⟩, ⟨areaIndex (0,4,7),true,(18109/62500)⟩, ⟨areaIndex (0,3,5),true,(75161/250000)⟩,
   ⟨areaIndex (0,2,4),true,(335311/1000000)⟩, ⟨areaIndex (1,4,9),true,(698411/1000000)⟩, ⟨areaIndex (1,2,8),true,(173157/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(149311/1000000)⟩, ⟨areaIndex (2,5,8),true,(117973/1000000)⟩, ⟨areaIndex (0,1,8),true,(23717/200000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 38,[212, 207, 20],⟨areaIndex (2,4,9),true,(32503/100000)⟩⟩, .regular ⟨.polynomial 3,[244, 224, 28, 226, 184],⟨areaIndex (0,1,3),true,(46243/200000)⟩⟩,
   .regular ⟨.polynomial 5,[224, 1, 9, 213, 191],⟨areaIndex (4,8,9),true,(7689/62500)⟩⟩, .regular ⟨.polynomial 6,[246, 220, 8, 155, 189],⟨areaIndex (0,2,5),true,(74963/500000)⟩⟩,
   .regular ⟨.polynomial 12,[207, 15, 11, 239, 227, 237, 191],⟨areaIndex (0,8,9),true,(114257/1000000)⟩⟩, .regular ⟨.polynomial 39,[11, 225, 217, 32, 9, 231, 189],⟨areaIndex (0,2,7),true,(98647/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[226, 12, 236, 9, 33, 218, 29],⟨areaIndex (0,1,7),true,(135707/1000000)⟩⟩, .regular ⟨.polynomial 15,[251, 144, 14, 242, 34, 211, 198],⟨areaIndex (1,3,8),true,(15381/125000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 238, 228],⟨areaIndex (0,1,9),true,(321707/1000000)⟩⟩, .regular ⟨.polynomial 18,[242, 4, 6],⟨areaIndex (0,4,9),true,(330281/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[8],⟨areaIndex (0,3,4),false,(153757/200000)⟩⟩, .regular ⟨.polynomial 25,[11],⟨areaIndex (2,4,9),false,(696027/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(696027/1000000)⟩, ⟨areaIndex (0,3,4),false,(153757/200000)⟩, ⟨areaIndex (0,4,9),true,(330281/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(321707/1000000)⟩, ⟨areaIndex (1,3,8),true,(15381/125000)⟩, ⟨areaIndex (0,1,7),true,(135707/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(98647/1000000)⟩, ⟨areaIndex (0,8,9),true,(114257/1000000)⟩, ⟨areaIndex (0,2,5),true,(74963/500000)⟩,
   ⟨areaIndex (4,8,9),true,(7689/62500)⟩, ⟨areaIndex (0,1,3),true,(46243/200000)⟩, ⟨areaIndex (2,4,9),true,(32503/100000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 28,[14],⟨areaIndex (2,4,5),false,(82369/125000)⟩⟩, .regular ⟨.polynomial 28,[13],⟨areaIndex (2,3,4),false,(696027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[208, 234, 244, 7, 4, 21],⟨areaIndex (4,7,9),true,(139039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[207, 222, 245, 9, 252, 17, 218],⟨areaIndex (3,4,7),true,(155069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[208, 223, 246, 10, 251, 17, 153],⟨areaIndex (3,7,8),true,(3221/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[6, 221, 250, 252, 247, 217, 2],⟨areaIndex (7,8,9),true,(98569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[208, 234, 242, 245, 29, 27, 253],⟨areaIndex (0,7,8),true,(51987/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[206, 223, 241, 11, 262, 24, 253],⟨areaIndex (0,5,8),true,(57323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 4, 232, 236, 237, 20],⟨areaIndex (2,5,7),true,(4167/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 5, 233, 237, 172, 226],⟨areaIndex (3,5,7),false,(163049/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 6, 234, 238, 9, 172],⟨areaIndex (4,5,7),false,(261873/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 219, 6, 225, 21, 266, 16],⟨areaIndex (0,1,8),true,(59399/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(59399/500000)⟩, ⟨areaIndex (4,5,7),false,(261873/500000)⟩, ⟨areaIndex (3,5,7),false,(163049/250000)⟩,
   ⟨areaIndex (2,5,7),true,(4167/31250)⟩, ⟨areaIndex (0,5,8),true,(57323/500000)⟩, ⟨areaIndex (0,7,8),true,(51987/500000)⟩,
   ⟨areaIndex (7,8,9),true,(98569/1000000)⟩, ⟨areaIndex (3,7,8),true,(3221/25000)⟩, ⟨areaIndex (3,4,7),true,(155069/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(139039/1000000)⟩, ⟨areaIndex (2,3,4),false,(696027/1000000)⟩, ⟨areaIndex (2,4,5),false,(82369/125000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 220, 7, 226, 241, 3],⟨areaIndex (2,5,8),true,(4719/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 221, 222, 223, 31, 21, 19],⟨areaIndex (0,2,8),true,(9361/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 222, 223, 224, 29, 178, 253],⟨areaIndex (1,2,8),true,(21661/125000)⟩⟩, .regular ⟨.polynomial 29,[224, 9],⟨areaIndex (1,4,9),true,(698419/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 261, 239],⟨areaIndex (0,2,4),true,(10493/31250)⟩⟩, .regular ⟨.polynomial 32,[264, 9, 231],⟨areaIndex (0,3,5),true,(150323/500000)⟩⟩,
   .regular ⟨.polynomial 33,[263, 11, 227],⟨areaIndex (0,4,7),true,(144987/500000)⟩⟩, .regular ⟨.polynomial 34,[4, 253, 242],⟨areaIndex (1,2,4),true,(44911/125000)⟩⟩,
   .regular ⟨.polynomial 35,[248, 244, 16],⟨areaIndex (2,3,4),true,(341069/1000000)⟩⟩, .regular ⟨.polynomial 36,[249, 241, 16],⟨areaIndex (2,3,8),true,(7871/25000)⟩⟩,
   .regular ⟨.polynomial 37,[245, 9, 232],⟨areaIndex (2,4,5),true,(12159/40000)⟩⟩, .regular ⟨.polynomial 38,[247, 242, 20],⟨areaIndex (2,4,9),true,(325039/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(325039/1000000)⟩, ⟨areaIndex (2,4,5),true,(12159/40000)⟩, ⟨areaIndex (2,3,8),true,(7871/25000)⟩,
   ⟨areaIndex (2,3,4),true,(341069/1000000)⟩, ⟨areaIndex (1,2,4),true,(44911/125000)⟩, ⟨areaIndex (0,4,7),true,(144987/500000)⟩,
   ⟨areaIndex (0,3,5),true,(150323/500000)⟩, ⟨areaIndex (0,2,4),true,(10493/31250)⟩, ⟨areaIndex (1,4,9),true,(698419/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(21661/125000)⟩, ⟨areaIndex (0,2,8),true,(9361/62500)⟩, ⟨areaIndex (2,5,8),true,(4719/40000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 3,[279, 259, 27, 261, 219],⟨areaIndex (0,1,3),true,(23153/100000)⟩⟩, .regular ⟨.polynomial 5,[259, 1, 9, 248, 226],⟨areaIndex (4,8,9),true,(61513/500000)⟩⟩,
   .regular ⟨.polynomial 12,[241, 14, 10, 273, 261, 271, 225],⟨areaIndex (0,8,9),true,(2857/25000)⟩⟩, .regular ⟨.polynomial 39,[10, 259, 251, 30, 8, 265, 223],⟨areaIndex (0,2,7),true,(24693/250000)⟩⟩,
   .regular ⟨.polynomial 14,[260, 11, 270, 8, 31, 252, 28],⟨areaIndex (0,1,7),true,(8491/62500)⟩⟩, .regular ⟨.polynomial 15,[285, 178, 13, 276, 32, 245, 232],⟨areaIndex (1,3,8),true,(123101/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 272, 262],⟨areaIndex (0,1,9),true,(5029/15625)⟩⟩, .regular ⟨.polynomial 18,[276, 4, 5],⟨areaIndex (0,4,9),true,(165153/500000)⟩⟩,
   .regular ⟨.polynomial 24,[7],⟨areaIndex (0,3,4),false,(76847/100000)⟩⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (2,4,9),false,(27841/40000)⟩⟩,
   .regular ⟨.polynomial 28,[13],⟨areaIndex (2,4,5),false,(658931/1000000)⟩⟩, .regular ⟨.polynomial 28,[12],⟨areaIndex (2,3,4),false,(27841/40000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(27841/40000)⟩, ⟨areaIndex (2,4,5),false,(658931/1000000)⟩, ⟨areaIndex (2,4,9),false,(27841/40000)⟩,
   ⟨areaIndex (0,3,4),false,(76847/100000)⟩, ⟨areaIndex (0,4,9),true,(165153/500000)⟩, ⟨areaIndex (0,1,9),true,(5029/15625)⟩,
   ⟨areaIndex (1,3,8),true,(123101/1000000)⟩, ⟨areaIndex (0,1,7),true,(8491/62500)⟩, ⟨areaIndex (0,2,7),true,(24693/250000)⟩,
   ⟨areaIndex (0,8,9),true,(2857/25000)⟩, ⟨areaIndex (4,8,9),true,(61513/500000)⟩, ⟨areaIndex (0,1,3),true,(23153/100000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[242, 268, 278, 7, 4, 20],⟨areaIndex (4,7,9),true,(34761/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[241, 256, 279, 9, 286, 16, 252],⟨areaIndex (3,4,7),true,(2423/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[242, 257, 280, 10, 285, 16, 187],⟨areaIndex (3,7,8),true,(128851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[6, 255, 284, 286, 281, 251, 2],⟨areaIndex (7,8,9),true,(24643/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[242, 268, 276, 279, 28, 26, 287],⟨areaIndex (0,7,8),true,(20813/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[240, 257, 275, 11, 296, 23, 287],⟨areaIndex (0,5,8),true,(114647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 4, 266, 270, 205, 259],⟨areaIndex (3,5,7),false,(130439/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 5, 267, 271, 8, 205],⟨areaIndex (4,5,7),false,(523731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 252, 5, 258, 19, 299, 15],⟨areaIndex (0,1,8),true,(7429/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[1, 253, 254, 255, 28, 53, 17],⟨areaIndex (0,2,8),true,(7497/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 254, 255, 256, 26, 210, 285],⟨areaIndex (1,2,8),true,(173313/1000000)⟩⟩, .regular ⟨.polynomial 29,[256, 7],⟨areaIndex (1,4,9),true,(349211/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(349211/500000)⟩, ⟨areaIndex (1,2,8),true,(173313/1000000)⟩, ⟨areaIndex (0,2,8),true,(7497/50000)⟩,
   ⟨areaIndex (0,1,8),true,(7429/62500)⟩, ⟨areaIndex (4,5,7),false,(523731/1000000)⟩, ⟨areaIndex (3,5,7),false,(130439/200000)⟩,
   ⟨areaIndex (0,5,8),true,(114647/1000000)⟩, ⟨areaIndex (0,7,8),true,(20813/200000)⟩, ⟨areaIndex (7,8,9),true,(24643/250000)⟩,
   ⟨areaIndex (3,7,8),true,(128851/1000000)⟩, ⟨areaIndex (3,4,7),true,(2423/15625)⟩, ⟨areaIndex (4,7,9),true,(34761/250000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 31,[2, 293, 271],⟨areaIndex (0,2,4),true,(16797/50000)⟩⟩, .regular ⟨.polynomial 32,[296, 7, 263],⟨areaIndex (0,3,5),true,(300647/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[295, 9, 259],⟨areaIndex (0,4,7),true,(58013/200000)⟩⟩, .regular ⟨.polynomial 34,[4, 285, 274],⟨areaIndex (1,2,4),true,(359313/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[280, 276, 14],⟨areaIndex (2,3,4),true,(21317/62500)⟩⟩, .regular ⟨.polynomial 36,[281, 273, 14],⟨areaIndex (2,3,8),true,(314851/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[278, 273, 17],⟨areaIndex (2,4,9),true,(81261/250000)⟩⟩, .regular ⟨.polynomial 3,[310, 290, 24, 292, 250],⟨areaIndex (0,1,3),true,(1853/8000)⟩⟩,
   .regular ⟨.polynomial 5,[290, 1, 8, 279, 257],⟨areaIndex (4,8,9),true,(123027/1000000)⟩⟩, .regular ⟨.polynomial 6,[312, 286, 7, 221, 255],⟨areaIndex (0,2,5),true,(149927/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[273, 13, 10, 305, 293, 303, 257],⟨areaIndex (0,8,9),true,(114287/1000000)⟩⟩, .regular ⟨.polynomial 39,[10, 291, 283, 28, 8, 297, 255],⟨areaIndex (0,2,7),true,(49407/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(49407/500000)⟩, ⟨areaIndex (0,8,9),true,(114287/1000000)⟩, ⟨areaIndex (0,2,5),true,(149927/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(123027/1000000)⟩, ⟨areaIndex (0,1,3),true,(1853/8000)⟩, ⟨areaIndex (2,4,9),true,(81261/250000)⟩,
   ⟨areaIndex (2,3,8),true,(314851/1000000)⟩, ⟨areaIndex (2,3,4),true,(21317/62500)⟩, ⟨areaIndex (1,2,4),true,(359313/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(58013/200000)⟩, ⟨areaIndex (0,3,5),true,(300647/1000000)⟩, ⟨areaIndex (0,2,4),true,(16797/50000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 14,[292, 11, 302, 8, 29, 284, 26],⟨areaIndex (0,1,7),true,(135901/1000000)⟩⟩, .regular ⟨.polynomial 17,[0, 303, 293],⟨areaIndex (0,1,9),true,(321901/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[307, 3, 5],⟨areaIndex (0,4,9),true,(165157/500000)⟩⟩, .regular ⟨.polynomial 24,[7],⟨areaIndex (0,3,4),false,(6147/8000)⟩⟩,
   .regular ⟨.polynomial 28,[11],⟨areaIndex (2,4,5),false,(41183/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[271, 297, 307, 4, 2, 17],⟨areaIndex (4,7,9),true,(27809/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[270, 285, 308, 6, 313, 12, 215],⟨areaIndex (3,7,8),true,(25771/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[3, 283, 312, 314, 309, 279, 1],⟨areaIndex (7,8,9),true,(98573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[270, 296, 304, 307, 23, 22, 315],⟨areaIndex (0,7,8),true,(3253/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[33, 31, 293, 297, 4, 231],⟨areaIndex (4,5,7),false,(32733/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[27, 278, 3, 284, 14, 325, 9],⟨areaIndex (0,1,8),true,(29721/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[1, 279, 280, 281, 22, 13, 11],⟨areaIndex (0,2,8),true,(149997/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(149997/1000000)⟩, ⟨areaIndex (0,1,8),true,(29721/250000)⟩, ⟨areaIndex (4,5,7),false,(32733/62500)⟩,
   ⟨areaIndex (0,7,8),true,(3253/31250)⟩, ⟨areaIndex (7,8,9),true,(98573/1000000)⟩, ⟨areaIndex (3,7,8),true,(25771/200000)⟩,
   ⟨areaIndex (4,7,9),true,(27809/200000)⟩, ⟨areaIndex (2,4,5),false,(41183/62500)⟩, ⟨areaIndex (0,3,4),false,(6147/8000)⟩,
   ⟨areaIndex (0,4,9),true,(165157/500000)⟩, ⟨areaIndex (0,1,9),true,(321901/1000000)⟩, ⟨areaIndex (0,1,7),true,(135901/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 280, 281, 282, 20, 236, 311],⟨areaIndex (1,2,8),true,(86659/500000)⟩⟩, .regular ⟨.polynomial 29,[282, 5],⟨areaIndex (1,4,9),true,(698423/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 319, 297],⟨areaIndex (0,2,4),true,(335997/1000000)⟩⟩, .regular ⟨.polynomial 33,[320, 6, 284],⟨areaIndex (0,4,7),true,(18131/62500)⟩⟩,
   .regular ⟨.polynomial 34,[3, 310, 299],⟨areaIndex (1,2,4),true,(179659/500000)⟩⟩, .regular ⟨.polynomial 36,[305, 297, 10],⟨areaIndex (2,3,8),true,(62971/200000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 310, 302, 16, 2, 316, 274],⟨areaIndex (0,2,7),true,(24707/250000)⟩⟩, .regular ⟨.polynomial 14,[311, 4, 321, 2, 17, 303, 45],⟨areaIndex (0,1,7),true,(33979/250000)⟩⟩,
   .regular ⟨.polynomial 16,[321, 288, 317, 300, 244, 13, 243],⟨areaIndex (1,7,8),true,(130537/1000000)⟩⟩, .regular ⟨.polynomial 17,[1, 323, 313],⟨areaIndex (0,1,9),true,(80479/250000)⟩⟩,
   .regular ⟨.polynomial 20,[316, 1, 291],⟨areaIndex (1,4,7),true,(316537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[287, 302, 325, 4, 330, 5, 232],⟨areaIndex (3,7,8),true,(16107/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(16107/125000)⟩, ⟨areaIndex (1,4,7),true,(316537/1000000)⟩, ⟨areaIndex (0,1,9),true,(80479/250000)⟩,
   ⟨areaIndex (1,7,8),true,(130537/1000000)⟩, ⟨areaIndex (0,1,7),true,(33979/250000)⟩, ⟨areaIndex (0,2,7),true,(24707/250000)⟩,
   ⟨areaIndex (2,3,8),true,(62971/200000)⟩, ⟨areaIndex (1,2,4),true,(179659/500000)⟩, ⟨areaIndex (0,4,7),true,(18131/62500)⟩,
   ⟨areaIndex (0,2,4),true,(335997/1000000)⟩, ⟨areaIndex (1,4,9),true,(698423/1000000)⟩, ⟨areaIndex (1,2,8),true,(86659/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[286, 312, 320, 323, 13, 12, 331],⟨areaIndex (0,7,8),true,(52053/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[15, 293, 294, 295, 10, 27, 6],⟨areaIndex (0,2,8),true,(2344/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[16, 294, 295, 296, 9, 250, 325],⟨areaIndex (1,2,8),true,(173319/1000000)⟩⟩, .regular ⟨.polynomial 31,[1, 332, 310],⟨areaIndex (0,2,4),true,(21001/62500)⟩⟩,
   .regular ⟨.polynomial 33,[333, 3, 297],⟨areaIndex (0,4,7),true,(145053/500000)⟩⟩, .regular ⟨.polynomial 34,[2, 323, 312],⟨areaIndex (1,2,4),true,(359319/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[318, 310, 6],⟨areaIndex (2,3,8),true,(39357/125000)⟩⟩, .regular ⟨.polynomial 3,[346, 326, 9, 328, 286],⟨areaIndex (0,1,3),true,(231663/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 324, 316, 10, 3, 330, 288],⟨areaIndex (0,2,7),true,(6177/62500)⟩⟩, .regular ⟨.polynomial 14,[325, 5, 335, 3, 11, 317, 59],⟨areaIndex (0,1,7),true,(1699/12500)⟩⟩,
   .regular ⟨.polynomial 17,[0, 336, 326],⟨areaIndex (0,1,9),true,(1006/3125)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (0,3,4),false,(768337/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(768337/1000000)⟩, ⟨areaIndex (0,1,9),true,(1006/3125)⟩, ⟨areaIndex (0,1,7),true,(1699/12500)⟩,
   ⟨areaIndex (0,2,7),true,(6177/62500)⟩, ⟨areaIndex (0,1,3),true,(231663/1000000)⟩, ⟨areaIndex (2,3,8),true,(39357/125000)⟩,
   ⟨areaIndex (1,2,4),true,(359319/1000000)⟩, ⟨areaIndex (0,4,7),true,(145053/500000)⟩, ⟨areaIndex (0,2,4),true,(21001/62500)⟩,
   ⟨areaIndex (1,2,8),true,(173319/1000000)⟩, ⟨areaIndex (0,2,8),true,(2344/15625)⟩, ⟨areaIndex (0,7,8),true,(52053/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[0, 312, 341, 343, 1, 331, 22],⟨areaIndex (1,8,9),true,(167481/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[27, 305, 306, 307, 9, 39, 4],⟨areaIndex (0,2,8),true,(75011/500000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 343, 321],⟨areaIndex (0,2,4),true,(168011/500000)⟩⟩, .regular ⟨.polynomial 14,[331, 0, 341, 9, 4, 323, 65],⟨areaIndex (0,1,7),true,(67961/500000)⟩⟩,
   .regular ⟨.polynomial 17,[0, 342, 332],⟨areaIndex (0,1,9),true,(160961/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(160961/500000)⟩, ⟨areaIndex (0,1,7),true,(67961/500000)⟩, ⟨areaIndex (0,2,4),true,(168011/500000)⟩,
   ⟨areaIndex (0,2,8),true,(75011/500000)⟩, ⟨areaIndex (1,8,9),true,(167481/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(160961/500000)⟩, ⟨areaIndex (0,3,5),true,(300647/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(359319/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(316537/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(698423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(167481/500000)⟩,
   ⟨areaIndex (2,3,4),true,(21317/62500)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(39357/125000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpppmmStage1
