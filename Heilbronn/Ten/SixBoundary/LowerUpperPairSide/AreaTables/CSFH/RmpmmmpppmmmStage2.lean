module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmpppmmm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpppmmmStage2

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((161/1000),(349637/500000)), ((55423/500000),(201211/500000)), ((476801/1000000),(881577/1000000)), ((152393/250000),(907/1000)), ((55423/500000),(775291/1000000)), ((152393/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((107979/250000),(42611/50000)), ((148163/1000000),(140117/250000)), ((101923/500000),(357317/500000)), ((367389/1000000),(888043/1000000)), ((810083/1000000),(1)), ((120659/1000000),(593219/1000000))]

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
   Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(769477848683/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(804003281/1000000000)⟩, ⟨areaIndex (2,8,9),false,(313272650851/500000000000)⟩,
   ⟨areaIndex (2,4,9),false,(148058091829/200000000000)⟩, ⟨areaIndex (2,4,5),false,(102098503801/125000000000)⟩, ⟨areaIndex (2,3,5),false,(955657507/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(171024037/200000000)⟩, ⟨areaIndex (1,5,9),false,(477454976637/500000000000)⟩, ⟨areaIndex (1,4,9),false,(444577/500000)⟩,
   ⟨areaIndex (1,3,5),false,(494845661/500000000)⟩, ⟨areaIndex (1,3,4),false,(444577/500000)⟩, ⟨areaIndex (1,2,4),false,(770731/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(870276014231/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(839/1000)⟩,
   ⟨areaIndex (0,3,4),false,(98659698511/125000000000)⟩, ⟨areaIndex (0,2,9),false,(129741373989/200000000000)⟩, ⟨areaIndex (0,2,5),false,(739643103/1000000000)⟩,
   ⟨areaIndex (0,2,4),false,(432232477/500000000)⟩, ⟨areaIndex (0,1,9),false,(68751822747/100000000000)⟩, ⟨areaIndex (0,1,3),false,(195716878093/250000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(29705456719/100000000000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(152393/250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(93719894543/250000000000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(55423/500000)⟩,
   ⟨areaIndex (0,1,3),true,(26340301489/125000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (769477848683/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (804003281/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (313272650851/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (148058091829/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (102098503801/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (955657507/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (171024037/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (477454976637/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (444577/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (494845661/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (444577/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (770731/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (870276014231/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (839/1000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (98659698511/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (129741373989/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (739643103/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (432232477/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (68751822747/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (195716878093/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (29705456719/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (152393/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (93719894543/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (55423/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (26340301489/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,0,1,5,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 9 2 3 4 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 4 0 1 7 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 4 3 5 8 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 3 8 0 1 4 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 5 8 0 1 4 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 5 9 1 2 4 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 8 1 2 3 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 9 0 1 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 8 9 0 2 3 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,1,7,9)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,4,8,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,2,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,4,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (2,3,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,5,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,5,8,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (4,5,8,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def terms26 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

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

def terms28 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((879341/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-1),[(0,2,9),(2,8,9)]), ((-1023/1000),[(0,2,9)]), ((1023/1000),[(0,2,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 0) (c := 5) (d := 8) (e := 9) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms31 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (0,1,9) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,2,4) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,3,5) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,4,7) 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (1,2,4) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,3,4) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,3,8) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,4,5) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,4,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (2,5,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (2,8,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (3,5,9) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 1 9 0 2 4 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (0,2,7,9)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (0,4,9) 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (4,5,7) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   clause26_holds S hbox hs,
   clause27_holds S hbox hs,
   clause28_holds S hbox hs,
   clause29_holds S hbox hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[73, 51, 70, 55, 20],⟨areaIndex (1,2,5),true,(105557/1000000)⟩⟩, .regular ⟨.polynomial 1,[44, 39, 43, 40, 7],⟨areaIndex (2,5,7),true,(5291/50000)⟩⟩,
   .regular ⟨.polynomial 2,[74, 29, 65, 51, 11],⟨areaIndex (0,3,9),true,(27611/200000)⟩⟩, .regular ⟨.polynomial 3,[51, 39, 50, 40, 14],⟨areaIndex (4,8,9),true,(58703/500000)⟩⟩,
   .regular ⟨.polynomial 4,[74, 47, 67, 3, 13],⟨areaIndex (0,2,5),true,(94971/1000000)⟩⟩, .regular ⟨.polynomial 5,[48, 26, 40, 33, 6],⟨areaIndex (2,5,8),true,(28137/250000)⟩⟩,
   .regular ⟨.polynomial 6,[64, 51, 62, 53, 25],⟨areaIndex (4,7,9),true,(4113/31250)⟩⟩, .regular ⟨.polynomial 7,[51, 63, 45, 4, 49, 65, 23],⟨areaIndex (3,4,7),true,(99787/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[53, 75, 64, 62, 77, 46, 11],⟨areaIndex (0,1,7),true,(105149/1000000)⟩⟩, .regular ⟨.polynomial 9,[37, 45, 30, 53, 36, 46, 13],⟨areaIndex (3,8,9),true,(95301/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[81, 0, 57, 72, 79, 40, 23],⟨areaIndex (1,3,8),true,(23223/200000)⟩⟩, .regular ⟨.polynomial 11,[82, 32, 58, 68, 80, 35, 24],⟨areaIndex (1,5,8),true,(57911/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(57911/500000)⟩, ⟨areaIndex (1,3,8),true,(23223/200000)⟩, ⟨areaIndex (3,8,9),true,(95301/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(105149/1000000)⟩, ⟨areaIndex (3,4,7),true,(99787/1000000)⟩, ⟨areaIndex (4,7,9),true,(4113/31250)⟩,
   ⟨areaIndex (2,5,8),true,(28137/250000)⟩, ⟨areaIndex (0,2,5),true,(94971/1000000)⟩, ⟨areaIndex (4,8,9),true,(58703/500000)⟩,
   ⟨areaIndex (0,3,9),true,(27611/200000)⟩, ⟨areaIndex (2,5,7),true,(5291/50000)⟩, ⟨areaIndex (1,2,5),true,(105557/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[66, 33, 49, 58, 60, 47, 12],⟨areaIndex (1,2,8),true,(51671/500000)⟩⟩, .regular ⟨.polynomial 13,[68, 35, 64, 47, 12, 39, 18],⟨areaIndex (1,7,8),true,(96743/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[65, 70, 77, 59, 84, 39, 34],⟨areaIndex (5,7,9),true,(29151/250000)⟩⟩, .regular ⟨.polynomial 15,[83, 36, 78, 47, 10, 5, 20],⟨areaIndex (0,8,9),true,(25481/200000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 72, 61],⟨areaIndex (0,1,9),true,(291149/1000000)⟩⟩, .regular ⟨.polynomial 17,[76, 1, 13],⟨areaIndex (0,4,9),true,(337811/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 66, 55],⟨areaIndex (1,2,4),true,(144671/500000)⟩⟩, .regular ⟨.polynomial 19,[67, 5, 42],⟨areaIndex (1,4,7),true,(282743/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[62, 58, 12],⟨areaIndex (2,3,4),true,(285787/1000000)⟩⟩, .regular ⟨.polynomial 21,[58, 15, 45],⟨areaIndex (2,4,5),true,(74637/250000)⟩⟩,
   .regular ⟨.polynomial 22,[60, 55, 15],⟨areaIndex (2,4,9),true,(19851/62500)⟩⟩, .regular ⟨.polynomial 23,[21, 56, 8],⟨areaIndex (2,5,9),true,(9857/31250)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(9857/31250)⟩, ⟨areaIndex (2,4,9),true,(19851/62500)⟩, ⟨areaIndex (2,4,5),true,(74637/250000)⟩,
   ⟨areaIndex (2,3,4),true,(285787/1000000)⟩, ⟨areaIndex (1,4,7),true,(282743/1000000)⟩, ⟨areaIndex (1,2,4),true,(144671/500000)⟩,
   ⟨areaIndex (0,4,9),true,(337811/1000000)⟩, ⟨areaIndex (0,1,9),true,(291149/1000000)⟩, ⟨areaIndex (0,8,9),true,(25481/200000)⟩,
   ⟨areaIndex (5,7,9),true,(29151/250000)⟩, ⟨areaIndex (1,7,8),true,(96743/1000000)⟩, ⟨areaIndex (1,2,8),true,(51671/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[52, 14, 45],⟨areaIndex (3,5,9),true,(281301/1000000)⟩⟩, .regular ⟨.polynomial 25,[49, 21, 46],⟨areaIndex (4,5,9),true,(151703/500000)⟩⟩,
   .regular ⟨.polynomial 26,[90],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (2,4,9),false,(175363/250000)⟩⟩,
   .regular ⟨.polynomial 27,[5],⟨areaIndex (2,4,5),false,(42649/62500)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (2,5,9),false,(348297/500000)⟩⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (4,5,9),false,(21393/31250)⟩⟩, .regular ⟨.polynomial 29,[62],⟨areaIndex (3,5,9),false,(786341/1000000)⟩⟩,
   .support 30 ⟨areaIndex (0,2,9), areaIndex (2,8,9), areaIndex (0,2,8), (1023/1000)⟩ [97, 34] ⟨areaIndex (0,2,8),true,(27031/250000)⟩, .regular ⟨.polynomial 31,[88],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 32,[65],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 32,[78],⟨areaIndex (3,4,5),false,(153/500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(27031/250000)⟩, ⟨areaIndex (3,5,9),false,(786341/1000000)⟩, ⟨areaIndex (4,5,9),false,(21393/31250)⟩,
   ⟨areaIndex (2,5,9),false,(348297/500000)⟩, ⟨areaIndex (2,4,5),false,(42649/62500)⟩, ⟨areaIndex (2,4,9),false,(175363/250000)⟩,
   ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (4,5,9),true,(151703/500000)⟩, ⟨areaIndex (3,5,9),true,(281301/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 33,[14],⟨areaIndex (2,3,4),false,(175363/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[56, 82, 93, 28, 108, 45],⟨areaIndex (1,4,7),false,(63361/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[57, 83, 94, 29, 20, 85],⟨areaIndex (4,7,9),true,(34893/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[58, 84, 95, 30, 96, 27, 60],⟨areaIndex (5,7,8),true,(96087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[58, 77, 99, 7, 37, 80, 69],⟨areaIndex (3,8,9),true,(97847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[57, 74, 97, 107, 105, 20, 70],⟨areaIndex (3,4,7),true,(147303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[58, 75, 98, 108, 104, 83, 1],⟨areaIndex (3,7,8),true,(3009/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[58, 73, 102, 105, 116, 98, 24],⟨areaIndex (1,2,8),true,(138051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[59, 74, 103, 106, 35, 94, 24],⟨areaIndex (1,7,8),true,(29197/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[60, 75, 104, 107, 101, 70, 6],⟨areaIndex (7,8,9),true,(98487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[57, 83, 94, 2, 58, 9],⟨areaIndex (2,3,8),false,(615913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[57, 77, 95, 36, 117, 110, 108],⟨areaIndex (0,5,8),true,(56227/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(56227/500000)⟩, ⟨areaIndex (2,3,8),false,(615913/1000000)⟩, ⟨areaIndex (7,8,9),true,(98487/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(29197/250000)⟩, ⟨areaIndex (1,2,8),true,(138051/1000000)⟩, ⟨areaIndex (3,7,8),true,(3009/25000)⟩,
   ⟨areaIndex (3,4,7),true,(147303/1000000)⟩, ⟨areaIndex (3,8,9),true,(97847/1000000)⟩, ⟨areaIndex (5,7,8),true,(96087/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(34893/250000)⟩, ⟨areaIndex (1,4,7),false,(63361/100000)⟩, ⟨areaIndex (2,3,4),false,(175363/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,3,9, true⟩,[10, 71, 3, 96, 97, 77, 73],⟨areaIndex (3,8,9),true,(1203/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[11, 72, 4, 97, 96, 10],⟨areaIndex (4,8,9),true,(2447/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[13, 8, 88, 92, 93, 28],⟨areaIndex (2,5,7),true,(65797/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[14, 9, 89, 93, 16, 82],⟨areaIndex (3,5,7),false,(327083/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[15, 10, 90, 94, 23, 16],⟨areaIndex (4,5,7),false,(542011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[6, 10, 87, 95, 48, 116, 5],⟨areaIndex (0,5,7),true,(62699/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[24, 39, 87, 3, 127, 124, 37],⟨areaIndex (0,1,7),true,(2038/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 15, 12, 83, 98, 4],⟨areaIndex (2,5,8),true,(60323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[24, 77, 7, 84, 124, 51, 121],⟨areaIndex (0,2,8),true,(1873/12500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 17, 80, 81, 38, 23, 110],⟨areaIndex (1,2,8),true,(159721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[5, 18, 81, 82, 87, 33, 83],⟨areaIndex (3,8,9),true,(125309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[28, 80, 9, 83, 119, 5, 115],⟨areaIndex (0,7,8),true,(62029/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(62029/500000)⟩, ⟨areaIndex (3,8,9),true,(125309/1000000)⟩, ⟨areaIndex (1,2,8),true,(159721/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(1873/12500)⟩, ⟨areaIndex (2,5,8),true,(60323/500000)⟩, ⟨areaIndex (0,1,7),true,(2038/15625)⟩,
   ⟨areaIndex (0,5,7),true,(62699/500000)⟩, ⟨areaIndex (4,5,7),false,(542011/1000000)⟩, ⟨areaIndex (3,5,7),false,(327083/500000)⟩,
   ⟨areaIndex (2,5,7),true,(65797/500000)⟩, ⟨areaIndex (4,8,9),true,(2447/20000)⟩, ⟨areaIndex (3,8,9),true,(1203/10000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[83, 14],⟨areaIndex (1,4,9),true,(698337/1000000)⟩⟩, .regular ⟨.polynomial 35,[95, 21],⟨areaIndex (2,3,5),true,(695937/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 118, 107],⟨areaIndex (0,1,9),true,(19777/62500)⟩⟩, .regular ⟨.polynomial 37,[6, 122, 100],⟨areaIndex (0,2,4),true,(2099/6250)⟩⟩,
   .regular ⟨.polynomial 38,[126, 16, 92],⟨areaIndex (0,3,5),true,(149227/500000)⟩⟩, .regular ⟨.polynomial 39,[124, 5, 88],⟨areaIndex (0,4,7),true,(155029/500000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 114, 103],⟨areaIndex (1,2,4),true,(345721/1000000)⟩⟩, .regular ⟨.polynomial 41,[109, 105, 25],⟨areaIndex (2,3,4),true,(333303/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[110, 102, 25],⟨areaIndex (2,3,8),true,(7659/25000)⟩⟩, .regular ⟨.polynomial 43,[106, 13, 93],⟨areaIndex (2,4,5),true,(153323/500000)⟩⟩,
   .regular ⟨.polynomial 44,[108, 103, 31],⟨areaIndex (2,4,9),true,(81393/250000)⟩⟩, .regular ⟨.polynomial 45,[20, 104, 56],⟨areaIndex (2,5,9),true,(170599/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(170599/500000)⟩, ⟨areaIndex (2,4,9),true,(81393/250000)⟩, ⟨areaIndex (2,4,5),true,(153323/500000)⟩,
   ⟨areaIndex (2,3,8),true,(7659/25000)⟩, ⟨areaIndex (2,3,4),true,(333303/1000000)⟩, ⟨areaIndex (1,2,4),true,(345721/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(155029/500000)⟩, ⟨areaIndex (0,3,5),true,(149227/500000)⟩, ⟨areaIndex (0,2,4),true,(2099/6250)⟩,
   ⟨areaIndex (0,1,9),true,(19777/62500)⟩, ⟨areaIndex (2,3,5),true,(695937/1000000)⟩, ⟨areaIndex (1,4,9),true,(698337/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[106, 105, 26],⟨areaIndex (2,8,9),true,(284487/1000000)⟩⟩, .regular ⟨.polynomial 47,[101, 14, 94],⟨areaIndex (3,5,9),true,(311309/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[144, 123, 11, 125, 81],⟨areaIndex (0,1,3),true,(14323/62500)⟩⟩, .regular ⟨.polynomial 1,[13, 113, 117, 5, 38],⟨areaIndex (2,5,7),true,(33231/250000)⟩⟩,
   .regular ⟨.polynomial 3,[124, 5, 15, 113, 87],⟨areaIndex (4,8,9),true,(123549/1000000)⟩⟩, .regular ⟨.polynomial 4,[147, 15, 12, 43, 86],⟨areaIndex (0,2,5),true,(37383/250000)⟩⟩,
   .regular ⟨.polynomial 5,[16, 99, 6, 106, 46],⟨areaIndex (2,5,8),true,(122661/1000000)⟩⟩, .regular ⟨.polynomial 49,[15, 124, 117, 16, 13, 131, 87],⟨areaIndex (0,2,7),true,(100653/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[125, 16, 136, 13, 17, 118, 52],⟨areaIndex (0,1,7),true,(33079/250000)⟩⟩, .regular ⟨.polynomial 9,[109, 10, 102, 13, 7, 118, 52],⟨areaIndex (3,8,9),true,(132223/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[153, 0, 21, 144, 19, 112, 95],⟨areaIndex (1,3,8),true,(125281/1000000)⟩⟩, .regular ⟨.polynomial 11,[154, 104, 22, 35, 20, 107, 96],⟨areaIndex (1,5,8),true,(16987/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(16987/125000)⟩, ⟨areaIndex (1,3,8),true,(125281/1000000)⟩, ⟨areaIndex (3,8,9),true,(132223/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(33079/250000)⟩, ⟨areaIndex (0,2,7),true,(100653/1000000)⟩, ⟨areaIndex (2,5,8),true,(122661/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(37383/250000)⟩, ⟨areaIndex (4,8,9),true,(123549/1000000)⟩, ⟨areaIndex (2,5,7),true,(33231/250000)⟩,
   ⟨areaIndex (0,1,3),true,(14323/62500)⟩, ⟨areaIndex (3,5,9),true,(311309/1000000)⟩, ⟨areaIndex (2,8,9),true,(284487/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 13,[139, 44, 135, 118, 50, 41, 49],⟨areaIndex (1,7,8),true,(129083/1000000)⟩⟩, .regular ⟨.polynomial 14,[136, 141, 20, 130, 155, 110, 58],⟨areaIndex (5,7,9),true,(129119/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[154, 107, 21, 13, 8, 4, 51],⟨areaIndex (0,8,9),true,(153849/1000000)⟩⟩, .regular ⟨.polynomial 16,[6, 143, 132],⟨areaIndex (0,1,9),true,(79579/250000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 144, 121],⟨areaIndex (0,2,9),true,(286653/1000000)⟩⟩, .regular ⟨.polynomial 17,[148, 2, 12],⟨areaIndex (0,4,9),true,(185199/500000)⟩⟩,
   .regular ⟨.polynomial 21,[127, 11, 114],⟨areaIndex (2,4,5),true,(308661/1000000)⟩⟩, .regular ⟨.polynomial 23,[15, 124, 5],⟨areaIndex (2,5,9),true,(355043/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[120, 10, 113],⟨areaIndex (3,5,9),true,(318223/1000000)⟩⟩, .regular ⟨.polynomial 25,[117, 16, 114],⟨areaIndex (4,5,9),true,(309549/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[19],⟨areaIndex (0,3,4),false,(48177/62500)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,9),false,(691339/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(691339/1000000)⟩, ⟨areaIndex (0,3,4),false,(48177/62500)⟩, ⟨areaIndex (4,5,9),true,(309549/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(318223/1000000)⟩, ⟨areaIndex (2,5,9),true,(355043/1000000)⟩, ⟨areaIndex (2,4,5),true,(308661/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(185199/500000)⟩, ⟨areaIndex (0,2,9),true,(286653/1000000)⟩, ⟨areaIndex (0,1,9),true,(79579/250000)⟩,
   ⟨areaIndex (0,8,9),true,(153849/1000000)⟩, ⟨areaIndex (5,7,9),true,(129119/1000000)⟩, ⟨areaIndex (1,7,8),true,(129083/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 28,[2],⟨areaIndex (2,5,9),false,(690451/1000000)⟩⟩, .regular ⟨.polynomial 28,[5],⟨areaIndex (4,5,9),false,(644957/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[36],⟨areaIndex (3,4,5),false,(304063/1000000)⟩⟩, .regular ⟨.polynomial 33,[31],⟨areaIndex (2,4,5),false,(666697/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[9],⟨areaIndex (2,3,4),false,(691339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[120, 146, 157, 20, 11, 40],⟨areaIndex (4,7,9),true,(72283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[121, 147, 158, 21, 54, 18, 123],⟨areaIndex (5,7,8),true,(50717/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[119, 136, 159, 23, 167, 35, 132],⟨areaIndex (3,4,7),true,(30823/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[120, 137, 160, 24, 166, 35, 22],⟨areaIndex (3,7,8),true,(129673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 135, 164, 167, 161, 130, 3],⟨areaIndex (7,8,9),true,(99221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[117, 143, 154, 48, 118, 5],⟨areaIndex (2,3,8),false,(152427/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[117, 137, 155, 24, 177, 42, 168],⟨areaIndex (0,5,8),true,(114489/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(114489/1000000)⟩, ⟨areaIndex (2,3,8),false,(152427/250000)⟩, ⟨areaIndex (7,8,9),true,(99221/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(129673/1000000)⟩, ⟨areaIndex (3,4,7),true,(30823/200000)⟩, ⟨areaIndex (5,7,8),true,(50717/500000)⟩,
   ⟨areaIndex (4,7,9),true,(72283/500000)⟩, ⟨areaIndex (2,3,4),false,(691339/1000000)⟩, ⟨areaIndex (2,4,5),false,(666697/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(304063/1000000)⟩, ⟨areaIndex (4,5,9),false,(644957/1000000)⟩, ⟨areaIndex (2,5,9),false,(690451/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[70, 131, 23, 156, 47, 6],⟨areaIndex (4,8,9),true,(123719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 5, 147, 151, 47, 18],⟨areaIndex (2,5,7),true,(6757/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 6, 148, 152, 75, 141],⟨areaIndex (3,5,7),false,(162617/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 7, 149, 153, 11, 12],⟨areaIndex (4,5,7),false,(52823/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[5, 7, 146, 154, 34, 47, 4],⟨areaIndex (0,5,7),true,(75001/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[16, 27, 146, 3, 186, 183, 25],⟨areaIndex (0,1,7),true,(1371/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 11, 9, 142, 52, 4],⟨areaIndex (2,5,8),true,(25569/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 12, 138, 139, 48, 81, 168],⟨areaIndex (1,2,8),true,(43569/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 13, 139, 140, 145, 23, 141],⟨areaIndex (3,8,9),true,(33163/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[19, 138, 8, 141, 53, 39, 28],⟨areaIndex (0,2,8),true,(196169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[20, 139, 9, 142, 52, 5, 174],⟨areaIndex (0,7,8),true,(135233/1000000)⟩⟩, .regular ⟨.polynomial 34,[142, 13],⟨areaIndex (1,4,9),true,(699071/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(699071/1000000)⟩, ⟨areaIndex (0,7,8),true,(135233/1000000)⟩, ⟨areaIndex (0,2,8),true,(196169/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(33163/250000)⟩, ⟨areaIndex (1,2,8),true,(43569/250000)⟩, ⟨areaIndex (2,5,8),true,(25569/200000)⟩,
   ⟨areaIndex (0,1,7),true,(1371/10000)⟩, ⟨areaIndex (0,5,7),true,(75001/500000)⟩, ⟨areaIndex (4,5,7),false,(52823/100000)⟩,
   ⟨areaIndex (3,5,7),false,(162617/250000)⟩, ⟨areaIndex (2,5,7),true,(6757/50000)⟩, ⟨areaIndex (4,8,9),true,(123719/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 35,[154, 17],⟨areaIndex (2,3,5),true,(175321/250000)⟩⟩, .regular ⟨.polynomial 36,[7, 177, 166],⟨areaIndex (0,1,9),true,(3231/10000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 181, 159],⟨areaIndex (0,2,4),true,(382169/1000000)⟩⟩, .regular ⟨.polynomial 38,[185, 15, 151],⟨areaIndex (0,3,5),true,(300489/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[183, 5, 147],⟨areaIndex (0,4,7),true,(321233/1000000)⟩⟩, .regular ⟨.polynomial 51,[184, 38, 16],⟨areaIndex (0,4,9),true,(46321/125000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 174, 163],⟨areaIndex (1,2,4),true,(90069/250000)⟩⟩, .regular ⟨.polynomial 41,[169, 165, 23],⟨areaIndex (2,3,4),true,(68023/200000)⟩⟩,
   .regular ⟨.polynomial 42,[170, 162, 23],⟨areaIndex (2,3,8),true,(315673/1000000)⟩⟩, .regular ⟨.polynomial 43,[166, 14, 153],⟨areaIndex (2,4,5),true,(62769/200000)⟩⟩,
   .regular ⟨.polynomial 44,[168, 163, 28],⟨areaIndex (2,4,9),true,(165283/500000)⟩⟩, .regular ⟨.polynomial 46,[165, 164, 25],⟨areaIndex (2,8,9),true,(285221/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(285221/1000000)⟩, ⟨areaIndex (2,4,9),true,(165283/500000)⟩, ⟨areaIndex (2,4,5),true,(62769/200000)⟩,
   ⟨areaIndex (2,3,8),true,(315673/1000000)⟩, ⟨areaIndex (2,3,4),true,(68023/200000)⟩, ⟨areaIndex (1,2,4),true,(90069/250000)⟩,
   ⟨areaIndex (0,4,9),true,(46321/125000)⟩, ⟨areaIndex (0,4,7),true,(321233/1000000)⟩, ⟨areaIndex (0,3,5),true,(300489/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(382169/1000000)⟩, ⟨areaIndex (0,1,9),true,(3231/10000)⟩, ⟨areaIndex (2,3,5),true,(175321/250000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 47,[160, 15, 153],⟨areaIndex (3,5,9),true,(79663/250000)⟩⟩, .regular ⟨.polynomial 48,[203, 182, 11, 184, 140],⟨areaIndex (0,1,3),true,(14589/62500)⟩⟩,
   .regular ⟨.polynomial 1,[13, 172, 176, 4, 33],⟨areaIndex (2,5,7),true,(34139/250000)⟩⟩, .regular ⟨.polynomial 3,[183, 4, 15, 172, 146],⟨areaIndex (4,8,9),true,(1553/12500)⟩⟩,
   .regular ⟨.polynomial 4,[206, 15, 12, 102, 145],⟨areaIndex (0,2,5),true,(9413/62500)⟩⟩, .regular ⟨.polynomial 52,[16, 34, 2, 165, 26],⟨areaIndex (2,5,8),true,(64441/500000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 183, 194, 18, 157],⟨areaIndex (4,7,9),true,(144689/1000000)⟩⟩, .regular ⟨.polynomial 49,[16, 184, 177, 17, 14, 191, 147],⟨areaIndex (0,2,7),true,(21473/200000)⟩⟩,
   .regular ⟨.polynomial 8,[185, 17, 196, 13, 18, 178, 44],⟨areaIndex (0,1,7),true,(71669/500000)⟩⟩, .regular ⟨.polynomial 9,[169, 10, 162, 13, 8, 178, 41],⟨areaIndex (3,8,9),true,(27601/200000)⟩⟩,
   .regular ⟨.polynomial 10,[213, 0, 22, 204, 20, 172, 155],⟨areaIndex (1,3,8),true,(126809/1000000)⟩⟩, .regular ⟨.polynomial 11,[214, 164, 23, 35, 21, 167, 156],⟨areaIndex (1,5,8),true,(69169/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(69169/500000)⟩, ⟨areaIndex (1,3,8),true,(126809/1000000)⟩, ⟨areaIndex (3,8,9),true,(27601/200000)⟩,
   ⟨areaIndex (0,1,7),true,(71669/500000)⟩, ⟨areaIndex (0,2,7),true,(21473/200000)⟩, ⟨areaIndex (4,7,9),true,(144689/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(64441/500000)⟩, ⟨areaIndex (0,2,5),true,(9413/62500)⟩, ⟨areaIndex (4,8,9),true,(1553/12500)⟩,
   ⟨areaIndex (2,5,7),true,(34139/250000)⟩, ⟨areaIndex (0,1,3),true,(14589/62500)⟩, ⟨areaIndex (3,5,9),true,(79663/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 14,[195, 200, 20, 189, 214, 169, 117],⟨areaIndex (5,7,9),true,(64691/500000)⟩⟩, .regular ⟨.polynomial 15,[213, 166, 21, 13, 8, 3, 110],⟨areaIndex (0,8,9),true,(19481/125000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 202, 191],⟨areaIndex (0,1,9),true,(164669/500000)⟩⟩, .regular ⟨.polynomial 50,[7, 203, 180],⟨areaIndex (0,2,9),true,(58673/200000)⟩⟩,
   .regular ⟨.polynomial 17,[207, 2, 12],⟨areaIndex (0,4,9),true,(11659/31250)⟩⟩, .regular ⟨.polynomial 21,[186, 11, 173],⟨areaIndex (2,4,5),true,(157441/500000)⟩⟩,
   .regular ⟨.polynomial 22,[188, 183, 11],⟨areaIndex (2,4,9),true,(330689/1000000)⟩⟩, .regular ⟨.polynomial 23,[16, 184, 6],⟨areaIndex (2,5,9),true,(179469/500000)⟩⟩,
   .regular ⟨.polynomial 24,[180, 10, 173],⟨areaIndex (3,5,9),true,(64801/200000)⟩⟩, .regular ⟨.polynomial 26,[19],⟨areaIndex (0,3,4),false,(47911/62500)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,9),false,(342559/500000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (4,5,9),false,(320531/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(320531/500000)⟩, ⟨areaIndex (2,4,9),false,(342559/500000)⟩, ⟨areaIndex (0,3,4),false,(47911/62500)⟩,
   ⟨areaIndex (3,5,9),true,(64801/200000)⟩, ⟨areaIndex (2,5,9),true,(179469/500000)⟩, ⟨areaIndex (2,4,9),true,(330689/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(157441/500000)⟩, ⟨areaIndex (0,4,9),true,(11659/31250)⟩, ⟨areaIndex (0,2,9),true,(58673/200000)⟩,
   ⟨areaIndex (0,1,9),true,(164669/500000)⟩, ⟨areaIndex (0,8,9),true,(19481/125000)⟩, ⟨areaIndex (5,7,9),true,(64691/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 32,[35],⟨areaIndex (3,4,5),false,(74679/250000)⟩⟩, .regular ⟨.polynomial 33,[29],⟨areaIndex (2,4,5),false,(131977/200000)⟩⟩,
   .regular ⟨.polynomial 33,[8],⟨areaIndex (2,3,4),false,(342559/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[178, 204, 215, 18, 10, 39],⟨areaIndex (4,7,9),true,(14503/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[179, 205, 216, 19, 52, 16, 181],⟨areaIndex (5,7,8),true,(102039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[177, 194, 217, 21, 225, 33, 190],⟨areaIndex (3,4,7),true,(38773/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[178, 195, 218, 22, 224, 33, 20],⟨areaIndex (3,7,8),true,(132371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[9, 193, 222, 225, 219, 188, 3],⟨areaIndex (7,8,9),true,(6207/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[175, 201, 212, 48, 176, 5],⟨areaIndex (2,3,8),false,(608251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[176, 202, 213, 49, 45, 14],⟨areaIndex (4,8,9),true,(24851/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[176, 196, 214, 23, 236, 42, 227],⟨areaIndex (0,5,8),true,(57351/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 5, 205, 209, 46, 17],⟨areaIndex (2,5,7),true,(137937/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(137937/1000000)⟩, ⟨areaIndex (0,5,8),true,(57351/500000)⟩, ⟨areaIndex (4,8,9),true,(24851/200000)⟩,
   ⟨areaIndex (2,3,8),false,(608251/1000000)⟩, ⟨areaIndex (7,8,9),true,(6207/62500)⟩, ⟨areaIndex (3,7,8),true,(132371/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(38773/250000)⟩, ⟨areaIndex (5,7,8),true,(102039/1000000)⟩, ⟨areaIndex (4,7,9),true,(14503/100000)⟩,
   ⟨areaIndex (2,3,4),false,(342559/500000)⟩, ⟨areaIndex (2,4,5),false,(131977/200000)⟩, ⟨areaIndex (3,4,5),false,(74679/250000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 6, 206, 210, 133, 199],⟨areaIndex (3,5,7),false,(648139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 7, 207, 211, 11, 12],⟨areaIndex (4,5,7),false,(104257/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[5, 7, 204, 212, 33, 46, 3],⟨areaIndex (0,5,7),true,(75461/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 10, 8, 199, 50, 3],⟨areaIndex (2,5,8),true,(65099/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 11, 195, 196, 45, 138, 225],⟨areaIndex (1,2,8),true,(178501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[17, 194, 7, 197, 50, 36, 25],⟨areaIndex (0,2,8),true,(20491/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[18, 195, 8, 198, 49, 3, 230],⟨areaIndex (0,7,8),true,(137337/1000000)⟩⟩, .regular ⟨.polynomial 34,[198, 11],⟨areaIndex (1,4,9),true,(349581/500000)⟩⟩,
   .regular ⟨.polynomial 35,[210, 15],⟨areaIndex (2,3,5),true,(701889/1000000)⟩⟩, .regular ⟨.polynomial 37,[3, 236, 214],⟨areaIndex (0,2,4),true,(39091/100000)⟩⟩,
   .regular ⟨.polynomial 38,[240, 11, 206],⟨areaIndex (0,3,5),true,(150351/500000)⟩⟩, .regular ⟨.polynomial 39,[238, 4, 202],⟨areaIndex (0,4,7),true,(323337/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(323337/1000000)⟩, ⟨areaIndex (0,3,5),true,(150351/500000)⟩, ⟨areaIndex (0,2,4),true,(39091/100000)⟩,
   ⟨areaIndex (2,3,5),true,(701889/1000000)⟩, ⟨areaIndex (1,4,9),true,(349581/500000)⟩, ⟨areaIndex (0,7,8),true,(137337/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(20491/100000)⟩, ⟨areaIndex (1,2,8),true,(178501/1000000)⟩, ⟨areaIndex (2,5,8),true,(65099/500000)⟩,
   ⟨areaIndex (0,5,7),true,(75461/500000)⟩, ⟨areaIndex (4,5,7),false,(104257/200000)⟩, ⟨areaIndex (3,5,7),false,(648139/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 51,[239, 34, 14],⟨areaIndex (0,4,9),true,(373103/1000000)⟩⟩, .regular ⟨.polynomial 40,[8, 229, 218],⟨areaIndex (1,2,4),true,(364501/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[224, 220, 20],⟨areaIndex (2,3,4),true,(85273/250000)⟩⟩, .regular ⟨.polynomial 42,[225, 217, 20],⟨areaIndex (2,3,8),true,(318371/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[221, 12, 208],⟨areaIndex (2,4,5),true,(158099/500000)⟩⟩, .regular ⟨.polynomial 44,[223, 218, 25],⟨areaIndex (2,4,9),true,(33103/100000)⟩⟩,
   .regular ⟨.polynomial 46,[220, 219, 22],⟨areaIndex (2,8,9),true,(4458/15625)⟩⟩, .regular ⟨.polynomial 48,[257, 236, 40, 238, 194],⟨areaIndex (0,1,3),true,(118703/500000)⟩⟩,
   .regular ⟨.polynomial 1,[11, 226, 230, 3, 29],⟨areaIndex (2,5,7),true,(69099/500000)⟩⟩, .regular ⟨.polynomial 3,[237, 3, 13, 226, 200],⟨areaIndex (4,8,9),true,(124307/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[260, 13, 11, 156, 199],⟨areaIndex (0,2,5),true,(6029/40000)⟩⟩, .regular ⟨.polynomial 52,[14, 30, 2, 219, 22],⟨areaIndex (2,5,8),true,(13033/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(13033/100000)⟩, ⟨areaIndex (0,2,5),true,(6029/40000)⟩, ⟨areaIndex (4,8,9),true,(124307/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(69099/500000)⟩, ⟨areaIndex (0,1,3),true,(118703/500000)⟩, ⟨areaIndex (2,8,9),true,(4458/15625)⟩,
   ⟨areaIndex (2,4,9),true,(33103/100000)⟩, ⟨areaIndex (2,4,5),true,(158099/500000)⟩, ⟨areaIndex (2,3,8),true,(318371/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(85273/250000)⟩, ⟨areaIndex (1,2,4),true,(364501/1000000)⟩, ⟨areaIndex (0,4,9),true,(373103/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 6,[11, 237, 248, 16, 211],⟨areaIndex (4,7,9),true,(36261/250000)⟩⟩, .regular ⟨.polynomial 49,[15, 238, 231, 46, 13, 245, 201],⟨areaIndex (0,2,7),true,(3411/31250)⟩⟩,
   .regular ⟨.polynomial 8,[239, 16, 250, 12, 47, 232, 39],⟨areaIndex (0,1,7),true,(147247/1000000)⟩⟩, .regular ⟨.polynomial 9,[223, 9, 216, 12, 42, 232, 37],⟨areaIndex (3,8,9),true,(140387/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[267, 0, 20, 258, 49, 226, 209],⟨areaIndex (1,3,8),true,(127789/1000000)⟩⟩, .regular ⟨.polynomial 11,[268, 218, 21, 30, 50, 221, 210],⟨areaIndex (1,5,8),true,(34797/250000)⟩⟩,
   .regular ⟨.polynomial 14,[249, 254, 19, 243, 268, 223, 171],⟨areaIndex (5,7,9),true,(129409/1000000)⟩⟩, .regular ⟨.polynomial 15,[267, 220, 20, 12, 8, 3, 164],⟨areaIndex (0,8,9),true,(78179/500000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 256, 245],⟨areaIndex (0,1,9),true,(333247/1000000)⟩⟩, .regular ⟨.polynomial 50,[7, 257, 234],⟨areaIndex (0,2,9),true,(18447/62500)⟩⟩,
   .regular ⟨.polynomial 17,[261, 2, 12],⟨areaIndex (0,4,9),true,(74733/200000)⟩⟩, .regular ⟨.polynomial 21,[240, 11, 227],⟨areaIndex (2,4,5),true,(31633/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(31633/100000)⟩, ⟨areaIndex (0,4,9),true,(74733/200000)⟩, ⟨areaIndex (0,2,9),true,(18447/62500)⟩,
   ⟨areaIndex (0,1,9),true,(333247/1000000)⟩, ⟨areaIndex (0,8,9),true,(78179/500000)⟩, ⟨areaIndex (5,7,9),true,(129409/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(34797/250000)⟩, ⟨areaIndex (1,3,8),true,(127789/1000000)⟩, ⟨areaIndex (3,8,9),true,(140387/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(147247/1000000)⟩, ⟨areaIndex (0,2,7),true,(3411/31250)⟩, ⟨areaIndex (4,7,9),true,(36261/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 22,[242, 237, 11],⟨areaIndex (2,4,9),true,(82761/250000)⟩⟩, .regular ⟨.polynomial 23,[16, 238, 6],⟨areaIndex (2,5,9),true,(360607/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[234, 10, 227],⟨areaIndex (3,5,9),true,(326387/1000000)⟩⟩, .regular ⟨.polynomial 26,[19],⟨areaIndex (0,3,4),false,(381297/500000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,9),false,(68367/100000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (4,5,9),false,(639393/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[33],⟨areaIndex (3,4,5),false,(298111/1000000)⟩⟩, .regular ⟨.polynomial 33,[28],⟨areaIndex (2,4,5),false,(164727/250000)⟩⟩,
   .regular ⟨.polynomial 33,[8],⟨areaIndex (2,3,4),false,(68367/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[232, 258, 269, 18, 10, 37],⟨areaIndex (4,7,9),true,(907/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[233, 259, 270, 19, 47, 16, 235],⟨areaIndex (5,7,8),true,(102183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[231, 248, 271, 21, 279, 32, 244],⟨areaIndex (3,4,7),true,(4851/31250)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(4851/31250)⟩, ⟨areaIndex (5,7,8),true,(102183/1000000)⟩, ⟨areaIndex (4,7,9),true,(907/6250)⟩,
   ⟨areaIndex (2,3,4),false,(68367/100000)⟩, ⟨areaIndex (2,4,5),false,(164727/250000)⟩, ⟨areaIndex (3,4,5),false,(298111/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(639393/1000000)⟩, ⟨areaIndex (2,4,9),false,(68367/100000)⟩, ⟨areaIndex (0,3,4),false,(381297/500000)⟩,
   ⟨areaIndex (3,5,9),true,(326387/1000000)⟩, ⟨areaIndex (2,5,9),true,(360607/1000000)⟩, ⟨areaIndex (2,4,9),true,(82761/250000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[232, 249, 272, 22, 278, 32, 20],⟨areaIndex (3,7,8),true,(133283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[9, 247, 276, 279, 16, 266, 41],⟨areaIndex (1,8,9),true,(67371/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 248, 277, 280, 274, 243, 4],⟨areaIndex (7,8,9),true,(24839/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[230, 256, 267, 46, 43, 14],⟨areaIndex (4,8,9),true,(124309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[230, 250, 268, 23, 290, 41, 281],⟨areaIndex (0,5,8),true,(28681/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[229, 1, 3, 269, 233, 8, 261],⟨areaIndex (2,3,8),false,(151943/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[9, 6, 260, 264, 45, 18],⟨areaIndex (2,5,7),true,(34627/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 7, 261, 265, 188, 254],⟨areaIndex (3,5,7),false,(64759/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 8, 262, 266, 12, 13],⟨areaIndex (4,5,7),false,(520197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[3, 8, 259, 267, 34, 46, 4],⟨areaIndex (0,5,7),true,(37769/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 11, 9, 254, 49, 3],⟨areaIndex (2,5,8),true,(130641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 12, 250, 251, 45, 193, 280],⟨areaIndex (1,2,8),true,(2806/15625)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(2806/15625)⟩, ⟨areaIndex (2,5,8),true,(130641/1000000)⟩, ⟨areaIndex (0,5,7),true,(37769/250000)⟩,
   ⟨areaIndex (4,5,7),false,(520197/1000000)⟩, ⟨areaIndex (3,5,7),false,(64759/100000)⟩, ⟨areaIndex (2,5,7),true,(34627/250000)⟩,
   ⟨areaIndex (2,3,8),false,(151943/250000)⟩, ⟨areaIndex (0,5,8),true,(28681/250000)⟩, ⟨areaIndex (4,8,9),true,(124309/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(24839/250000)⟩, ⟨areaIndex (1,8,9),true,(67371/200000)⟩, ⟨areaIndex (3,7,8),true,(133283/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[18, 249, 8, 252, 50, 37, 26],⟨areaIndex (0,2,8),true,(103333/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[19, 250, 9, 253, 49, 3, 285],⟨areaIndex (0,7,8),true,(137793/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[253, 11],⟨areaIndex (1,4,9),true,(349603/500000)⟩⟩, .regular ⟨.polynomial 35,[265, 16],⟨areaIndex (2,3,5),true,(702033/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 291, 269],⟨areaIndex (0,2,4),true,(196333/500000)⟩⟩, .regular ⟨.polynomial 38,[295, 12, 261],⟨areaIndex (0,3,5),true,(75181/250000)⟩⟩,
   .regular ⟨.polynomial 39,[293, 4, 257],⟨areaIndex (0,4,7),true,(323793/1000000)⟩⟩, .regular ⟨.polynomial 51,[294, 35, 15],⟨areaIndex (0,4,9),true,(373667/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 284, 273],⟨areaIndex (1,2,4),true,(22849/62500)⟩⟩, .regular ⟨.polynomial 41,[279, 275, 21],⟨areaIndex (2,3,4),true,(21327/62500)⟩⟩,
   .regular ⟨.polynomial 42,[280, 272, 21],⟨areaIndex (2,3,8),true,(319283/1000000)⟩⟩, .regular ⟨.polynomial 43,[276, 12, 263],⟨areaIndex (2,4,5),true,(316641/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(316641/1000000)⟩, ⟨areaIndex (2,3,8),true,(319283/1000000)⟩, ⟨areaIndex (2,3,4),true,(21327/62500)⟩,
   ⟨areaIndex (1,2,4),true,(22849/62500)⟩, ⟨areaIndex (0,4,9),true,(373667/1000000)⟩, ⟨areaIndex (0,4,7),true,(323793/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(75181/250000)⟩, ⟨areaIndex (0,2,4),true,(196333/500000)⟩, ⟨areaIndex (2,3,5),true,(702033/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(349603/500000)⟩, ⟨areaIndex (0,7,8),true,(137793/1000000)⟩, ⟨areaIndex (0,2,8),true,(103333/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 44,[278, 273, 26],⟨areaIndex (2,4,9),true,(4139/12500)⟩⟩, .regular ⟨.polynomial 46,[275, 274, 22],⟨areaIndex (2,8,9),true,(71339/250000)⟩⟩,
   .regular ⟨.polynomial 48,[312, 291, 41, 293, 249],⟨areaIndex (0,1,3),true,(119951/500000)⟩⟩, .regular ⟨.polynomial 1,[11, 281, 285, 3, 30],⟨areaIndex (2,5,7),true,(13857/100000)⟩⟩,
   .regular ⟨.polynomial 3,[292, 3, 13, 281, 255],⟨areaIndex (4,8,9),true,(124323/1000000)⟩⟩, .regular ⟨.polynomial 4,[315, 13, 11, 211, 254],⟨areaIndex (0,2,5),true,(30149/200000)⟩⟩,
   .regular ⟨.polynomial 52,[14, 31, 2, 274, 22],⟨areaIndex (2,5,8),true,(130673/1000000)⟩⟩, .regular ⟨.polynomial 6,[11, 292, 303, 16, 266],⟨areaIndex (4,7,9),true,(72563/500000)⟩⟩,
   .regular ⟨.polynomial 49,[15, 293, 286, 47, 13, 300, 256],⟨areaIndex (0,2,7),true,(3431/31250)⟩⟩, .regular ⟨.polynomial 8,[294, 16, 305, 12, 48, 287, 40],⟨areaIndex (0,1,7),true,(37119/250000)⟩⟩,
   .regular ⟨.polynomial 9,[278, 9, 271, 12, 43, 287, 38],⟨areaIndex (3,8,9),true,(35241/250000)⟩⟩, .regular ⟨.polynomial 10,[322, 0, 20, 313, 50, 281, 264],⟨areaIndex (1,3,8),true,(25657/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(25657/200000)⟩, ⟨areaIndex (3,8,9),true,(35241/250000)⟩, ⟨areaIndex (0,1,7),true,(37119/250000)⟩,
   ⟨areaIndex (0,2,7),true,(3431/31250)⟩, ⟨areaIndex (4,7,9),true,(72563/500000)⟩, ⟨areaIndex (2,5,8),true,(130673/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(30149/200000)⟩, ⟨areaIndex (4,8,9),true,(124323/1000000)⟩, ⟨areaIndex (2,5,7),true,(13857/100000)⟩,
   ⟨areaIndex (0,1,3),true,(119951/500000)⟩, ⟨areaIndex (2,8,9),true,(71339/250000)⟩, ⟨areaIndex (2,4,9),true,(4139/12500)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 11,[323, 273, 21, 31, 51, 276, 265],⟨areaIndex (1,5,8),true,(139629/1000000)⟩⟩, .regular ⟨.polynomial 14,[304, 309, 19, 298, 323, 278, 226],⟨areaIndex (5,7,9),true,(32353/250000)⟩⟩,
   .regular ⟨.polynomial 15,[322, 275, 20, 12, 8, 3, 219],⟨areaIndex (0,8,9),true,(156479/1000000)⟩⟩, .regular ⟨.polynomial 16,[5, 311, 300],⟨areaIndex (0,1,9),true,(83619/250000)⟩⟩,
   .regular ⟨.polynomial 50,[7, 312, 289],⟨areaIndex (0,2,9),true,(18487/62500)⟩⟩, .regular ⟨.polynomial 17,[316, 2, 12],⟨areaIndex (0,4,9),true,(186901/500000)⟩⟩,
   .regular ⟨.polynomial 21,[295, 11, 282],⟨areaIndex (2,4,5),true,(316673/1000000)⟩⟩, .regular ⟨.polynomial 22,[297, 292, 11],⟨areaIndex (2,4,9),true,(165563/500000)⟩⟩,
   .regular ⟨.polynomial 23,[16, 293, 6],⟨areaIndex (2,5,9),true,(180491/500000)⟩⟩, .regular ⟨.polynomial 24,[289, 10, 282],⟨areaIndex (3,5,9),true,(81741/250000)⟩⟩,
   .regular ⟨.polynomial 26,[19],⟨areaIndex (0,3,4),false,(380049/500000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,9),false,(683327/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(683327/1000000)⟩, ⟨areaIndex (0,3,4),false,(380049/500000)⟩, ⟨areaIndex (3,5,9),true,(81741/250000)⟩,
   ⟨areaIndex (2,5,9),true,(180491/500000)⟩, ⟨areaIndex (2,4,9),true,(165563/500000)⟩, ⟨areaIndex (2,4,5),true,(316673/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(186901/500000)⟩, ⟨areaIndex (0,2,9),true,(18487/62500)⟩, ⟨areaIndex (0,1,9),true,(83619/250000)⟩,
   ⟨areaIndex (0,8,9),true,(156479/1000000)⟩, ⟨areaIndex (5,7,9),true,(32353/250000)⟩, ⟨areaIndex (1,5,8),true,(139629/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 28,[3],⟨areaIndex (4,5,9),false,(319509/500000)⟩⟩, .regular ⟨.polynomial 32,[33],⟨areaIndex (3,4,5),false,(297967/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[28],⟨areaIndex (2,4,5),false,(41173/62500)⟩⟩, .regular ⟨.polynomial 33,[8],⟨areaIndex (2,3,4),false,(683327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[287, 313, 324, 18, 10, 37],⟨areaIndex (4,7,9),true,(18143/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[288, 314, 325, 19, 48, 16, 290],⟨areaIndex (5,7,8),true,(51123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[286, 303, 326, 21, 334, 32, 299],⟨areaIndex (3,4,7),true,(38813/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[287, 304, 327, 22, 333, 32, 20],⟨areaIndex (3,7,8),true,(66779/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[9, 302, 331, 334, 16, 321, 41],⟨areaIndex (1,8,9),true,(843/2500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 303, 332, 335, 329, 298, 4],⟨areaIndex (7,8,9),true,(99379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[285, 311, 322, 46, 43, 14],⟨areaIndex (4,8,9),true,(31081/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[285, 305, 323, 23, 345, 41, 336],⟨areaIndex (0,5,8),true,(57363/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(57363/500000)⟩, ⟨areaIndex (4,8,9),true,(31081/250000)⟩, ⟨areaIndex (7,8,9),true,(99379/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(843/2500)⟩, ⟨areaIndex (3,7,8),true,(66779/500000)⟩, ⟨areaIndex (3,4,7),true,(38813/250000)⟩,
   ⟨areaIndex (5,7,8),true,(51123/500000)⟩, ⟨areaIndex (4,7,9),true,(18143/125000)⟩, ⟨areaIndex (2,3,4),false,(683327/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(41173/62500)⟩, ⟨areaIndex (3,4,5),false,(297967/1000000)⟩, ⟨areaIndex (4,5,9),false,(319509/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[284, 1, 3, 324, 288, 8, 316],⟨areaIndex (2,3,8),false,(303819/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[9, 6, 315, 319, 45, 18],⟨areaIndex (2,5,7),true,(34661/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 7, 316, 320, 243, 309],⟨areaIndex (3,5,7),false,(32373/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 8, 317, 321, 12, 13],⟨areaIndex (4,5,7),false,(260003/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[3, 8, 314, 322, 34, 46, 4],⟨areaIndex (0,5,7),true,(15111/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 11, 9, 309, 49, 3],⟨areaIndex (2,5,8),true,(65389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 12, 305, 306, 45, 248, 335],⟨areaIndex (1,2,8),true,(179861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[18, 304, 8, 307, 50, 37, 26],⟨areaIndex (0,2,8),true,(103531/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[19, 305, 9, 308, 49, 3, 340],⟨areaIndex (0,7,8),true,(68947/500000)⟩⟩, .regular ⟨.polynomial 34,[308, 11],⟨areaIndex (1,4,9),true,(699229/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[320, 16],⟨areaIndex (2,3,5),true,(43881/62500)⟩⟩, .regular ⟨.polynomial 37,[3, 346, 324],⟨areaIndex (0,2,4),true,(196531/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(196531/500000)⟩, ⟨areaIndex (2,3,5),true,(43881/62500)⟩, ⟨areaIndex (1,4,9),true,(699229/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(68947/500000)⟩, ⟨areaIndex (0,2,8),true,(103531/500000)⟩, ⟨areaIndex (1,2,8),true,(179861/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(65389/500000)⟩, ⟨areaIndex (0,5,7),true,(15111/100000)⟩, ⟨areaIndex (4,5,7),false,(260003/500000)⟩,
   ⟨areaIndex (3,5,7),false,(32373/50000)⟩, ⟨areaIndex (2,5,7),true,(34661/250000)⟩, ⟨areaIndex (2,3,8),false,(303819/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 38,[350, 12, 316],⟨areaIndex (0,3,5),true,(150363/500000)⟩⟩, .regular ⟨.polynomial 39,[348, 4, 312],⟨areaIndex (0,4,7),true,(161947/500000)⟩⟩,
   .regular ⟨.polynomial 51,[349, 35, 15],⟨areaIndex (0,4,9),true,(373803/1000000)⟩⟩, .regular ⟨.polynomial 40,[8, 339, 328],⟨areaIndex (1,2,4),true,(365861/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[334, 330, 21],⟨areaIndex (2,3,4),true,(85313/250000)⟩⟩, .regular ⟨.polynomial 42,[335, 327, 21],⟨areaIndex (2,3,8),true,(159779/500000)⟩⟩,
   .regular ⟨.polynomial 43,[331, 12, 318],⟨areaIndex (2,4,5),true,(158389/500000)⟩⟩, .regular ⟨.polynomial 44,[333, 328, 26],⟨areaIndex (2,4,9),true,(41393/125000)⟩⟩,
   .regular ⟨.polynomial 46,[330, 329, 22],⟨areaIndex (2,8,9),true,(285379/1000000)⟩⟩, .regular ⟨.polynomial 48,[367, 346, 41, 348, 304],⟨areaIndex (0,1,3),true,(120343/500000)⟩⟩,
   .regular ⟨.polynomial 1,[11, 336, 340, 3, 30],⟨areaIndex (2,5,7),true,(138667/1000000)⟩⟩, .regular ⟨.polynomial 3,[347, 3, 13, 336, 310],⟨areaIndex (4,8,9),true,(124329/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(124329/1000000)⟩, ⟨areaIndex (2,5,7),true,(138667/1000000)⟩, ⟨areaIndex (0,1,3),true,(120343/500000)⟩,
   ⟨areaIndex (2,8,9),true,(285379/1000000)⟩, ⟨areaIndex (2,4,9),true,(41393/125000)⟩, ⟨areaIndex (2,4,5),true,(158389/500000)⟩,
   ⟨areaIndex (2,3,8),true,(159779/500000)⟩, ⟨areaIndex (2,3,4),true,(85313/250000)⟩, ⟨areaIndex (1,2,4),true,(365861/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(373803/1000000)⟩, ⟨areaIndex (0,4,7),true,(161947/500000)⟩, ⟨areaIndex (0,3,5),true,(150363/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 4,[370, 13, 11, 266, 309],⟨areaIndex (0,2,5),true,(150751/1000000)⟩⟩, .regular ⟨.polynomial 52,[14, 31, 2, 329, 22],⟨areaIndex (2,5,8),true,(130791/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 347, 358, 16, 321],⟨areaIndex (4,7,9),true,(36287/250000)⟩⟩, .regular ⟨.polynomial 49,[15, 348, 341, 47, 13, 355, 311],⟨areaIndex (0,2,7),true,(109973/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[349, 16, 360, 12, 48, 342, 40],⟨areaIndex (0,1,7),true,(14881/100000)⟩⟩, .regular ⟨.polynomial 9,[333, 9, 326, 12, 43, 342, 38],⟨areaIndex (3,8,9),true,(70541/500000)⟩⟩,
   .regular ⟨.polynomial 11,[377, 327, 20, 30, 50, 330, 319],⟨areaIndex (1,5,8),true,(27953/200000)⟩⟩, .regular ⟨.polynomial 15,[375, 328, 18, 10, 6, 1, 272],⟨areaIndex (0,8,9),true,(39127/250000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 364, 353],⟨areaIndex (0,1,9),true,(33481/100000)⟩⟩, .regular ⟨.polynomial 50,[5, 365, 342],⟨areaIndex (0,2,9),true,(295973/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[369, 2, 10],⟨areaIndex (0,4,9),true,(373837/1000000)⟩⟩, .regular ⟨.polynomial 21,[348, 9, 335],⟨areaIndex (2,4,5),true,(316791/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(316791/1000000)⟩, ⟨areaIndex (0,4,9),true,(373837/1000000)⟩, ⟨areaIndex (0,2,9),true,(295973/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(33481/100000)⟩, ⟨areaIndex (0,8,9),true,(39127/250000)⟩, ⟨areaIndex (1,5,8),true,(27953/200000)⟩,
   ⟨areaIndex (3,8,9),true,(70541/500000)⟩, ⟨areaIndex (0,1,7),true,(14881/100000)⟩, ⟨areaIndex (0,2,7),true,(109973/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(36287/250000)⟩, ⟨areaIndex (2,5,8),true,(130791/1000000)⟩, ⟨areaIndex (0,2,5),true,(150751/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 22,[350, 345, 9],⟨areaIndex (2,4,9),true,(82787/250000)⟩⟩, .regular ⟨.polynomial 23,[14, 346, 59],⟨areaIndex (2,5,9),true,(361079/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[342, 8, 335],⟨areaIndex (3,5,9),true,(163541/500000)⟩⟩, .regular ⟨.polynomial 26,[17],⟨areaIndex (0,3,4),false,(379657/500000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,9),false,(683209/1000000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (4,5,9),false,(638921/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[31],⟨areaIndex (3,4,5),false,(18619/62500)⟩⟩, .regular ⟨.polynomial 33,[26],⟨areaIndex (2,4,5),false,(164687/250000)⟩⟩,
   .regular ⟨.polynomial 33,[8],⟨areaIndex (2,3,4),false,(683209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[340, 366, 377, 16, 10, 35],⟨areaIndex (4,7,9),true,(2268/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[341, 367, 378, 17, 46, 15, 343],⟨areaIndex (5,7,8),true,(12783/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[339, 356, 379, 19, 387, 30, 352],⟨areaIndex (3,4,7),true,(31051/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(31051/200000)⟩, ⟨areaIndex (5,7,8),true,(12783/125000)⟩, ⟨areaIndex (4,7,9),true,(2268/15625)⟩,
   ⟨areaIndex (2,3,4),false,(683209/1000000)⟩, ⟨areaIndex (2,4,5),false,(164687/250000)⟩, ⟨areaIndex (3,4,5),false,(18619/62500)⟩,
   ⟨areaIndex (4,5,9),false,(638921/1000000)⟩, ⟨areaIndex (2,4,9),false,(683209/1000000)⟩, ⟨areaIndex (0,3,4),false,(379657/500000)⟩,
   ⟨areaIndex (3,5,9),true,(163541/500000)⟩, ⟨areaIndex (2,5,9),true,(361079/1000000)⟩, ⟨areaIndex (2,4,9),true,(82787/250000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[340, 357, 380, 20, 386, 30, 18],⟨areaIndex (3,7,8),true,(133631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[9, 355, 384, 387, 16, 374, 39],⟨areaIndex (1,8,9),true,(42163/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 356, 385, 388, 382, 351, 4],⟨areaIndex (7,8,9),true,(99387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[338, 364, 375, 44, 41, 14],⟨areaIndex (4,8,9),true,(12433/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[336, 0, 2, 376, 340, 7, 368],⟨areaIndex (2,3,8),false,(75949/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 5, 367, 371, 42, 17],⟨areaIndex (2,5,7),true,(138693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 6, 368, 372, 295, 361],⟨areaIndex (3,5,7),false,(129483/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 7, 369, 373, 11, 12],⟨areaIndex (4,5,7),false,(519959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[3, 7, 366, 374, 31, 43, 56],⟨areaIndex (0,5,7),true,(75559/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 10, 8, 361, 46, 3],⟨areaIndex (2,5,8),true,(16353/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 11, 357, 358, 42, 300, 387],⟨areaIndex (1,2,8),true,(179933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[17, 356, 7, 359, 47, 34, 25],⟨areaIndex (0,2,8),true,(207159/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(207159/1000000)⟩, ⟨areaIndex (1,2,8),true,(179933/1000000)⟩, ⟨areaIndex (2,5,8),true,(16353/125000)⟩,
   ⟨areaIndex (0,5,7),true,(75559/500000)⟩, ⟨areaIndex (4,5,7),false,(519959/1000000)⟩, ⟨areaIndex (3,5,7),false,(129483/200000)⟩,
   ⟨areaIndex (2,5,7),true,(138693/1000000)⟩, ⟨areaIndex (2,3,8),false,(75949/125000)⟩, ⟨areaIndex (4,8,9),true,(12433/100000)⟩,
   ⟨areaIndex (7,8,9),true,(99387/1000000)⟩, ⟨areaIndex (1,8,9),true,(42163/125000)⟩, ⟨areaIndex (3,7,8),true,(133631/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[18, 357, 8, 360, 46, 3, 392],⟨areaIndex (0,7,8),true,(137917/1000000)⟩⟩, .regular ⟨.polynomial 34,[360, 10],⟨areaIndex (1,4,9),true,(699237/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[372, 15],⟨areaIndex (2,3,5),true,(351057/500000)⟩⟩, .regular ⟨.polynomial 37,[3, 398, 376],⟨areaIndex (0,2,4),true,(393159/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[399, 3, 363],⟨areaIndex (0,4,7),true,(323917/1000000)⟩⟩, .regular ⟨.polynomial 40,[6, 389, 378],⟨areaIndex (1,2,4),true,(365933/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[384, 380, 18],⟨areaIndex (2,3,4),true,(68251/200000)⟩⟩, .regular ⟨.polynomial 42,[385, 377, 18],⟨areaIndex (2,3,8),true,(319631/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[381, 10, 368],⟨areaIndex (2,4,5),true,(39603/125000)⟩⟩, .regular ⟨.polynomial 44,[383, 378, 23],⟨areaIndex (2,4,9),true,(20697/62500)⟩⟩,
   .regular ⟨.polynomial 46,[380, 379, 19],⟨areaIndex (2,8,9),true,(285387/1000000)⟩⟩, .regular ⟨.polynomial 48,[417, 396, 38, 398, 354],⟨areaIndex (0,1,3),true,(240899/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(240899/1000000)⟩, ⟨areaIndex (2,8,9),true,(285387/1000000)⟩, ⟨areaIndex (2,4,9),true,(20697/62500)⟩,
   ⟨areaIndex (2,4,5),true,(39603/125000)⟩, ⟨areaIndex (2,3,8),true,(319631/1000000)⟩, ⟨areaIndex (2,3,4),true,(68251/200000)⟩,
   ⟨areaIndex (1,2,4),true,(365933/1000000)⟩, ⟨areaIndex (0,4,7),true,(323917/1000000)⟩, ⟨areaIndex (0,2,4),true,(393159/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(351057/500000)⟩, ⟨areaIndex (1,4,9),true,(699237/1000000)⟩, ⟨areaIndex (0,7,8),true,(137917/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 1,[9, 386, 390, 3, 27],⟨areaIndex (2,5,7),true,(1387/10000)⟩⟩, .regular ⟨.polynomial 3,[397, 3, 11, 386, 360],⟨areaIndex (4,8,9),true,(124331/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[420, 11, 61, 316, 359],⟨areaIndex (0,2,5),true,(150753/1000000)⟩⟩, .regular ⟨.polynomial 52,[12, 28, 2, 379, 20],⟨areaIndex (2,5,8),true,(32707/250000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 397, 390, 43, 11, 404, 360],⟨areaIndex (0,2,7),true,(5501/50000)⟩⟩, .regular ⟨.polynomial 8,[398, 13, 409, 11, 44, 391, 36],⟨areaIndex (0,1,7),true,(18613/125000)⟩⟩,
   .regular ⟨.polynomial 9,[382, 8, 375, 11, 39, 391, 34],⟨areaIndex (3,8,9),true,(8819/62500)⟩⟩, .regular ⟨.polynomial 11,[426, 376, 17, 79, 46, 379, 368],⟨areaIndex (1,5,8),true,(69901/500000)⟩⟩,
   .regular ⟨.polynomial 15,[424, 377, 67, 9, 5, 1, 321],⟨areaIndex (0,8,9),true,(78257/500000)⟩⟩, .regular ⟨.polynomial 16,[3, 413, 402],⟨areaIndex (0,1,9),true,(41863/125000)⟩⟩,
   .regular ⟨.polynomial 50,[5, 414, 391],⟨areaIndex (0,2,9),true,(14801/50000)⟩⟩, .regular ⟨.polynomial 17,[418, 2, 9],⟨areaIndex (0,4,9),true,(74769/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(74769/200000)⟩, ⟨areaIndex (0,2,9),true,(14801/50000)⟩, ⟨areaIndex (0,1,9),true,(41863/125000)⟩,
   ⟨areaIndex (0,8,9),true,(78257/500000)⟩, ⟨areaIndex (1,5,8),true,(69901/500000)⟩, ⟨areaIndex (3,8,9),true,(8819/62500)⟩,
   ⟨areaIndex (0,1,7),true,(18613/125000)⟩, ⟨areaIndex (0,2,7),true,(5501/50000)⟩, ⟨areaIndex (2,5,8),true,(32707/250000)⟩,
   ⟨areaIndex (0,2,5),true,(150753/1000000)⟩, ⟨areaIndex (4,8,9),true,(124331/1000000)⟩, ⟨areaIndex (2,5,7),true,(1387/10000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 21,[397, 8, 384],⟨areaIndex (2,4,5),true,(79207/250000)⟩⟩, .regular ⟨.polynomial 23,[12, 394, 107],⟨areaIndex (2,5,9),true,(45139/125000)⟩⟩,
   .regular ⟨.polynomial 24,[390, 7, 383],⟨areaIndex (3,5,9),true,(5111/15625)⟩⟩, .regular ⟨.polynomial 26,[15],⟨areaIndex (0,3,4),false,(759101/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[3],⟨areaIndex (2,4,9),false,(170793/250000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (4,5,9),false,(79861/125000)⟩⟩,
   .regular ⟨.polynomial 32,[27],⟨areaIndex (3,4,5),false,(148943/500000)⟩⟩, .regular ⟨.polynomial 33,[24],⟨areaIndex (2,4,5),false,(131749/200000)⟩⟩,
   .regular ⟨.polynomial 33,[7],⟨areaIndex (2,3,4),false,(170793/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[388, 414, 425, 15, 9, 31],⟨areaIndex (4,7,9),true,(72577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[389, 415, 426, 16, 94, 14, 391],⟨areaIndex (5,7,8),true,(102269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[387, 404, 427, 18, 433, 27, 16],⟨areaIndex (3,7,8),true,(8353/62500)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(8353/62500)⟩, ⟨areaIndex (5,7,8),true,(102269/1000000)⟩, ⟨areaIndex (4,7,9),true,(72577/500000)⟩,
   ⟨areaIndex (2,3,4),false,(170793/250000)⟩, ⟨areaIndex (2,4,5),false,(131749/200000)⟩, ⟨areaIndex (3,4,5),false,(148943/500000)⟩,
   ⟨areaIndex (4,5,9),false,(79861/125000)⟩, ⟨areaIndex (2,4,9),false,(170793/250000)⟩, ⟨areaIndex (0,3,4),false,(759101/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(5111/15625)⟩, ⟨areaIndex (2,5,9),true,(45139/125000)⟩, ⟨areaIndex (2,4,5),true,(79207/250000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[8, 402, 431, 434, 14, 421, 34],⟨areaIndex (1,8,9),true,(337333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[9, 403, 432, 435, 429, 398, 3],⟨areaIndex (7,8,9),true,(99389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[382, 24, 1, 422, 386, 5, 414],⟨areaIndex (2,3,8),false,(607577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 51, 413, 417, 36, 14],⟨areaIndex (2,5,7),true,(34677/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 52, 414, 418, 341, 407],⟨areaIndex (3,5,7),false,(647401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 53, 415, 419, 9, 10],⟨areaIndex (4,5,7),false,(519947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[3, 6, 412, 420, 27, 89, 102],⟨areaIndex (0,5,7),true,(151121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 8, 7, 407, 40, 3],⟨areaIndex (2,5,8),true,(130837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 9, 403, 404, 38, 346, 433],⟨areaIndex (1,2,8),true,(11247/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[15, 402, 31, 405, 41, 30, 22],⟨areaIndex (0,2,8),true,(12949/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[16, 403, 32, 406, 41, 3, 438],⟨areaIndex (0,7,8),true,(34481/250000)⟩⟩, .regular ⟨.polynomial 34,[406, 9],⟨areaIndex (1,4,9),true,(699239/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(699239/1000000)⟩, ⟨areaIndex (0,7,8),true,(34481/250000)⟩, ⟨areaIndex (0,2,8),true,(12949/62500)⟩,
   ⟨areaIndex (1,2,8),true,(11247/62500)⟩, ⟨areaIndex (2,5,8),true,(130837/1000000)⟩, ⟨areaIndex (0,5,7),true,(151121/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(519947/1000000)⟩, ⟨areaIndex (3,5,7),false,(647401/1000000)⟩, ⟨areaIndex (2,5,7),true,(34677/250000)⟩,
   ⟨areaIndex (2,3,8),false,(607577/1000000)⟩, ⟨areaIndex (7,8,9),true,(99389/1000000)⟩, ⟨areaIndex (1,8,9),true,(337333/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 35,[418, 13],⟨areaIndex (2,3,5),true,(702119/1000000)⟩⟩, .regular ⟨.polynomial 37,[3, 444, 422],⟨areaIndex (0,2,4),true,(12287/31250)⟩⟩,
   .regular ⟨.polynomial 39,[445, 3, 409],⟨areaIndex (0,4,7),true,(80981/250000)⟩⟩, .regular ⟨.polynomial 40,[6, 435, 424],⟨areaIndex (1,2,4),true,(5718/15625)⟩⟩,
   .regular ⟨.polynomial 42,[430, 422, 16],⟨areaIndex (2,3,8),true,(9989/31250)⟩⟩, .regular ⟨.polynomial 43,[426, 9, 413],⟨areaIndex (2,4,5),true,(316837/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[428, 423, 20],⟨areaIndex (2,4,9),true,(165577/500000)⟩⟩, .regular ⟨.polynomial 48,[461, 440, 33, 442, 398],⟨areaIndex (0,1,3),true,(240959/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[7, 430, 434, 2, 23],⟨areaIndex (2,5,7),true,(13871/100000)⟩⟩, .regular ⟨.polynomial 3,[441, 2, 9, 430, 404],⟨areaIndex (4,8,9),true,(31083/250000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 23, 1, 422, 17],⟨areaIndex (2,5,8),true,(65419/500000)⟩⟩, .regular ⟨.polynomial 6,[35, 440, 451, 11, 414],⟨areaIndex (4,7,9),true,(29031/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(29031/200000)⟩, ⟨areaIndex (2,5,8),true,(65419/500000)⟩, ⟨areaIndex (4,8,9),true,(31083/250000)⟩,
   ⟨areaIndex (2,5,7),true,(13871/100000)⟩, ⟨areaIndex (0,1,3),true,(240959/1000000)⟩, ⟨areaIndex (2,4,9),true,(165577/500000)⟩,
   ⟨areaIndex (2,4,5),true,(316837/1000000)⟩, ⟨areaIndex (2,3,8),true,(9989/31250)⟩, ⟨areaIndex (1,2,4),true,(5718/15625)⟩,
   ⟨areaIndex (0,4,7),true,(80981/250000)⟩, ⟨areaIndex (0,2,4),true,(12287/31250)⟩, ⟨areaIndex (2,3,5),true,(702119/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 49,[10, 441, 434, 38, 9, 448, 404],⟨areaIndex (0,2,7),true,(110033/1000000)⟩⟩, .regular ⟨.polynomial 8,[442, 11, 453, 9, 39, 435, 32],⟨areaIndex (0,1,7),true,(148931/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[426, 7, 419, 55, 35, 435, 30],⟨areaIndex (3,8,9),true,(35277/250000)⟩⟩, .regular ⟨.polynomial 11,[470, 420, 15, 123, 41, 423, 412],⟨areaIndex (1,5,8),true,(34953/250000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 456, 445],⟨areaIndex (0,1,9),true,(334931/1000000)⟩⟩, .regular ⟨.polynomial 50,[4, 457, 434],⟨areaIndex (0,2,9),true,(296033/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[439, 7, 426],⟨areaIndex (2,4,5),true,(158419/500000)⟩⟩, .regular ⟨.polynomial 22,[441, 436, 7],⟨areaIndex (2,4,9),true,(66231/200000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 437, 150],⟨areaIndex (2,5,9),true,(180561/500000)⟩⟩, .regular ⟨.polynomial 24,[433, 6, 426],⟨areaIndex (3,5,9),true,(81777/250000)⟩⟩,
   .regular ⟨.polynomial 26,[14],⟨areaIndex (0,3,4),false,(759041/1000000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,9),false,(341581/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(341581/500000)⟩, ⟨areaIndex (0,3,4),false,(759041/1000000)⟩, ⟨areaIndex (3,5,9),true,(81777/250000)⟩,
   ⟨areaIndex (2,5,9),true,(180561/500000)⟩, ⟨areaIndex (2,4,9),true,(66231/200000)⟩, ⟨areaIndex (2,4,5),true,(158419/500000)⟩,
   ⟨areaIndex (0,2,9),true,(296033/1000000)⟩, ⟨areaIndex (0,1,9),true,(334931/1000000)⟩, ⟨areaIndex (1,5,8),true,(34953/250000)⟩,
   ⟨areaIndex (3,8,9),true,(35277/250000)⟩, ⟨areaIndex (0,1,7),true,(148931/1000000)⟩, ⟨areaIndex (0,2,7),true,(110033/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 28,[3],⟨areaIndex (4,5,9),false,(319439/500000)⟩⟩, .regular ⟨.polynomial 32,[24],⟨areaIndex (3,4,5),false,(297881/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[7],⟨areaIndex (2,3,4),false,(341581/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[430, 456, 467, 13, 135, 11, 432],⟨areaIndex (5,7,8),true,(102271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[428, 445, 468, 15, 474, 23, 13],⟨areaIndex (3,7,8),true,(33413/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[6, 443, 472, 475, 469, 438, 17],⟨areaIndex (7,8,9),true,(9939/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[3, 90, 452, 456, 29, 11],⟨areaIndex (2,5,7),true,(17339/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[4, 91, 453, 457, 380, 446],⟨areaIndex (3,5,7),false,(647397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[5, 92, 454, 458, 48, 6],⟨areaIndex (4,5,7),false,(64993/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 5, 4, 445, 32, 2],⟨areaIndex (2,5,8),true,(130841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 6, 441, 442, 30, 384, 471],⟨areaIndex (1,2,8),true,(179957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[10, 440, 25, 443, 33, 68, 17],⟨areaIndex (0,2,8),true,(207191/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(207191/1000000)⟩, ⟨areaIndex (1,2,8),true,(179957/1000000)⟩, ⟨areaIndex (2,5,8),true,(130841/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(64993/125000)⟩, ⟨areaIndex (3,5,7),false,(647397/1000000)⟩, ⟨areaIndex (2,5,7),true,(17339/125000)⟩,
   ⟨areaIndex (7,8,9),true,(9939/100000)⟩, ⟨areaIndex (3,7,8),true,(33413/250000)⟩, ⟨areaIndex (5,7,8),true,(102271/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(341581/500000)⟩, ⟨areaIndex (3,4,5),false,(297881/1000000)⟩, ⟨areaIndex (4,5,9),false,(319439/500000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[11, 441, 26, 444, 33, 41, 476],⟨areaIndex (0,7,8),true,(5517/40000)⟩⟩, .regular ⟨.polynomial 35,[455, 9],⟨areaIndex (2,3,5),true,(702121/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[2, 481, 459],⟨areaIndex (0,2,4),true,(393191/1000000)⟩⟩, .regular ⟨.polynomial 39,[482, 2, 446],⟨areaIndex (0,4,7),true,(12957/40000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 472, 461],⟨areaIndex (1,2,4),true,(365957/1000000)⟩⟩, .regular ⟨.polynomial 42,[467, 459, 12],⟨areaIndex (2,3,8),true,(79913/250000)⟩⟩,
   .regular ⟨.polynomial 43,[463, 8, 450],⟨areaIndex (2,4,5),true,(316841/1000000)⟩⟩, .regular ⟨.polynomial 46,[461, 460, 13],⟨areaIndex (2,8,9),true,(28539/100000)⟩⟩,
   .regular ⟨.polynomial 53,[452, 451, 16],⟨areaIndex (4,5,7),true,(288271/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 467, 471, 2, 18],⟨areaIndex (2,5,7),true,(138713/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[8, 18, 0, 458, 14],⟨areaIndex (2,5,8),true,(65421/500000)⟩⟩, .regular ⟨.polynomial 49,[8, 476, 469, 30, 7, 483, 439],⟨areaIndex (0,2,7),true,(110037/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(110037/1000000)⟩, ⟨areaIndex (2,5,8),true,(65421/500000)⟩, ⟨areaIndex (2,5,7),true,(138713/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(288271/1000000)⟩, ⟨areaIndex (2,8,9),true,(28539/100000)⟩, ⟨areaIndex (2,4,5),true,(316841/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(79913/250000)⟩, ⟨areaIndex (1,2,4),true,(365957/1000000)⟩, ⟨areaIndex (0,4,7),true,(12957/40000)⟩,
   ⟨areaIndex (0,2,4),true,(393191/1000000)⟩, ⟨areaIndex (2,3,5),true,(702121/1000000)⟩, ⟨areaIndex (0,7,8),true,(5517/40000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 8,[477, 9, 488, 7, 31, 470, 24],⟨areaIndex (0,1,7),true,(74469/500000)⟩⟩, .regular ⟨.polynomial 9,[461, 29, 454, 90, 27, 470, 65],⟨areaIndex (3,8,9),true,(141109/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 490, 479],⟨areaIndex (0,1,9),true,(167469/500000)⟩⟩, .regular ⟨.polynomial 21,[472, 4, 459],⟨areaIndex (2,4,5),true,(158421/500000)⟩⟩,
   .regular ⟨.polynomial 24,[464, 2, 457],⟨areaIndex (3,5,9),true,(327109/1000000)⟩⟩, .regular ⟨.polynomial 32,[15],⟨areaIndex (3,4,5),false,(297879/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[2],⟨areaIndex (2,3,4),false,(341579/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[455, 472, 495, 7, 501, 13, 5],⟨areaIndex (3,7,8),true,(133653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[1, 116, 478, 482, 1],⟨areaIndex (3,4,7),false,(248579/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[2, 117, 479, 483, 73, 3],⟨areaIndex (4,5,7),false,(519943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[0, 30, 465, 466, 17, 408, 495],⟨areaIndex (1,2,8),true,(89979/500000)⟩⟩, .regular ⟨.polynomial 42,[485, 477, 3],⟨areaIndex (2,3,8),true,(319653/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(319653/1000000)⟩, ⟨areaIndex (1,2,8),true,(89979/500000)⟩, ⟨areaIndex (4,5,7),false,(519943/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(248579/500000)⟩, ⟨areaIndex (3,7,8),true,(133653/1000000)⟩, ⟨areaIndex (2,3,4),false,(341579/500000)⟩,
   ⟨areaIndex (3,4,5),false,(297879/1000000)⟩, ⟨areaIndex (3,5,9),true,(327109/1000000)⟩, ⟨areaIndex (2,4,5),true,(158421/500000)⟩,
   ⟨areaIndex (0,1,9),true,(167469/500000)⟩, ⟨areaIndex (3,8,9),true,(141109/1000000)⟩, ⟨areaIndex (0,1,7),true,(74469/500000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 48,[514, 493, 9, 495, 451],⟨areaIndex (0,1,3),true,(240981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, false⟩,[410, 473, 14, 1, 462, 459],⟨areaIndex (0,5,8),false,(853/1600)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(853/1600)⟩, ⟨areaIndex (0,1,3),true,(240981/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(240981/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(150363/500000)⟩, ⟨areaIndex (0,3,5),false,(839/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(57363/500000)⟩, ⟨areaIndex (0,5,8),false,(853/1600)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(89979/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(138713/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(28539/100000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),false,(248579/500000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(327109/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(141109/1000000)⟩, ⟨areaIndex (4,5,7),true,(288271/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(102271/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state37.contains) = true := by decide +kernel
  intro e he
  exact hb38 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpppmmmStage2
