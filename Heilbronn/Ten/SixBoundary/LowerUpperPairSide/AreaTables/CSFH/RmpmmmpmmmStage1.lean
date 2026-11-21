module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmpmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((127433/1000000),(15401/31250)), ((25441/200000),(232127/1000000)), ((14909/20000),(169699/200000)), ((310499/500000),(741229/1000000)), ((42721/250000),(264957/500000)), ((616319/1000000),(833487/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((19411/31250),(82371/100000)), ((55287/250000),(484959/1000000)), ((250849/1000000),(481059/1000000)), ((701589/1000000),(907/1000)), ((228701/250000),(1)), ((128601/1000000),(37709/100000))]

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
   Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(189501/500000)⟩, ⟨areaIndex (2,5,9),false,(9865317127/20000000000)⟩, ⟨areaIndex (2,4,9),false,(23560654647/50000000000)⟩,
   ⟨areaIndex (1,5,9),false,(155086203923/200000000000)⟩, ⟨areaIndex (1,4,9),false,(867177836921/1000000000000)⟩, ⟨areaIndex (1,3,4),false,(422835214179/500000000000)⟩,
   ⟨areaIndex (1,2,9),false,(2719912461/10000000000)⟩, ⟨areaIndex (1,2,4),false,(72129/100000)⟩, ⟨areaIndex (1,2,3),false,(53464106541/100000000000)⟩,
   ⟨areaIndex (0,5,9),false,(353027/500000)⟩, ⟨areaIndex (0,4,9),false,(6815370371/7812500000)⟩, ⟨areaIndex (0,2,4),false,(807897267427/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(60877341979/250000000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(14332217011/125000000000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(334471262573/1000000000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(12396139211/20000000000)⟩, ⟨areaIndex (2,3,4),true,(174671581919/500000000000)⟩, ⟨areaIndex (1,5,7),true,(291097920771/1000000000000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(154125197601/1000000000000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(350056524689/1000000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(123382838439/200000000000)⟩, ⟨areaIndex (1,3,4),true,(547144639777/1000000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(360141770247/1000000000000)⟩, ⟨areaIndex (1,2,3),true,(159386278177/500000000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(29361725933/250000000000)⟩, ⟨areaIndex (0,2,3),true,(1981444117/4000000000)⟩,
   ⟨areaIndex (0,1,9),true,(29181198393/250000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(132771146007/1000000000000)⟩,
   ⟨areaIndex (0,1,3),true,(7608677433/40000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,5) true (189501/500000) (by decide) (by decide +kernel) (by
        have hc := S.contact_caps.2.2.2.2.1
        have hb := (hbox 3).1
        norm_num [Box.lower,Box.upper,box,physical,pointAt,cloud,Bracket.eval,sgArea] at hb hc ⊢
        linarith only [hb,hc]),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (9865317127/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (23560654647/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (155086203923/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (867177836921/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (422835214179/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (2719912461/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (72129/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (53464106541/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (353027/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (6815370371/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (807897267427/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (60877341979/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,9) true true
      [((-1),[4, 13]), ((1),[3, 4]), ((1),[13]), ((1),[12]), ((-1),[]), ((-1),[3, 12])] (14332217011/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (334471262573/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (12396139211/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (174671581919/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (291097920771/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (154125197601/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (350056524689/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (123382838439/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (547144639777/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,8) true true
      [((-1),[2, 11]), ((1),[1, 11])] (360141770247/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true true
      [((-1),[2, 3]), ((1),[1, 3])] (159386278177/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (29361725933/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (1981444117/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (29181198393/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (132771146007/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (7608677433/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,5,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (3,4,5) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,2,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 1 3 4 5 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 9 3 4 5 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 4 0 5 7 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 4 0 7 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 3 5 1 2 4 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 3 5 1 4 7 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 5 8 1 3 4 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 5 9 2 3 4 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 7 9 0 1 2 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,4,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,5,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,2,4,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,3,4,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,3,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,4,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (1,4,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,3,4,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,4,5,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,4,7,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (4,5,8,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def terms36 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .fan (0,5,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (1,2,3) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,5,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (1,8,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (2,3,4) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,3,8) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,4,5) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,8,9) 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (4,5,7) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (4,5,9) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨8,1,2,4,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 2 3 4 5 7 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 2 4 1 5 7 9

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 4 9 0 1 3 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 7 9 1 2 4 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (1,2,3,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,2,8,9)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (1,5,7,9)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (1,7,8,9)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .fan (0,8,9) 7

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .fan (1,3,4) 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (1,4,9) 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨8,1,4,7,9⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 1 4 0 5 7 9

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 1 4 3 5 7 9

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 8 9 0 1 3 7

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .fan (0,4,9) 7

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨4,1,7,8,9⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨7,0,1,4,9⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨7,1,4,8,9⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨8,0,1,7,9⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .affine (1,4,8,9)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨1,0,2,8,9⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .plucker ⟨7,0,1,8,9⟩

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 0 5 1 4 7 9

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .six 1 7 0 4 5 9

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .six 8 9 1 3 5 7

def clause83 : Clause := [(relation83.index facts true).getD []]

def terms84 : SignedPoly := [((4885524/5303125),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause84 : Clause := [(terms84.index facts).getD []]

theorem clause84_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause84).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms84 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms84,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation85 : Relation := .six 1 9 2 4 5 7

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .affine (0,4,5,9)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .affine (2,3,4,5)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (2,3,5,8)

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .plucker ⟨8,1,3,4,7⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .fan (1,4,9) 7

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .affine (0,4,7,9)

def clause91 : Clause := [(relation91.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   clause84_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 46, 25],⟨areaIndex (0,2,8),false,(310949/500000)⟩⟩, .regular ⟨.polynomial 1,[43, 35, 26],⟨areaIndex (1,2,4),true,(546141/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[9, 36, 27],⟨areaIndex (1,2,8),false,(53529/100000)⟩⟩, .regular ⟨.polynomial 2,[5, 29, 25],⟨areaIndex (4,7,9),false,(142607/500000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 26, 17],⟨areaIndex (2,5,7),false,(153633/500000)⟩⟩, .regular ⟨.polynomial 4,[5, 24, 21],⟨areaIndex (3,4,8),false,(96501/500000)⟩⟩,
   .regular ⟨.polynomial 5,[60, 35, 56, 44, 14],⟨areaIndex (0,3,7),true,(23851/200000)⟩⟩, .regular ⟨.polynomial 6,[47, 36, 45, 38, 15],⟨areaIndex (3,4,7),true,(77971/500000)⟩⟩,
   .regular ⟨.polynomial 7,[47, 37, 46, 38, 16],⟨areaIndex (3,5,7),true,(1721/8000)⟩⟩, .regular ⟨.polynomial 8,[62, 33, 54, 7, 13],⟨areaIndex (0,2,4),true,(29987/62500)⟩⟩,
   .regular ⟨.polynomial 9,[44, 34, 43, 35, 17],⟨areaIndex (4,8,9),true,(62727/500000)⟩⟩, .regular ⟨.polynomial 10,[51, 25, 45, 3, 5],⟨areaIndex (1,4,7),true,(338789/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(338789/1000000)⟩, ⟨areaIndex (4,8,9),true,(62727/500000)⟩, ⟨areaIndex (0,2,4),true,(29987/62500)⟩,
   ⟨areaIndex (3,5,7),true,(1721/8000)⟩, ⟨areaIndex (3,4,7),true,(77971/500000)⟩, ⟨areaIndex (0,3,7),true,(23851/200000)⟩,
   ⟨areaIndex (3,4,8),false,(96501/500000)⟩, ⟨areaIndex (2,5,7),false,(153633/500000)⟩, ⟨areaIndex (4,7,9),false,(142607/500000)⟩,
   ⟨areaIndex (1,2,8),false,(53529/100000)⟩, ⟨areaIndex (1,2,4),true,(546141/1000000)⟩, ⟨areaIndex (0,2,8),false,(310949/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[43, 28, 37, 33, 6],⟨areaIndex (2,4,5),true,(302773/1000000)⟩⟩, .regular ⟨.polynomial 12,[52, 29, 48, 32, 13],⟨areaIndex (1,5,8),true,(94599/500000)⟩⟩,
   .regular ⟨.polynomial 13,[44, 30, 1, 33, 14],⟨areaIndex (2,5,8),true,(226383/1000000)⟩⟩, .regular ⟨.polynomial 14,[52, 40, 49, 43, 12],⟨areaIndex (3,4,8),true,(7433/62500)⟩⟩,
   .regular ⟨.polynomial 15,[61, 29, 60, 31, 12],⟨areaIndex (0,5,9),true,(317267/1000000)⟩⟩, .regular ⟨.polynomial 15,[62, 30, 61, 32, 26],⟨areaIndex (4,7,9),true,(128161/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[34, 72, 37, 71, 2, 70, 18],⟨areaIndex (0,1,8),true,(108437/1000000)⟩⟩, .regular ⟨.polynomial 17,[35, 67, 38, 64, 3, 2, 19],⟨areaIndex (0,8,9),true,(42289/125000)⟩⟩,
   .regular ⟨.polynomial 18,[33, 10, 64, 7, 3, 46, 22],⟨areaIndex (0,5,7),true,(108533/500000)⟩⟩, .regular ⟨.polynomial 19,[33, 11, 1, 47, 65, 46, 23],⟨areaIndex (0,7,8),true,(89909/500000)⟩⟩,
   .regular ⟨.polynomial 20,[20, 41, 47, 61, 56, 52, 22],⟨areaIndex (1,2,8),true,(437481/1000000)⟩⟩, .regular ⟨.polynomial 20,[21, 42, 48, 62, 57, 53, 20],⟨areaIndex (3,4,5),true,(1239/4000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(1239/4000)⟩, ⟨areaIndex (1,2,8),true,(437481/1000000)⟩, ⟨areaIndex (0,7,8),true,(89909/500000)⟩,
   ⟨areaIndex (0,5,7),true,(108533/500000)⟩, ⟨areaIndex (0,8,9),true,(42289/125000)⟩, ⟨areaIndex (0,1,8),true,(108437/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(128161/1000000)⟩, ⟨areaIndex (0,5,9),true,(317267/1000000)⟩, ⟨areaIndex (3,4,8),true,(7433/62500)⟩,
   ⟨areaIndex (2,5,8),true,(226383/1000000)⟩, ⟨areaIndex (1,5,8),true,(94599/500000)⟩, ⟨areaIndex (2,4,5),true,(302773/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 21,[12, 43, 38, 63, 58, 15, 24],⟨areaIndex (1,7,8),true,(287299/1000000)⟩⟩, .regular ⟨.polynomial 22,[45, 11, 58, 44, 61, 41, 30],⟨areaIndex (5,8,9),true,(66327/500000)⟩⟩,
   .regular ⟨.polynomial 23,[57, 39, 52, 44, 55, 41, 27],⟨areaIndex (3,4,7),true,(82189/500000)⟩⟩, .regular ⟨.polynomial 24,[82, 39, 4, 71, 8, 49, 26],⟨areaIndex (1,7,9),true,(19109/200000)⟩⟩,
   .regular ⟨.polynomial 25,[74, 6, 42],⟨areaIndex (0,4,7),true,(182909/500000)⟩⟩, .regular ⟨.polynomial 26,[8, 73, 42],⟨areaIndex (0,5,9),true,(201533/500000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 64, 55],⟨areaIndex (1,2,4),true,(623481/1000000)⟩⟩, .regular ⟨.polynomial 28,[68, 65, 15],⟨areaIndex (1,3,4),true,(8781/15625)⟩⟩,
   .regular ⟨.polynomial 29,[70, 4, 49],⟨areaIndex (1,3,9),true,(56309/200000)⟩⟩, .regular ⟨.polynomial 30,[67, 8, 47],⟨areaIndex (1,4,7),true,(473299/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 6, 16],⟨areaIndex (1,4,9),true,(139401/200000)⟩⟩, .regular ⟨.polynomial 32,[64, 61, 8],⟨areaIndex (2,3,4),true,(175189/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(175189/500000)⟩, ⟨areaIndex (1,4,9),true,(139401/200000)⟩, ⟨areaIndex (1,4,7),true,(473299/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(56309/200000)⟩, ⟨areaIndex (1,3,4),true,(8781/15625)⟩, ⟨areaIndex (1,2,4),true,(623481/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(201533/500000)⟩, ⟨areaIndex (0,4,7),true,(182909/500000)⟩, ⟨areaIndex (1,7,9),true,(19109/200000)⟩,
   ⟨areaIndex (3,4,7),true,(82189/500000)⟩, ⟨areaIndex (5,8,9),true,(66327/500000)⟩, ⟨areaIndex (1,7,8),true,(287299/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 33,[61, 21, 52],⟨areaIndex (2,4,5),true,(412383/1000000)⟩⟩, .regular ⟨.polynomial 34,[63, 59, 19],⟨areaIndex (2,4,9),true,(314161/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[54, 27, 12],⟨areaIndex (4,5,9),true,(87777/250000)⟩⟩, .regular ⟨.polynomial 36,[82],⟨areaIndex (1,2,5),true,(79693/250000)⟩⟩,
   .regular ⟨.polynomial 37,[16],⟨areaIndex (2,3,5),false,(2761/4000)⟩⟩, .regular ⟨.polynomial 38,[4],⟨areaIndex (2,3,4),false,(587617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[52, 24, 86, 13, 97, 11, 83],⟨areaIndex (1,2,7),true,(9347/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,4, false⟩,[52, 56, 87, 22, 96, 78, 47],⟨areaIndex (1,4,7),false,(600943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[53, 57, 88, 23, 89, 5],⟨areaIndex (4,7,9),true,(137659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[53, 74, 83, 2, 31, 30, 64],⟨areaIndex (5,7,8),true,(26587/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,2, true⟩,[53, 71, 80, 23, 101, 57],⟨areaIndex (0,2,8),false,(587573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[54, 72, 81, 24, 98, 96, 57],⟨areaIndex (0,8,9),false,(9644/15625)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(9644/15625)⟩, ⟨areaIndex (0,2,8),false,(587573/1000000)⟩, ⟨areaIndex (5,7,8),true,(26587/200000)⟩,
   ⟨areaIndex (4,7,9),true,(137659/1000000)⟩, ⟨areaIndex (1,4,7),false,(600943/1000000)⟩, ⟨areaIndex (1,2,7),true,(9347/62500)⟩,
   ⟨areaIndex (2,3,4),false,(587617/1000000)⟩, ⟨areaIndex (2,3,5),false,(2761/4000)⟩, ⟨areaIndex (1,2,5),true,(79693/250000)⟩,
   ⟨areaIndex (4,5,9),true,(87777/250000)⟩, ⟨areaIndex (2,4,9),true,(314161/1000000)⟩, ⟨areaIndex (2,4,5),true,(412383/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,1,9, true⟩,[55, 73, 82, 25, 89, 52],⟨areaIndex (1,8,9),false,(631567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[56, 74, 83, 26, 57, 7],⟨areaIndex (2,3,8),false,(252511/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[57, 75, 84, 27, 15, 12],⟨areaIndex (4,8,9),true,(1043/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,9, true⟩,[7, 65, 26, 85, 18, 71, 68],⟨areaIndex (3,8,9),true,(33133/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,4, true⟩,[56, 7, 24, 18, 105, 97],⟨areaIndex (0,4,7),true,(24991/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[57, 8, 25, 19, 105, 100, 23],⟨areaIndex (0,5,7),true,(262231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[57, 67, 26, 86, 22, 30, 74],⟨areaIndex (3,4,7),true,(38469/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[58, 68, 27, 87, 92, 74, 3],⟨areaIndex (3,7,8),true,(13867/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[14, 1, 82, 85, 86, 19],⟨areaIndex (2,5,7),true,(1021/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[16, 48, 0, 86, 112, 111, 109],⟨areaIndex (0,1,7),true,(14501/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[8, 2, 81, 87, 18, 97, 44],⟨areaIndex (1,5,7),true,(15177/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[60, 72, 81, 2, 23, 35, 79],⟨areaIndex (3,4,7),true,(97941/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(97941/500000)⟩, ⟨areaIndex (1,5,7),true,(15177/50000)⟩, ⟨areaIndex (0,1,7),true,(14501/125000)⟩,
   ⟨areaIndex (2,5,7),true,(1021/6250)⟩, ⟨areaIndex (3,7,8),true,(13867/100000)⟩, ⟨areaIndex (3,4,7),true,(38469/200000)⟩,
   ⟨areaIndex (0,5,7),true,(262231/1000000)⟩, ⟨areaIndex (0,4,7),true,(24991/62500)⟩, ⟨areaIndex (3,8,9),true,(33133/250000)⟩,
   ⟨areaIndex (4,8,9),true,(1043/8000)⟩, ⟨areaIndex (2,3,8),false,(252511/500000)⟩, ⟨areaIndex (1,8,9),false,(631567/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[61, 73, 82, 3, 88, 79, 8],⟨areaIndex (3,7,8),true,(151619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[61, 77, 80, 45, 115, 114, 113],⟨areaIndex (0,1,8),true,(63307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[62, 78, 81, 46, 55, 9, 8],⟨areaIndex (0,7,8),true,(116487/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[63, 79, 82, 47, 93, 26],⟨areaIndex (2,5,8),true,(1583/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[64, 80, 83, 48, 82, 25],⟨areaIndex (5,8,9),true,(145907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[65, 81, 84, 49, 82, 20, 78],⟨areaIndex (7,8,9),true,(51979/500000)⟩⟩,
   .regular ⟨.polynomial 39,[80, 0],⟨areaIndex (0,4,9),true,(10997/15625)⟩⟩, .regular ⟨.polynomial 40,[13, 111, 80],⟨areaIndex (0,5,9),true,(448231/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[25, 106, 97],⟨areaIndex (1,2,3),true,(5243/15625)⟩⟩, .regular ⟨.polynomial 42,[10, 41, 82],⟨areaIndex (1,5,9),true,(98417/200000)⟩⟩,
   .regular ⟨.polynomial 43,[45, 42, 4],⟨areaIndex (1,8,9),true,(243401/500000)⟩⟩, .regular ⟨.polynomial 44,[100, 97, 11],⟨areaIndex (2,3,4),true,(190941/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(190941/500000)⟩, ⟨areaIndex (1,8,9),true,(243401/500000)⟩, ⟨areaIndex (1,5,9),true,(98417/200000)⟩,
   ⟨areaIndex (1,2,3),true,(5243/15625)⟩, ⟨areaIndex (0,5,9),true,(448231/1000000)⟩, ⟨areaIndex (0,4,9),true,(10997/15625)⟩,
   ⟨areaIndex (7,8,9),true,(51979/500000)⟩, ⟨areaIndex (5,8,9),true,(145907/1000000)⟩, ⟨areaIndex (2,5,8),true,(1583/6250)⟩,
   ⟨areaIndex (0,7,8),true,(116487/500000)⟩, ⟨areaIndex (0,1,8),true,(63307/500000)⟩, ⟨areaIndex (3,7,8),true,(151619/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[101, 95, 11],⟨areaIndex (2,3,8),true,(337619/1000000)⟩⟩, .regular ⟨.polynomial 46,[98, 9, 89],⟨areaIndex (2,4,5),true,(5491/12500)⟩⟩,
   .regular ⟨.polynomial 2,[100, 96, 29],⟨areaIndex (2,4,9),true,(323659/1000000)⟩⟩, .regular ⟨.polynomial 47,[98, 97, 9],⟨areaIndex (2,8,9),true,(144979/500000)⟩⟩,
   .regular ⟨.polynomial 48,[92, 90, 30],⟨areaIndex (4,5,7),true,(63787/200000)⟩⟩, .regular ⟨.polynomial 49,[93, 26, 12],⟨areaIndex (4,5,9),true,(184641/500000)⟩⟩,
   .regular ⟨.polynomial 50,[9, 104, 47, 107, 36],⟨areaIndex (1,2,7),true,(75891/500000)⟩⟩, .regular ⟨.polynomial 8,[132, 4, 12, 48, 83],⟨areaIndex (0,2,4),true,(69447/125000)⟩⟩,
   .regular ⟨.polynomial 51,[48, 105, 114, 8, 87],⟨areaIndex (3,4,8),true,(121697/1000000)⟩⟩, .regular ⟨.polynomial 13,[111, 97, 7, 100, 81],⟨areaIndex (2,5,8),true,(6497/25000)⟩⟩,
   .regular ⟨.polynomial 52,[101, 4, 100, 98, 82],⟨areaIndex (5,8,9),true,(150367/1000000)⟩⟩, .regular ⟨.polynomial 53,[117, 7, 12, 108, 80],⟨areaIndex (4,8,9),true,(16869/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(16869/125000)⟩, ⟨areaIndex (5,8,9),true,(150367/1000000)⟩, ⟨areaIndex (2,5,8),true,(6497/25000)⟩,
   ⟨areaIndex (3,4,8),true,(121697/1000000)⟩, ⟨areaIndex (0,2,4),true,(69447/125000)⟩, ⟨areaIndex (1,2,7),true,(75891/500000)⟩,
   ⟨areaIndex (4,5,9),true,(184641/500000)⟩, ⟨areaIndex (4,5,7),true,(63787/200000)⟩, ⟨areaIndex (2,8,9),true,(144979/500000)⟩,
   ⟨areaIndex (2,4,9),true,(323659/1000000)⟩, ⟨areaIndex (2,4,5),true,(5491/12500)⟩, ⟨areaIndex (2,3,8),true,(337619/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 54,[7, 111, 97, 12, 6, 113, 43],⟨areaIndex (4,7,9),true,(72089/500000)⟩⟩, .regular ⟨.polynomial 18,[98, 5, 129, 11, 17, 111, 87],⟨areaIndex (0,5,7),true,(284811/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[99, 55, 58, 12, 16, 112, 88],⟨areaIndex (1,5,7),true,(309241/1000000)⟩⟩, .regular ⟨.polynomial 20,[84, 87, 56, 106, 112, 126, 117],⟨areaIndex (1,4,8),false,(28241/200000)⟩⟩,
   .regular ⟨.polynomial 20,[57, 107, 113, 127, 122, 118, 88],⟨areaIndex (1,2,8),true,(228229/500000)⟩⟩, .regular ⟨.polynomial 20,[58, 108, 114, 128, 123, 119, 86],⟨areaIndex (3,4,5),true,(323187/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[56, 109, 104, 129, 124, 81, 90],⟨areaIndex (1,7,8),true,(64061/200000)⟩⟩, .regular ⟨.polynomial 56,[145, 6, 129, 24, 33, 111, 95],⟨areaIndex (0,3,7),true,(122443/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[147, 26, 3, 136, 30, 114, 45],⟨areaIndex (1,7,9),true,(108741/1000000)⟩⟩, .regular ⟨.polynomial 57,[62, 27, 118, 0, 127, 115, 90],⟨areaIndex (4,7,9),true,(31227/200000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 138, 107],⟨areaIndex (0,5,9),true,(470811/1000000)⟩⟩, .regular ⟨.polynomial 58,[16, 133, 124],⟨areaIndex (1,2,3),true,(168891/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(168891/500000)⟩, ⟨areaIndex (0,5,9),true,(470811/1000000)⟩, ⟨areaIndex (4,7,9),true,(31227/200000)⟩,
   ⟨areaIndex (1,7,9),true,(108741/1000000)⟩, ⟨areaIndex (0,3,7),true,(122443/1000000)⟩, ⟨areaIndex (1,7,8),true,(64061/200000)⟩,
   ⟨areaIndex (3,4,5),true,(323187/1000000)⟩, ⟨areaIndex (1,2,8),true,(228229/500000)⟩, ⟨areaIndex (1,4,8),false,(28241/200000)⟩,
   ⟨areaIndex (1,5,7),true,(309241/1000000)⟩, ⟨areaIndex (0,5,7),true,(284811/1000000)⟩, ⟨areaIndex (4,7,9),true,(72089/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 27,[7, 130, 121],⟨areaIndex (1,2,4),true,(321229/500000)⟩⟩, .regular ⟨.polynomial 59,[8, 48, 21],⟨areaIndex (1,2,9),true,(114849/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[135, 132, 17],⟨areaIndex (1,3,4),true,(564753/1000000)⟩⟩, .regular ⟨.polynomial 29,[137, 6, 116],⟨areaIndex (1,3,9),true,(294741/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[134, 9, 114],⟨areaIndex (1,4,7),true,(101261/200000)⟩⟩, .regular ⟨.polynomial 31,[0, 105, 7],⟨areaIndex (1,7,9),false,(102369/500000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 9, 8],⟨areaIndex (1,4,9),true,(771181/1000000)⟩⟩, .regular ⟨.polynomial 60,[16, 10, 116],⟨areaIndex (1,5,9),true,(255491/500000)⟩⟩,
   .regular ⟨.polynomial 61,[13, 11, 38],⟨areaIndex (1,8,9),true,(133251/250000)⟩⟩, .regular ⟨.polynomial 33,[130, 23, 121],⟨areaIndex (2,4,5),true,(11147/25000)⟩⟩,
   .regular ⟨.polynomial 35,[122, 22, 23],⟨areaIndex (4,5,9),true,(378319/1000000)⟩⟩, .regular ⟨.polynomial 37,[17],⟨areaIndex (2,3,5),false,(676813/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(676813/1000000)⟩, ⟨areaIndex (4,5,9),true,(378319/1000000)⟩, ⟨areaIndex (2,4,5),true,(11147/25000)⟩,
   ⟨areaIndex (1,8,9),true,(133251/250000)⟩, ⟨areaIndex (1,5,9),true,(255491/500000)⟩, ⟨areaIndex (1,4,9),true,(771181/1000000)⟩,
   ⟨areaIndex (1,7,9),false,(102369/500000)⟩, ⟨areaIndex (1,4,7),true,(101261/200000)⟩, ⟨areaIndex (1,3,9),true,(294741/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(564753/1000000)⟩, ⟨areaIndex (1,2,9),true,(114849/1000000)⟩, ⟨areaIndex (1,2,4),true,(321229/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 38,[2],⟨areaIndex (2,3,4),false,(13853/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,4, false⟩,[61, 43, 153, 46, 162, 21, 113],⟨areaIndex (1,4,7),false,(589369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[117, 135, 144, 21, 11, 38],⟨areaIndex (3,4,8),true,(24411/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[1, 125, 20, 145, 1],⟨areaIndex (1,7,8),false,(403369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,9, true⟩,[2, 126, 21, 146, 116, 10],⟨areaIndex (1,8,9),false,(625811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,9, true⟩,[3, 127, 22, 147, 13, 133, 130],⟨areaIndex (3,8,9),true,(34151/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[4, 128, 23, 148, 11, 20],⟨areaIndex (4,8,9),true,(73163/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,4, true⟩,[119, 21, 22, 14, 168, 48],⟨areaIndex (0,4,7),true,(217413/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[120, 22, 23, 15, 168, 163, 21],⟨areaIndex (0,5,7),true,(156793/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,5, true⟩,[121, 23, 24, 16, 152, 13],⟨areaIndex (1,5,7),true,(63533/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[122, 3, 13, 152, 169, 128],⟨areaIndex (0,8,9),false,(305957/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[122, 132, 26, 1, 20, 29, 139],⟨areaIndex (3,4,7),true,(197881/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(197881/1000000)⟩, ⟨areaIndex (0,8,9),false,(305957/500000)⟩, ⟨areaIndex (1,5,7),true,(63533/200000)⟩,
   ⟨areaIndex (0,5,7),true,(156793/500000)⟩, ⟨areaIndex (0,4,7),true,(217413/500000)⟩, ⟨areaIndex (4,8,9),true,(73163/500000)⟩,
   ⟨areaIndex (3,8,9),true,(34151/250000)⟩, ⟨areaIndex (1,8,9),false,(625811/1000000)⟩, ⟨areaIndex (1,7,8),false,(403369/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(24411/200000)⟩, ⟨areaIndex (1,4,7),false,(589369/1000000)⟩, ⟨areaIndex (2,3,4),false,(13853/25000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,0,9, true⟩,[7, 54, 27, 29, 171, 1],⟨areaIndex (0,7,9),false,(177683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[12, 1, 147, 150, 25, 24],⟨areaIndex (1,2,7),true,(164517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[13, 2, 148, 151, 152, 16],⟨areaIndex (2,5,7),true,(89429/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[15, 114, 0, 152, 178, 177, 175],⟨areaIndex (0,1,7),true,(118691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[125, 137, 146, 1, 52, 34, 144],⟨areaIndex (3,4,7),true,(40871/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[126, 138, 147, 2, 52, 144, 11],⟨areaIndex (3,7,8),true,(154931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[126, 142, 145, 15, 34, 10, 9],⟨areaIndex (0,7,8),true,(65163/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[127, 143, 146, 16, 157, 21],⟨areaIndex (2,5,8),true,(261499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[128, 144, 147, 17, 146, 21],⟨areaIndex (5,8,9),true,(30517/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[129, 145, 148, 18, 146, 35, 142],⟨areaIndex (7,8,9),true,(27123/250000)⟩⟩,
   .regular ⟨.polynomial 39,[144, 0],⟨areaIndex (0,4,9),true,(354171/500000)⟩⟩, .regular ⟨.polynomial 40,[14, 175, 144],⟨areaIndex (0,5,9),true,(249793/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(249793/500000)⟩, ⟨areaIndex (0,4,9),true,(354171/500000)⟩, ⟨areaIndex (7,8,9),true,(27123/250000)⟩,
   ⟨areaIndex (5,8,9),true,(30517/200000)⟩, ⟨areaIndex (2,5,8),true,(261499/1000000)⟩, ⟨areaIndex (0,7,8),true,(65163/250000)⟩,
   ⟨areaIndex (3,7,8),true,(154931/1000000)⟩, ⟨areaIndex (3,4,7),true,(40871/200000)⟩, ⟨areaIndex (0,1,7),true,(118691/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(89429/500000)⟩, ⟨areaIndex (1,2,7),true,(164517/1000000)⟩, ⟨areaIndex (0,7,9),false,(177683/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 62,[5, 176, 2],⟨areaIndex (0,8,9),true,(7221/15625)⟩⟩, .regular ⟨.polynomial 41,[11, 171, 162],⟨areaIndex (1,2,3),true,(350517/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[171, 168, 23],⟨areaIndex (1,3,4),true,(565111/1000000)⟩⟩, .regular ⟨.polynomial 64,[169, 30, 20],⟨areaIndex (1,4,9),true,(77233/100000)⟩⟩,
   .regular ⟨.polynomial 43,[45, 43, 6],⟨areaIndex (1,8,9),true,(268769/500000)⟩⟩, .regular ⟨.polynomial 44,[166, 163, 12],⟨areaIndex (2,3,4),true,(78071/200000)⟩⟩,
   .regular ⟨.polynomial 45,[167, 161, 12],⟨areaIndex (2,3,8),true,(340931/1000000)⟩⟩, .regular ⟨.polynomial 46,[164, 11, 155],⟨areaIndex (2,4,5),true,(447499/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[163, 162, 10],⟨areaIndex (2,8,9),true,(73623/250000)⟩⟩, .regular ⟨.polynomial 49,[157, 26, 12],⟨areaIndex (4,5,9),true,(391911/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[197, 6, 195, 44, 149],⟨areaIndex (0,1,9),true,(120721/1000000)⟩⟩, .regular ⟨.polynomial 66,[9, 162, 182, 4, 35],⟨areaIndex (1,3,8),true,(179461/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(179461/500000)⟩, ⟨areaIndex (0,1,9),true,(120721/1000000)⟩, ⟨areaIndex (4,5,9),true,(391911/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(73623/250000)⟩, ⟨areaIndex (2,4,5),true,(447499/1000000)⟩, ⟨areaIndex (2,3,8),true,(340931/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(78071/200000)⟩, ⟨areaIndex (1,8,9),true,(268769/500000)⟩, ⟨areaIndex (1,4,9),true,(77233/100000)⟩,
   ⟨areaIndex (1,3,4),true,(565111/1000000)⟩, ⟨areaIndex (1,2,3),true,(350517/1000000)⟩, ⟨areaIndex (0,8,9),true,(7221/15625)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 67,[197, 29, 13, 178, 148],⟨areaIndex (0,4,8),true,(98369/1000000)⟩⟩, .regular ⟨.polynomial 51,[10, 170, 179, 7, 152],⟨areaIndex (3,4,8),true,(123193/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[176, 162, 6, 165, 146],⟨areaIndex (2,5,8),true,(32737/125000)⟩⟩, .regular ⟨.polynomial 52,[166, 5, 165, 163, 147],⟨areaIndex (5,8,9),true,(1949/12500)⟩⟩,
   .regular ⟨.polynomial 68,[182, 18, 11, 162, 36],⟨areaIndex (4,8,9),true,(148947/1000000)⟩⟩, .regular ⟨.polynomial 69,[162, 202, 193, 184, 17, 48, 153],⟨areaIndex (0,5,7),true,(322453/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[163, 15, 167, 185, 168, 49, 154],⟨areaIndex (3,5,7),true,(219307/1000000)⟩⟩, .regular ⟨.polynomial 20,[148, 151, 54, 170, 176, 190, 181],⟨areaIndex (1,4,8),false,(138357/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[55, 171, 177, 191, 186, 182, 152],⟨areaIndex (1,2,8),true,(92223/200000)⟩⟩, .regular ⟨.polynomial 20,[56, 172, 178, 192, 187, 183, 150],⟨areaIndex (3,4,5),true,(81621/250000)⟩⟩,
   .regular ⟨.polynomial 21,[53, 173, 168, 193, 188, 3, 154],⟨areaIndex (1,7,8),true,(32943/100000)⟩⟩, .regular ⟨.polynomial 24,[210, 25, 2, 199, 93, 177, 108],⟨areaIndex (1,7,9),true,(27549/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(27549/250000)⟩, ⟨areaIndex (1,7,8),true,(32943/100000)⟩, ⟨areaIndex (3,4,5),true,(81621/250000)⟩,
   ⟨areaIndex (1,2,8),true,(92223/200000)⟩, ⟨areaIndex (1,4,8),false,(138357/1000000)⟩, ⟨areaIndex (3,5,7),true,(219307/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(322453/1000000)⟩, ⟨areaIndex (4,8,9),true,(148947/1000000)⟩, ⟨areaIndex (5,8,9),true,(1949/12500)⟩,
   ⟨areaIndex (2,5,8),true,(32737/125000)⟩, ⟨areaIndex (3,4,8),true,(123193/1000000)⟩, ⟨areaIndex (0,4,8),true,(98369/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 57,[59, 26, 181, 0, 190, 178, 153],⟨areaIndex (4,7,9),true,(33103/200000)⟩⟩, .regular ⟨.polynomial 71,[211, 27, 195, 24, 33, 43, 44],⟨areaIndex (0,3,7),true,(63781/500000)⟩⟩,
   .regular ⟨.polynomial 25,[13, 31, 172],⟨areaIndex (0,4,7),true,(452021/1000000)⟩⟩, .regular ⟨.polynomial 26,[9, 203, 172],⟨areaIndex (0,5,9),true,(508453/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 194, 185],⟨areaIndex (1,2,4),true,(129423/200000)⟩⟩, .regular ⟨.polynomial 59,[8, 48, 20],⟨areaIndex (1,2,9),true,(32449/250000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 196, 16],⟨areaIndex (1,3,4),true,(115023/200000)⟩⟩, .regular ⟨.polynomial 29,[201, 7, 180],⟨areaIndex (1,3,9),true,(74049/250000)⟩⟩,
   .regular ⟨.polynomial 30,[198, 9, 178],⟨areaIndex (1,4,7),true,(51543/100000)⟩⟩, .regular ⟨.polynomial 31,[0, 169, 8],⟨areaIndex (1,7,9),false,(186233/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 10, 9],⟨areaIndex (1,4,9),true,(791141/1000000)⟩⟩, .regular ⟨.polynomial 61,[12, 11, 37],⟨areaIndex (1,8,9),true,(274059/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(274059/500000)⟩, ⟨areaIndex (1,4,9),true,(791141/1000000)⟩, ⟨areaIndex (1,7,9),false,(186233/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(51543/100000)⟩, ⟨areaIndex (1,3,9),true,(74049/250000)⟩, ⟨areaIndex (1,3,4),true,(115023/200000)⟩,
   ⟨areaIndex (1,2,9),true,(32449/250000)⟩, ⟨areaIndex (1,2,4),true,(129423/200000)⟩, ⟨areaIndex (0,5,9),true,(508453/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(452021/1000000)⟩, ⟨areaIndex (0,3,7),true,(63781/500000)⟩, ⟨areaIndex (4,7,9),true,(33103/200000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 33,[193, 21, 184],⟨areaIndex (2,4,5),true,(55987/125000)⟩⟩, .regular ⟨.polynomial 35,[185, 20, 21],⟨areaIndex (4,5,9),true,(397867/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[16],⟨areaIndex (2,3,5),false,(168379/250000)⟩⟩, .regular ⟨.polynomial 38,[2],⟨areaIndex (2,3,4),false,(69013/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[182, 15, 216, 13, 227, 11, 10],⟨areaIndex (1,2,7),true,(85569/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,4, false⟩,[54, 43, 217, 46, 226, 21, 177],⟨areaIndex (1,4,7),false,(7239/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,9, true⟩,[0, 188, 19, 208, 31, 184, 53],⟨areaIndex (0,8,9),false,(601331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[1, 189, 20, 209, 1],⟨areaIndex (1,7,8),false,(2457/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,9, true⟩,[2, 190, 21, 210, 180, 10],⟨areaIndex (1,8,9),false,(77321/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[3, 191, 22, 211, 14, 52],⟨areaIndex (3,4,8),true,(125173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,9, true⟩,[4, 192, 23, 212, 14, 198, 195],⟨areaIndex (3,8,9),true,(2759/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[5, 193, 24, 213, 12, 22],⟨areaIndex (4,8,9),true,(153627/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(153627/1000000)⟩, ⟨areaIndex (3,8,9),true,(2759/20000)⟩, ⟨areaIndex (3,4,8),true,(125173/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(77321/125000)⟩, ⟨areaIndex (1,7,8),false,(2457/6250)⟩, ⟨areaIndex (0,8,9),false,(601331/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(7239/12500)⟩, ⟨areaIndex (1,2,7),true,(85569/500000)⟩, ⟨areaIndex (2,3,4),false,(69013/125000)⟩,
   ⟨areaIndex (2,3,5),false,(168379/250000)⟩, ⟨areaIndex (4,5,9),true,(397867/1000000)⟩, ⟨areaIndex (2,4,5),true,(55987/125000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[184, 23, 24, 15, 232, 227, 20],⟨areaIndex (0,5,7),true,(67987/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,9, true⟩,[4, 51, 25, 26, 38, 6],⟨areaIndex (0,7,9),false,(154439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,1,2, true⟩,[5, 52, 26, 27, 179, 188],⟨areaIndex (1,2,7),false,(15059/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[6, 53, 27, 28, 16, 3],⟨areaIndex (4,7,9),true,(10383/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[12, 59, 210, 213, 214, 15],⟨areaIndex (2,5,7),true,(3597/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 34, 0, 214, 240, 239, 237],⟨areaIndex (0,1,7),true,(118959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[187, 199, 208, 1, 48, 32, 206],⟨areaIndex (3,4,7),true,(8263/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[188, 200, 209, 2, 48, 206, 8],⟨areaIndex (3,7,8),true,(156133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[188, 204, 207, 10, 30, 29, 7],⟨areaIndex (0,7,8),true,(138659/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[189, 205, 208, 11, 219, 20],⟨areaIndex (2,5,8),true,(130997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[190, 206, 209, 12, 208, 20],⟨areaIndex (5,8,9),true,(157381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[191, 207, 210, 13, 208, 7, 204],⟨areaIndex (7,8,9),true,(3467/31250)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(3467/31250)⟩, ⟨areaIndex (5,8,9),true,(157381/1000000)⟩, ⟨areaIndex (2,5,8),true,(130997/500000)⟩,
   ⟨areaIndex (0,7,8),true,(138659/500000)⟩, ⟨areaIndex (3,7,8),true,(156133/1000000)⟩, ⟨areaIndex (3,4,7),true,(8263/40000)⟩,
   ⟨areaIndex (0,1,7),true,(118959/1000000)⟩, ⟨areaIndex (2,5,7),true,(3597/20000)⟩, ⟨areaIndex (4,7,9),true,(10383/62500)⟩,
   ⟨areaIndex (1,2,7),false,(15059/50000)⟩, ⟨areaIndex (0,7,9),false,(154439/1000000)⟩, ⟨areaIndex (0,5,7),true,(67987/200000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 72,[202, 236, 8],⟨areaIndex (0,4,7),false,(15331/25000)⟩⟩, .regular ⟨.polynomial 40,[12, 237, 206],⟨areaIndex (0,5,9),true,(105187/200000)⟩⟩,
   .regular ⟨.polynomial 62,[5, 238, 2],⟨areaIndex (0,8,9),true,(240631/500000)⟩⟩, .regular ⟨.polynomial 41,[22, 233, 224],⟨areaIndex (1,2,3),true,(178569/500000)⟩⟩,
   .regular ⟨.polynomial 63,[52, 230, 18],⟨areaIndex (1,3,4),true,(115419/200000)⟩⟩, .regular ⟨.polynomial 64,[231, 29, 17],⟨areaIndex (1,4,9),true,(158949/200000)⟩⟩,
   .regular ⟨.polynomial 43,[43, 42, 6],⟨areaIndex (1,8,9),true,(55057/100000)⟩⟩, .regular ⟨.polynomial 44,[228, 225, 12],⟨areaIndex (2,3,4),true,(15703/40000)⟩⟩,
   .regular ⟨.polynomial 45,[229, 223, 12],⟨areaIndex (2,3,8),true,(342133/1000000)⟩⟩, .regular ⟨.polynomial 46,[226, 11, 217],⟨areaIndex (2,4,5),true,(223997/500000)⟩⟩,
   .regular ⟨.polynomial 47,[225, 224, 10],⟨areaIndex (2,8,9),true,(18559/62500)⟩⟩, .regular ⟨.polynomial 49,[219, 23, 12],⟨areaIndex (4,5,9),true,(50501/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(50501/125000)⟩, ⟨areaIndex (2,8,9),true,(18559/62500)⟩, ⟨areaIndex (2,4,5),true,(223997/500000)⟩,
   ⟨areaIndex (2,3,8),true,(342133/1000000)⟩, ⟨areaIndex (2,3,4),true,(15703/40000)⟩, ⟨areaIndex (1,8,9),true,(55057/100000)⟩,
   ⟨areaIndex (1,4,9),true,(158949/200000)⟩, ⟨areaIndex (1,3,4),true,(115419/200000)⟩, ⟨areaIndex (1,2,3),true,(178569/500000)⟩,
   ⟨areaIndex (0,8,9),true,(240631/500000)⟩, ⟨areaIndex (0,5,9),true,(105187/200000)⟩, ⟨areaIndex (0,4,7),false,(15331/25000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 65,[259, 6, 257, 42, 211],⟨areaIndex (0,1,9),true,(126363/1000000)⟩⟩, .regular ⟨.polynomial 66,[9, 224, 244, 4, 34],⟨areaIndex (1,3,8),true,(181347/500000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 220, 240, 19, 32],⟨areaIndex (3,4,8),true,(15731/125000)⟩⟩, .regular ⟨.polynomial 73,[241, 23, 9, 221, 33],⟨areaIndex (4,8,9),true,(30861/200000)⟩⟩,
   .regular ⟨.polynomial 13,[238, 224, 6, 227, 208],⟨areaIndex (2,5,8),true,(131009/500000)⟩⟩, .regular ⟨.polynomial 52,[228, 5, 227, 225, 209],⟨areaIndex (5,8,9),true,(19861/125000)⟩⟩,
   .regular ⟨.polynomial 74,[24, 26, 254, 45, 17],⟨areaIndex (1,7,9),true,(110393/1000000)⟩⟩, .regular ⟨.polynomial 75,[46, 19, 0, 225, 35],⟨areaIndex (4,7,9),true,(171577/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[150, 4, 17, 246, 35],⟨areaIndex (0,4,8),true,(5197/50000)⟩⟩, .regular ⟨.polynomial 77,[151, 21, 18, 58, 36],⟨areaIndex (0,7,8),true,(139507/500000)⟩⟩,
   .regular ⟨.polynomial 68,[248, 22, 15, 228, 38],⟨areaIndex (4,8,9),true,(156493/1000000)⟩⟩, .regular ⟨.polynomial 69,[228, 268, 259, 250, 21, 50, 219],⟨areaIndex (0,5,7),true,(343371/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(343371/1000000)⟩, ⟨areaIndex (4,8,9),true,(156493/1000000)⟩, ⟨areaIndex (0,7,8),true,(139507/500000)⟩,
   ⟨areaIndex (0,4,8),true,(5197/50000)⟩, ⟨areaIndex (4,7,9),true,(171577/1000000)⟩, ⟨areaIndex (1,7,9),true,(110393/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(19861/125000)⟩, ⟨areaIndex (2,5,8),true,(131009/500000)⟩, ⟨areaIndex (4,8,9),true,(30861/200000)⟩,
   ⟨areaIndex (3,4,8),true,(15731/125000)⟩, ⟨areaIndex (1,3,8),true,(181347/500000)⟩, ⟨areaIndex (0,1,9),true,(126363/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 70,[229, 19, 233, 251, 234, 51, 220],⟨areaIndex (3,5,7),true,(44631/200000)⟩⟩, .regular ⟨.polynomial 20,[214, 217, 56, 236, 242, 256, 247],⟨areaIndex (1,4,8),false,(68829/500000)⟩⟩,
   .regular ⟨.polynomial 20,[57, 237, 243, 257, 252, 248, 218],⟨areaIndex (1,2,8),true,(231129/500000)⟩⟩, .regular ⟨.polynomial 20,[58, 238, 244, 258, 253, 249, 216],⟨areaIndex (3,4,5),true,(327293/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[55, 239, 234, 259, 254, 3, 220],⟨areaIndex (1,7,8),true,(166307/500000)⟩⟩, .regular ⟨.polynomial 24,[276, 29, 2, 265, 159, 243, 174],⟨areaIndex (1,7,9),true,(22153/200000)⟩⟩,
   .regular ⟨.polynomial 71,[276, 30, 260, 27, 36, 43, 45],⟨areaIndex (0,3,7),true,(66501/500000)⟩⟩, .regular ⟨.polynomial 25,[10, 9, 237],⟨areaIndex (0,4,7),true,(237977/500000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 268, 237],⟨areaIndex (0,5,9),true,(529371/1000000)⟩⟩, .regular ⟨.polynomial 27,[6, 259, 250],⟨areaIndex (1,2,4),true,(324129/500000)⟩⟩,
   .regular ⟨.polynomial 59,[7, 49, 23],⟨areaIndex (1,2,9),true,(70317/500000)⟩⟩, .regular ⟨.polynomial 28,[21, 261, 20],⟨areaIndex (1,3,4),true,(290771/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(290771/500000)⟩, ⟨areaIndex (1,2,9),true,(70317/500000)⟩, ⟨areaIndex (1,2,4),true,(324129/500000)⟩,
   ⟨areaIndex (0,5,9),true,(529371/1000000)⟩, ⟨areaIndex (0,4,7),true,(237977/500000)⟩, ⟨areaIndex (0,3,7),true,(66501/500000)⟩,
   ⟨areaIndex (1,7,9),true,(22153/200000)⟩, ⟨areaIndex (1,7,8),true,(166307/500000)⟩, ⟨areaIndex (3,4,5),true,(327293/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(231129/500000)⟩, ⟨areaIndex (1,4,8),false,(68829/500000)⟩, ⟨areaIndex (3,5,7),true,(44631/200000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 29,[266, 6, 245],⟨areaIndex (1,3,9),true,(59353/200000)⟩⟩, .regular ⟨.polynomial 30,[263, 8, 243],⟨areaIndex (1,4,7),true,(259307/500000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 8, 18],⟨areaIndex (1,4,9),true,(200239/250000)⟩⟩, .regular ⟨.polynomial 78,[265, 235, 16],⟨areaIndex (1,8,9),false,(123537/200000)⟩⟩,
   .regular ⟨.polynomial 61,[11, 10, 40],⟨areaIndex (1,8,9),true,(554323/1000000)⟩⟩, .regular ⟨.polynomial 61,[12, 1, 41],⟨areaIndex (1,7,9),false,(174127/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[259, 25, 250],⟨areaIndex (2,4,5),true,(224009/500000)⟩⟩, .regular ⟨.polynomial 35,[251, 20, 25],⟨areaIndex (4,5,9),true,(408381/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[16],⟨areaIndex (2,3,5),false,(672707/1000000)⟩⟩, .regular ⟨.polynomial 38,[2],⟨areaIndex (2,3,4),false,(275991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[248, 26, 282, 14, 293, 12, 11],⟨areaIndex (1,2,7),true,(89091/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,4, false⟩,[64, 47, 283, 25, 292, 21, 243],⟨areaIndex (1,4,7),false,(113973/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(113973/200000)⟩, ⟨areaIndex (1,2,7),true,(89091/500000)⟩, ⟨areaIndex (2,3,4),false,(275991/500000)⟩,
   ⟨areaIndex (2,3,5),false,(672707/1000000)⟩, ⟨areaIndex (4,5,9),true,(408381/1000000)⟩, ⟨areaIndex (2,4,5),true,(224009/500000)⟩,
   ⟨areaIndex (1,7,9),false,(174127/1000000)⟩, ⟨areaIndex (1,8,9),true,(554323/1000000)⟩, ⟨areaIndex (1,8,9),false,(123537/200000)⟩,
   ⟨areaIndex (1,4,9),true,(200239/250000)⟩, ⟨areaIndex (1,4,7),true,(259307/500000)⟩, ⟨areaIndex (1,3,9),true,(59353/200000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,9, true⟩,[0, 254, 19, 274, 35, 250, 58],⟨areaIndex (0,8,9),false,(118443/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,1,2, true⟩,[1, 255, 20, 275, 248, 58],⟨areaIndex (1,2,8),false,(267509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[2, 256, 21, 276, 2],⟨areaIndex (1,7,8),false,(76773/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,1,9, true⟩,[3, 257, 22, 277, 247, 9],⟨areaIndex (1,8,9),false,(306277/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[4, 258, 23, 278, 16, 57],⟨areaIndex (3,4,8),true,(128617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,9, true⟩,[5, 259, 24, 279, 16, 265, 262],⟨areaIndex (3,8,9),true,(69447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[6, 260, 25, 280, 15, 34],⟨areaIndex (4,8,9),true,(79357/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[251, 35, 25, 17, 299, 294, 22],⟨areaIndex (0,5,7),true,(35397/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,9, true⟩,[4, 56, 26, 27, 43, 7],⟨areaIndex (0,7,9),false,(140499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,1,2, true⟩,[5, 57, 27, 28, 7, 255],⟨areaIndex (1,2,7),false,(59059/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[6, 58, 28, 29, 19, 3],⟨areaIndex (4,7,9),true,(86883/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[13, 64, 277, 280, 281, 16],⟨areaIndex (2,5,7),true,(179911/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(179911/1000000)⟩, ⟨areaIndex (4,7,9),true,(86883/500000)⟩, ⟨areaIndex (1,2,7),false,(59059/200000)⟩,
   ⟨areaIndex (0,7,9),false,(140499/1000000)⟩, ⟨areaIndex (0,5,7),true,(35397/100000)⟩, ⟨areaIndex (4,8,9),true,(79357/500000)⟩,
   ⟨areaIndex (3,8,9),true,(69447/500000)⟩, ⟨areaIndex (3,4,8),true,(128617/1000000)⟩, ⟨areaIndex (1,8,9),false,(306277/500000)⟩,
   ⟨areaIndex (1,7,8),false,(76773/200000)⟩, ⟨areaIndex (1,2,8),false,(267509/500000)⟩, ⟨areaIndex (0,8,9),false,(118443/200000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[15, 35, 0, 281, 307, 306, 304],⟨areaIndex (0,1,7),true,(119/1000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[254, 266, 275, 1, 53, 33, 273],⟨areaIndex (3,4,7),true,(103573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[255, 267, 276, 2, 53, 273, 8],⟨areaIndex (3,7,8),true,(15671/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[255, 271, 274, 10, 32, 31, 7],⟨areaIndex (0,7,8),true,(292143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[256, 272, 275, 11, 286, 21],⟨areaIndex (2,5,8),true,(32753/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[257, 273, 276, 12, 275, 21],⟨areaIndex (5,8,9),true,(159961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[258, 274, 277, 13, 275, 7, 271],⟨areaIndex (7,8,9),true,(56409/500000)⟩⟩, .regular ⟨.polynomial 40,[11, 303, 272],⟨areaIndex (0,5,9),true,(53997/100000)⟩⟩,
   .regular ⟨.polynomial 62,[4, 304, 1],⟨areaIndex (0,8,9),true,(497961/1000000)⟩⟩, .regular ⟨.polynomial 62,[20, 305, 2],⟨areaIndex (0,7,8),false,(386397/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[23, 300, 291],⟨areaIndex (1,2,3),true,(182091/500000)⟩⟩, .regular ⟨.polynomial 63,[57, 297, 18],⟨areaIndex (1,3,4),true,(584311/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(584311/1000000)⟩, ⟨areaIndex (1,2,3),true,(182091/500000)⟩, ⟨areaIndex (0,7,8),false,(386397/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(497961/1000000)⟩, ⟨areaIndex (0,5,9),true,(53997/100000)⟩, ⟨areaIndex (7,8,9),true,(56409/500000)⟩,
   ⟨areaIndex (5,8,9),true,(159961/1000000)⟩, ⟨areaIndex (2,5,8),true,(32753/125000)⟩, ⟨areaIndex (0,7,8),true,(292143/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(15671/100000)⟩, ⟨areaIndex (3,4,7),true,(103573/500000)⟩, ⟨areaIndex (0,1,7),true,(119/1000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 64,[298, 31, 17],⟨areaIndex (1,4,9),true,(806037/1000000)⟩⟩, .regular ⟨.polynomial 43,[44, 43, 6],⟨areaIndex (1,8,9),true,(556197/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[295, 292, 12],⟨areaIndex (2,3,4),true,(196573/500000)⟩⟩, .regular ⟨.polynomial 45,[296, 290, 12],⟨areaIndex (2,3,8),true,(34271/100000)⟩⟩,
   .regular ⟨.polynomial 46,[293, 11, 284],⟨areaIndex (2,4,5),true,(56003/125000)⟩⟩, .regular ⟨.polynomial 47,[292, 291, 10],⟨areaIndex (2,8,9),true,(149409/500000)⟩⟩,
   .regular ⟨.polynomial 49,[286, 23, 12],⟨areaIndex (4,5,9),true,(16467/40000)⟩⟩, .regular ⟨.polynomial 79,[326, 5, 209, 44, 29],⟨areaIndex (0,1,9),true,(129963/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[9, 291, 311, 4, 35],⟨areaIndex (1,3,8),true,(364633/1000000)⟩⟩, .regular ⟨.polynomial 10,[9, 287, 307, 19, 33],⟨areaIndex (3,4,8),true,(129163/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[308, 23, 9, 288, 34],⟨areaIndex (4,8,9),true,(1599/10000)⟩⟩, .regular ⟨.polynomial 13,[305, 291, 6, 294, 275],⟨areaIndex (2,5,8),true,(10481/40000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(10481/40000)⟩, ⟨areaIndex (4,8,9),true,(1599/10000)⟩, ⟨areaIndex (3,4,8),true,(129163/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(364633/1000000)⟩, ⟨areaIndex (0,1,9),true,(129963/1000000)⟩, ⟨areaIndex (4,5,9),true,(16467/40000)⟩,
   ⟨areaIndex (2,8,9),true,(149409/500000)⟩, ⟨areaIndex (2,4,5),true,(56003/125000)⟩, ⟨areaIndex (2,3,8),true,(34271/100000)⟩,
   ⟨areaIndex (2,3,4),true,(196573/500000)⟩, ⟨areaIndex (1,8,9),true,(556197/1000000)⟩, ⟨areaIndex (1,4,9),true,(806037/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 52,[295, 5, 294, 292, 276],⟨areaIndex (5,8,9),true,(160769/1000000)⟩⟩, .regular ⟨.polynomial 80,[24, 18, 321, 56, 15],⟨areaIndex (1,7,9),true,(287/2500)⟩⟩,
   .regular ⟨.polynomial 75,[48, 19, 0, 292, 35],⟨areaIndex (4,7,9),true,(180233/1000000)⟩⟩, .regular ⟨.polynomial 76,[217, 4, 18, 313, 35],⟨areaIndex (0,4,8),true,(108653/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[218, 21, 19, 59, 36],⟨areaIndex (0,7,8),true,(293709/1000000)⟩⟩, .regular ⟨.polynomial 68,[315, 22, 15, 295, 38],⟨areaIndex (4,8,9),true,(40521/250000)⟩⟩,
   .regular ⟨.polynomial 81,[52, 22, 3, 334, 4, 329, 286],⟨areaIndex (0,5,7),true,(44321/125000)⟩⟩, .regular ⟨.polynomial 70,[296, 19, 300, 318, 301, 53, 287],⟨areaIndex (3,5,7),true,(224823/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[331, 6, 13, 31, 24, 54, 294],⟨areaIndex (1,5,7),true,(194701/500000)⟩⟩, .regular ⟨.polynomial 20,[43, 285, 59, 304, 310, 324, 315],⟨areaIndex (1,4,8),false,(3433/25000)⟩⟩,
   .regular ⟨.polynomial 20,[60, 305, 311, 325, 320, 316, 286],⟨areaIndex (1,2,8),true,(231269/500000)⟩⟩, .regular ⟨.polynomial 21,[57, 306, 301, 326, 321, 3, 287],⟨areaIndex (1,7,8),true,(83451/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(83451/250000)⟩, ⟨areaIndex (1,2,8),true,(231269/500000)⟩, ⟨areaIndex (1,4,8),false,(3433/25000)⟩,
   ⟨areaIndex (1,5,7),true,(194701/500000)⟩, ⟨areaIndex (3,5,7),true,(224823/1000000)⟩, ⟨areaIndex (0,5,7),true,(44321/125000)⟩,
   ⟨areaIndex (4,8,9),true,(40521/250000)⟩, ⟨areaIndex (0,7,8),true,(293709/1000000)⟩, ⟨areaIndex (0,4,8),true,(108653/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(180233/1000000)⟩, ⟨areaIndex (1,7,9),true,(287/2500)⟩, ⟨areaIndex (5,8,9),true,(160769/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 21,[58, 307, 302, 327, 322, 4, 45],⟨areaIndex (3,4,5),true,(13183/40000)⟩⟩, .regular ⟨.polynomial 71,[343, 30, 327, 28, 36, 43, 45],⟨areaIndex (0,3,7),true,(68809/500000)⟩⟩,
   .regular ⟨.polynomial 83,[329, 31, 5, 44, 328, 13, 46],⟨areaIndex (3,5,7),true,(56581/250000)⟩⟩, .regular ⟨.polynomial 25,[11, 10, 305],⟨areaIndex (0,4,7),true,(247681/500000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 336, 305],⟨areaIndex (0,5,9),true,(67571/125000)⟩⟩, .regular ⟨.polynomial 27,[6, 327, 318],⟨areaIndex (1,2,4),true,(324269/500000)⟩⟩,
   .regular ⟨.polynomial 59,[7, 50, 24],⟨areaIndex (1,2,9),true,(74401/500000)⟩⟩, .regular ⟨.polynomial 28,[22, 329, 21],⟨areaIndex (1,3,4),true,(146699/250000)⟩⟩,
   .regular ⟨.polynomial 29,[334, 18, 313],⟨areaIndex (1,3,9),true,(188/625)⟩⟩, .regular ⟨.polynomial 30,[331, 9, 311],⟨areaIndex (1,4,7),true,(129951/250000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 20, 19],⟨areaIndex (1,4,9),true,(814837/1000000)⟩⟩, .regular ⟨.polynomial 78,[333, 303, 17],⟨areaIndex (1,8,9),false,(306047/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(306047/500000)⟩, ⟨areaIndex (1,4,9),true,(814837/1000000)⟩, ⟨areaIndex (1,4,7),true,(129951/250000)⟩,
   ⟨areaIndex (1,3,9),true,(188/625)⟩, ⟨areaIndex (1,3,4),true,(146699/250000)⟩, ⟨areaIndex (1,2,9),true,(74401/500000)⟩,
   ⟨areaIndex (1,2,4),true,(324269/500000)⟩, ⟨areaIndex (0,5,9),true,(67571/125000)⟩, ⟨areaIndex (0,4,7),true,(247681/500000)⟩,
   ⟨areaIndex (3,5,7),true,(56581/250000)⟩, ⟨areaIndex (0,3,7),true,(68809/500000)⟩, ⟨areaIndex (3,4,5),true,(13183/40000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 60,[15, 22, 313],⟨areaIndex (1,5,9),true,(298601/500000)⟩⟩, .regular ⟨.polynomial 61,[13, 23, 42],⟨areaIndex (1,8,9),true,(280711/500000)⟩⟩,
   .regular ⟨.polynomial 61,[14, 2, 43],⟨areaIndex (1,7,9),false,(5171/31250)⟩⟩, .regular ⟨.polynomial 33,[328, 27, 319],⟨areaIndex (2,4,5),true,(17921/40000)⟩⟩,
   .regular ⟨.polynomial 34,[330, 326, 25],⟨areaIndex (2,4,9),true,(366233/1000000)⟩⟩, .regular ⟨.polynomial 35,[321, 23, 28],⟨areaIndex (4,5,9),true,(415853/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[1],⟨areaIndex (2,4,5),false,(555021/1000000)⟩⟩, .regular ⟨.polynomial 36,[44],⟨areaIndex (1,2,5),true,(182091/500000)⟩⟩,
   .regular ⟨.polynomial 37,[19],⟨areaIndex (2,3,5),false,(26817/40000)⟩⟩, .regular ⟨.polynomial 38,[5],⟨areaIndex (2,3,4),false,(22079/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[320, 31, 354, 18, 365, 16, 15],⟨areaIndex (1,2,7),true,(18391/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,4, false⟩,[70, 52, 355, 30, 364, 25, 315],⟨areaIndex (1,4,7),false,(562071/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(562071/1000000)⟩, ⟨areaIndex (1,2,7),true,(18391/100000)⟩, ⟨areaIndex (2,3,4),false,(22079/40000)⟩,
   ⟨areaIndex (2,3,5),false,(26817/40000)⟩, ⟨areaIndex (1,2,5),true,(182091/500000)⟩, ⟨areaIndex (2,4,5),false,(555021/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(415853/1000000)⟩, ⟨areaIndex (2,4,9),true,(366233/1000000)⟩, ⟨areaIndex (2,4,5),true,(17921/40000)⟩,
   ⟨areaIndex (1,7,9),false,(5171/31250)⟩, ⟨areaIndex (1,8,9),true,(280711/500000)⟩, ⟨areaIndex (1,5,9),true,(298601/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,8, false⟩,[71, 53, 356, 31, 250, 12],⟨areaIndex (1,7,8),false,(23453/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[321, 342, 351, 2, 299, 37, 332],⟨areaIndex (5,7,8),true,(27827/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,9, true⟩,[2, 328, 26, 348, 42, 324, 65],⟨areaIndex (0,8,9),false,(146357/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,1,2, true⟩,[3, 329, 27, 349, 322, 65],⟨areaIndex (1,2,8),false,(531461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,9, true⟩,[4, 330, 28, 350, 320, 13],⟨areaIndex (1,8,9),false,(75949/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,5, false⟩,[5, 331, 29, 351, 9, 10, 312],⟨areaIndex (2,5,8),false,(361937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[6, 332, 30, 352, 22, 64],⟨areaIndex (3,4,8),true,(26273/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,9, true⟩,[7, 333, 31, 353, 22, 339, 336],⟨areaIndex (3,8,9),true,(35061/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[8, 334, 32, 354, 21, 41],⟨areaIndex (4,8,9),true,(164643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[325, 42, 43, 23, 373, 368, 28],⟨areaIndex (0,5,7),true,(361281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,9, true⟩,[5, 63, 44, 34, 50, 7],⟨areaIndex (0,7,9),false,(130967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,1,2, true⟩,[6, 64, 45, 35, 7, 329],⟨areaIndex (1,2,7),false,(29023/100000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,7),false,(29023/100000)⟩, ⟨areaIndex (0,7,9),false,(130967/1000000)⟩, ⟨areaIndex (0,5,7),true,(361281/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(164643/1000000)⟩, ⟨areaIndex (3,8,9),true,(35061/250000)⟩, ⟨areaIndex (3,4,8),true,(26273/200000)⟩,
   ⟨areaIndex (2,5,8),false,(361937/1000000)⟩, ⟨areaIndex (1,8,9),false,(75949/125000)⟩, ⟨areaIndex (1,2,8),false,(531461/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(146357/250000)⟩, ⟨areaIndex (5,7,8),true,(27827/200000)⟩, ⟨areaIndex (1,7,8),false,(23453/62500)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[7, 65, 46, 36, 25, 3],⟨areaIndex (4,7,9),true,(182407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[15, 71, 351, 354, 355, 21],⟨areaIndex (2,5,7),true,(89957/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[17, 35, 0, 355, 381, 380, 378],⟨areaIndex (0,1,7),true,(7443/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[328, 340, 349, 1, 60, 38, 347],⟨areaIndex (3,4,7),true,(51921/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[329, 341, 350, 2, 60, 347, 8],⟨areaIndex (3,7,8),true,(157311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[329, 345, 348, 10, 39, 37, 7],⟨areaIndex (0,7,8),true,(75731/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[330, 346, 349, 11, 348, 24],⟨areaIndex (5,8,9),true,(32359/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[331, 347, 350, 12, 348, 6, 344],⟨areaIndex (7,8,9),true,(57469/500000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 376, 345],⟨areaIndex (0,5,9),true,(547281/1000000)⟩⟩, .regular ⟨.polynomial 62,[3, 377, 1],⟨areaIndex (0,8,9),true,(255431/500000)⟩⟩,
   .regular ⟨.polynomial 62,[19, 378, 2],⟨areaIndex (0,7,8),false,(37749/100000)⟩⟩, .regular ⟨.polynomial 41,[24, 373, 364],⟨areaIndex (1,2,3),true,(36991/100000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(36991/100000)⟩, ⟨areaIndex (0,7,8),false,(37749/100000)⟩, ⟨areaIndex (0,8,9),true,(255431/500000)⟩,
   ⟨areaIndex (0,5,9),true,(547281/1000000)⟩, ⟨areaIndex (7,8,9),true,(57469/500000)⟩, ⟨areaIndex (5,8,9),true,(32359/200000)⟩,
   ⟨areaIndex (0,7,8),true,(75731/250000)⟩, ⟨areaIndex (3,7,8),true,(157311/1000000)⟩, ⟨areaIndex (3,4,7),true,(51921/250000)⟩,
   ⟨areaIndex (0,1,7),true,(7443/62500)⟩, ⟨areaIndex (2,5,7),true,(89957/500000)⟩, ⟨areaIndex (4,7,9),true,(182407/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 63,[63, 370, 17],⟨areaIndex (1,3,4),true,(294499/500000)⟩⟩, .regular ⟨.polynomial 64,[371, 35, 16],⟨areaIndex (1,4,9),true,(163813/200000)⟩⟩,
   .regular ⟨.polynomial 43,[50, 60, 6],⟨areaIndex (1,8,9),true,(281771/500000)⟩⟩, .regular ⟨.polynomial 45,[368, 362, 10],⟨areaIndex (2,3,8),true,(343311/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[363, 362, 8],⟨areaIndex (2,8,9),true,(150469/500000)⟩⟩, .regular ⟨.polynomial 48,[357, 355, 27],⟨areaIndex (4,5,7),true,(65027/200000)⟩⟩,
   .regular ⟨.polynomial 49,[358, 21, 11],⟨areaIndex (4,5,9),true,(209719/500000)⟩⟩, .regular ⟨.polynomial 79,[398, 4, 281, 48, 27],⟨areaIndex (0,1,9),true,(8379/62500)⟩⟩,
   .regular ⟨.polynomial 66,[8, 363, 383, 4, 35],⟨areaIndex (1,3,8),true,(183611/500000)⟩⟩, .regular ⟨.polynomial 10,[8, 359, 379, 17, 33],⟨areaIndex (3,4,8),true,(65909/500000)⟩⟩,
   .regular ⟨.polynomial 73,[380, 21, 8, 360, 34],⟨areaIndex (4,8,9),true,(165703/1000000)⟩⟩, .regular ⟨.polynomial 52,[366, 4, 365, 363, 347],⟨areaIndex (5,8,9),true,(81337/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(81337/500000)⟩, ⟨areaIndex (4,8,9),true,(165703/1000000)⟩, ⟨areaIndex (3,4,8),true,(65909/500000)⟩,
   ⟨areaIndex (1,3,8),true,(183611/500000)⟩, ⟨areaIndex (0,1,9),true,(8379/62500)⟩, ⟨areaIndex (4,5,9),true,(209719/500000)⟩,
   ⟨areaIndex (4,5,7),true,(65027/200000)⟩, ⟨areaIndex (2,8,9),true,(150469/500000)⟩, ⟨areaIndex (2,3,8),true,(343311/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(281771/500000)⟩, ⟨areaIndex (1,4,9),true,(163813/200000)⟩, ⟨areaIndex (1,3,4),true,(294499/500000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 80,[21, 16, 392, 60, 13],⟨areaIndex (1,7,9),true,(118497/1000000)⟩⟩, .regular ⟨.polynomial 75,[51, 17, 0, 363, 36],⟨areaIndex (4,7,9),true,(188583/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[288, 3, 16, 384, 33],⟨areaIndex (0,4,8),true,(28181/250000)⟩⟩, .regular ⟨.polynomial 77,[289, 19, 17, 63, 34],⟨areaIndex (0,7,8),true,(304613/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[386, 20, 13, 366, 39],⟨areaIndex (4,8,9),true,(168151/1000000)⟩⟩, .regular ⟨.polynomial 82,[400, 4, 10, 26, 20, 55, 363],⟨areaIndex (1,5,7),true,(39599/100000)⟩⟩,
   .regular ⟨.polynomial 85,[50, 5, 12, 59, 380, 53, 358],⟨areaIndex (2,5,7),true,(90529/500000)⟩⟩, .regular ⟨.polynomial 20,[61, 374, 380, 394, 389, 385, 355],⟨areaIndex (1,2,8),true,(462607/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[58, 375, 370, 395, 390, 65, 356],⟨areaIndex (1,7,8),true,(66893/200000)⟩⟩, .regular ⟨.polynomial 21,[59, 376, 371, 396, 391, 66, 44],⟨areaIndex (3,4,5),true,(337811/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[412, 26, 396, 24, 31, 38, 41],⟨areaIndex (0,3,7),true,(28333/200000)⟩⟩, .regular ⟨.polynomial 83,[398, 27, 5, 39, 397, 11, 42],⟨areaIndex (3,5,7),true,(233003/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(233003/1000000)⟩, ⟨areaIndex (0,3,7),true,(28333/200000)⟩, ⟨areaIndex (3,4,5),true,(337811/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(66893/200000)⟩, ⟨areaIndex (1,2,8),true,(462607/1000000)⟩, ⟨areaIndex (2,5,7),true,(90529/500000)⟩,
   ⟨areaIndex (1,5,7),true,(39599/100000)⟩, ⟨areaIndex (4,8,9),true,(168151/1000000)⟩, ⟨areaIndex (0,7,8),true,(304613/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(28181/250000)⟩, ⟨areaIndex (4,7,9),true,(188583/1000000)⟩, ⟨areaIndex (1,7,9),true,(118497/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 86,[370, 27, 17],⟨areaIndex (0,4,5),true,(94351/1000000)⟩⟩, .regular ⟨.polynomial 25,[10, 9, 375],⟨areaIndex (0,4,7),true,(510337/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 396, 387],⟨areaIndex (1,2,4),true,(648607/1000000)⟩⟩, .regular ⟨.polynomial 59,[7, 46, 22],⟨areaIndex (1,2,9),true,(155953/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[19, 398, 18],⟨areaIndex (1,3,4),true,(14801/25000)⟩⟩, .regular ⟨.polynomial 29,[403, 16, 382],⟨areaIndex (1,3,9),true,(304497/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[400, 9, 380],⟨areaIndex (1,4,7),true,(104093/200000)⟩⟩, .regular ⟨.polynomial 30,[55, 10, 381],⟨areaIndex (1,4,8),false,(67303/500000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 19, 18],⟨areaIndex (1,4,9),true,(165509/200000)⟩⟩, .regular ⟨.polynomial 78,[403, 373, 16],⟨areaIndex (1,8,9),false,(606027/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[16, 21, 383],⟨areaIndex (1,5,9),true,(607487/1000000)⟩⟩, .regular ⟨.polynomial 61,[14, 22, 39],⟨areaIndex (1,8,9),true,(5679/10000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(5679/10000)⟩, ⟨areaIndex (1,5,9),true,(607487/1000000)⟩, ⟨areaIndex (1,8,9),false,(606027/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(165509/200000)⟩, ⟨areaIndex (1,4,8),false,(67303/500000)⟩, ⟨areaIndex (1,4,7),true,(104093/200000)⟩,
   ⟨areaIndex (1,3,9),true,(304497/1000000)⟩, ⟨areaIndex (1,3,4),true,(14801/25000)⟩, ⟨areaIndex (1,2,9),true,(155953/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(648607/1000000)⟩, ⟨areaIndex (0,4,7),true,(510337/1000000)⟩, ⟨areaIndex (0,4,5),true,(94351/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 61,[15, 2, 40],⟨areaIndex (1,7,9),false,(9789/62500)⟩⟩, .regular ⟨.polynomial 87,[403, 66, 15],⟨areaIndex (2,3,4),true,(100649/250000)⟩⟩,
   .regular ⟨.polynomial 88,[404, 56, 393],⟨areaIndex (2,3,8),true,(350869/1000000)⟩⟩, .regular ⟨.polynomial 35,[391, 22, 27],⟨areaIndex (4,5,9),true,(16953/40000)⟩⟩,
   .regular ⟨.polynomial 37,[18],⟨areaIndex (2,3,5),false,(662189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[387, 27, 421, 15, 432, 14, 13],⟨areaIndex (1,2,7),true,(94529/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,4, false⟩,[63, 46, 422, 26, 431, 10, 382],⟨areaIndex (1,4,7),false,(277241/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,8, false⟩,[64, 47, 423, 27, 317, 9],⟨areaIndex (1,7,8),false,(73183/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,9, true⟩,[1, 394, 23, 414, 36, 390, 57],⟨areaIndex (0,8,9),false,(289607/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,1,2, true⟩,[2, 395, 24, 415, 388, 57],⟨areaIndex (1,2,8),false,(264007/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,9, true⟩,[3, 396, 25, 416, 386, 9],⟨areaIndex (1,8,9),false,(120511/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[4, 397, 26, 417, 18, 55],⟨areaIndex (3,4,8),true,(33533/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(33533/250000)⟩, ⟨areaIndex (1,8,9),false,(120511/200000)⟩, ⟨areaIndex (1,2,8),false,(264007/500000)⟩,
   ⟨areaIndex (0,8,9),false,(289607/500000)⟩, ⟨areaIndex (1,7,8),false,(73183/200000)⟩, ⟨areaIndex (1,4,7),false,(277241/500000)⟩,
   ⟨areaIndex (1,2,7),true,(94529/500000)⟩, ⟨areaIndex (2,3,5),false,(662189/1000000)⟩, ⟨areaIndex (4,5,9),true,(16953/40000)⟩,
   ⟨areaIndex (2,3,8),true,(350869/1000000)⟩, ⟨areaIndex (2,3,4),true,(100649/250000)⟩, ⟨areaIndex (1,7,9),false,(9789/62500)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,3,9, true⟩,[5, 398, 27, 418, 18, 404, 401],⟨areaIndex (3,8,9),true,(141537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[6, 399, 28, 419, 16, 35],⟨areaIndex (4,8,9),true,(170429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[390, 36, 37, 19, 438, 25, 53],⟨areaIndex (0,5,7),true,(91459/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,9, true⟩,[4, 55, 38, 30, 43, 6],⟨areaIndex (0,7,9),false,(121647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[5, 56, 39, 31, 19, 2],⟨areaIndex (4,7,9),true,(191371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 29, 34, 418, 444, 443, 441],⟨areaIndex (0,1,7),true,(119581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[391, 403, 412, 35, 16, 32, 410],⟨areaIndex (3,4,7),true,(105509/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[392, 404, 413, 36, 16, 410, 6],⟨areaIndex (3,7,8),true,(79717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[392, 408, 411, 8, 33, 30, 5],⟨areaIndex (0,7,8),true,(155733/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[393, 409, 412, 9, 411, 17],⟨areaIndex (5,8,9),true,(163751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[394, 410, 413, 10, 411, 5, 407],⟨areaIndex (7,8,9),true,(58569/500000)⟩⟩, .regular ⟨.polynomial 40,[8, 439, 408],⟨areaIndex (0,5,9),true,(137959/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(137959/250000)⟩, ⟨areaIndex (7,8,9),true,(58569/500000)⟩, ⟨areaIndex (5,8,9),true,(163751/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(155733/500000)⟩, ⟨areaIndex (3,7,8),true,(79717/500000)⟩, ⟨areaIndex (3,4,7),true,(105509/500000)⟩,
   ⟨areaIndex (0,1,7),true,(119581/1000000)⟩, ⟨areaIndex (4,7,9),true,(191371/1000000)⟩, ⟨areaIndex (0,7,9),false,(121647/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(91459/250000)⟩, ⟨areaIndex (4,8,9),true,(170429/1000000)⟩, ⟨areaIndex (3,8,9),true,(141537/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 62,[3, 440, 1],⟨areaIndex (0,8,9),true,(130401/250000)⟩⟩, .regular ⟨.polynomial 62,[16, 441, 2],⟨areaIndex (0,7,8),false,(92269/250000)⟩⟩,
   .regular ⟨.polynomial 41,[20, 436, 427],⟨areaIndex (1,2,3),true,(187529/500000)⟩⟩, .regular ⟨.polynomial 64,[433, 27, 13],⟨areaIndex (1,4,9),true,(831329/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[43, 51, 5],⟨areaIndex (1,8,9),true,(5701/10000)⟩⟩, .regular ⟨.polynomial 49,[417, 15, 7],⟨areaIndex (4,5,9),true,(21359/50000)⟩⟩,
   .regular ⟨.polynomial 79,[457, 1, 340, 38, 20],⟨areaIndex (0,1,9),true,(137809/1000000)⟩⟩, .regular ⟨.polynomial 66,[4, 422, 442, 28, 26],⟨areaIndex (1,3,8),true,(379553/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[438, 15, 4, 418, 25],⟨areaIndex (4,8,9),true,(171531/1000000)⟩⟩, .regular ⟨.polynomial 52,[424, 3, 423, 421, 405],⟨areaIndex (5,8,9),true,(82287/500000)⟩⟩,
   .regular ⟨.polynomial 80,[16, 11, 450, 49, 8],⟨areaIndex (1,7,9),true,(122231/1000000)⟩⟩, .regular ⟨.polynomial 75,[40, 12, 0, 421, 27],⟨areaIndex (4,7,9),true,(197679/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(197679/1000000)⟩, ⟨areaIndex (1,7,9),true,(122231/1000000)⟩, ⟨areaIndex (5,8,9),true,(82287/500000)⟩,
   ⟨areaIndex (4,8,9),true,(171531/1000000)⟩, ⟨areaIndex (1,3,8),true,(379553/1000000)⟩, ⟨areaIndex (0,1,9),true,(137809/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(21359/50000)⟩, ⟨areaIndex (1,8,9),true,(5701/10000)⟩, ⟨areaIndex (1,4,9),true,(831329/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(187529/500000)⟩, ⟨areaIndex (0,7,8),false,(92269/250000)⟩, ⟨areaIndex (0,8,9),true,(130401/250000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 76,[346, 3, 11, 442, 25],⟨areaIndex (0,4,8),true,(116549/1000000)⟩⟩, .regular ⟨.polynomial 77,[347, 14, 12, 52, 26],⟨areaIndex (0,7,8),true,(9817/31250)⟩⟩,
   .regular ⟨.polynomial 89,[6, 424, 444, 18, 30],⟨areaIndex (3,4,8),true,(136987/1000000)⟩⟩, .regular ⟨.polynomial 68,[445, 16, 10, 425, 31],⟨areaIndex (4,8,9),true,(87333/500000)⟩⟩,
   .regular ⟨.polynomial 82,[51, 5, 10, 22, 16, 45, 422],⟨areaIndex (1,5,7),true,(25063/62500)⟩⟩, .regular ⟨.polynomial 85,[109, 6, 71, 49, 439, 42, 417],⟨areaIndex (2,5,7),true,(46693/250000)⟩⟩,
   .regular ⟨.polynomial 21,[47, 433, 428, 453, 448, 54, 414],⟨areaIndex (1,7,8),true,(168133/500000)⟩⟩, .regular ⟨.polynomial 21,[48, 434, 429, 454, 449, 55, 35],⟨areaIndex (3,4,5),true,(87073/250000)⟩⟩,
   .regular ⟨.polynomial 71,[470, 21, 454, 19, 26, 31, 33],⟨areaIndex (0,3,7),true,(145573/1000000)⟩⟩, .regular ⟨.polynomial 83,[456, 22, 4, 32, 455, 11, 34],⟨areaIndex (3,5,7),true,(59881/250000)⟩⟩,
   .regular ⟨.polynomial 86,[428, 22, 16],⟨areaIndex (0,4,5),true,(13331/125000)⟩⟩, .regular ⟨.polynomial 25,[10, 9, 433],⟨areaIndex (0,4,7),true,(523693/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(523693/1000000)⟩, ⟨areaIndex (0,4,5),true,(13331/125000)⟩, ⟨areaIndex (3,5,7),true,(59881/250000)⟩,
   ⟨areaIndex (0,3,7),true,(145573/1000000)⟩, ⟨areaIndex (3,4,5),true,(87073/250000)⟩, ⟨areaIndex (1,7,8),true,(168133/500000)⟩,
   ⟨areaIndex (2,5,7),true,(46693/250000)⟩, ⟨areaIndex (1,5,7),true,(25063/62500)⟩, ⟨areaIndex (4,8,9),true,(87333/500000)⟩,
   ⟨areaIndex (3,4,8),true,(136987/1000000)⟩, ⟨areaIndex (0,7,8),true,(9817/31250)⟩, ⟨areaIndex (0,4,8),true,(116549/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 28,[16, 454, 9],⟨areaIndex (1,3,4),true,(30477/50000)⟩⟩, .regular ⟨.polynomial 30,[455, 6, 435],⟨areaIndex (1,4,7),true,(261133/500000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 15, 14],⟨areaIndex (1,4,9),true,(13159/15625)⟩⟩, .regular ⟨.polynomial 78,[427, 22, 11],⟨areaIndex (1,4,8),false,(30603/250000)⟩⟩,
   .regular ⟨.polynomial 78,[458, 428, 12],⟨areaIndex (1,8,9),false,(74939/125000)⟩⟩, .regular ⟨.polynomial 61,[10, 18, 30],⟨areaIndex (1,8,9),true,(115127/200000)⟩⟩,
   .regular ⟨.polynomial 61,[11, 1, 31],⟨areaIndex (1,7,9),false,(36527/250000)⟩⟩, .regular ⟨.polynomial 37,[11],⟨areaIndex (2,3,5),false,(162927/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,4, false⟩,[47, 33, 472, 18, 481, 4, 432],⟨areaIndex (1,4,7),false,(545371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,9, true⟩,[0, 443, 14, 463, 26, 439, 41],⟨areaIndex (0,8,9),false,(572089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,9, true⟩,[1, 444, 15, 464, 434, 3],⟨areaIndex (1,8,9),false,(596341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[2, 445, 16, 465, 10, 40],⟨areaIndex (3,4,8),true,(69963/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(69963/500000)⟩, ⟨areaIndex (1,8,9),false,(596341/1000000)⟩, ⟨areaIndex (0,8,9),false,(572089/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(545371/1000000)⟩, ⟨areaIndex (2,3,5),false,(162927/250000)⟩, ⟨areaIndex (1,7,9),false,(36527/250000)⟩,
   ⟨areaIndex (1,8,9),true,(115127/200000)⟩, ⟨areaIndex (1,8,9),false,(74939/125000)⟩, ⟨areaIndex (1,4,8),false,(30603/250000)⟩,
   ⟨areaIndex (1,4,9),true,(13159/15625)⟩, ⟨areaIndex (1,4,7),true,(261133/500000)⟩, ⟨areaIndex (1,3,4),true,(30477/50000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[3, 446, 17, 466, 9, 24],⟨areaIndex (4,8,9),true,(88661/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[437, 25, 26, 11, 485, 14, 37],⟨areaIndex (0,5,7),true,(185631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[438, 1, 8, 468, 438],⟨areaIndex (1,4,8),false,(114221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,1,4, false⟩,[4, 40, 28, 20, 0, 439],⟨areaIndex (1,4,7),false,(135627/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[5, 41, 29, 21, 13, 3],⟨areaIndex (4,7,9),true,(50443/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[9, 19, 23, 466, 492, 491, 489],⟨areaIndex (0,1,7),true,(120861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[438, 454, 457, 6, 21, 18, 4],⟨areaIndex (0,7,8),true,(4021/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[439, 455, 458, 7, 456, 2, 452],⟨areaIndex (7,8,9),true,(11969/100000)⟩⟩,
   .regular ⟨.polynomial 62,[1, 484, 0],⟨areaIndex (0,8,9),true,(53437/100000)⟩⟩, .regular ⟨.polynomial 62,[11, 485, 1],⟨areaIndex (0,7,8),false,(359399/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[20, 35, 5],⟨areaIndex (1,4,9),true,(846269/1000000)⟩⟩, .regular ⟨.polynomial 43,[12, 36, 3],⟨areaIndex (1,7,8),false,(17721/50000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,7,8),false,(17721/50000)⟩, ⟨areaIndex (1,4,9),true,(846269/1000000)⟩, ⟨areaIndex (0,7,8),false,(359399/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(53437/100000)⟩, ⟨areaIndex (7,8,9),true,(11969/100000)⟩, ⟨areaIndex (0,7,8),true,(4021/12500)⟩,
   ⟨areaIndex (0,1,7),true,(120861/1000000)⟩, ⟨areaIndex (4,7,9),true,(50443/250000)⟩, ⟨areaIndex (1,4,7),false,(135627/250000)⟩,
   ⟨areaIndex (1,4,8),false,(114221/1000000)⟩, ⟨areaIndex (0,5,7),true,(185631/500000)⟩, ⟨areaIndex (4,8,9),true,(88661/500000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 73,[478, 7, 1, 458, 8],⟨areaIndex (4,8,9),true,(179661/1000000)⟩⟩, .regular ⟨.polynomial 80,[7, 5, 489, 30, 3],⟨areaIndex (1,7,9),true,(3977/31250)⟩⟩,
   .regular ⟨.polynomial 75,[24, 6, 0, 460, 2],⟨areaIndex (4,7,9),true,(104883/500000)⟩⟩, .regular ⟨.polynomial 76,[385, 2, 6, 481, 16],⟨areaIndex (0,4,8),true,(3037/25000)⟩⟩,
   .regular ⟨.polynomial 77,[386, 8, 7, 33, 17],⟨areaIndex (0,7,8),true,(163367/500000)⟩⟩, .regular ⟨.polynomial 21,[27, 468, 463, 488, 483, 31, 449],⟨areaIndex (1,7,8),true,(84577/250000)⟩⟩,
   .regular ⟨.polynomial 91,[460, 494, 3],⟨areaIndex (0,4,7),false,(284801/500000)⟩⟩, .regular ⟨.polynomial 30,[485, 1, 465],⟨areaIndex (1,4,7),true,(131077/250000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 456, 6],⟨areaIndex (4,7,9),false,(107803/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,7,9, true⟩,[2, 467, 4, 5, 497, 0],⟨areaIndex (7,8,9),false,(119237/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(119237/1000000)⟩, ⟨areaIndex (4,7,9),false,(107803/500000)⟩, ⟨areaIndex (1,4,7),true,(131077/250000)⟩,
   ⟨areaIndex (0,4,7),false,(284801/500000)⟩, ⟨areaIndex (1,7,8),true,(84577/250000)⟩, ⟨areaIndex (0,7,8),true,(163367/500000)⟩,
   ⟨areaIndex (0,4,8),true,(3037/25000)⟩, ⟨areaIndex (4,7,9),true,(104883/500000)⟩, ⟨areaIndex (1,7,9),true,(3977/31250)⟩,
   ⟨areaIndex (4,8,9),true,(179661/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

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
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  exact false_of_endpoints (l := 14) (u := 0)
    (index := areaIndex (7,8,9)) (low := (11969/100000))
    (high := (119237/1000000)) hb38
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpmmmStage1
