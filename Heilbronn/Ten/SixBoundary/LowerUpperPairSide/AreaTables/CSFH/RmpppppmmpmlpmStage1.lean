module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpppppmmpmLpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmlpmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((60601/500000),(262411/1000000)), ((28551/250000),(106241/200000)), ((678163/1000000),(872769/1000000)), ((548781/1000000),(853491/1000000)), ((678163/1000000),(872769/1000000)), ((230381/250000),(1)), ((179553/1000000),(528599/1000000)), ((11639/40000),(648139/1000000)), ((427033/1000000),(194997/250000)), ((107387/500000),(76611/125000)), ((247/1250),(139903/250000)), ((407733/500000),(17561/20000)), ((91731/100000),(1)), ((61271/500000),(80809/200000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (1,3,6) true, Bracket.fact (0,4,6) false,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (0,2,6) true, Bracket.fact (0,6,9) false, Bracket.fact (2,4,6) true,
   Bracket.fact (3,5,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,6,8) false,
   Bracket.fact (4,6,8) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,8) true,
   Bracket.fact (5,6,9) true, Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false,
   Bracket.fact (6,8,9) false, Bracket.fact (2,6,7) false, Bracket.fact (5,6,7) true,
   Bracket.fact (0,3,6) true, Bracket.fact (1,4,6) true, Bracket.fact (3,6,7) true,
   Bracket.fact (4,6,7) true, Bracket.fact (0,6,7) false, Bracket.fact (1,6,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(80527777323/500000000000)⟩, ⟨areaIndex (3,5,9),false,(74306382921/100000000000)⟩, ⟨areaIndex (3,4,9),false,(247361262523/1000000000000)⟩,
   ⟨areaIndex (2,5,9),false,(119169073867/200000000000)⟩, ⟨areaIndex (2,4,8),false,(675169/1000000)⟩, ⟨areaIndex (2,4,5),false,(872769/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(692745173283/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(900643017033/1000000000000)⟩, ⟨areaIndex (1,5,9),false,(46596977759/50000000000)⟩,
   ⟨areaIndex (1,4,5),false,(872769/1000000)⟩, ⟨areaIndex (1,3,8),false,(183001759381/250000000000)⟩, ⟨areaIndex (1,3,5),false,(245817021541/250000000000)⟩,
   ⟨areaIndex (1,3,4),false,(576306016021/1000000000000)⟩, ⟨areaIndex (0,8,9),false,(47286451/62500000)⟩, ⟨areaIndex (0,5,9),false,(439399/500000)⟩,
   ⟨areaIndex (0,5,8),false,(61473238297/125000000000)⟩, ⟨areaIndex (0,4,9),false,(43894463079/50000000000)⟩, ⟨areaIndex (0,4,5),false,(383493825831/500000000000)⟩,
   ⟨areaIndex (0,3,9),false,(730949/1000000)⟩, ⟨areaIndex (0,3,5),false,(439399/500000)⟩, ⟨areaIndex (0,3,4),false,(588829742623/1000000000000)⟩,
   ⟨areaIndex (0,2,9),false,(193012382273/500000000000)⟩, ⟨areaIndex (0,2,5),false,(383493825831/500000000000)⟩, ⟨areaIndex (0,2,4),false,(872769/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(19457182513/25000000000)⟩, ⟨areaIndex (0,1,8),false,(473878859527/1000000000000)⟩, ⟨areaIndex (0,1,5),false,(46682189159/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(2881978257/5000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(80830926133/200000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,6),true,(95191629421/1000000000000)⟩,
   ⟨areaIndex (3,4,5),true,(99356982967/1000000000000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(127231/1000000)⟩, ⟨areaIndex (1,5,9),true,(42089994713/100000000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(158476438379/250000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(144704210937/200000000000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(347/500)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(279/1000)⟩,
   ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(446986049419/1000000000000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,2,8),true,(85382770313/200000000000)⟩, ⟨areaIndex (0,2,5),true,(446986049419/1000000000000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(411170257377/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,8) true false
      [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10])] (80527777323/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (74306382921/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (247361262523/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (119169073867/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (675169/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (872769/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (692745173283/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (900643017033/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (46596977759/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (872769/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (183001759381/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (245817021541/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (576306016021/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (47286451/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (439399/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (61473238297/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (43894463079/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (383493825831/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (730949/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (439399/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (588829742623/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (193012382273/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (383493825831/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (872769/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (19457182513/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (473878859527/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (46682189159/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (2881978257/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (80830926133/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,6) true true
      [((-1),[4, 7]), ((1),[3, 4]), ((1),[7]), ((1),[6]), ((-1),[]), ((-1),[3, 6])] (95191629421/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true true
      [((-1),[4, 5]), ((1),[3, 4]), ((1),[5]), ((-1),[])] (99356982967/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (127231/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (42089994713/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (158476438379/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (144704210937/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,5) true true
      [((-1),[4, 5]), ((1),[0, 4])] (446986049419/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (85382770313/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (446986049419/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (411170257377/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,4) 6

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,4,6⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,3,4,5,6⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨8,3,4,5,7⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 3 2 5 7 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 5 0 3 4 6

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 5 0 3 6 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 5 0 4 6 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 2 7 0 5 8 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 2 8 0 1 3 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 5 9 1 3 4 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 5 9 2 4 7 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,2,5,6)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,3,4,6)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,3,6,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,4,6,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,3,4,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,3,5,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,3,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (2,4,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (3,5,7,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (3,5,8,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (4,5,7,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def terms39 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms40 : SignedPoly := [((1),[(0,7,8),(0,1,8)]), ((-1023/1000),[(0,7,8)]), ((1023/1000),[(1,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 7) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms41 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .fan (0,3,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (0,7,8) 6

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (1,2,4) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (1,3,4) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (2,4,8) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (2,5,9) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (2,8,9) 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (4,5,7) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 3 5 0 4 8 9

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 3 7 0 4 8 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 5 8 1 3 4 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 7 9 2 3 4 5

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (0,3,4,9)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (0,3,5,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,3,5,8)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (3,5,6,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (1,3,5) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (3,5,7) 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 4 7 2 3 5 9

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (0,1,3,7)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (1,3,7,8)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 0 4 3 6 8 9

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (0,3,8,9)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (2,5,7,9)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .fan (0,5,7) 6

def clause73 : Clause := [(relation73.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[23, 71, 50],⟨areaIndex (0,2,7),false,(500769/1000000)⟩⟩, .regular ⟨.polynomial 1,[78, 73, 42],⟨areaIndex (0,3,4),true,(281191/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 39, 31],⟨areaIndex (3,8,9),false,(69633/125000)⟩⟩, .regular ⟨.polynomial 3,[85, 75, 84, 80, 23],⟨areaIndex (0,2,6),true,(174551/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[82, 76, 81, 77, 24],⟨areaIndex (0,5,6),true,(180207/1000000)⟩⟩, .regular ⟨.polynomial 5,[64, 61, 63, 62, 17],⟨areaIndex (1,5,7),true,(219051/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[90, 57, 86, 68, 29],⟨areaIndex (1,2,5),true,(216839/1000000)⟩⟩, .regular ⟨.polynomial 7,[91, 50, 86, 68, 28],⟨areaIndex (1,2,8),true,(85033/500000)⟩⟩,
   .regular ⟨.polynomial 8,[89, 53, 87, 58, 12],⟨areaIndex (0,2,7),true,(77199/500000)⟩⟩, .regular ⟨.polynomial 9,[2, 61, 70, 62, 12],⟨areaIndex (1,2,3),true,(35541/250000)⟩⟩,
   .regular ⟨.polynomial 10,[64, 57, 62, 61, 17],⟨areaIndex (2,4,9),true,(4443/40000)⟩⟩, .regular ⟨.polynomial 11,[1, 49, 69, 64, 22],⟨areaIndex (2,3,7),true,(52989/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(52989/500000)⟩, ⟨areaIndex (2,4,9),true,(4443/40000)⟩, ⟨areaIndex (1,2,3),true,(35541/250000)⟩,
   ⟨areaIndex (0,2,7),true,(77199/500000)⟩, ⟨areaIndex (1,2,8),true,(85033/500000)⟩, ⟨areaIndex (1,2,5),true,(216839/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(219051/1000000)⟩, ⟨areaIndex (0,5,6),true,(180207/1000000)⟩, ⟨areaIndex (0,2,6),true,(174551/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(69633/125000)⟩, ⟨areaIndex (0,3,4),true,(281191/1000000)⟩, ⟨areaIndex (0,2,7),false,(500769/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[90, 41, 80, 49, 13],⟨areaIndex (0,5,8),true,(86859/500000)⟩⟩, .regular ⟨.polynomial 13,[72, 42, 68, 50, 14],⟨areaIndex (1,5,8),true,(2238/15625)⟩⟩,
   .regular ⟨.polynomial 14,[67, 43, 61, 51, 15],⟨areaIndex (2,5,8),true,(60889/500000)⟩⟩, .regular ⟨.polynomial 15,[57, 44, 52, 49, 15],⟨areaIndex (3,5,9),true,(290747/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[87, 61, 81, 66, 15],⟨areaIndex (4,7,8),true,(25907/250000)⟩⟩, .regular ⟨.polynomial 17,[92, 46, 80, 54, 32],⟨areaIndex (3,8,9),true,(23/125)⟩⟩,
   .regular ⟨.polynomial 18,[58, 49, 55, 1, 18],⟨areaIndex (3,7,8),true,(5677/50000)⟩⟩, .regular ⟨.polynomial 19,[88, 49, 83, 53, 33],⟨areaIndex (4,7,9),true,(116213/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[51, 10, 65, 79, 5, 78, 30],⟨areaIndex (2,5,7),true,(25091/200000)⟩⟩, .regular ⟨.polynomial 21,[19, 69, 93, 74, 98, 72, 43],⟨areaIndex (3,4,6),true,(40479/200000)⟩⟩,
   .regular ⟨.polynomial 22,[99, 7, 88, 75, 97, 70, 44],⟨areaIndex (3,6,8),true,(26549/200000)⟩⟩, .regular ⟨.polynomial 23,[95, 2, 90, 74, 94, 71, 45],⟨areaIndex (4,6,7),true,(133191/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(133191/1000000)⟩, ⟨areaIndex (3,6,8),true,(26549/200000)⟩, ⟨areaIndex (3,4,6),true,(40479/200000)⟩,
   ⟨areaIndex (2,5,7),true,(25091/200000)⟩, ⟨areaIndex (4,7,9),true,(116213/1000000)⟩, ⟨areaIndex (3,7,8),true,(5677/50000)⟩,
   ⟨areaIndex (3,8,9),true,(23/125)⟩, ⟨areaIndex (4,7,8),true,(25907/250000)⟩, ⟨areaIndex (3,5,9),true,(290747/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(60889/500000)⟩, ⟨areaIndex (1,5,8),true,(2238/15625)⟩, ⟨areaIndex (0,5,8),true,(86859/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[11, 68, 53, 15, 92, 69, 37],⟨areaIndex (2,5,7),true,(125639/1000000)⟩⟩, .regular ⟨.polynomial 25,[108, 70, 83, 104, 101, 17, 31],⟨areaIndex (0,1,7),true,(58799/500000)⟩⟩,
   .regular ⟨.polynomial 26,[86, 56, 82, 10, 84, 60, 34],⟨areaIndex (3,4,7),true,(97187/1000000)⟩⟩, .regular ⟨.polynomial 27,[77, 56, 72, 61, 76, 57, 30],⟨areaIndex (4,7,8),true,(60571/500000)⟩⟩,
   .regular ⟨.polynomial 28,[24, 23, 76],⟨areaIndex (0,2,5),true,(223879/500000)⟩⟩, .regular ⟨.polynomial 29,[106, 101, 7],⟨areaIndex (0,3,4),true,(77679/200000)⟩⟩,
   .regular ⟨.polynomial 30,[107, 96, 7],⟨areaIndex (0,3,8),true,(63749/200000)⟩⟩, .regular ⟨.polynomial 31,[103, 98, 7],⟨areaIndex (0,4,7),true,(319191/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[90, 88, 5],⟨areaIndex (1,3,4),true,(283187/1000000)⟩⟩, .regular ⟨.polynomial 33,[40, 18, 70],⟨areaIndex (2,3,8),false,(342933/500000)⟩⟩,
   .regular ⟨.polynomial 34,[22, 79, 15],⟨areaIndex (2,3,8),true,(156259/500000)⟩⟩, .regular ⟨.polynomial 35,[85, 80, 7],⟨areaIndex (2,4,8),true,(153571/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(153571/500000)⟩, ⟨areaIndex (2,3,8),true,(156259/500000)⟩, ⟨areaIndex (2,3,8),false,(342933/500000)⟩,
   ⟨areaIndex (1,3,4),true,(283187/1000000)⟩, ⟨areaIndex (0,4,7),true,(319191/1000000)⟩, ⟨areaIndex (0,3,8),true,(63749/200000)⟩,
   ⟨areaIndex (0,3,4),true,(77679/200000)⟩, ⟨areaIndex (0,2,5),true,(223879/500000)⟩, ⟨areaIndex (4,7,8),true,(60571/500000)⟩,
   ⟨areaIndex (3,4,7),true,(97187/1000000)⟩, ⟨areaIndex (0,1,7),true,(58799/500000)⟩, ⟨areaIndex (2,5,7),true,(125639/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[73, 17, 67],⟨areaIndex (3,5,7),true,(14977/50000)⟩⟩, .regular ⟨.polynomial 37,[74, 19, 66],⟨areaIndex (3,5,9),true,(37/100)⟩⟩,
   .regular ⟨.polynomial 38,[73, 10, 69],⟨areaIndex (4,5,7),true,(153571/500000)⟩⟩, .support 39 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [113, 66] ⟨areaIndex (1,3,9),true,(121801/1000000)⟩,
   .support 40 ⟨areaIndex (0,7,8), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [105, 65] ⟨areaIndex (1,7,8),true,(468/3125)⟩, .regular ⟨.polynomial 41,[94],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 42,[93],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[70, 101, 119, 17, 13, 10],⟨areaIndex (3,4,7),true,(54179/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[66, 92, 39, 40, 109, 89, 75],⟨areaIndex (6,7,8),true,(115553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,2,3, true⟩,[65, 23, 117, 122, 69, 2],⟨areaIndex (2,3,6),false,(145193/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,4,5, true⟩,[66, 24, 118, 123, 63, 4],⟨areaIndex (4,5,6),false,(573041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[66, 84, 34, 16, 66],⟨areaIndex (0,5,8),false,(467053/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(467053/1000000)⟩, ⟨areaIndex (4,5,6),false,(573041/1000000)⟩, ⟨areaIndex (2,3,6),false,(145193/250000)⟩,
   ⟨areaIndex (6,7,8),true,(115553/1000000)⟩, ⟨areaIndex (3,4,7),true,(54179/500000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (1,7,8),true,(468/3125)⟩, ⟨areaIndex (1,3,9),true,(121801/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(153571/500000)⟩, ⟨areaIndex (3,5,9),true,(37/100)⟩, ⟨areaIndex (3,5,7),true,(14977/50000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,0,9, true⟩,[67, 85, 35, 17, 66, 62],⟨areaIndex (0,8,9),false,(189143/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[66, 84, 36, 119, 125, 5, 12],⟨areaIndex (3,7,8),true,(60761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[66, 30, 114, 18, 134, 112, 111],⟨areaIndex (1,2,7),true,(1761/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[2, 79, 115, 116, 21, 91, 90],⟨areaIndex (3,4,7),true,(12931/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,4,5, true⟩,[64, 0, 108, 110, 61, 10],⟨areaIndex (4,5,7),false,(160117/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[64, 16, 47, 111, 43, 106],⟨areaIndex (2,3,7),true,(27237/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[64, 4, 13, 112, 115, 106, 97],⟨areaIndex (2,7,9),true,(11663/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[62, 92, 40, 20, 109, 60],⟨areaIndex (2,4,8),false,(129487/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[10, 92, 102, 2, 20, 96, 89],⟨areaIndex (4,7,8),true,(12729/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[23, 7, 102, 3, 50, 116, 43],⟨areaIndex (1,5,7),true,(117479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[63, 19, 33, 108, 110, 97, 20],⟨areaIndex (3,7,9),true,(30629/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[64, 94, 44, 23, 16, 17],⟨areaIndex (3,4,8),false,(32913/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(32913/125000)⟩, ⟨areaIndex (3,7,9),true,(30629/250000)⟩, ⟨areaIndex (1,5,7),true,(117479/500000)⟩,
   ⟨areaIndex (4,7,8),true,(12729/100000)⟩, ⟨areaIndex (2,4,8),false,(129487/200000)⟩, ⟨areaIndex (2,7,9),true,(11663/100000)⟩,
   ⟨areaIndex (2,3,7),true,(27237/250000)⟩, ⟨areaIndex (4,5,7),false,(160117/250000)⟩, ⟨areaIndex (3,4,7),true,(12931/100000)⟩,
   ⟨areaIndex (1,2,7),true,(1761/15625)⟩, ⟨areaIndex (3,7,8),true,(60761/500000)⟩, ⟨areaIndex (0,8,9),false,(189143/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[65, 95, 45, 24, 112, 99, 22],⟨areaIndex (3,8,9),true,(2381/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[5, 4, 106, 111, 18, 1],⟨areaIndex (3,4,7),false,(31989/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[63, 91, 1, 99, 80, 76],⟨areaIndex (0,8,9),false,(375153/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[64, 92, 2, 100, 74, 23],⟨areaIndex (1,3,8),false,(360949/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[65, 93, 3, 101, 71, 116],⟨areaIndex (2,3,8),false,(663559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[66, 94, 4, 102, 119, 70, 54],⟨areaIndex (2,4,8),false,(624477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[13, 97, 9, 101, 24, 4],⟨areaIndex (3,4,8),false,(127147/500000)⟩⟩, .regular ⟨.polynomial 43,[26, 98],⟨areaIndex (1,3,5),true,(74961/100000)⟩⟩,
   .regular ⟨.polynomial 44,[144, 132, 9],⟨areaIndex (0,3,9),true,(77129/250000)⟩⟩, .regular ⟨.polynomial 45,[136, 135, 24],⟨areaIndex (0,7,8),true,(301553/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[19, 126, 120],⟨areaIndex (1,2,4),true,(18669/62500)⟩⟩, .regular ⟨.polynomial 47,[129, 127, 19],⟨areaIndex (1,3,4),true,(31531/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(31531/100000)⟩, ⟨areaIndex (1,2,4),true,(18669/62500)⟩, ⟨areaIndex (0,7,8),true,(301553/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(77129/250000)⟩, ⟨areaIndex (1,3,5),true,(74961/100000)⟩, ⟨areaIndex (3,4,8),false,(127147/500000)⟩,
   ⟨areaIndex (2,4,8),false,(624477/1000000)⟩, ⟨areaIndex (2,3,8),false,(663559/1000000)⟩, ⟨areaIndex (1,3,8),false,(360949/500000)⟩,
   ⟨areaIndex (0,8,9),false,(375153/500000)⟩, ⟨areaIndex (3,4,7),false,(31989/125000)⟩, ⟨areaIndex (3,8,9),true,(2381/12500)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[122, 117, 15],⟨areaIndex (2,4,8),true,(31329/100000)⟩⟩, .regular ⟨.polynomial 49,[48, 18, 103],⟨areaIndex (2,5,9),true,(335269/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[119, 19, 102],⟨areaIndex (2,8,9),true,(30263/100000)⟩⟩, .regular ⟨.polynomial 2,[112, 14, 104],⟨areaIndex (3,5,9),true,(2353/6250)⟩⟩,
   .regular ⟨.polynomial 51,[111, 19, 107],⟨areaIndex (4,5,7),true,(31329/100000)⟩⟩, .regular ⟨.polynomial 52,[47, 140, 8, 147, 93],⟨areaIndex (0,3,8),true,(339721/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[162, 129, 49, 7, 101],⟨areaIndex (1,2,5),true,(45439/200000)⟩⟩, .regular ⟨.polynomial 8,[160, 124, 158, 129, 13],⟨areaIndex (0,2,7),true,(166931/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[1, 132, 141, 133, 83],⟨areaIndex (1,2,3),true,(7189/50000)⟩⟩, .regular ⟨.polynomial 10,[135, 7, 133, 132, 88],⟨areaIndex (2,4,9),true,(7439/62500)⟩⟩,
   .regular ⟨.polynomial 14,[135, 111, 8, 119, 83],⟨areaIndex (2,5,8),true,(6441/50000)⟩⟩, .regular ⟨.polynomial 17,[5, 112, 146, 120, 35],⟨areaIndex (3,8,9),true,(41167/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(41167/200000)⟩, ⟨areaIndex (2,5,8),true,(6441/50000)⟩, ⟨areaIndex (2,4,9),true,(7439/62500)⟩,
   ⟨areaIndex (1,2,3),true,(7189/50000)⟩, ⟨areaIndex (0,2,7),true,(166931/1000000)⟩, ⟨areaIndex (1,2,5),true,(45439/200000)⟩,
   ⟨areaIndex (0,3,8),true,(339721/1000000)⟩, ⟨areaIndex (4,5,7),true,(31329/100000)⟩, ⟨areaIndex (3,5,9),true,(2353/6250)⟩,
   ⟨areaIndex (2,8,9),true,(30263/100000)⟩, ⟨areaIndex (2,5,9),true,(335269/1000000)⟩, ⟨areaIndex (2,4,8),true,(31329/100000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 20,[115, 3, 129, 16, 1, 142, 20],⟨areaIndex (2,5,7),true,(16461/125000)⟩⟩, .regular ⟨.polynomial 21,[55, 133, 157, 138, 162, 136, 107],⟨areaIndex (3,4,6),true,(107697/500000)⟩⟩,
   .regular ⟨.polynomial 22,[163, 3, 152, 139, 8, 134, 108],⟨areaIndex (3,6,8),true,(70481/500000)⟩⟩, .regular ⟨.polynomial 23,[159, 2, 154, 138, 55, 135, 109],⟨areaIndex (4,6,7),true,(6941/50000)⟩⟩,
   .regular ⟨.polynomial 24,[75, 33, 117, 8, 156, 133, 25],⟨areaIndex (2,5,7),true,(26743/200000)⟩⟩, .regular ⟨.polynomial 53,[159, 13, 152, 131, 158, 126, 108],⟨areaIndex (4,8,9),true,(47937/250000)⟩⟩,
   .regular ⟨.polynomial 54,[160, 31, 0, 166, 153, 38, 106],⟨areaIndex (3,7,8),true,(27103/200000)⟩⟩, .regular ⟨.polynomial 55,[19, 122, 147, 128, 149, 126, 29],⟨areaIndex (1,5,8),true,(182179/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[146, 122, 134, 37, 143, 33, 99],⟨areaIndex (4,7,9),true,(12041/100000)⟩⟩, .regular ⟨.polynomial 29,[170, 165, 7],⟨areaIndex (0,3,4),true,(200697/500000)⟩⟩,
   .regular ⟨.polynomial 57,[0, 110, 96],⟨areaIndex (0,3,9),false,(723857/1000000)⟩⟩, .regular ⟨.polynomial 58,[114, 17, 132],⟨areaIndex (0,5,8),false,(446077/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(446077/1000000)⟩, ⟨areaIndex (0,3,9),false,(723857/1000000)⟩, ⟨areaIndex (0,3,4),true,(200697/500000)⟩,
   ⟨areaIndex (4,7,9),true,(12041/100000)⟩, ⟨areaIndex (1,5,8),true,(182179/1000000)⟩, ⟨areaIndex (3,7,8),true,(27103/200000)⟩,
   ⟨areaIndex (4,8,9),true,(47937/250000)⟩, ⟨areaIndex (2,5,7),true,(26743/200000)⟩, ⟨areaIndex (4,6,7),true,(6941/50000)⟩,
   ⟨areaIndex (3,6,8),true,(70481/500000)⟩, ⟨areaIndex (3,4,6),true,(107697/500000)⟩, ⟨areaIndex (2,5,7),true,(16461/125000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 31,[168, 163, 8],⟨areaIndex (0,4,7),true,(16241/50000)⟩⟩, .regular ⟨.polynomial 59,[108, 5, 134],⟨areaIndex (1,3,8),false,(70809/100000)⟩⟩,
   .regular ⟨.polynomial 60,[135, 11, 130],⟨areaIndex (3,5,6),true,(163481/500000)⟩⟩, .regular ⟨.polynomial 36,[136, 8, 130],⟨areaIndex (3,5,7),true,(64303/200000)⟩⟩,
   .regular ⟨.polynomial 37,[137, 16, 129],⟨areaIndex (3,5,9),true,(78367/200000)⟩⟩, .support 40 ⟨areaIndex (0,7,8), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [31, 126] ⟨areaIndex (1,7,8),true,(80933/500000)⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[125, 152, 5, 22, 125],⟨areaIndex (0,2,7),false,(454949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[125, 151, 98, 99, 33, 148, 134],⟨areaIndex (6,7,8),true,(118287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[123, 141, 91, 26, 131, 130],⟨areaIndex (0,1,8),false,(5913/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[121, 12, 169, 8, 189, 34, 166],⟨areaIndex (1,2,7),true,(114791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[43, 134, 170, 36, 12, 146, 145],⟨areaIndex (3,4,7),true,(5249/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,0,5, false⟩,[118, 7, 49, 165, 133, 126],⟨areaIndex (0,5,7),false,(660969/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(660969/1000000)⟩, ⟨areaIndex (3,4,7),true,(5249/40000)⟩, ⟨areaIndex (1,2,7),true,(114791/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(5913/12500)⟩, ⟨areaIndex (6,7,8),true,(118287/1000000)⟩, ⟨areaIndex (0,2,7),false,(454949/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(80933/500000)⟩, ⟨areaIndex (3,5,9),true,(78367/200000)⟩, ⟨areaIndex (3,5,7),true,(64303/200000)⟩,
   ⟨areaIndex (3,5,6),true,(163481/500000)⟩, ⟨areaIndex (1,3,8),false,(70809/100000)⟩, ⟨areaIndex (0,4,7),true,(16241/50000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[119, 8, 50, 166, 27, 161],⟨areaIndex (2,3,7),true,(56327/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[11, 18, 7, 167, 170, 161, 34],⟨areaIndex (2,7,9),true,(30133/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[64, 146, 156, 1, 37, 150, 143],⟨areaIndex (4,7,8),true,(5131/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[46, 20, 156, 2, 32, 43, 19],⟨areaIndex (1,5,7),true,(270899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[47, 21, 157, 3, 160, 13, 144],⟨areaIndex (5,6,7),true,(12579/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[118, 36, 24, 163, 165, 152, 12],⟨areaIndex (3,7,9),true,(124843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[48, 3, 159, 164, 71, 47],⟨areaIndex (3,4,7),false,(252729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[49, 4, 160, 165, 120, 115],⟨areaIndex (4,5,7),false,(636801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[117, 145, 32, 153, 21, 130],⟨areaIndex (0,8,9),false,(374709/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[118, 146, 33, 154, 171, 122, 35],⟨areaIndex (2,4,8),false,(311741/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[71, 150, 151, 153, 11, 18, 154],⟨areaIndex (3,7,8),true,(136289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[3, 150, 8, 154, 77, 4],⟨areaIndex (3,4,8),false,(63383/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(63383/250000)⟩, ⟨areaIndex (3,7,8),true,(136289/1000000)⟩, ⟨areaIndex (2,4,8),false,(311741/500000)⟩,
   ⟨areaIndex (0,8,9),false,(374709/500000)⟩, ⟨areaIndex (4,5,7),false,(636801/1000000)⟩, ⟨areaIndex (3,4,7),false,(252729/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(124843/1000000)⟩, ⟨areaIndex (5,6,7),true,(12579/100000)⟩, ⟨areaIndex (1,5,7),true,(270899/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(5131/40000)⟩, ⟨areaIndex (2,7,9),true,(30133/250000)⟩, ⟨areaIndex (2,3,7),true,(56327/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 43,[18, 151],⟨areaIndex (1,3,5),true,(190429/250000)⟩⟩, .regular ⟨.polynomial 44,[197, 185, 7],⟨areaIndex (0,3,9),true,(310843/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[189, 188, 18],⟨areaIndex (0,7,8),true,(304287/1000000)⟩⟩, .regular ⟨.polynomial 46,[17, 179, 173],⟨areaIndex (1,2,4),true,(300791/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[182, 180, 17],⟨areaIndex (1,3,4),true,(12689/40000)⟩⟩, .regular ⟨.polynomial 61,[136, 183, 13],⟨areaIndex (3,5,7),false,(61937/100000)⟩⟩,
   .regular ⟨.polynomial 49,[37, 16, 156],⟨areaIndex (2,5,9),true,(347247/1000000)⟩⟩, .regular ⟨.polynomial 50,[172, 17, 155],⟨areaIndex (2,8,9),true,(76633/250000)⟩⟩,
   .regular ⟨.polynomial 62,[165, 9, 159],⟨areaIndex (3,5,7),true,(322289/1000000)⟩⟩, .regular ⟨.polynomial 51,[164, 18, 160],⟨areaIndex (4,5,7),true,(12571/40000)⟩⟩,
   .regular ⟨.polynomial 52,[36, 193, 8, 200, 146],⟨areaIndex (0,3,8),true,(87561/250000)⟩⟩, .regular ⟨.polynomial 6,[215, 182, 102, 7, 154],⟨areaIndex (1,2,5),true,(114133/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(114133/500000)⟩, ⟨areaIndex (0,3,8),true,(87561/250000)⟩, ⟨areaIndex (4,5,7),true,(12571/40000)⟩,
   ⟨areaIndex (3,5,7),true,(322289/1000000)⟩, ⟨areaIndex (2,8,9),true,(76633/250000)⟩, ⟨areaIndex (2,5,9),true,(347247/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(61937/100000)⟩, ⟨areaIndex (1,3,4),true,(12689/40000)⟩, ⟨areaIndex (1,2,4),true,(300791/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(304287/1000000)⟩, ⟨areaIndex (0,3,9),true,(310843/1000000)⟩, ⟨areaIndex (1,3,5),true,(190429/250000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 8,[213, 177, 211, 182, 14],⟨areaIndex (0,2,7),true,(83599/500000)⟩⟩, .regular ⟨.polynomial 9,[1, 185, 194, 186, 136],⟨areaIndex (1,2,3),true,(143947/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[188, 7, 186, 185, 141],⟨areaIndex (2,4,9),true,(30179/250000)⟩⟩, .regular ⟨.polynomial 63,[211, 172, 4, 6, 154],⟨areaIndex (3,7,8),true,(138289/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[217, 175, 42, 1, 152],⟨areaIndex (2,3,4),true,(64357/500000)⟩⟩, .regular ⟨.polynomial 14,[190, 166, 10, 174, 138],⟨areaIndex (2,5,8),true,(130319/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[214, 194, 41, 196, 23],⟨areaIndex (0,1,7),true,(123/800)⟩⟩, .regular ⟨.polynomial 16,[42, 184, 16, 189, 36],⟨areaIndex (4,7,8),true,(128601/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 169, 203, 177, 137],⟨areaIndex (0,5,8),true,(174333/1000000)⟩⟩, .regular ⟨.polynomial 17,[10, 170, 204, 178, 45],⟨areaIndex (3,8,9),true,(54427/250000)⟩⟩,
   .regular ⟨.polynomial 20,[173, 8, 187, 21, 4, 200, 44],⟨areaIndex (2,5,7),true,(27213/200000)⟩⟩, .regular ⟨.polynomial 21,[49, 191, 215, 196, 220, 194, 165],⟨areaIndex (3,4,6),true,(21697/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(21697/100000)⟩, ⟨areaIndex (2,5,7),true,(27213/200000)⟩, ⟨areaIndex (3,8,9),true,(54427/250000)⟩,
   ⟨areaIndex (0,5,8),true,(174333/1000000)⟩, ⟨areaIndex (4,7,8),true,(128601/1000000)⟩, ⟨areaIndex (0,1,7),true,(123/800)⟩,
   ⟨areaIndex (2,5,8),true,(130319/1000000)⟩, ⟨areaIndex (2,3,4),true,(64357/500000)⟩, ⟨areaIndex (3,7,8),true,(138289/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(30179/250000)⟩, ⟨areaIndex (1,2,3),true,(143947/1000000)⟩, ⟨areaIndex (0,2,7),true,(83599/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 22,[221, 6, 210, 197, 13, 192, 166],⟨areaIndex (3,6,8),true,(142419/1000000)⟩⟩, .regular ⟨.polynomial 23,[217, 2, 212, 196, 48, 193, 167],⟨areaIndex (4,6,7),true,(140033/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[45, 196, 19, 39, 198, 16, 153],⟨areaIndex (4,7,9),true,(123507/1000000)⟩⟩, .regular ⟨.polynomial 55,[22, 178, 203, 184, 205, 182, 32],⟨areaIndex (1,5,8),true,(92589/500000)⟩⟩,
   .regular ⟨.polynomial 67,[9, 224, 206],⟨areaIndex (0,1,3),true,(1359/4000)⟩⟩, .regular ⟨.polynomial 29,[226, 221, 5],⟨areaIndex (0,3,4),true,(40297/100000)⟩⟩,
   .regular ⟨.polynomial 57,[0, 166, 152],⟨areaIndex (0,3,9),false,(722281/1000000)⟩⟩, .regular ⟨.polynomial 58,[170, 20, 188],⟨areaIndex (0,5,8),false,(217777/500000)⟩⟩,
   .regular ⟨.polynomial 31,[224, 219, 6],⟨areaIndex (0,4,7),true,(326033/1000000)⟩⟩, .regular ⟨.polynomial 59,[164, 5, 190],⟨areaIndex (1,3,8),false,(705091/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[212, 52, 18],⟨areaIndex (1,3,8),true,(78631/200000)⟩⟩, .regular ⟨.polynomial 60,[192, 10, 187],⟨areaIndex (3,5,6),true,(328419/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(328419/1000000)⟩, ⟨areaIndex (1,3,8),true,(78631/200000)⟩, ⟨areaIndex (1,3,8),false,(705091/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(326033/1000000)⟩, ⟨areaIndex (0,5,8),false,(217777/500000)⟩, ⟨areaIndex (0,3,9),false,(722281/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(40297/100000)⟩, ⟨areaIndex (0,1,3),true,(1359/4000)⟩, ⟨areaIndex (1,5,8),true,(92589/500000)⟩,
   ⟨areaIndex (4,7,9),true,(123507/1000000)⟩, ⟨areaIndex (4,6,7),true,(140033/1000000)⟩, ⟨areaIndex (3,6,8),true,(142419/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 36,[193, 20, 187],⟨areaIndex (3,5,7),true,(324289/1000000)⟩⟩, .regular ⟨.polynomial 37,[194, 15, 186],⟨areaIndex (3,5,9),true,(100927/250000)⟩⟩,
   .regular ⟨.polynomial 38,[193, 18, 189],⟨areaIndex (4,5,7),true,(314601/1000000)⟩⟩, .support 40 ⟨areaIndex (0,7,8), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [36, 54] ⟨areaIndex (1,7,8),true,(163583/1000000)⟩,
   .regular ⟨.polynomial 42,[23],⟨areaIndex (2,4,5),false,(435643/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[184, 211, 8, 28, 184],⟨areaIndex (0,2,7),false,(56717/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[184, 210, 157, 158, 39, 207, 193],⟨areaIndex (6,7,8),true,(118619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[185, 211, 158, 159, 226, 35, 192],⟨areaIndex (6,8,9),true,(216043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[183, 201, 23, 33, 191, 190],⟨areaIndex (0,1,8),false,(29483/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,7, true⟩,[184, 202, 24, 34, 241, 8],⟨areaIndex (3,7,8),true,(69543/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[182, 19, 230, 13, 250, 42, 227],⟨areaIndex (1,2,7),true,(28753/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,3,9, true⟩,[59, 54, 234, 162, 45, 9, 53],⟨areaIndex (3,6,9),true,(199477/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(199477/1000000)⟩, ⟨areaIndex (1,2,7),true,(28753/250000)⟩, ⟨areaIndex (3,7,8),true,(69543/500000)⟩,
   ⟨areaIndex (0,1,8),false,(29483/62500)⟩, ⟨areaIndex (6,8,9),true,(216043/1000000)⟩, ⟨areaIndex (6,7,8),true,(118619/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(56717/125000)⟩, ⟨areaIndex (2,4,5),false,(435643/500000)⟩, ⟨areaIndex (1,7,8),true,(163583/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(314601/1000000)⟩, ⟨areaIndex (3,5,9),true,(100927/250000)⟩, ⟨areaIndex (3,5,7),true,(324289/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[51, 196, 232, 45, 18, 208, 207],⟨areaIndex (3,4,7),true,(65733/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,0,5, false⟩,[180, 12, 57, 227, 195, 188],⟨areaIndex (0,5,7),false,(659807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[181, 13, 58, 228, 36, 223],⟨areaIndex (2,3,7),true,(22623/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,3, true⟩,[182, 208, 23, 16, 22, 190],⟨areaIndex (0,3,8),false,(299021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[18, 6, 12, 230, 233, 224, 44],⟨areaIndex (2,7,9),true,(30291/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[108, 7, 218, 2, 41, 52, 25],⟨areaIndex (1,5,7),true,(275013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[109, 8, 219, 3, 222, 18, 206],⟨areaIndex (5,6,7),true,(62997/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 16, 32, 225, 227, 214, 17],⟨areaIndex (3,7,9),true,(31541/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[58, 36, 221, 226, 133, 56],⟨areaIndex (3,4,7),false,(252531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[51, 208, 11, 214, 135, 0],⟨areaIndex (3,4,8),false,(10081/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[179, 207, 36, 215, 27, 192],⟨areaIndex (0,8,9),false,(749221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[180, 208, 37, 216, 42, 18, 44],⟨areaIndex (2,4,8),false,(621973/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(621973/1000000)⟩, ⟨areaIndex (0,8,9),false,(749221/1000000)⟩, ⟨areaIndex (3,4,8),false,(10081/40000)⟩,
   ⟨areaIndex (3,4,7),false,(252531/1000000)⟩, ⟨areaIndex (3,7,9),true,(31541/250000)⟩, ⟨areaIndex (5,6,7),true,(62997/500000)⟩,
   ⟨areaIndex (1,5,7),true,(275013/1000000)⟩, ⟨areaIndex (2,7,9),true,(30291/250000)⟩, ⟨areaIndex (0,3,8),false,(299021/500000)⟩,
   ⟨areaIndex (2,3,7),true,(22623/200000)⟩, ⟨areaIndex (0,5,7),false,(659807/1000000)⟩, ⟨areaIndex (3,4,7),true,(65733/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 43,[20, 211],⟨areaIndex (1,3,5),true,(763433/1000000)⟩⟩, .regular ⟨.polynomial 44,[257, 245, 5],⟨areaIndex (0,3,9),true,(78041/250000)⟩⟩,
   .regular ⟨.polynomial 45,[249, 248, 19],⟨areaIndex (0,7,8),true,(304619/1000000)⟩⟩, .regular ⟨.polynomial 46,[16, 239, 233],⟨areaIndex (1,2,4),true,(75253/250000)⟩⟩,
   .regular ⟨.polynomial 47,[242, 240, 15],⟨areaIndex (1,3,4),true,(158733/500000)⟩⟩, .regular ⟨.polynomial 61,[196, 243, 11],⟨areaIndex (3,5,7),false,(76907/125000)⟩⟩,
   .regular ⟨.polynomial 49,[43, 13, 216],⟨areaIndex (2,5,9),true,(350229/1000000)⟩⟩, .regular ⟨.polynomial 50,[232, 14, 215],⟨areaIndex (2,8,9),true,(76791/250000)⟩⟩,
   .regular ⟨.polynomial 52,[38, 251, 6, 258, 204],⟨areaIndex (0,3,8),true,(35163/100000)⟩⟩, .regular ⟨.polynomial 6,[273, 240, 160, 5, 212],⟨areaIndex (1,2,5),true,(228379/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[271, 235, 269, 240, 10],⟨areaIndex (0,2,7),true,(167603/1000000)⟩⟩, .regular ⟨.polynomial 9,[1, 243, 252, 244, 194],⟨areaIndex (1,2,3),true,(28793/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(28793/200000)⟩, ⟨areaIndex (0,2,7),true,(167603/1000000)⟩, ⟨areaIndex (1,2,5),true,(228379/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(35163/100000)⟩, ⟨areaIndex (2,8,9),true,(76791/250000)⟩, ⟨areaIndex (2,5,9),true,(350229/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(76907/125000)⟩, ⟨areaIndex (1,3,4),true,(158733/500000)⟩, ⟨areaIndex (1,2,4),true,(75253/250000)⟩,
   ⟨areaIndex (0,7,8),true,(304619/1000000)⟩, ⟨areaIndex (0,3,9),true,(78041/250000)⟩, ⟨areaIndex (1,3,5),true,(763433/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 10,[55, 5, 244, 243, 199],⟨areaIndex (2,4,9),true,(60857/500000)⟩⟩, .regular ⟨.polynomial 64,[274, 232, 43, 0, 209],⟨areaIndex (2,3,4),true,(32347/250000)⟩⟩,
   .regular ⟨.polynomial 14,[247, 223, 7, 231, 195],⟨areaIndex (2,5,8),true,(130693/1000000)⟩⟩, .regular ⟨.polynomial 65,[271, 251, 42, 253, 18],⟨areaIndex (0,1,7),true,(154317/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[43, 241, 13, 246, 34],⟨areaIndex (4,7,8),true,(129261/1000000)⟩⟩, .regular ⟨.polynomial 69,[8, 228, 14, 234, 45],⟨areaIndex (3,7,8),true,(140123/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 227, 261, 235, 195],⟨areaIndex (0,5,8),true,(43641/250000)⟩⟩, .regular ⟨.polynomial 17,[10, 228, 262, 236, 47],⟨areaIndex (3,8,9),true,(6977/31250)⟩⟩,
   .regular ⟨.polynomial 70,[36, 50, 0, 272, 32, 270, 216],⟨areaIndex (3,6,8),true,(143951/1000000)⟩⟩, .regular ⟨.polynomial 20,[232, 9, 246, 20, 6, 259, 47],⟨areaIndex (2,5,7),true,(136921/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[52, 250, 274, 255, 279, 253, 224],⟨areaIndex (3,4,6),true,(217161/1000000)⟩⟩, .regular ⟨.polynomial 23,[275, 1, 270, 254, 50, 251, 225],⟨areaIndex (4,6,7),true,(35071/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(35071/250000)⟩, ⟨areaIndex (3,4,6),true,(217161/1000000)⟩, ⟨areaIndex (2,5,7),true,(136921/1000000)⟩,
   ⟨areaIndex (3,6,8),true,(143951/1000000)⟩, ⟨areaIndex (3,8,9),true,(6977/31250)⟩, ⟨areaIndex (0,5,8),true,(43641/250000)⟩,
   ⟨areaIndex (3,7,8),true,(140123/1000000)⟩, ⟨areaIndex (4,7,8),true,(129261/1000000)⟩, ⟨areaIndex (0,1,7),true,(154317/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(130693/1000000)⟩, ⟨areaIndex (2,3,4),true,(32347/250000)⟩, ⟨areaIndex (2,4,9),true,(60857/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 66,[46, 254, 17, 35, 256, 45, 211],⟨areaIndex (4,7,9),true,(62647/500000)⟩⟩, .regular ⟨.polynomial 55,[20, 236, 261, 242, 263, 240, 28],⟨areaIndex (1,5,8),true,(46353/250000)⟩⟩,
   .regular ⟨.polynomial 67,[10, 282, 264],⟨areaIndex (0,1,3),true,(340317/1000000)⟩⟩, .regular ⟨.polynomial 29,[284, 279, 4],⟨areaIndex (0,3,4),true,(403161/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[0, 224, 210],⟨areaIndex (0,3,9),false,(72209/100000)⟩⟩, .regular ⟨.polynomial 58,[228, 20, 246],⟨areaIndex (0,5,8),false,(54271/125000)⟩⟩,
   .regular ⟨.polynomial 71,[38, 273, 10],⟨areaIndex (0,3,9),true,(159611/500000)⟩⟩, .regular ⟨.polynomial 31,[283, 278, 7],⟨areaIndex (0,4,7),true,(81571/250000)⟩⟩,
   .regular ⟨.polynomial 59,[223, 6, 249],⟨areaIndex (1,3,8),false,(704857/1000000)⟩⟩, .regular ⟨.polynomial 68,[271, 53, 15],⟨areaIndex (1,3,8),true,(198353/500000)⟩⟩,
   .regular ⟨.polynomial 60,[251, 13, 246],⟨areaIndex (3,5,6),true,(329951/1000000)⟩⟩, .regular ⟨.polynomial 36,[252, 17, 246],⟨areaIndex (3,5,7),true,(326123/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(326123/1000000)⟩, ⟨areaIndex (3,5,6),true,(329951/1000000)⟩, ⟨areaIndex (1,3,8),true,(198353/500000)⟩,
   ⟨areaIndex (1,3,8),false,(704857/1000000)⟩, ⟨areaIndex (0,4,7),true,(81571/250000)⟩, ⟨areaIndex (0,3,9),true,(159611/500000)⟩,
   ⟨areaIndex (0,5,8),false,(54271/125000)⟩, ⟨areaIndex (0,3,9),false,(72209/100000)⟩, ⟨areaIndex (0,3,4),true,(403161/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(340317/1000000)⟩, ⟨areaIndex (1,5,8),true,(46353/250000)⟩, ⟨areaIndex (4,7,9),true,(62647/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 37,[253, 16, 245],⟨areaIndex (3,5,9),true,(25579/62500)⟩⟩, .regular ⟨.polynomial 38,[252, 20, 248],⟨areaIndex (4,5,7),true,(315261/1000000)⟩⟩,
   .support 40 ⟨areaIndex (0,7,8), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [35, 53] ⟨areaIndex (1,7,8),true,(20519/125000)⟩, .regular ⟨.polynomial 42,[25],⟨areaIndex (2,4,5),false,(217653/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[243, 270, 8, 29, 243],⟨areaIndex (0,2,7),false,(90697/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[243, 269, 216, 217, 38, 266, 252],⟨areaIndex (6,7,8),true,(118659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[244, 270, 217, 218, 285, 34, 251],⟨areaIndex (6,8,9),true,(3378/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[242, 260, 24, 34, 250, 249],⟨areaIndex (0,1,8),false,(94311/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,7, true⟩,[243, 261, 25, 35, 300, 8],⟨areaIndex (3,7,8),true,(35083/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[241, 20, 289, 13, 309, 41, 286],⟨areaIndex (1,2,7),true,(23007/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,3,9, true⟩,[56, 51, 293, 221, 15, 9, 50],⟨areaIndex (3,6,9),true,(50733/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[48, 255, 291, 44, 19, 267, 266],⟨areaIndex (3,4,7),true,(131499/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(131499/1000000)⟩, ⟨areaIndex (3,6,9),true,(50733/250000)⟩, ⟨areaIndex (1,2,7),true,(23007/200000)⟩,
   ⟨areaIndex (3,7,8),true,(35083/250000)⟩, ⟨areaIndex (0,1,8),false,(94311/200000)⟩, ⟨areaIndex (6,8,9),true,(3378/15625)⟩,
   ⟨areaIndex (6,7,8),true,(118659/1000000)⟩, ⟨areaIndex (0,2,7),false,(90697/200000)⟩, ⟨areaIndex (2,4,5),false,(217653/250000)⟩,
   ⟨areaIndex (1,7,8),true,(20519/125000)⟩, ⟨areaIndex (4,5,7),true,(315261/1000000)⟩, ⟨areaIndex (3,5,9),true,(25579/62500)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,0,5, false⟩,[239, 12, 54, 286, 254, 247],⟨areaIndex (0,5,7),false,(329519/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[240, 13, 55, 287, 37, 282],⟨areaIndex (2,3,7),true,(113389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,0,3, true⟩,[241, 267, 24, 16, 23, 249],⟨areaIndex (0,3,8),false,(597779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[18, 6, 12, 289, 292, 283, 43],⟨areaIndex (2,7,9),true,(121257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[167, 7, 277, 2, 42, 51, 26],⟨areaIndex (1,5,7),true,(27551/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[168, 8, 278, 3, 281, 18, 265],⟨areaIndex (5,6,7),true,(126209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 16, 32, 284, 286, 273, 17],⟨areaIndex (3,7,9),true,(126783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[55, 38, 280, 285, 192, 57],⟨areaIndex (3,4,7),false,(15761/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[50, 267, 11, 273, 194, 0],⟨areaIndex (3,4,8),false,(251611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[238, 266, 37, 274, 28, 251],⟨areaIndex (0,8,9),false,(749197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[239, 267, 38, 275, 44, 18, 45],⟨areaIndex (2,4,8),false,(310629/500000)⟩⟩, .regular ⟨.polynomial 43,[20, 270],⟨areaIndex (1,3,5),true,(382001/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(382001/500000)⟩, ⟨areaIndex (2,4,8),false,(310629/500000)⟩, ⟨areaIndex (0,8,9),false,(749197/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(251611/1000000)⟩, ⟨areaIndex (3,4,7),false,(15761/62500)⟩, ⟨areaIndex (3,7,9),true,(126783/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(126209/1000000)⟩, ⟨areaIndex (1,5,7),true,(27551/100000)⟩, ⟨areaIndex (2,7,9),true,(121257/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(597779/1000000)⟩, ⟨areaIndex (2,3,7),true,(113389/1000000)⟩, ⟨areaIndex (0,5,7),false,(329519/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 45,[307, 306, 18],⟨areaIndex (0,7,8),true,(304659/1000000)⟩⟩, .regular ⟨.polynomial 46,[15, 297, 291],⟨areaIndex (1,2,4),true,(60207/200000)⟩⟩,
   .regular ⟨.polynomial 47,[300, 298, 14],⟨areaIndex (1,3,4),true,(317499/1000000)⟩⟩, .regular ⟨.polynomial 61,[254, 301, 10],⟨areaIndex (3,5,7),false,(614759/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[42, 12, 274],⟨areaIndex (2,5,9),true,(175589/500000)⟩⟩, .regular ⟨.polynomial 50,[290, 13, 273],⟨areaIndex (2,8,9),true,(307257/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[38, 309, 35, 316, 262],⟨areaIndex (0,3,8),true,(22033/62500)⟩⟩, .regular ⟨.polynomial 6,[331, 298, 218, 5, 270],⟨areaIndex (1,2,5),true,(228391/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[329, 293, 327, 298, 9],⟨areaIndex (0,2,7),true,(41949/250000)⟩⟩, .regular ⟨.polynomial 9,[1, 301, 310, 302, 252],⟨areaIndex (1,2,3),true,(143967/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[56, 5, 302, 301, 257],⟨areaIndex (2,4,9),true,(1908/15625)⟩⟩, .regular ⟨.polynomial 64,[332, 290, 43, 0, 267],⟨areaIndex (2,3,4),true,(64799/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(64799/500000)⟩, ⟨areaIndex (2,4,9),true,(1908/15625)⟩, ⟨areaIndex (1,2,3),true,(143967/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(41949/250000)⟩, ⟨areaIndex (1,2,5),true,(228391/1000000)⟩, ⟨areaIndex (0,3,8),true,(22033/62500)⟩,
   ⟨areaIndex (2,8,9),true,(307257/1000000)⟩, ⟨areaIndex (2,5,9),true,(175589/500000)⟩, ⟨areaIndex (3,5,7),false,(614759/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(317499/1000000)⟩, ⟨areaIndex (1,2,4),true,(60207/200000)⟩, ⟨areaIndex (0,7,8),true,(304659/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 14,[305, 281, 7, 289, 253],⟨areaIndex (2,5,8),true,(130811/1000000)⟩⟩, .regular ⟨.polynomial 65,[329, 309, 41, 311, 17],⟨areaIndex (0,1,7),true,(154627/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[42, 299, 13, 304, 33],⟨areaIndex (4,7,8),true,(8087/62500)⟩⟩, .regular ⟨.polynomial 69,[8, 286, 14, 292, 45],⟨areaIndex (3,7,8),true,(140771/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 285, 319, 293, 253],⟨areaIndex (0,5,8),true,(87357/500000)⟩⟩, .regular ⟨.polynomial 17,[10, 286, 320, 294, 47],⟨areaIndex (3,8,9),true,(224169/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[35, 50, 0, 330, 31, 328, 274],⟨areaIndex (3,6,8),true,(144529/1000000)⟩⟩, .regular ⟨.polynomial 20,[290, 9, 304, 19, 6, 317, 46],⟨areaIndex (2,5,7),true,(68529/500000)⟩⟩,
   .regular ⟨.polynomial 21,[52, 308, 332, 313, 337, 311, 282],⟨areaIndex (3,4,6),true,(6787/31250)⟩⟩, .regular ⟨.polynomial 23,[333, 1, 328, 312, 49, 309, 283],⟨areaIndex (4,6,7),true,(140331/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[45, 312, 17, 34, 314, 44, 269],⟨areaIndex (4,7,9),true,(15761/125000)⟩⟩, .regular ⟨.polynomial 55,[20, 294, 319, 300, 321, 298, 27],⟨areaIndex (1,5,8),true,(37137/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(37137/200000)⟩, ⟨areaIndex (4,7,9),true,(15761/125000)⟩, ⟨areaIndex (4,6,7),true,(140331/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(6787/31250)⟩, ⟨areaIndex (2,5,7),true,(68529/500000)⟩, ⟨areaIndex (3,6,8),true,(144529/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(224169/1000000)⟩, ⟨areaIndex (0,5,8),true,(87357/500000)⟩, ⟨areaIndex (3,7,8),true,(140771/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(8087/62500)⟩, ⟨areaIndex (0,1,7),true,(154627/1000000)⟩, ⟨areaIndex (2,5,8),true,(130811/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 67,[10, 340, 322],⟨areaIndex (0,1,3),true,(340627/1000000)⟩⟩, .regular ⟨.polynomial 29,[342, 337, 4],⟨areaIndex (0,3,4),true,(25199/62500)⟩⟩,
   .regular ⟨.polynomial 58,[285, 19, 303],⟨areaIndex (0,5,8),false,(43327/100000)⟩⟩, .regular ⟨.polynomial 71,[36, 330, 9],⟨areaIndex (0,3,9),true,(32039/100000)⟩⟩,
   .regular ⟨.polynomial 31,[340, 335, 6],⟨areaIndex (0,4,7),true,(326331/1000000)⟩⟩, .regular ⟨.polynomial 59,[280, 5, 306],⟨areaIndex (1,3,8),false,(88073/125000)⟩⟩,
   .regular ⟨.polynomial 68,[328, 51, 14],⟨areaIndex (1,3,8),true,(397923/1000000)⟩⟩, .regular ⟨.polynomial 60,[308, 12, 303],⟨areaIndex (3,5,6),true,(330529/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[309, 16, 303],⟨areaIndex (3,5,7),true,(326771/1000000)⟩⟩, .regular ⟨.polynomial 37,[310, 15, 302],⟨areaIndex (3,5,9),true,(410169/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[309, 19, 305],⟨areaIndex (4,5,7),true,(4928/15625)⟩⟩, .support 40 ⟨areaIndex (0,7,8), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [34, 51] ⟨areaIndex (1,7,8),true,(6569/40000)⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(6569/40000)⟩, ⟨areaIndex (4,5,7),true,(4928/15625)⟩, ⟨areaIndex (3,5,9),true,(410169/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(326771/1000000)⟩, ⟨areaIndex (3,5,6),true,(330529/1000000)⟩, ⟨areaIndex (1,3,8),true,(397923/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(88073/125000)⟩, ⟨areaIndex (0,4,7),true,(326331/1000000)⟩, ⟨areaIndex (0,3,9),true,(32039/100000)⟩,
   ⟨areaIndex (0,5,8),false,(43327/100000)⟩, ⟨areaIndex (0,3,4),true,(25199/62500)⟩, ⟨areaIndex (0,1,3),true,(340627/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 42,[24],⟨areaIndex (2,4,5),false,(435201/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[300, 327, 8, 28, 300],⟨areaIndex (0,2,7),false,(226719/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[300, 326, 273, 274, 37, 323, 309],⟨areaIndex (6,7,8),true,(14833/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[301, 327, 274, 275, 342, 33, 308],⟨areaIndex (6,8,9),true,(216213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[299, 317, 23, 33, 307, 306],⟨areaIndex (0,1,8),false,(471443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,7, true⟩,[300, 318, 24, 34, 357, 8],⟨areaIndex (3,7,8),true,(5637/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[298, 19, 346, 13, 366, 40, 343],⟨areaIndex (1,2,7),true,(57519/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,3,9, true⟩,[54, 49, 350, 278, 15, 9, 48],⟨areaIndex (3,6,9),true,(203849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[46, 312, 348, 43, 18, 324, 323],⟨areaIndex (3,4,7),true,(8219/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,0,5, false⟩,[296, 12, 52, 343, 311, 304],⟨areaIndex (0,5,7),false,(658767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[297, 13, 53, 344, 36, 339],⟨areaIndex (2,3,7),true,(22697/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,3, true⟩,[298, 324, 23, 16, 22, 306],⟨areaIndex (0,3,8),false,(298753/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(298753/500000)⟩, ⟨areaIndex (2,3,7),true,(22697/200000)⟩, ⟨areaIndex (0,5,7),false,(658767/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(8219/62500)⟩, ⟨areaIndex (3,6,9),true,(203849/1000000)⟩, ⟨areaIndex (1,2,7),true,(57519/500000)⟩,
   ⟨areaIndex (3,7,8),true,(5637/40000)⟩, ⟨areaIndex (0,1,8),false,(471443/1000000)⟩, ⟨areaIndex (6,8,9),true,(216213/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(14833/125000)⟩, ⟨areaIndex (0,2,7),false,(226719/500000)⟩, ⟨areaIndex (2,4,5),false,(435201/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[18, 6, 12, 346, 349, 340, 42],⟨areaIndex (2,7,9),true,(379/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[224, 7, 334, 2, 41, 49, 25],⟨areaIndex (1,5,7),true,(275807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[225, 8, 335, 3, 338, 18, 322],⟨areaIndex (5,6,7),true,(12629/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 16, 31, 341, 343, 330, 17],⟨areaIndex (3,7,9),true,(15861/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[53, 37, 337, 342, 249, 55],⟨areaIndex (3,4,7),false,(63013/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[49, 324, 11, 330, 251, 0],⟨areaIndex (3,4,8),false,(62887/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[295, 323, 36, 331, 42, 17, 43],⟨areaIndex (2,4,8),false,(19407/31250)⟩⟩, .regular ⟨.polynomial 43,[19, 326],⟨areaIndex (1,3,5),true,(30563/40000)⟩⟩,
   .regular ⟨.polynomial 45,[363, 362, 17],⟨areaIndex (0,7,8),true,(38083/125000)⟩⟩, .regular ⟨.polynomial 46,[14, 353, 347],⟨areaIndex (1,2,4),true,(150519/500000)⟩⟩,
   .regular ⟨.polynomial 47,[356, 354, 13],⟨areaIndex (1,3,4),true,(4961/15625)⟩⟩, .regular ⟨.polynomial 61,[310, 357, 9],⟨areaIndex (3,5,7),false,(307231/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(307231/500000)⟩, ⟨areaIndex (1,3,4),true,(4961/15625)⟩, ⟨areaIndex (1,2,4),true,(150519/500000)⟩,
   ⟨areaIndex (0,7,8),true,(38083/125000)⟩, ⟨areaIndex (1,3,5),true,(30563/40000)⟩, ⟨areaIndex (2,4,8),false,(19407/31250)⟩,
   ⟨areaIndex (3,4,8),false,(62887/250000)⟩, ⟨areaIndex (3,4,7),false,(63013/250000)⟩, ⟨areaIndex (3,7,9),true,(15861/125000)⟩,
   ⟨areaIndex (5,6,7),true,(12629/100000)⟩, ⟨areaIndex (1,5,7),true,(275807/1000000)⟩, ⟨areaIndex (2,7,9),true,(379/3125)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 49,[40, 11, 330],⟨areaIndex (2,5,9),true,(175669/500000)⟩⟩, .regular ⟨.polynomial 50,[346, 12, 329],⟨areaIndex (2,8,9),true,(3841/12500)⟩⟩,
   .regular ⟨.polynomial 52,[36, 365, 34, 372, 318],⟨areaIndex (0,3,8),true,(35267/100000)⟩⟩, .regular ⟨.polynomial 6,[387, 354, 274, 5, 326],⟨areaIndex (1,2,5),true,(28549/125000)⟩⟩,
   .regular ⟨.polynomial 8,[385, 349, 383, 354, 9],⟨areaIndex (0,2,7),true,(167859/1000000)⟩⟩, .regular ⟨.polynomial 10,[53, 4, 357, 356, 312],⟨areaIndex (2,4,9),true,(122217/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[387, 345, 40, 0, 322],⟨areaIndex (2,3,4),true,(129649/1000000)⟩⟩, .regular ⟨.polynomial 14,[360, 336, 6, 344, 308],⟨areaIndex (2,5,8),true,(130831/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[384, 364, 39, 366, 15],⟨areaIndex (0,1,7),true,(154721/1000000)⟩⟩, .regular ⟨.polynomial 16,[40, 354, 12, 359, 31],⟨areaIndex (4,7,8),true,(16177/125000)⟩⟩,
   .regular ⟨.polynomial 69,[7, 341, 13, 347, 43],⟨areaIndex (3,7,8),true,(70547/500000)⟩⟩, .regular ⟨.polynomial 17,[8, 340, 374, 348, 308],⟨areaIndex (0,5,8),true,(87369/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(87369/500000)⟩, ⟨areaIndex (3,7,8),true,(70547/500000)⟩, ⟨areaIndex (4,7,8),true,(16177/125000)⟩,
   ⟨areaIndex (0,1,7),true,(154721/1000000)⟩, ⟨areaIndex (2,5,8),true,(130831/1000000)⟩, ⟨areaIndex (2,3,4),true,(129649/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(122217/1000000)⟩, ⟨areaIndex (0,2,7),true,(167859/1000000)⟩, ⟨areaIndex (1,2,5),true,(28549/125000)⟩,
   ⟨areaIndex (0,3,8),true,(35267/100000)⟩, ⟨areaIndex (2,8,9),true,(3841/12500)⟩, ⟨areaIndex (2,5,9),true,(175669/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 17,[9, 341, 375, 349, 45],⟨areaIndex (3,8,9),true,(28083/125000)⟩⟩, .regular ⟨.polynomial 70,[33, 47, 0, 385, 29, 383, 329],⟨areaIndex (3,6,8),true,(72347/500000)⟩⟩,
   .regular ⟨.polynomial 20,[345, 64, 359, 18, 6, 372, 44],⟨areaIndex (2,5,7),true,(137123/1000000)⟩⟩, .regular ⟨.polynomial 21,[49, 363, 387, 368, 392, 366, 337],⟨areaIndex (3,4,6),true,(217187/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[388, 1, 383, 367, 47, 364, 338],⟨areaIndex (4,6,7),true,(28069/200000)⟩⟩, .regular ⟨.polynomial 55,[18, 348, 373, 354, 375, 352, 24],⟨areaIndex (1,5,8),true,(92889/500000)⟩⟩,
   .regular ⟨.polynomial 67,[9, 394, 376],⟨areaIndex (0,1,3),true,(340721/1000000)⟩⟩, .regular ⟨.polynomial 29,[396, 391, 3],⟨areaIndex (0,3,4),true,(403187/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[339, 17, 357],⟨areaIndex (0,5,8),false,(54141/125000)⟩⟩, .regular ⟨.polynomial 71,[33, 384, 8],⟨areaIndex (0,3,9),true,(160579/500000)⟩⟩,
   .regular ⟨.polynomial 31,[394, 389, 5],⟨areaIndex (0,4,7),true,(65269/200000)⟩⟩, .regular ⟨.polynomial 59,[334, 5, 360],⟨areaIndex (1,3,8),false,(704491/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(704491/1000000)⟩, ⟨areaIndex (0,4,7),true,(65269/200000)⟩, ⟨areaIndex (0,3,9),true,(160579/500000)⟩,
   ⟨areaIndex (0,5,8),false,(54141/125000)⟩, ⟨areaIndex (0,3,4),true,(403187/1000000)⟩, ⟨areaIndex (0,1,3),true,(340721/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(92889/500000)⟩, ⟨areaIndex (4,6,7),true,(28069/200000)⟩, ⟨areaIndex (3,4,6),true,(217187/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(137123/1000000)⟩, ⟨areaIndex (3,6,8),true,(72347/500000)⟩, ⟨areaIndex (3,8,9),true,(28083/125000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 68,[382, 48, 13],⟨areaIndex (1,3,8),true,(398319/1000000)⟩⟩, .regular ⟨.polynomial 72,[10, 36, 355],⟨areaIndex (2,5,9),true,(351403/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[363, 12, 358],⟨areaIndex (3,5,6),true,(165347/500000)⟩⟩, .regular ⟨.polynomial 36,[364, 16, 358],⟨areaIndex (3,5,7),true,(163547/500000)⟩⟩,
   .regular ⟨.polynomial 37,[365, 15, 357],⟨areaIndex (3,5,9),true,(51333/125000)⟩⟩, .regular ⟨.polynomial 38,[364, 19, 360],⟨areaIndex (4,5,7),true,(39427/125000)⟩⟩,
   .support 40 ⟨areaIndex (0,7,8), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [33, 49] ⟨areaIndex (1,7,8),true,(164261/1000000)⟩, .regular ⟨.polynomial 42,[24],⟨areaIndex (2,4,5),false,(870351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[355, 382, 9, 27, 355],⟨areaIndex (0,2,7),false,(28339/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[355, 381, 328, 329, 36, 378, 364],⟨areaIndex (6,7,8),true,(23733/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[356, 382, 329, 330, 397, 32, 363],⟨areaIndex (6,8,9),true,(216219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[354, 372, 23, 32, 362, 361],⟨areaIndex (0,1,8),false,(18857/40000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(18857/40000)⟩, ⟨areaIndex (6,8,9),true,(216219/1000000)⟩, ⟨areaIndex (6,7,8),true,(23733/200000)⟩,
   ⟨areaIndex (0,2,7),false,(28339/62500)⟩, ⟨areaIndex (2,4,5),false,(870351/1000000)⟩, ⟨areaIndex (1,7,8),true,(164261/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(39427/125000)⟩, ⟨areaIndex (3,5,9),true,(51333/125000)⟩, ⟨areaIndex (3,5,7),true,(163547/500000)⟩,
   ⟨areaIndex (3,5,6),true,(165347/500000)⟩, ⟨areaIndex (2,5,9),true,(351403/1000000)⟩, ⟨areaIndex (1,3,8),true,(398319/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,3,7, true⟩,[355, 373, 24, 33, 412, 8],⟨areaIndex (3,7,8),true,(141107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,3,9, true⟩,[51, 46, 404, 332, 15, 8, 45],⟨areaIndex (3,6,9),true,(6381/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,0,5, false⟩,[349, 10, 48, 396, 364, 357],⟨areaIndex (0,5,7),false,(82329/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[350, 11, 49, 397, 89, 392],⟨areaIndex (2,3,7),true,(28383/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,0,3, true⟩,[351, 377, 22, 15, 21, 359],⟨areaIndex (0,3,8),false,(298707/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[17, 4, 10, 399, 402, 393, 39],⟨areaIndex (2,7,9),true,(121287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[277, 5, 387, 2, 38, 46, 24],⟨areaIndex (1,5,7),true,(27589/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[278, 6, 388, 3, 391, 16, 375],⟨areaIndex (5,6,7),true,(126313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[12, 14, 29, 394, 396, 383, 15],⟨areaIndex (3,7,9),true,(126943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[50, 35, 390, 395, 302, 51],⟨areaIndex (3,4,7),false,(126011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[46, 377, 9, 383, 304, 0],⟨areaIndex (3,4,8),false,(251517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[348, 376, 34, 384, 40, 15, 41],⟨areaIndex (2,4,8),false,(620967/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(620967/1000000)⟩, ⟨areaIndex (3,4,8),false,(251517/1000000)⟩, ⟨areaIndex (3,4,7),false,(126011/500000)⟩,
   ⟨areaIndex (3,7,9),true,(126943/1000000)⟩, ⟨areaIndex (5,6,7),true,(126313/1000000)⟩, ⟨areaIndex (1,5,7),true,(27589/100000)⟩,
   ⟨areaIndex (2,7,9),true,(121287/1000000)⟩, ⟨areaIndex (0,3,8),false,(298707/500000)⟩, ⟨areaIndex (2,3,7),true,(28383/250000)⟩,
   ⟨areaIndex (0,5,7),false,(82329/125000)⟩, ⟨areaIndex (3,6,9),true,(6381/31250)⟩, ⟨areaIndex (3,7,8),true,(141107/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[349, 377, 35, 385, 401, 22],⟨areaIndex (2,5,8),true,(3271/25000)⟩⟩, .regular ⟨.polynomial 43,[18, 380],⟨areaIndex (1,3,5),true,(764111/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[417, 416, 16],⟨areaIndex (0,7,8),true,(60933/200000)⟩⟩, .regular ⟨.polynomial 61,[362, 409, 8],⟨areaIndex (3,5,7),false,(614379/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[37, 10, 382],⟨areaIndex (2,5,9),true,(35141/100000)⟩⟩, .regular ⟨.polynomial 50,[398, 11, 381],⟨areaIndex (2,8,9),true,(307287/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[34, 417, 32, 424, 370],⟨areaIndex (0,3,8),true,(176377/500000)⟩⟩, .regular ⟨.polynomial 8,[436, 400, 434, 405, 7],⟨areaIndex (0,2,7),true,(1343/8000)⟩⟩,
   .regular ⟨.polynomial 10,[49, 3, 408, 407, 363],⟨areaIndex (2,4,9),true,(15281/125000)⟩⟩, .regular ⟨.polynomial 64,[438, 396, 37, 0, 373],⟨areaIndex (2,3,4),true,(2026/15625)⟩⟩,
   .regular ⟨.polynomial 65,[434, 414, 35, 416, 12],⟨areaIndex (0,1,7),true,(19343/125000)⟩⟩, .regular ⟨.polynomial 16,[36, 404, 8, 409, 26],⟨areaIndex (4,7,8),true,(129423/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(129423/1000000)⟩, ⟨areaIndex (0,1,7),true,(19343/125000)⟩, ⟨areaIndex (2,3,4),true,(2026/15625)⟩,
   ⟨areaIndex (2,4,9),true,(15281/125000)⟩, ⟨areaIndex (0,2,7),true,(1343/8000)⟩, ⟨areaIndex (0,3,8),true,(176377/500000)⟩,
   ⟨areaIndex (2,8,9),true,(307287/1000000)⟩, ⟨areaIndex (2,5,9),true,(35141/100000)⟩, ⟨areaIndex (3,5,7),false,(614379/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(60933/200000)⟩, ⟨areaIndex (1,3,5),true,(764111/1000000)⟩, ⟨areaIndex (2,5,8),true,(3271/25000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 69,[5, 391, 9, 397, 39],⟨areaIndex (3,7,8),true,(141159/1000000)⟩⟩, .regular ⟨.polynomial 17,[6, 390, 424, 398, 358],⟨areaIndex (0,5,8),true,(5461/31250)⟩⟩,
   .regular ⟨.polynomial 17,[7, 391, 425, 399, 41],⟨areaIndex (3,8,9),true,(56189/250000)⟩⟩, .regular ⟨.polynomial 70,[28, 43, 0, 435, 25, 433, 379],⟨areaIndex (3,6,8),true,(144743/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[395, 114, 409, 14, 15, 422, 40],⟨areaIndex (2,5,7),true,(137147/1000000)⟩⟩, .regular ⟨.polynomial 23,[437, 0, 432, 416, 42, 413, 387],⟨areaIndex (4,6,7),true,(2807/20000)⟩⟩,
   .regular ⟨.polynomial 55,[67, 397, 422, 403, 424, 401, 20],⟨areaIndex (1,5,8),true,(929/5000)⟩⟩, .regular ⟨.polynomial 67,[8, 443, 425],⟨areaIndex (0,1,3),true,(42593/125000)⟩⟩,
   .regular ⟨.polynomial 58,[387, 13, 405],⟨areaIndex (0,5,8),false,(108261/250000)⟩⟩, .regular ⟨.polynomial 71,[28, 432, 6],⟨areaIndex (0,3,9),true,(160671/500000)⟩⟩,
   .regular ⟨.polynomial 31,[442, 437, 4],⟨areaIndex (0,4,7),true,(6527/20000)⟩⟩, .regular ⟨.polynomial 59,[382, 4, 408],⟨areaIndex (1,3,8),false,(704469/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(704469/1000000)⟩, ⟨areaIndex (0,4,7),true,(6527/20000)⟩, ⟨areaIndex (0,3,9),true,(160671/500000)⟩,
   ⟨areaIndex (0,5,8),false,(108261/250000)⟩, ⟨areaIndex (0,1,3),true,(42593/125000)⟩, ⟨areaIndex (1,5,8),true,(929/5000)⟩,
   ⟨areaIndex (4,6,7),true,(2807/20000)⟩, ⟨areaIndex (2,5,7),true,(137147/1000000)⟩, ⟨areaIndex (3,6,8),true,(144743/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(56189/250000)⟩, ⟨areaIndex (0,5,8),true,(5461/31250)⟩, ⟨areaIndex (3,7,8),true,(141159/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 68,[430, 41, 11],⟨areaIndex (1,3,8),true,(19921/50000)⟩⟩, .regular ⟨.polynomial 60,[410, 9, 405],⟨areaIndex (3,5,6),true,(330743/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[411, 13, 405],⟨areaIndex (3,5,7),true,(327159/1000000)⟩⟩, .regular ⟨.polynomial 37,[412, 12, 404],⟨areaIndex (3,5,9),true,(102689/250000)⟩⟩,
   .regular ⟨.polynomial 38,[411, 16, 407],⟨areaIndex (4,5,7),true,(315423/1000000)⟩⟩, .support 40 ⟨areaIndex (0,7,8), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [26, 41] ⟨areaIndex (1,7,8),true,(164267/1000000)⟩,
   .regular ⟨.polynomial 42,[20],⟨areaIndex (2,4,5),false,(13599/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[402, 429, 8, 23, 402],⟨areaIndex (0,2,7),false,(453419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[402, 428, 375, 376, 443, 26, 409],⟨areaIndex (6,8,9),true,(216221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,7, true⟩,[400, 418, 19, 26, 457, 6],⟨areaIndex (3,7,8),true,(28233/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,3,9, true⟩,[43, 38, 449, 377, 12, 6, 37],⟨areaIndex (3,6,9),true,(204299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,0,5, false⟩,[394, 8, 40, 441, 409, 402],⟨areaIndex (0,5,7),false,(164651/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(164651/250000)⟩, ⟨areaIndex (3,6,9),true,(204299/1000000)⟩, ⟨areaIndex (3,7,8),true,(28233/200000)⟩,
   ⟨areaIndex (6,8,9),true,(216221/1000000)⟩, ⟨areaIndex (0,2,7),false,(453419/1000000)⟩, ⟨areaIndex (2,4,5),false,(13599/15625)⟩,
   ⟨areaIndex (1,7,8),true,(164267/1000000)⟩, ⟨areaIndex (4,5,7),true,(315423/1000000)⟩, ⟨areaIndex (3,5,9),true,(102689/250000)⟩,
   ⟨areaIndex (3,5,7),true,(327159/1000000)⟩, ⟨areaIndex (3,5,6),true,(330743/1000000)⟩, ⟨areaIndex (1,3,8),true,(19921/50000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[395, 9, 41, 442, 134, 437],⟨areaIndex (2,3,7),true,(113541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,3, true⟩,[396, 422, 18, 12, 17, 404],⟨areaIndex (0,3,8),false,(37337/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[14, 4, 8, 444, 447, 438, 32],⟨areaIndex (2,7,9),true,(15161/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[322, 5, 432, 2, 83, 37, 20],⟨areaIndex (1,5,7),true,(275913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[323, 6, 433, 3, 436, 14, 420],⟨areaIndex (5,6,7),true,(1579/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 12, 24, 439, 441, 428, 13],⟨areaIndex (3,7,9),true,(126953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[42, 30, 435, 440, 347, 43],⟨areaIndex (3,4,7),false,(63003/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[39, 422, 9, 428, 349, 0],⟨areaIndex (3,4,8),false,(62877/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[393, 421, 29, 429, 34, 13, 35],⟨areaIndex (2,4,8),false,(12419/20000)⟩⟩, .regular ⟨.polynomial 43,[15, 424],⟨areaIndex (1,3,5),true,(764117/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[29, 7, 424],⟨areaIndex (2,5,9),true,(70287/200000)⟩⟩, .regular ⟨.polynomial 52,[75, 458, 25, 465, 411],⟨areaIndex (0,3,8),true,(176387/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(176387/500000)⟩, ⟨areaIndex (2,5,9),true,(70287/200000)⟩, ⟨areaIndex (1,3,5),true,(764117/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(12419/20000)⟩, ⟨areaIndex (3,4,8),false,(62877/250000)⟩, ⟨areaIndex (3,4,7),false,(63003/250000)⟩,
   ⟨areaIndex (3,7,9),true,(126953/1000000)⟩, ⟨areaIndex (5,6,7),true,(1579/12500)⟩, ⟨areaIndex (1,5,7),true,(275913/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(15161/125000)⟩, ⟨areaIndex (0,3,8),false,(37337/62500)⟩, ⟨areaIndex (2,3,7),true,(113541/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 10,[38, 1, 448, 447, 403],⟨areaIndex (2,4,9),true,(122257/1000000)⟩⟩, .regular ⟨.polynomial 64,[478, 436, 77, 0, 413],⟨areaIndex (2,3,4),true,(32417/250000)⟩⟩,
   .regular ⟨.polynomial 14,[451, 427, 3, 435, 399],⟨areaIndex (2,5,8),true,(32711/250000)⟩⟩, .regular ⟨.polynomial 65,[475, 455, 28, 457, 8],⟨areaIndex (0,1,7),true,(2418/15625)⟩⟩,
   .regular ⟨.polynomial 16,[29, 445, 49, 450, 20],⟨areaIndex (4,7,8),true,(64713/500000)⟩⟩, .regular ⟨.polynomial 69,[5, 432, 50, 438, 32],⟨areaIndex (3,7,8),true,(14119/100000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 431, 465, 439, 33],⟨areaIndex (3,8,9),true,(224803/1000000)⟩⟩, .regular ⟨.polynomial 70,[22, 83, 0, 475, 20, 473, 419],⟨areaIndex (3,6,8),true,(3619/25000)⟩⟩,
   .regular ⟨.polynomial 20,[435, 154, 449, 10, 5, 462, 32],⟨areaIndex (2,5,7),true,(137153/1000000)⟩⟩, .regular ⟨.polynomial 23,[477, 0, 472, 456, 34, 453, 427],⟨areaIndex (4,6,7),true,(140351/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[107, 437, 462, 443, 464, 441, 15],⟨areaIndex (1,5,8),true,(11613/62500)⟩⟩, .regular ⟨.polynomial 67,[7, 483, 465],⟨areaIndex (0,1,3),true,(21297/62500)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(21297/62500)⟩, ⟨areaIndex (1,5,8),true,(11613/62500)⟩, ⟨areaIndex (4,6,7),true,(140351/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(137153/1000000)⟩, ⟨areaIndex (3,6,8),true,(3619/25000)⟩, ⟨areaIndex (3,8,9),true,(224803/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(14119/100000)⟩, ⟨areaIndex (4,7,8),true,(64713/500000)⟩, ⟨areaIndex (0,1,7),true,(2418/15625)⟩,
   ⟨areaIndex (2,5,8),true,(32711/250000)⟩, ⟨areaIndex (2,3,4),true,(32417/250000)⟩, ⟨areaIndex (2,4,9),true,(122257/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 58,[427, 12, 445],⟨areaIndex (0,5,8),false,(6766/15625)⟩⟩, .regular ⟨.polynomial 71,[23, 472, 6],⟨areaIndex (0,3,9),true,(321411/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[482, 477, 4],⟨areaIndex (0,4,7),true,(326351/1000000)⟩⟩, .regular ⟨.polynomial 68,[469, 33, 9],⟨areaIndex (1,3,8),true,(398457/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[449, 8, 444],⟨areaIndex (3,5,6),true,(8269/25000)⟩⟩, .regular ⟨.polynomial 36,[450, 11, 444],⟨areaIndex (3,5,7),true,(32719/100000)⟩⟩,
   .regular ⟨.polynomial 37,[451, 11, 443],⟨areaIndex (3,5,9),true,(410803/1000000)⟩⟩, .regular ⟨.polynomial 38,[450, 14, 446],⟨areaIndex (4,5,7),true,(157713/500000)⟩⟩,
   .regular ⟨.polynomial 42,[18],⟨areaIndex (2,4,5),false,(217583/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,3,9, true⟩,[33, 28, 484, 412, 7, 2, 27],⟨areaIndex (3,6,9),true,(204331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,0,5, false⟩,[429, 4, 30, 476, 444, 437],⟨areaIndex (0,5,7),false,(658591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[430, 5, 31, 477, 169, 472],⟨areaIndex (2,3,7),true,(56773/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(56773/500000)⟩, ⟨areaIndex (0,5,7),false,(658591/1000000)⟩, ⟨areaIndex (3,6,9),true,(204331/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(217583/250000)⟩, ⟨areaIndex (4,5,7),true,(157713/500000)⟩, ⟨areaIndex (3,5,9),true,(410803/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(32719/100000)⟩, ⟨areaIndex (3,5,6),true,(8269/25000)⟩, ⟨areaIndex (1,3,8),true,(398457/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(326351/1000000)⟩, ⟨areaIndex (0,3,9),true,(321411/1000000)⟩, ⟨areaIndex (0,5,8),false,(6766/15625)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,0,3, true⟩,[431, 457, 13, 8, 12, 439],⟨areaIndex (0,3,8),false,(74673/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[356, 19, 466, 1, 117, 27, 14],⟨areaIndex (1,5,7),true,(3449/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[357, 20, 467, 2, 470, 9, 454],⟨areaIndex (5,6,7),true,(63161/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[6, 7, 18, 473, 475, 462, 8],⟨areaIndex (3,7,9),true,(126959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[31, 23, 469, 474, 381, 32],⟨areaIndex (3,4,7),false,(252009/1000000)⟩⟩, .regular ⟨.polynomial 52,[105, 488, 15, 495, 441],⟨areaIndex (0,3,8),true,(352781/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[502, 482, 15, 484, 1],⟨areaIndex (0,1,7),true,(77377/500000)⟩⟩, .regular ⟨.polynomial 69,[1, 458, 76, 464, 18],⟨areaIndex (3,7,8),true,(70599/500000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 457, 491, 465, 425],⟨areaIndex (0,5,8),true,(43689/250000)⟩⟩, .regular ⟨.polynomial 17,[3, 458, 492, 466, 20],⟨areaIndex (3,8,9),true,(44963/200000)⟩⟩,
   .regular ⟨.polynomial 70,[49, 110, 0, 502, 12, 500, 446],⟨areaIndex (3,6,8),true,(28953/200000)⟩⟩, .regular ⟨.polynomial 55,[132, 462, 487, 468, 489, 466, 6],⟨areaIndex (1,5,8),true,(18581/100000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(18581/100000)⟩, ⟨areaIndex (3,6,8),true,(28953/200000)⟩, ⟨areaIndex (3,8,9),true,(44963/200000)⟩,
   ⟨areaIndex (0,5,8),true,(43689/250000)⟩, ⟨areaIndex (3,7,8),true,(70599/500000)⟩, ⟨areaIndex (0,1,7),true,(77377/500000)⟩,
   ⟨areaIndex (0,3,8),true,(352781/1000000)⟩, ⟨areaIndex (3,4,7),false,(252009/1000000)⟩, ⟨areaIndex (3,7,9),true,(126959/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(63161/500000)⟩, ⟨areaIndex (1,5,7),true,(3449/12500)⟩, ⟨areaIndex (0,3,8),false,(74673/125000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 67,[5, 508, 490],⟨areaIndex (0,1,3),true,(170377/500000)⟩⟩, .regular ⟨.polynomial 58,[452, 7, 470],⟨areaIndex (0,5,8),false,(433017/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[13, 497, 4],⟨areaIndex (0,3,9),true,(321431/1000000)⟩⟩, .regular ⟨.polynomial 60,[472, 4, 467],⟨areaIndex (3,5,6),true,(66153/200000)⟩⟩,
   .regular ⟨.polynomial 36,[473, 8, 467],⟨areaIndex (3,5,7),true,(163599/500000)⟩⟩, .regular ⟨.polynomial 37,[474, 7, 466],⟨areaIndex (3,5,9),true,(82163/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,3,9, true⟩,[19, 15, 505, 433, 3, 0, 14],⟨areaIndex (3,6,9),true,(204343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[450, 2, 17, 497, 189, 492],⟨areaIndex (2,3,7),true,(113547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[375, 12, 485, 0, 488, 4, 472],⟨areaIndex (5,6,7),true,(126323/1000000)⟩⟩, .regular ⟨.polynomial 73,[436, 508, 0],⟨areaIndex (0,5,7),true,(39953/100000)⟩⟩,
   .regular ⟨.polynomial 52,[122, 505, 7, 512, 458],⟨areaIndex (0,3,8),true,(352783/1000000)⟩⟩, .regular ⟨.polynomial 69,[0, 474, 92, 480, 9],⟨areaIndex (3,7,8),true,(141201/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(141201/1000000)⟩, ⟨areaIndex (0,3,8),true,(352783/1000000)⟩, ⟨areaIndex (0,5,7),true,(39953/100000)⟩,
   ⟨areaIndex (5,6,7),true,(126323/1000000)⟩, ⟨areaIndex (2,3,7),true,(113547/1000000)⟩, ⟨areaIndex (3,6,9),true,(204343/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(82163/200000)⟩, ⟨areaIndex (3,5,7),true,(163599/500000)⟩, ⟨areaIndex (3,5,6),true,(66153/200000)⟩,
   ⟨areaIndex (0,3,9),true,(321431/1000000)⟩, ⟨areaIndex (0,5,8),false,(433017/1000000)⟩, ⟨areaIndex (0,1,3),true,(170377/500000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 17,[1, 473, 507, 481, 10],⟨areaIndex (3,8,9),true,(224819/1000000)⟩⟩, .regular ⟨.polynomial 70,[64, 125, 0, 517, 6, 515, 461],⟨areaIndex (3,6,8),true,(144767/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[483, 0, 478],⟨areaIndex (3,5,6),true,(330767/1000000)⟩⟩, .regular ⟨.polynomial 36,[484, 3, 478],⟨areaIndex (3,5,7),true,(327201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[467, 485, 19, 5, 419, 455],⟨areaIndex (2,5,8),false,(79279/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(79279/200000)⟩, ⟨areaIndex (3,5,7),true,(327201/1000000)⟩, ⟨areaIndex (3,5,6),true,(330767/1000000)⟩,
   ⟨areaIndex (3,6,8),true,(144767/1000000)⟩, ⟨areaIndex (3,8,9),true,(224819/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(170377/500000)⟩, ⟨areaIndex (0,3,4),true,(403187/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,6),true,(180207/1000000)⟩, ⟨areaIndex (0,5,7),true,(39953/100000)⟩, ⟨areaIndex (0,5,8),true,(43689/250000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(18581/100000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(79279/200000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (3,5,6),true,(330767/1000000)⟩, ⟨areaIndex (3,5,7),true,(327201/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmlpmStage1
