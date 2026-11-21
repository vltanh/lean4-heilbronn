module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLHmpmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhmpmpStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((62477/500000),(207257/1000000)), ((2657/25000),(90951/250000)), ((341389/500000),(406299/500000)), ((90807/125000),(106493/125000)), ((341389/500000),(789981/1000000)), ((116929/125000),(1)), ((217817/1000000),(223277/500000)), ((348971/1000000),(307869/500000)), ((570671/1000000),(714163/1000000)), ((24033/100000),(239473/500000)), ((679461/2000000),(230067/500000)), ((818987/1000000),(856701/1000000)), ((47423/50000),(1)), ((31263/250000),(236063/1000000))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,6) false, Bracket.fact (0,2,6) true, Bracket.fact (1,5,6) false,
   Bracket.fact (0,3,6) true, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (0,6,7) false, Bracket.fact (0,6,8) true, Bracket.fact (0,6,9) false,
   Bracket.fact (1,6,7) false, Bracket.fact (1,7,9) false, Bracket.fact (2,4,6) true,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true,
   Bracket.fact (3,6,7) true, Bracket.fact (3,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (4,6,8) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,8) true,
   Bracket.fact (5,6,9) true, Bracket.fact (6,8,9) false, Bracket.fact (5,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(142996830753/1000000000000)⟩, ⟨areaIndex (3,5,8),false,(32678465273/250000000000)⟩, ⟨areaIndex (3,4,8),false,(161179492019/1000000000000)⟩,
   ⟨areaIndex (2,8,9),false,(705490453229/2000000000000)⟩, ⟨areaIndex (2,5,9),false,(239200311507/500000000000)⟩, ⟨areaIndex (2,4,9),false,(158611/500000)⟩,
   ⟨areaIndex (2,4,8),false,(454344471021/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(98930166807/125000000000)⟩, ⟨areaIndex (2,3,8),false,(282010831981/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(56181913777/62500000000)⟩, ⟨areaIndex (1,8,9),false,(368228682897/500000000000)⟩, ⟨areaIndex (1,5,9),false,(22970219391/25000000000)⟩,
   ⟨areaIndex (1,3,5),false,(3075826901/3125000000)⟩, ⟨areaIndex (1,2,4),false,(353159/500000)⟩, ⟨areaIndex (1,2,3),false,(37608961387/62500000000)⟩,
   ⟨areaIndex (0,5,9),false,(437523/500000)⟩, ⟨areaIndex (0,4,9),false,(218744771939/250000000000)⟩, ⟨areaIndex (0,3,8),false,(527398424789/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(437523/500000)⟩, ⟨areaIndex (0,3,4),false,(116088416861/250000000000)⟩, ⟨areaIndex (0,2,9),false,(57666174497/250000000000)⟩,
   ⟨areaIndex (0,2,8),false,(326055866271/500000000000)⟩, ⟨areaIndex (0,2,7),false,(188445357359/500000000000)⟩, ⟨areaIndex (0,2,5),false,(177765157377/250000000000)⟩,
   ⟨areaIndex (0,2,4),false,(404885957691/500000000000)⟩, ⟨areaIndex (0,2,3),false,(365564183413/500000000000)⟩, ⟨areaIndex (0,1,9),false,(27217092253/125000000000)⟩,
   ⟨areaIndex (0,1,5),false,(39793154373/125000000000)⟩, ⟨areaIndex (0,1,3),false,(110449177337/250000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(260799688493/500000000000)⟩, ⟨areaIndex (3,5,9),true,(490393/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(60328274917/500000000000)⟩, ⟨areaIndex (3,4,6),true,(13154874889/100000000000)⟩, ⟨areaIndex (3,4,5),true,(6318086223/62500000000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(96319849113/500000000000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(34672575271/250000000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(204764694679/500000000000)⟩, ⟨areaIndex (2,3,5),true,(23925578761/31250000000)⟩, ⟨areaIndex (2,3,4),true,(25479031919/125000000000)⟩,
   ⟨areaIndex (1,5,8),true,(68469311637/250000000000)⟩, ⟨areaIndex (1,3,8),true,(53810158683/125000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(13428213989/15625000000)⟩, ⟨areaIndex (1,3,4),true,(34139632739/125000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(347/500)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(19790660547/80000000000)⟩,
   ⟨areaIndex (0,5,7),true,(16621934217/40000000000)⟩, ⟨areaIndex (0,4,9),true,(364564416547/500000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(9943637403/20000000000)⟩,
   ⟨areaIndex (0,3,9),true,(11484789673/25000000000)⟩, ⟨areaIndex (0,3,8),true,(157543795971/500000000000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(29127/40000)⟩, ⟨areaIndex (0,2,9),true,(29645195771/250000000000)⟩, ⟨areaIndex (0,2,8),true,(976174620357/2000000000000)⟩,
   ⟨areaIndex (0,2,5),true,(9943637403/20000000000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(133911583139/250000000000)⟩,
   ⟨areaIndex (0,1,8),true,(116212512137/1000000000000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(44578932773/250000000000)⟩,
   ⟨areaIndex (0,1,3),true,(2361020407/12500000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,8) true false
      [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10])] (142996830753/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,8) true false
      [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10])] (32678465273/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,8) true false
      [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((1),[]), ((1),[3, 10])] (161179492019/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (705490453229/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (239200311507/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (158611/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (454344471021/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (98930166807/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (282010831981/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (56181913777/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (368228682897/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (22970219391/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (3075826901/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (353159/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (37608961387/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (437523/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (218744771939/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (527398424789/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (437523/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (116088416861/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (57666174497/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (326055866271/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (188445357359/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (177765157377/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (404885957691/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (365564183413/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (27217092253/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (39793154373/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (110449177337/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (260799688493/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (490393/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (60328274917/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,6) true true
      [((-1),[4, 7]), ((1),[3, 4]), ((1),[7]), ((1),[6]), ((-1),[]), ((-1),[3, 6])] (13154874889/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true true
      [((-1),[4, 5]), ((1),[3, 4]), ((1),[5]), ((-1),[])] (6318086223/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (96319849113/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,9) false true
      [((1),[4, 13]), ((-1),[2, 13]), ((-1),[12]), ((1),[2])] (34672575271/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (204764694679/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (23925578761/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (25479031919/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (68469311637/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (53810158683/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (13428213989/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (34139632739/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (19790660547/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (16621934217/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (364564416547/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,5) true true
      [((-1),[4, 5]), ((1),[0, 4])] (9943637403/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false true
      [((1),[13]), ((-1),[0]), ((-1),[3, 12]), ((1),[0, 12])] (11484789673/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,8) true true
      [((-1),[11]), ((1),[0]), ((1),[3, 10]), ((-1),[0, 10])] (157543795971/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (29127/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (29645195771/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (976174620357/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (9943637403/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (133911583139/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (116212512137/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (44578932773/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (2361020407/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,8) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,8,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,4,6⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,3,4,5,6⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,3,4,6,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨0,4,6,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,1,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,0,4,5,6⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨2,0,5,6,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨2,4,6,7,8⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨5,0,2,6,7⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨5,0,2,6,8⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨8,0,2,7,9⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨9,0,1,2,8⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 0 2 1 3 4 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 0 9 2 4 7 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 0 9 2 5 6 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 2 5 0 3 4 6

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 5 0 3 6 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 5 0 4 6 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 5 9 2 3 7 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 5 9 2 4 7 8

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,2,4,6)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,3,4,6)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,3,6,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (0,4,6,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,5,6,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,2,4,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,4,5,6)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (2,4,6,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,4,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (2,5,7,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (3,4,5,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (4,5,7,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def terms42 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((1),[(0,6,7)]), ((1),[(2,6,7)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation45 : Relation := .fan (0,4,7) 6

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (0,5,7) 6

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (0,5,9) 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (0,7,8) 6

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (2,3,8) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (2,4,6) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨0,2,5,8,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨2,0,5,6,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨4,0,2,3,7⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 1 3 2 4 5 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 2 6 0 5 8 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 5 9 0 1 3 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,1,3,7)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (0,2,3,4)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (0,2,3,7)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,2,4,5)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (0,2,5,9)

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (0,3,4,5)

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (0,3,4,8)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (2,3,7,8)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (2,5,6,9)

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .fan (0,2,4) 7

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .fan (1,2,4) 7

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨2,0,1,3,8⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 2 9 0 3 4 5

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 4 6 0 2 8 9

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 4 7 0 2 8 9

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (0,2,4,7)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (0,4,7,9)

def clause79 : Clause := [(relation79.index facts true).getD []]

def terms80 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause80 : Clause := [(terms80.index facts).getD []]

theorem clause80_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause80).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms80 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms80,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation81 : Relation := .fan (0,2,3) 7

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .fan (2,8,9) 7

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨0,2,4,8,9⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨2,1,4,6,8⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨4,0,2,6,8⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .plucker ⟨6,0,4,7,8⟩

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .plucker ⟨7,2,4,8,9⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .six 1 7 0 2 3 4

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .six 2 4 0 1 3 7

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .six 2 4 0 3 6 7

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .six 2 9 0 3 4 8

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .affine (0,3,5,8)

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .affine (0,3,8,9)

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .affine (0,6,7,8)

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .affine (1,2,3,7)

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .affine (2,4,5,8)

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .affine (2,7,8,9)

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .fan (2,4,5) 8

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .plucker ⟨0,1,2,3,6⟩

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .plucker ⟨8,3,4,5,7⟩

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .six 8 9 0 1 3 7

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .six 8 9 0 1 2 3

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .affine (3,4,6,8)

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .affine (3,5,6,8)

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .affine (3,5,8,9)

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .fan (0,3,5) 8

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .fan (3,5,6) 8

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .plucker ⟨5,3,6,7,8⟩

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause111 : Clause := [(relation111.index facts false).getD []]

def relation112 : Relation := .six 3 5 2 4 8 9

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .affine (0,2,6,8)

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .affine (0,4,8,9)

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .affine (2,3,4,8)

def clause115 : Clause := [(relation115.index facts false).getD []]

def relation116 : Relation := .affine (2,3,5,8)

def clause116 : Clause := [(relation116.index facts true).getD []]

def relation117 : Relation := .affine (3,5,7,8)

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .fan (2,3,5) 8

def clause118 : Clause := [(relation118.index facts true).getD []]

def relation119 : Relation := .fan (3,5,7) 8

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause120 : Clause := [(relation120.index facts false).getD []]

def relation121 : Relation := .plucker ⟨4,0,3,7,8⟩

def clause121 : Clause := [(relation121.index facts true).getD []]

def relation122 : Relation := .six 0 3 4 6 7 8

def clause122 : Clause := [(relation122.index facts true).getD []]

def relation123 : Relation := .six 0 4 3 5 7 8

def clause123 : Clause := [(relation123.index facts false).getD []]

def relation124 : Relation := .six 2 7 0 3 4 8

def clause124 : Clause := [(relation124.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124]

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
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   clause80_holds S hs,
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[68, 64, 37],⟨areaIndex (0,3,4),true,(79387/250000)⟩⟩, .regular ⟨.polynomial 0,[20, 69, 65],⟨areaIndex (3,4,6),false,(139177/500000)⟩⟩,
   .regular ⟨.polynomial 1,[8, 47, 43],⟨areaIndex (4,7,8),false,(53669/200000)⟩⟩, .regular ⟨.polynomial 2,[82, 60, 78, 73, 24],⟨areaIndex (0,1,9),true,(60053/500000)⟩⟩,
   .regular ⟨.polynomial 3,[78, 68, 77, 72, 23],⟨areaIndex (0,2,6),true,(246271/1000000)⟩⟩, .regular ⟨.polynomial 4,[74, 69, 73, 70, 24],⟨areaIndex (0,5,6),true,(61353/250000)⟩⟩,
   .regular ⟨.polynomial 5,[74, 67, 72, 70, 25],⟨areaIndex (0,6,9),true,(119017/500000)⟩⟩, .regular ⟨.polynomial 6,[71, 64, 69, 0, 23],⟨areaIndex (0,6,8),true,(12383/125000)⟩⟩,
   .regular ⟨.polynomial 7,[87, 52, 81, 64, 28],⟨areaIndex (1,2,4),true,(167863/500000)⟩⟩, .regular ⟨.polynomial 8,[88, 48, 80, 65, 29],⟨areaIndex (1,2,8),true,(77319/250000)⟩⟩,
   .regular ⟨.polynomial 9,[83, 53, 5, 56, 33],⟨areaIndex (2,4,6),true,(33113/100000)⟩⟩, .regular ⟨.polynomial 10,[84, 52, 82, 56, 17],⟨areaIndex (0,2,7),true,(120981/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(120981/500000)⟩, ⟨areaIndex (2,4,6),true,(33113/100000)⟩, ⟨areaIndex (1,2,8),true,(77319/250000)⟩,
   ⟨areaIndex (1,2,4),true,(167863/500000)⟩, ⟨areaIndex (0,6,8),true,(12383/125000)⟩, ⟨areaIndex (0,6,9),true,(119017/500000)⟩,
   ⟨areaIndex (0,5,6),true,(61353/250000)⟩, ⟨areaIndex (0,2,6),true,(246271/1000000)⟩, ⟨areaIndex (0,1,9),true,(60053/500000)⟩,
   ⟨areaIndex (4,7,8),false,(53669/200000)⟩, ⟨areaIndex (3,4,6),false,(139177/500000)⟩, ⟨areaIndex (0,3,4),true,(79387/250000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[85, 53, 83, 57, 34],⟨areaIndex (2,4,8),true,(145843/500000)⟩⟩, .regular ⟨.polynomial 11,[8, 55, 84, 56, 36],⟨areaIndex (2,6,8),true,(32639/250000)⟩⟩,
   .regular ⟨.polynomial 12,[86, 55, 2, 56, 35],⟨areaIndex (2,5,7),true,(71191/500000)⟩⟩, .regular ⟨.polynomial 13,[6, 56, 5, 60, 21],⟨areaIndex (1,2,7),true,(5281/40000)⟩⟩,
   .regular ⟨.polynomial 14,[66, 1, 65, 61, 23],⟨areaIndex (2,3,7),true,(25327/200000)⟩⟩, .regular ⟨.polynomial 15,[63, 58, 62, 59, 23],⟨areaIndex (2,5,7),true,(90743/500000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 59, 63, 4, 24],⟨areaIndex (2,6,7),true,(47251/500000)⟩⟩, .regular ⟨.polynomial 17,[13, 1, 79, 62, 42],⟨areaIndex (5,6,7),true,(58493/500000)⟩⟩,
   .regular ⟨.polynomial 18,[14, 62, 79, 63, 43],⟨areaIndex (5,6,8),true,(49421/500000)⟩⟩, .regular ⟨.polynomial 19,[67, 56, 63, 59, 30],⟨areaIndex (4,5,8),true,(11683/125000)⟩⟩,
   .regular ⟨.polynomial 20,[93, 51, 79, 63, 25],⟨areaIndex (0,7,8),true,(311653/1000000)⟩⟩, .regular ⟨.polynomial 21,[19, 62, 80, 79, 33],⟨areaIndex (0,2,9),true,(133139/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(133139/1000000)⟩, ⟨areaIndex (0,7,8),true,(311653/1000000)⟩, ⟨areaIndex (4,5,8),true,(11683/125000)⟩,
   ⟨areaIndex (5,6,8),true,(49421/500000)⟩, ⟨areaIndex (5,6,7),true,(58493/500000)⟩, ⟨areaIndex (2,6,7),true,(47251/500000)⟩,
   ⟨areaIndex (2,5,7),true,(90743/500000)⟩, ⟨areaIndex (2,3,7),true,(25327/200000)⟩, ⟨areaIndex (1,2,7),true,(5281/40000)⟩,
   ⟨areaIndex (2,5,7),true,(71191/500000)⟩, ⟨areaIndex (2,6,8),true,(32639/250000)⟩, ⟨areaIndex (2,4,8),true,(145843/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[79, 12, 60, 103, 77, 97, 49],⟨areaIndex (1,4,7),true,(194011/1000000)⟩⟩, .regular ⟨.polynomial 23,[70, 82, 66, 86, 22, 45, 31],⟨areaIndex (0,7,9),true,(31013/200000)⟩⟩,
   .regular ⟨.polynomial 24,[69, 83, 5, 2, 68, 19, 41],⟨areaIndex (2,6,8),true,(353/2500)⟩⟩, .regular ⟨.polynomial 25,[26, 70, 91, 76, 95, 73, 50],⟨areaIndex (3,4,6),true,(58109/250000)⟩⟩,
   .regular ⟨.polynomial 25,[27, 71, 92, 77, 96, 74, 26],⟨areaIndex (0,2,5),true,(593763/1000000)⟩⟩, .regular ⟨.polynomial 26,[97, 71, 21, 78, 96, 72, 52],⟨areaIndex (3,6,8),true,(17307/100000)⟩⟩,
   .regular ⟨.polynomial 27,[94, 12, 88, 76, 93, 73, 53],⟨areaIndex (4,6,7),true,(30199/200000)⟩⟩, .regular ⟨.polynomial 28,[14, 61, 72, 65, 79, 62, 35],⟨areaIndex (3,7,8),true,(4989/25000)⟩⟩,
   .regular ⟨.polynomial 29,[77, 62, 73, 65, 19, 63, 36],⟨areaIndex (4,7,8),true,(176179/1000000)⟩⟩, .regular ⟨.polynomial 30,[57, 28, 97],⟨areaIndex (2,4,6),false,(470501/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[102, 98, 6],⟨areaIndex (0,3,4),true,(104609/250000)⟩⟩, .regular ⟨.polynomial 32,[103, 27, 5],⟨areaIndex (0,3,8),true,(182567/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(182567/500000)⟩, ⟨areaIndex (0,3,4),true,(104609/250000)⟩, ⟨areaIndex (2,4,6),false,(470501/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(176179/1000000)⟩, ⟨areaIndex (3,7,8),true,(4989/25000)⟩, ⟨areaIndex (4,6,7),true,(30199/200000)⟩,
   ⟨areaIndex (3,6,8),true,(17307/100000)⟩, ⟨areaIndex (0,2,5),true,(593763/1000000)⟩, ⟨areaIndex (3,4,6),true,(58109/250000)⟩,
   ⟨areaIndex (2,6,8),true,(353/2500)⟩, ⟨areaIndex (0,7,9),true,(31013/200000)⟩, ⟨areaIndex (1,4,7),true,(194011/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 33,[100, 94, 5],⟨areaIndex (0,4,7),true,(67399/200000)⟩⟩, .regular ⟨.polynomial 34,[31, 95, 17],⟨areaIndex (0,5,7),true,(227699/500000)⟩⟩,
   .regular ⟨.polynomial 35,[22, 13, 83],⟨areaIndex (1,2,4),true,(104759/250000)⟩⟩, .regular ⟨.polynomial 36,[85, 5, 82],⟨areaIndex (4,5,6),true,(316499/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[85, 21, 9],⟨areaIndex (2,4,6),true,(338497/1000000)⟩⟩, .regular ⟨.polynomial 38,[86, 82, 8],⟨areaIndex (2,4,8),true,(362179/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[24, 82, 73],⟨areaIndex (2,5,9),true,(183743/500000)⟩⟩, .regular ⟨.polynomial 40,[45, 78, 43],⟨areaIndex (3,4,5),false,(211177/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[22, 11, 76],⟨areaIndex (4,5,7),true,(362643/1000000)⟩⟩, .support 42 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [84, 51] ⟨areaIndex (2,4,9),true,(155087/1000000)⟩,
   .regular ⟨.polynomial 43,[92],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 6,2,9, true⟩,[71, 6, 111, 42, 67, 52],⟨areaIndex (2,6,9),false,(3822/15625)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,6,9),false,(3822/15625)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,4,9),true,(155087/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(362643/1000000)⟩, ⟨areaIndex (3,4,5),false,(211177/1000000)⟩, ⟨areaIndex (2,5,9),true,(183743/500000)⟩,
   ⟨areaIndex (2,4,8),true,(362179/1000000)⟩, ⟨areaIndex (2,4,6),true,(338497/1000000)⟩, ⟨areaIndex (4,5,6),true,(316499/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(104759/250000)⟩, ⟨areaIndex (0,5,7),true,(227699/500000)⟩, ⟨areaIndex (0,4,7),true,(67399/200000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[72, 93, 11, 36, 109, 2],⟨areaIndex (4,7,9),true,(148279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[72, 92, 43, 44, 26, 90, 81],⟨areaIndex (6,7,8),true,(121597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,2,4, true⟩,[69, 22, 114, 118, 74, 100],⟨areaIndex (2,4,6),false,(44459/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,5,9, false⟩,[70, 23, 115, 119, 66, 85, 84],⟨areaIndex (5,6,9),false,(321861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[68, 3, 26, 15, 131, 13, 108],⟨areaIndex (1,2,7),true,(7539/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,0,1, true⟩,[68, 84, 27, 15, 80, 79],⟨areaIndex (0,1,7),false,(232153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[68, 37, 107, 1, 130, 49, 122],⟨areaIndex (0,6,7),true,(7293/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,2, true⟩,[67, 90, 106, 107, 134, 80, 78],⟨areaIndex (0,2,8),false,(644483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[63, 11, 38, 101, 106, 105],⟨areaIndex (2,3,7),true,(68353/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[63, 24, 98, 102, 136, 134, 132],⟨areaIndex (0,1,7),true,(57607/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,3, false⟩,[64, 25, 99, 103, 83, 23, 22],⟨areaIndex (0,3,7),false,(271429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,9, false⟩,[65, 26, 100, 104, 79, 120, 116],⟨areaIndex (0,7,9),true,(77533/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(77533/500000)⟩, ⟨areaIndex (0,3,7),false,(271429/1000000)⟩, ⟨areaIndex (0,1,7),true,(57607/500000)⟩,
   ⟨areaIndex (2,3,7),true,(68353/500000)⟩, ⟨areaIndex (0,2,8),false,(644483/1000000)⟩, ⟨areaIndex (0,6,7),true,(7293/62500)⟩,
   ⟨areaIndex (0,1,7),false,(232153/1000000)⟩, ⟨areaIndex (1,2,7),true,(7539/50000)⟩, ⟨areaIndex (5,6,9),false,(321861/1000000)⟩,
   ⟨areaIndex (2,4,6),false,(44459/100000)⟩, ⟨areaIndex (6,7,8),true,(121597/1000000)⟩, ⟨areaIndex (4,7,9),true,(148279/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,6, true⟩,[66, 27, 101, 105, 19, 33],⟨areaIndex (2,6,7),true,(98189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[67, 28, 102, 106, 68, 61],⟨areaIndex (4,5,7),false,(496711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,5,6, false⟩,[68, 29, 103, 107, 105, 22, 41],⟨areaIndex (5,6,7),true,(139943/1000000)⟩⟩, .regular ⟨.polynomial 44,[8, 2],⟨areaIndex (0,2,4),true,(721727/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[128, 9, 33],⟨areaIndex (0,4,7),true,(360683/1000000)⟩⟩, .regular ⟨.polynomial 46,[59, 10, 2],⟨areaIndex (0,5,7),true,(502043/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 6, 97],⟨areaIndex (0,5,9),true,(750109/1000000)⟩⟩, .regular ⟨.polynomial 48,[12, 59, 17],⟨areaIndex (0,7,8),true,(337349/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[11, 109, 36],⟨areaIndex (2,3,8),true,(214633/500000)⟩⟩, .regular ⟨.polynomial 50,[114, 8, 38],⟨areaIndex (2,4,6),true,(42773/125000)⟩⟩,
   .regular ⟨.polynomial 2,[149, 127, 145, 46, 14],⟨areaIndex (0,1,9),true,(15519/125000)⟩⟩, .regular ⟨.polynomial 3,[145, 135, 7, 139, 90],⟨areaIndex (0,2,6),true,(15739/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(15739/62500)⟩, ⟨areaIndex (0,1,9),true,(15519/125000)⟩, ⟨areaIndex (2,4,6),true,(42773/125000)⟩,
   ⟨areaIndex (2,3,8),true,(214633/500000)⟩, ⟨areaIndex (0,7,8),true,(337349/1000000)⟩, ⟨areaIndex (0,5,9),true,(750109/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(502043/1000000)⟩, ⟨areaIndex (0,4,7),true,(360683/1000000)⟩, ⟨areaIndex (0,2,4),true,(721727/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(139943/1000000)⟩, ⟨areaIndex (4,5,7),false,(496711/1000000)⟩, ⟨areaIndex (2,6,7),true,(98189/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 51,[43, 129, 48, 131, 87],⟨areaIndex (0,2,8),true,(508553/1000000)⟩⟩, .regular ⟨.polynomial 10,[9, 114, 0, 118, 79],⟨areaIndex (0,2,7),true,(125913/500000)⟩⟩,
   .regular ⟨.polynomial 52,[2, 31, 50, 117, 97],⟨areaIndex (2,6,9),true,(147559/1000000)⟩⟩, .regular ⟨.polynomial 16,[5, 116, 120, 48, 81],⟨areaIndex (2,6,7),true,(1546/15625)⟩⟩,
   .regular ⟨.polynomial 53,[41, 130, 104, 32, 94],⟨areaIndex (1,3,4),true,(304337/1000000)⟩⟩, .regular ⟨.polynomial 54,[42, 122, 12, 127, 101],⟨areaIndex (3,4,7),true,(27769/200000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 117, 135, 134, 88],⟨areaIndex (0,2,9),true,(8417/62500)⟩⟩, .regular ⟨.polynomial 22,[2, 5, 1, 158, 132, 15, 104],⟨areaIndex (1,4,7),true,(214289/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[126, 133, 62, 3, 125, 134, 18],⟨areaIndex (1,2,3),true,(402043/1000000)⟩⟩, .regular ⟨.polynomial 25,[46, 124, 145, 130, 149, 127, 104],⟨areaIndex (3,4,6),true,(245631/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[47, 125, 146, 131, 150, 128, 80],⟨areaIndex (0,2,5),true,(627471/1000000)⟩⟩, .regular ⟨.polynomial 27,[147, 65, 28, 129, 18, 126, 106],⟨areaIndex (4,6,7),true,(92399/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(92399/500000)⟩, ⟨areaIndex (0,2,5),true,(627471/1000000)⟩, ⟨areaIndex (3,4,6),true,(245631/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(402043/1000000)⟩, ⟨areaIndex (1,4,7),true,(214289/1000000)⟩, ⟨areaIndex (0,2,9),true,(8417/62500)⟩,
   ⟨areaIndex (3,4,7),true,(27769/200000)⟩, ⟨areaIndex (1,3,4),true,(304337/1000000)⟩, ⟨areaIndex (2,6,7),true,(1546/15625)⟩,
   ⟨areaIndex (2,6,9),true,(147559/1000000)⟩, ⟨areaIndex (0,2,7),true,(125913/500000)⟩, ⟨areaIndex (0,2,8),true,(508553/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 56,[143, 9, 114, 12, 141, 127, 99],⟨areaIndex (2,6,8),true,(71119/500000)⟩⟩, .regular ⟨.polynomial 57,[163, 116, 138, 18, 27, 119, 96],⟨areaIndex (0,3,7),true,(31307/200000)⟩⟩,
   .regular ⟨.polynomial 28,[29, 116, 127, 120, 17, 117, 90],⟨areaIndex (3,7,8),true,(102677/500000)⟩⟩, .regular ⟨.polynomial 29,[132, 117, 128, 120, 45, 118, 91],⟨areaIndex (4,7,8),true,(189883/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[34, 29, 141],⟨areaIndex (0,1,3),false,(205291/500000)⟩⟩, .regular ⟨.polynomial 59,[113, 54, 42],⟨areaIndex (0,2,3),false,(87167/125000)⟩⟩,
   .regular ⟨.polynomial 60,[16, 4, 33],⟨areaIndex (0,2,3),true,(545067/1000000)⟩⟩, .regular ⟨.polynomial 61,[115, 8, 137],⟨areaIndex (0,4,5),true,(511699/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[9, 112, 49],⟨areaIndex (0,5,9),true,(191073/250000)⟩⟩, .regular ⟨.polynomial 63,[58, 111, 49],⟨areaIndex (0,4,5),false,(667787/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[162, 158, 12],⟨areaIndex (0,3,4),true,(431631/1000000)⟩⟩, .regular ⟨.polynomial 64,[0, 112, 97],⟨areaIndex (0,4,8),false,(256947/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(256947/1000000)⟩, ⟨areaIndex (0,3,4),true,(431631/1000000)⟩, ⟨areaIndex (0,4,5),false,(667787/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(191073/250000)⟩, ⟨areaIndex (0,4,5),true,(511699/1000000)⟩, ⟨areaIndex (0,2,3),true,(545067/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(87167/125000)⟩, ⟨areaIndex (0,1,3),false,(205291/500000)⟩, ⟨areaIndex (4,7,8),true,(189883/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(102677/500000)⟩, ⟨areaIndex (0,3,7),true,(31307/200000)⟩, ⟨areaIndex (2,6,8),true,(71119/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 33,[160, 41, 12],⟨areaIndex (0,4,7),true,(197243/500000)⟩⟩, .regular ⟨.polynomial 65,[40, 138, 10],⟨areaIndex (2,3,8),true,(21753/50000)⟩⟩,
   .regular ⟨.polynomial 37,[143, 22, 14],⟨areaIndex (2,4,6),true,(188371/500000)⟩⟩, .regular ⟨.polynomial 38,[144, 140, 11],⟨areaIndex (2,4,8),true,(375883/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[143, 52, 48],⟨areaIndex (2,5,9),false,(473469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,2, false⟩,[11, 44, 15, 27, 180, 20],⟨areaIndex (1,2,7),true,(163419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[126, 147, 5, 28, 126],⟨areaIndex (0,2,7),false,(161143/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,8, false⟩,[127, 148, 6, 29, 165, 3],⟨areaIndex (4,7,8),true,(96897/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[127, 147, 98, 32, 36, 145, 136],⟨areaIndex (6,7,8),true,(62479/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,0,2, false⟩,[124, 23, 169, 173, 14, 41],⟨areaIndex (0,2,6),true,(253711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,0,5, true⟩,[125, 24, 170, 174, 175, 14],⟨areaIndex (0,5,6),true,(248319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,4,8, true⟩,[126, 25, 171, 175, 11, 109],⟨areaIndex (4,6,8),false,(93153/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,6,8),false,(93153/500000)⟩, ⟨areaIndex (0,5,6),true,(248319/1000000)⟩, ⟨areaIndex (0,2,6),true,(253711/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(62479/500000)⟩, ⟨areaIndex (4,7,8),true,(96897/500000)⟩, ⟨areaIndex (0,2,7),false,(161143/500000)⟩,
   ⟨areaIndex (1,2,7),true,(163419/1000000)⟩, ⟨areaIndex (2,5,9),false,(473469/1000000)⟩, ⟨areaIndex (2,4,8),true,(375883/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(188371/500000)⟩, ⟨areaIndex (2,3,8),true,(21753/50000)⟩, ⟨areaIndex (0,4,7),true,(197243/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[122, 51, 161, 6, 184, 2, 176],⟨areaIndex (0,6,7),true,(58919/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,2, true⟩,[121, 144, 160, 161, 188, 19, 132],⟨areaIndex (0,2,8),false,(631269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,6, true⟩,[116, 6, 151, 155, 11, 25],⟨areaIndex (2,6,7),true,(10623/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[49, 143, 7, 89, 12, 154, 0],⟨areaIndex (2,6,8),true,(74307/500000)⟩⟩,
   .regular ⟨.polynomial 67,[38, 15, 157],⟨areaIndex (0,2,4),true,(46207/62500)⟩⟩, .regular ⟨.polynomial 45,[177, 4, 29],⟨areaIndex (0,4,7),true,(98909/250000)⟩⟩,
   .regular ⟨.polynomial 48,[5, 106, 9],⟨areaIndex (0,7,8),true,(17093/50000)⟩⟩, .regular ⟨.polynomial 68,[13, 35, 160],⟨areaIndex (1,2,4),true,(117677/250000)⟩⟩,
   .regular ⟨.polynomial 50,[161, 5, 32],⟨areaIndex (2,4,6),true,(96007/250000)⟩⟩, .regular ⟨.polynomial 1,[162, 158, 13],⟨areaIndex (2,4,8),true,(189897/500000)⟩⟩,
   .regular ⟨.polynomial 2,[197, 175, 193, 39, 8],⟨areaIndex (0,1,9),true,(127033/1000000)⟩⟩, .regular ⟨.polynomial 3,[28, 183, 6, 187, 138],⟨areaIndex (0,2,6),true,(257233/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(257233/1000000)⟩, ⟨areaIndex (0,1,9),true,(127033/1000000)⟩, ⟨areaIndex (2,4,8),true,(189897/500000)⟩,
   ⟨areaIndex (2,4,6),true,(96007/250000)⟩, ⟨areaIndex (1,2,4),true,(117677/250000)⟩, ⟨areaIndex (0,7,8),true,(17093/50000)⟩,
   ⟨areaIndex (0,4,7),true,(98909/250000)⟩, ⟨areaIndex (0,2,4),true,(46207/62500)⟩, ⟨areaIndex (2,6,8),true,(74307/500000)⟩,
   ⟨areaIndex (2,6,7),true,(10623/100000)⟩, ⟨areaIndex (0,2,8),false,(631269/1000000)⟩, ⟨areaIndex (0,6,7),true,(58919/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 51,[37, 177, 41, 179, 135],⟨areaIndex (0,2,8),true,(13393/25000)⟩⟩, .regular ⟨.polynomial 69,[200, 23, 0, 40, 31],⟨areaIndex (1,2,8),true,(183443/500000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 163, 1, 167, 128],⟨areaIndex (0,2,7),true,(130493/500000)⟩⟩, .regular ⟨.polynomial 13,[7, 164, 1, 168, 129],⟨areaIndex (1,2,7),true,(171447/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 165, 169, 12, 130],⟨areaIndex (2,6,7),true,(54513/500000)⟩⟩, .regular ⟨.polynomial 53,[30, 179, 36, 81, 143],⟨areaIndex (1,3,4),true,(324829/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[31, 175, 36, 82, 144],⟨areaIndex (2,3,4),true,(52341/250000)⟩⟩, .regular ⟨.polynomial 71,[32, 173, 33, 80, 151],⟨areaIndex (3,4,5),true,(4703/40000)⟩⟩,
   .regular ⟨.polynomial 54,[33, 173, 14, 1, 152],⟨areaIndex (3,4,7),true,(75931/500000)⟩⟩, .regular ⟨.polynomial 72,[34, 11, 33, 82, 153],⟨areaIndex (3,4,8),true,(1646/15625)⟩⟩,
   .regular ⟨.polynomial 72,[35, 12, 154, 132, 83],⟨areaIndex (0,4,8),true,(10919/100000)⟩⟩, .regular ⟨.polynomial 73,[17, 172, 16, 176, 28],⟨areaIndex (4,7,8),true,(106407/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(106407/500000)⟩, ⟨areaIndex (0,4,8),true,(10919/100000)⟩, ⟨areaIndex (3,4,8),true,(1646/15625)⟩,
   ⟨areaIndex (3,4,7),true,(75931/500000)⟩, ⟨areaIndex (3,4,5),true,(4703/40000)⟩, ⟨areaIndex (2,3,4),true,(52341/250000)⟩,
   ⟨areaIndex (1,3,4),true,(324829/1000000)⟩, ⟨areaIndex (2,6,7),true,(54513/500000)⟩, ⟨areaIndex (1,2,7),true,(171447/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(130493/500000)⟩, ⟨areaIndex (1,2,8),true,(183443/500000)⟩, ⟨areaIndex (0,2,8),true,(13393/25000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 74,[14, 167, 174, 2, 140],⟨areaIndex (4,5,8),true,(98603/1000000)⟩⟩, .regular ⟨.polynomial 21,[14, 172, 190, 189, 143],⟨areaIndex (0,2,9),true,(135763/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 11, 5, 213, 187, 21, 44],⟨areaIndex (1,4,7),true,(120211/500000)⟩⟩, .regular ⟨.polynomial 55,[181, 188, 117, 9, 180, 189, 73],⟨areaIndex (1,2,3),true,(409531/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[41, 179, 200, 185, 204, 182, 159],⟨areaIndex (3,4,6),true,(247357/1000000)⟩⟩, .regular ⟨.polynomial 25,[42, 180, 201, 186, 205, 183, 135],⟨areaIndex (0,2,5),true,(631879/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[202, 120, 29, 184, 24, 181, 161],⟨areaIndex (4,6,7),true,(47623/250000)⟩⟩, .regular ⟨.polynomial 75,[44, 96, 47, 186, 95, 159, 157],⟨areaIndex (2,4,9),true,(35997/200000)⟩⟩,
   .regular ⟨.polynomial 76,[179, 204, 197, 23, 160, 32, 30],⟨areaIndex (4,6,9),true,(24701/62500)⟩⟩, .regular ⟨.polynomial 77,[180, 27, 198, 186, 161, 138, 31],⟨areaIndex (4,7,9),true,(89523/500000)⟩⟩,
   .regular ⟨.polynomial 57,[220, 173, 195, 49, 84, 176, 153],⟨areaIndex (0,3,7),true,(157971/1000000)⟩⟩, .regular ⟨.polynomial 28,[86, 173, 184, 177, 45, 174, 42],⟨areaIndex (3,7,8),true,(26079/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(26079/125000)⟩, ⟨areaIndex (0,3,7),true,(157971/1000000)⟩, ⟨areaIndex (4,7,9),true,(89523/500000)⟩,
   ⟨areaIndex (4,6,9),true,(24701/62500)⟩, ⟨areaIndex (2,4,9),true,(35997/200000)⟩, ⟨areaIndex (4,6,7),true,(47623/250000)⟩,
   ⟨areaIndex (0,2,5),true,(631879/1000000)⟩, ⟨areaIndex (3,4,6),true,(247357/1000000)⟩, ⟨areaIndex (1,2,3),true,(409531/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(120211/500000)⟩, ⟨areaIndex (0,2,9),true,(135763/1000000)⟩, ⟨areaIndex (4,5,8),true,(98603/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 59,[168, 49, 97],⟨areaIndex (0,2,3),false,(684141/1000000)⟩⟩, .regular ⟨.polynomial 60,[22, 2, 88],⟨areaIndex (0,2,3),true,(555663/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[170, 8, 192],⟨areaIndex (0,4,5),true,(516107/1000000)⟩⟩, .regular ⟨.polynomial 78,[24, 33, 192],⟨areaIndex (0,2,4),true,(374811/500000)⟩⟩,
   .regular ⟨.polynomial 63,[53, 166, 104],⟨areaIndex (0,4,5),false,(10228/15625)⟩⟩, .regular ⟨.polynomial 63,[54, 2, 105],⟨areaIndex (0,3,5),true,(736561/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[218, 214, 13],⟨areaIndex (0,3,4),true,(433357/1000000)⟩⟩, .regular ⟨.polynomial 64,[0, 168, 153],⟨areaIndex (0,4,8),false,(255221/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[216, 43, 13],⟨areaIndex (0,4,7),true,(40133/100000)⟩⟩, .regular ⟨.polynomial 79,[0, 93, 11],⟨areaIndex (0,4,9),true,(367721/500000)⟩⟩,
   .regular ⟨.polynomial 35,[30, 19, 199],⟨areaIndex (1,2,4),true,(504869/1000000)⟩⟩, .regular ⟨.polynomial 65,[98, 196, 11],⟨areaIndex (2,3,8),true,(219169/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(219169/500000)⟩, ⟨areaIndex (1,2,4),true,(504869/1000000)⟩, ⟨areaIndex (0,4,9),true,(367721/500000)⟩,
   ⟨areaIndex (0,4,7),true,(40133/100000)⟩, ⟨areaIndex (0,4,8),false,(255221/1000000)⟩, ⟨areaIndex (0,3,4),true,(433357/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(736561/1000000)⟩, ⟨areaIndex (0,4,5),false,(10228/15625)⟩, ⟨areaIndex (0,2,4),true,(374811/500000)⟩,
   ⟨areaIndex (0,4,5),true,(516107/1000000)⟩, ⟨areaIndex (0,2,3),true,(555663/1000000)⟩, ⟨areaIndex (0,2,3),false,(684141/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 37,[201, 31, 17],⟨areaIndex (2,4,6),true,(196259/500000)⟩⟩, .regular ⟨.polynomial 38,[202, 198, 25],⟨areaIndex (2,4,8),true,(199407/500000)⟩⟩,
   .regular ⟨.polynomial 41,[25, 26, 190],⟨areaIndex (4,5,7),true,(404417/1000000)⟩⟩, .regular ⟨.polynomial 80,[31],⟨areaIndex (2,3,5),false,(35297/40000)⟩⟩,
   .regular ⟨.polynomial 43,[33],⟨areaIndex (2,4,5),false,(197659/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,2, false⟩,[16, 104, 18, 38, 240, 25],⟨areaIndex (1,2,7),true,(174811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[186, 207, 9, 39, 186],⟨areaIndex (0,2,7),false,(157721/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,6, true⟩,[187, 208, 10, 40, 227, 112],⟨areaIndex (4,6,7),false,(5989/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[187, 207, 57, 44, 49, 205, 196],⟨areaIndex (6,7,8),true,(31387/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,0,2, false⟩,[184, 28, 229, 233, 19, 17],⟨areaIndex (0,2,6),true,(13071/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,0,5, true⟩,[185, 29, 230, 234, 16, 19],⟨areaIndex (0,5,6),true,(125441/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,0,9, false⟩,[186, 30, 231, 235, 233, 13],⟨areaIndex (0,6,9),true,(239299/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(239299/1000000)⟩, ⟨areaIndex (0,5,6),true,(125441/500000)⟩, ⟨areaIndex (0,2,6),true,(13071/50000)⟩,
   ⟨areaIndex (6,7,8),true,(31387/250000)⟩, ⟨areaIndex (4,6,7),false,(5989/25000)⟩, ⟨areaIndex (0,2,7),false,(157721/500000)⟩,
   ⟨areaIndex (1,2,7),true,(174811/1000000)⟩, ⟨areaIndex (2,4,5),false,(197659/250000)⟩, ⟨areaIndex (2,3,5),false,(35297/40000)⟩,
   ⟨areaIndex (4,5,7),true,(404417/1000000)⟩, ⟨areaIndex (2,4,8),true,(199407/500000)⟩, ⟨areaIndex (2,4,6),true,(196259/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 6,1,2, false⟩,[187, 31, 232, 236, 247, 32, 13],⟨areaIndex (1,2,6),true,(119441/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,2,4, true⟩,[188, 32, 233, 237, 193, 42],⟨areaIndex (2,4,6),false,(221741/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,4,5, true⟩,[189, 33, 234, 238, 21, 126],⟨areaIndex (4,5,6),false,(86937/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,4,8, true⟩,[190, 34, 235, 239, 19, 173],⟨areaIndex (4,6,8),false,(23159/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,0,8, true⟩,[188, 31, 4, 236, 41, 229],⟨areaIndex (0,6,8),true,(51813/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[187, 116, 226, 11, 249, 7, 241],⟨areaIndex (0,6,7),true,(119029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,0,2, true⟩,[186, 209, 225, 226, 253, 29, 197],⟨areaIndex (0,2,8),false,(627597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[15, 210, 217, 19, 221, 47],⟨areaIndex (4,5,8),true,(98809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[15, 17, 158, 221, 49, 225],⟨areaIndex (2,3,7),true,(27623/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, false⟩,[16, 1, 219, 19, 200, 28],⟨areaIndex (0,5,8),false,(84657/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[184, 46, 219, 223, 30, 57],⟨areaIndex (0,2,7),true,(263097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[185, 47, 220, 224, 24, 57],⟨areaIndex (1,2,7),true,(178439/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(178439/1000000)⟩, ⟨areaIndex (0,2,7),true,(263097/1000000)⟩, ⟨areaIndex (0,5,8),false,(84657/250000)⟩,
   ⟨areaIndex (2,3,7),true,(27623/200000)⟩, ⟨areaIndex (4,5,8),true,(98809/1000000)⟩, ⟨areaIndex (0,2,8),false,(627597/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(119029/1000000)⟩, ⟨areaIndex (0,6,8),true,(51813/500000)⟩, ⟨areaIndex (4,6,8),false,(23159/125000)⟩,
   ⟨areaIndex (4,5,6),false,(86937/200000)⟩, ⟨areaIndex (2,4,6),false,(221741/500000)⟩, ⟨areaIndex (1,2,6),true,(119441/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,6, true⟩,[186, 48, 221, 225, 23, 68],⟨areaIndex (2,6,7),true,(27691/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,9, false⟩,[187, 49, 222, 226, 41, 220],⟨areaIndex (2,7,9),true,(93949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[188, 50, 223, 227, 21, 182],⟨areaIndex (4,5,7),false,(99247/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[0, 215, 51, 7, 26, 226, 2],⟨areaIndex (2,6,8),true,(15267/100000)⟩⟩,
   .regular ⟨.polynomial 81,[5, 41, 7],⟨areaIndex (0,2,3),true,(559183/1000000)⟩⟩, .regular ⟨.polynomial 67,[6, 32, 230],⟨areaIndex (0,2,4),true,(757427/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[250, 12, 47],⟨areaIndex (0,4,7),true,(402521/1000000)⟩⟩, .regular ⟨.polynomial 48,[13, 14, 22],⟨areaIndex (0,7,8),true,(348203/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[8, 53, 233],⟨areaIndex (1,2,4),true,(511861/1000000)⟩⟩, .regular ⟨.polynomial 50,[234, 8, 50],⟨areaIndex (2,4,6),true,(24641/62500)⟩⟩,
   .regular ⟨.polynomial 82,[231, 8, 219],⟨areaIndex (2,8,9),true,(279949/1000000)⟩⟩, .regular ⟨.polynomial 2,[270, 248, 266, 57, 16],⟨areaIndex (0,1,9),true,(127979/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(127979/1000000)⟩, ⟨areaIndex (2,8,9),true,(279949/1000000)⟩, ⟨areaIndex (2,4,6),true,(24641/62500)⟩,
   ⟨areaIndex (1,2,4),true,(511861/1000000)⟩, ⟨areaIndex (0,7,8),true,(348203/1000000)⟩, ⟨areaIndex (0,4,7),true,(402521/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(757427/1000000)⟩, ⟨areaIndex (0,2,3),true,(559183/1000000)⟩, ⟨areaIndex (2,6,8),true,(15267/100000)⟩,
   ⟨areaIndex (4,5,7),false,(99247/200000)⟩, ⟨areaIndex (2,7,9),true,(93949/1000000)⟩, ⟨areaIndex (2,6,7),true,(27691/250000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 3,[7, 256, 6, 260, 211],⟨areaIndex (0,2,6),true,(32961/125000)⟩⟩, .regular ⟨.polynomial 83,[7, 250, 213, 41, 18],⟨areaIndex (0,4,9),true,(743763/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[56, 251, 60, 253, 209],⟨areaIndex (0,2,8),true,(21581/40000)⟩⟩, .regular ⟨.polynomial 84,[44, 252, 261, 64, 211],⟨areaIndex (0,3,8),true,(8021/20000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 237, 1, 241, 202],⟨areaIndex (0,2,7),true,(265473/1000000)⟩⟩, .regular ⟨.polynomial 85,[8, 13, 28, 39, 27],⟨areaIndex (1,2,8),true,(391031/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[9, 239, 0, 243, 204],⟨areaIndex (1,2,7),true,(184813/1000000)⟩⟩, .regular ⟨.polynomial 16,[9, 240, 244, 15, 205],⟨areaIndex (2,6,7),true,(2239/20000)⟩⟩,
   .regular ⟨.polynomial 70,[49, 249, 55, 156, 218],⟨areaIndex (2,3,4),true,(107029/500000)⟩⟩, .regular ⟨.polynomial 72,[50, 43, 49, 154, 225],⟨areaIndex (3,4,8),true,(23397/200000)⟩⟩,
   .regular ⟨.polynomial 72,[51, 44, 226, 204, 155],⟨areaIndex (0,4,8),true,(34567/250000)⟩⟩, .regular ⟨.polynomial 86,[267, 45, 0, 13, 227],⟨areaIndex (4,6,8),true,(113121/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(113121/1000000)⟩, ⟨areaIndex (0,4,8),true,(34567/250000)⟩, ⟨areaIndex (3,4,8),true,(23397/200000)⟩,
   ⟨areaIndex (2,3,4),true,(107029/500000)⟩, ⟨areaIndex (2,6,7),true,(2239/20000)⟩, ⟨areaIndex (1,2,7),true,(184813/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(391031/1000000)⟩, ⟨areaIndex (0,2,7),true,(265473/1000000)⟩, ⟨areaIndex (0,3,8),true,(8021/20000)⟩,
   ⟨areaIndex (0,2,8),true,(21581/40000)⟩, ⟨areaIndex (0,4,9),true,(743763/1000000)⟩, ⟨areaIndex (0,2,6),true,(32961/125000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 87,[268, 39, 30, 0, 40],⟨areaIndex (0,6,8),true,(20989/200000)⟩⟩, .regular ⟨.polynomial 73,[18, 246, 17, 250, 42],⟨areaIndex (4,7,8),true,(221331/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[251, 235, 247, 64, 203],⟨areaIndex (2,7,9),true,(47141/500000)⟩⟩, .regular ⟨.polynomial 89,[11, 237, 264, 242, 29],⟨areaIndex (3,8,9),true,(300741/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[50, 243, 250, 6, 216],⟨areaIndex (4,5,8),true,(21143/200000)⟩⟩, .regular ⟨.polynomial 21,[17, 18, 266, 265, 219],⟨areaIndex (0,2,9),true,(136287/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[255, 267, 251, 16, 207, 230, 216],⟨areaIndex (0,7,9),true,(158061/1000000)⟩⟩, .regular ⟨.polynomial 90,[10, 153, 60, 12, 25, 264, 66],⟨areaIndex (1,4,7),true,(256077/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[290, 257, 265, 26, 154, 11, 225],⟨areaIndex (0,3,7),true,(39879/250000)⟩⟩, .regular ⟨.polynomial 92,[281, 258, 39, 12, 0, 23, 237],⟨areaIndex (3,6,7),true,(119809/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[63, 257, 278, 263, 282, 260, 237],⟨areaIndex (3,4,6),true,(247583/1000000)⟩⟩, .regular ⟨.polynomial 25,[64, 258, 279, 264, 283, 261, 213],⟨areaIndex (0,2,5),true,(79057/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(79057/125000)⟩, ⟨areaIndex (3,4,6),true,(247583/1000000)⟩, ⟨areaIndex (3,6,7),true,(119809/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(39879/250000)⟩, ⟨areaIndex (1,4,7),true,(256077/1000000)⟩, ⟨areaIndex (0,7,9),true,(158061/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(136287/1000000)⟩, ⟨areaIndex (4,5,8),true,(21143/200000)⟩, ⟨areaIndex (3,8,9),true,(300741/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(47141/500000)⟩, ⟨areaIndex (4,7,8),true,(221331/1000000)⟩, ⟨areaIndex (0,6,8),true,(20989/200000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 27,[280, 198, 42, 262, 29, 259, 239],⟨areaIndex (4,6,7),true,(38511/200000)⟩⟩, .regular ⟨.polynomial 93,[66, 26, 14, 264, 219, 237, 234],⟨areaIndex (2,4,9),true,(91959/500000)⟩⟩,
   .regular ⟨.polynomial 76,[27, 282, 275, 28, 238, 46, 43],⟨areaIndex (4,6,9),true,(5117/12500)⟩⟩, .regular ⟨.polynomial 77,[28, 32, 276, 264, 239, 216, 44],⟨areaIndex (4,7,9),true,(183763/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[244, 69, 173],⟨areaIndex (0,2,3),false,(136483/200000)⟩⟩, .regular ⟨.polynomial 60,[24, 8, 44],⟨areaIndex (0,2,3),true,(17597/31250)⟩⟩,
   .regular ⟨.polynomial 61,[246, 6, 268],⟨areaIndex (0,4,5),true,(129171/250000)⟩⟩, .regular ⟨.polynomial 78,[26, 36, 268],⟨areaIndex (0,2,4),true,(380497/500000)⟩⟩,
   .regular ⟨.polynomial 63,[73, 242, 180],⟨areaIndex (0,4,5),false,(326433/500000)⟩⟩, .regular ⟨.polynomial 31,[293, 289, 10],⟨areaIndex (0,3,4),true,(433583/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[0, 243, 228],⟨areaIndex (0,4,8),false,(50999/200000)⟩⟩, .regular ⟨.polynomial 64,[1, 24, 229],⟨areaIndex (0,3,8),true,(410671/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(410671/1000000)⟩, ⟨areaIndex (0,4,8),false,(50999/200000)⟩, ⟨areaIndex (0,3,4),true,(433583/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(326433/500000)⟩, ⟨areaIndex (0,2,4),true,(380497/500000)⟩, ⟨areaIndex (0,4,5),true,(129171/250000)⟩,
   ⟨areaIndex (0,2,3),true,(17597/31250)⟩, ⟨areaIndex (0,2,3),false,(136483/200000)⟩, ⟨areaIndex (4,7,9),true,(183763/1000000)⟩,
   ⟨areaIndex (4,6,9),true,(5117/12500)⟩, ⟨areaIndex (2,4,9),true,(91959/500000)⟩, ⟨areaIndex (4,6,7),true,(38511/200000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 94,[0, 287, 263],⟨areaIndex (0,3,5),true,(375527/500000)⟩⟩, .regular ⟨.polynomial 95,[246, 286, 21],⟨areaIndex (0,3,9),true,(233671/500000)⟩⟩,
   .regular ⟨.polynomial 33,[294, 56, 13],⟨areaIndex (0,4,7),true,(50573/125000)⟩⟩, .regular ⟨.polynomial 79,[0, 20, 11],⟨areaIndex (0,4,9),true,(93301/125000)⟩⟩,
   .regular ⟨.polynomial 96,[58, 27, 67],⟨areaIndex (0,7,8),true,(174761/500000)⟩⟩, .regular ⟨.polynomial 97,[34, 286, 56],⟨areaIndex (1,2,3),true,(51991/125000)⟩⟩,
   .regular ⟨.polynomial 35,[35, 22, 279],⟨areaIndex (1,2,4),true,(53389/100000)⟩⟩, .regular ⟨.polynomial 36,[65, 278, 64],⟨areaIndex (2,4,5),false,(785167/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[78, 278, 27],⟨areaIndex (2,4,5),true,(43573/62500)⟩⟩, .regular ⟨.polynomial 37,[282, 37, 20],⟨areaIndex (2,4,6),true,(79501/200000)⟩⟩,
   .regular ⟨.polynomial 38,[283, 279, 32],⟨areaIndex (2,4,8),true,(407331/1000000)⟩⟩, .regular ⟨.polynomial 99,[280, 32, 268],⟨areaIndex (2,8,9),true,(140141/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(140141/500000)⟩, ⟨areaIndex (2,4,8),true,(407331/1000000)⟩, ⟨areaIndex (2,4,6),true,(79501/200000)⟩,
   ⟨areaIndex (2,4,5),true,(43573/62500)⟩, ⟨areaIndex (2,4,5),false,(785167/1000000)⟩, ⟨areaIndex (1,2,4),true,(53389/100000)⟩,
   ⟨areaIndex (1,2,3),true,(51991/125000)⟩, ⟨areaIndex (0,7,8),true,(174761/500000)⟩, ⟨areaIndex (0,4,9),true,(93301/125000)⟩,
   ⟨areaIndex (0,4,7),true,(50573/125000)⟩, ⟨areaIndex (0,3,9),true,(233671/500000)⟩, ⟨areaIndex (0,3,5),true,(375527/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 41,[31, 34, 272],⟨areaIndex (4,5,7),true,(210023/500000)⟩⟩, .regular ⟨.polynomial 43,[4],⟨areaIndex (2,3,4),false,(18927/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 6,0,2, true⟩,[266, 4, 306, 49, 266],⟨areaIndex (0,2,6),false,(319267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[267, 288, 12, 46, 267],⟨areaIndex (0,2,7),false,(78047/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,1,2, false⟩,[268, 289, 13, 47, 323, 9],⟨areaIndex (1,2,7),true,(185709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[268, 288, 78, 52, 12, 286, 277],⟨areaIndex (6,7,8),true,(2531/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,0,2, false⟩,[265, 31, 310, 314, 24, 22],⟨areaIndex (0,2,6),true,(66297/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,0,5, true⟩,[266, 32, 311, 315, 18, 24],⟨areaIndex (0,5,6),true,(2539/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,0,9, false⟩,[267, 33, 312, 316, 18, 16],⟨areaIndex (0,6,9),true,(243087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,2, false⟩,[268, 34, 313, 317, 328, 15, 14],⟨areaIndex (1,2,6),true,(30747/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,2,3, true⟩,[269, 35, 314, 318, 29, 8],⟨areaIndex (2,3,6),false,(11743/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,2,4, true⟩,[270, 36, 315, 319, 275, 50],⟨areaIndex (2,4,6),false,(221271/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,6),false,(221271/500000)⟩, ⟨areaIndex (2,3,6),false,(11743/25000)⟩, ⟨areaIndex (1,2,6),true,(30747/125000)⟩,
   ⟨areaIndex (0,6,9),true,(243087/1000000)⟩, ⟨areaIndex (0,5,6),true,(2539/10000)⟩, ⟨areaIndex (0,2,6),true,(66297/250000)⟩,
   ⟨areaIndex (6,7,8),true,(2531/20000)⟩, ⟨areaIndex (1,2,7),true,(185709/1000000)⟩, ⟨areaIndex (0,2,7),false,(78047/250000)⟩,
   ⟨areaIndex (0,2,6),false,(319267/1000000)⟩, ⟨areaIndex (2,3,4),false,(18927/62500)⟩, ⟨areaIndex (4,5,7),true,(210023/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 6,4,5, true⟩,[271, 37, 316, 320, 27, 208],⟨areaIndex (4,5,6),false,(433651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,4,8, true⟩,[272, 38, 317, 321, 26, 255],⟨areaIndex (4,6,8),false,(11571/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,0,8, true⟩,[270, 35, 5, 318, 51, 311],⟨areaIndex (0,6,8),true,(112177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[269, 78, 308, 10, 331, 8, 323],⟨areaIndex (0,6,7),true,(119611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,0,2, true⟩,[268, 291, 307, 308, 335, 35, 279],⟨areaIndex (0,2,8),false,(627117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[6, 43, 57, 80, 336, 335, 333],⟨areaIndex (0,1,7),true,(115851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[22, 17, 240, 303, 57, 307],⟨areaIndex (2,3,7),true,(70081/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, false⟩,[23, 50, 301, 20, 282, 34],⟨areaIndex (0,5,8),false,(327897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[266, 54, 301, 305, 36, 65],⟨areaIndex (0,2,7),true,(266203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[267, 55, 302, 306, 26, 63],⟨areaIndex (1,2,7),true,(94661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[268, 56, 303, 307, 25, 304],⟨areaIndex (2,5,7),true,(36427/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,6, true⟩,[269, 57, 304, 308, 25, 79],⟨areaIndex (2,6,7),true,(22523/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(22523/200000)⟩, ⟨areaIndex (2,5,7),true,(36427/200000)⟩, ⟨areaIndex (1,2,7),true,(94661/500000)⟩,
   ⟨areaIndex (0,2,7),true,(266203/1000000)⟩, ⟨areaIndex (0,5,8),false,(327897/1000000)⟩, ⟨areaIndex (2,3,7),true,(70081/500000)⟩,
   ⟨areaIndex (0,1,7),true,(115851/1000000)⟩, ⟨areaIndex (0,2,8),false,(627117/1000000)⟩, ⟨areaIndex (0,6,7),true,(119611/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(112177/1000000)⟩, ⟨areaIndex (4,6,8),false,(11571/62500)⟩, ⟨areaIndex (4,5,6),false,(433651/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,9, false⟩,[270, 58, 305, 309, 46, 24],⟨areaIndex (2,7,9),true,(95017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[271, 59, 306, 310, 29, 265],⟨areaIndex (4,5,7),false,(98601/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[0, 298, 60, 57, 28, 309, 2],⟨areaIndex (2,6,8),true,(154647/1000000)⟩⟩, .regular ⟨.polynomial 81,[6, 54, 8],⟨areaIndex (0,2,3),true,(565881/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[7, 37, 313],⟨areaIndex (0,2,4),true,(763787/1000000)⟩⟩, .regular ⟨.polynomial 45,[333, 13, 52],⟨areaIndex (0,4,7),true,(202583/500000)⟩⟩,
   .regular ⟨.polynomial 48,[14, 15, 24],⟨areaIndex (0,7,8),true,(179169/500000)⟩⟩, .regular ⟨.polynomial 68,[9, 59, 316],⟨areaIndex (1,2,4),true,(538399/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[33, 314, 63],⟨areaIndex (2,4,5),true,(141137/200000)⟩⟩, .regular ⟨.polynomial 50,[318, 9, 56],⟨areaIndex (2,4,6),true,(39817/100000)⟩⟩,
   .regular ⟨.polynomial 82,[315, 9, 303],⟨areaIndex (2,8,9),true,(281017/1000000)⟩⟩, .regular ⟨.polynomial 101,[354, 343, 351, 7, 32],⟨areaIndex (0,1,3),true,(95963/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(95963/500000)⟩, ⟨areaIndex (2,8,9),true,(281017/1000000)⟩, ⟨areaIndex (2,4,6),true,(39817/100000)⟩,
   ⟨areaIndex (2,4,5),true,(141137/200000)⟩, ⟨areaIndex (1,2,4),true,(538399/1000000)⟩, ⟨areaIndex (0,7,8),true,(179169/500000)⟩,
   ⟨areaIndex (0,4,7),true,(202583/500000)⟩, ⟨areaIndex (0,2,4),true,(763787/1000000)⟩, ⟨areaIndex (0,2,3),true,(565881/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(154647/1000000)⟩, ⟨areaIndex (4,5,7),false,(98601/200000)⟩, ⟨areaIndex (2,7,9),true,(95017/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 2,[355, 333, 351, 66, 19],⟨areaIndex (0,1,9),true,(64087/500000)⟩⟩, .regular ⟨.polynomial 3,[9, 341, 8, 345, 296],⟨areaIndex (0,2,6),true,(266303/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[9, 335, 298, 51, 21],⟨areaIndex (0,4,9),true,(375727/500000)⟩⟩, .regular ⟨.polynomial 51,[63, 336, 69, 338, 294],⟨areaIndex (0,2,8),true,(540131/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[348, 1, 50, 344, 299],⟨areaIndex (0,6,9),true,(122049/500000)⟩⟩, .regular ⟨.polynomial 84,[55, 338, 51, 78, 297],⟨areaIndex (0,3,8),true,(52219/125000)⟩⟩,
   .regular ⟨.polynomial 6,[346, 339, 79, 1, 298],⟨areaIndex (0,6,8),true,(112337/1000000)⟩⟩, .regular ⟨.polynomial 10,[14, 324, 3, 328, 289],⟨areaIndex (0,2,7),true,(266899/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[12, 17, 34, 45, 32],⟨areaIndex (1,2,8),true,(414549/1000000)⟩⟩, .regular ⟨.polynomial 13,[13, 326, 0, 330, 291],⟨areaIndex (1,2,7),true,(195059/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[85, 23, 335, 331, 50],⟨areaIndex (2,3,7),true,(140339/1000000)⟩⟩, .regular ⟨.polynomial 15,[14, 328, 332, 329, 293],⟨areaIndex (2,5,7),true,(91939/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(91939/500000)⟩, ⟨areaIndex (2,3,7),true,(140339/1000000)⟩, ⟨areaIndex (1,2,7),true,(195059/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(414549/1000000)⟩, ⟨areaIndex (0,2,7),true,(266899/1000000)⟩, ⟨areaIndex (0,6,8),true,(112337/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(52219/125000)⟩, ⟨areaIndex (0,6,9),true,(122049/500000)⟩, ⟨areaIndex (0,2,8),true,(540131/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(375727/500000)⟩, ⟨areaIndex (0,2,6),true,(266303/1000000)⟩, ⟨areaIndex (0,1,9),true,(64087/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 16,[14, 329, 333, 21, 294],⟨areaIndex (2,6,7),true,(28289/250000)⟩⟩, .regular ⟨.polynomial 70,[63, 338, 68, 245, 307],⟨areaIndex (2,3,4),true,(214673/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[64, 17, 65, 48, 314],⟨areaIndex (3,4,5),true,(133697/1000000)⟩⟩, .regular ⟨.polynomial 72,[65, 52, 64, 49, 315],⟨areaIndex (3,4,8),true,(122739/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[66, 53, 316, 294, 50],⟨areaIndex (0,4,8),true,(152207/1000000)⟩⟩, .regular ⟨.polynomial 73,[23, 334, 22, 338, 49],⟨areaIndex (4,7,8),true,(45489/200000)⟩⟩,
   .regular ⟨.polynomial 88,[339, 323, 335, 74, 291],⟨areaIndex (2,7,9),true,(95917/1000000)⟩⟩, .regular ⟨.polynomial 89,[13, 325, 352, 330, 35],⟨areaIndex (3,8,9),true,(315321/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[57, 331, 338, 4, 304],⟨areaIndex (4,5,8),true,(27271/250000)⟩⟩, .regular ⟨.polynomial 102,[5, 329, 332, 3, 297],⟨areaIndex (3,7,8),true,(227747/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[21, 23, 355, 354, 308],⟨areaIndex (0,2,9),true,(136547/1000000)⟩⟩, .regular ⟨.polynomial 23,[344, 356, 340, 20, 296, 319, 305],⟨areaIndex (0,7,9),true,(31927/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(31927/200000)⟩, ⟨areaIndex (0,2,9),true,(136547/1000000)⟩, ⟨areaIndex (3,7,8),true,(227747/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(27271/250000)⟩, ⟨areaIndex (3,8,9),true,(315321/1000000)⟩, ⟨areaIndex (2,7,9),true,(95917/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(45489/200000)⟩, ⟨areaIndex (0,4,8),true,(152207/1000000)⟩, ⟨areaIndex (3,4,8),true,(122739/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(133697/1000000)⟩, ⟨areaIndex (2,3,4),true,(214673/1000000)⟩, ⟨areaIndex (2,6,7),true,(28289/250000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 90,[10, 42, 74, 14, 31, 353, 79],⟨areaIndex (1,4,7),true,(264467/1000000)⟩⟩, .regular ⟨.polynomial 91,[25, 346, 354, 32, 43, 11, 314],⟨areaIndex (0,3,7),true,(20131/125000)⟩⟩,
   .regular ⟨.polynomial 92,[370, 347, 46, 12, 0, 28, 326],⟨areaIndex (3,6,7),true,(60789/500000)⟩⟩, .regular ⟨.polynomial 25,[77, 346, 367, 352, 371, 30, 326],⟨areaIndex (3,4,6),true,(249141/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[78, 347, 368, 353, 372, 31, 302],⟨areaIndex (0,2,5),true,(127287/200000)⟩⟩, .regular ⟨.polynomial 27,[369, 17, 49, 32, 35, 348, 328],⟨areaIndex (4,6,7),true,(48937/250000)⟩⟩,
   .regular ⟨.polynomial 93,[80, 31, 13, 353, 308, 326, 323],⟨areaIndex (2,4,9),true,(93687/500000)⟩⟩, .regular ⟨.polynomial 76,[32, 371, 364, 33, 327, 53, 50],⟨areaIndex (4,6,9),true,(414213/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[33, 38, 365, 353, 328, 305, 51],⟨areaIndex (4,7,9),true,(7431/40000)⟩⟩, .regular ⟨.polynomial 103,[33, 338, 362, 366, 51, 13, 319],⟨areaIndex (0,3,7),true,(161477/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[334, 84, 68],⟨areaIndex (0,2,3),false,(679021/1000000)⟩⟩, .regular ⟨.polynomial 60,[27, 1, 24],⟨areaIndex (0,2,3),true,(113743/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(113743/200000)⟩, ⟨areaIndex (0,2,3),false,(679021/1000000)⟩, ⟨areaIndex (0,3,7),true,(161477/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(7431/40000)⟩, ⟨areaIndex (4,6,9),true,(414213/1000000)⟩, ⟨areaIndex (2,4,9),true,(93687/500000)⟩,
   ⟨areaIndex (4,6,7),true,(48937/250000)⟩, ⟨areaIndex (0,2,5),true,(127287/200000)⟩, ⟨areaIndex (3,4,6),true,(249141/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(60789/500000)⟩, ⟨areaIndex (0,3,7),true,(20131/125000)⟩, ⟨areaIndex (1,4,7),true,(264467/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 61,[336, 7, 39],⟨areaIndex (0,4,5),true,(133087/250000)⟩⟩, .regular ⟨.polynomial 78,[29, 43, 358],⟨areaIndex (0,2,4),true,(153013/200000)⟩⟩,
   .regular ⟨.polynomial 63,[88, 332, 270],⟨areaIndex (0,4,5),false,(4079/6250)⟩⟩, .regular ⟨.polynomial 31,[383, 379, 11],⟨areaIndex (0,3,4),true,(435141/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[0, 333, 318],⟨areaIndex (0,4,8),false,(253437/1000000)⟩⟩, .regular ⟨.polynomial 64,[1, 24, 319],⟨areaIndex (0,3,8),true,(53271/125000)⟩⟩,
   .regular ⟨.polynomial 94,[0, 377, 353],⟨areaIndex (0,3,5),true,(766551/1000000)⟩⟩, .regular ⟨.polynomial 95,[336, 376, 23],⟨areaIndex (0,3,9),true,(240961/500000)⟩⟩,
   .regular ⟨.polynomial 33,[384, 64, 14],⟨areaIndex (0,4,7),true,(408359/1000000)⟩⟩, .regular ⟨.polynomial 79,[0, 21, 12],⟨areaIndex (0,4,9),true,(753769/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[66, 39, 76],⟨areaIndex (0,7,8),true,(179249/500000)⟩⟩, .regular ⟨.polynomial 97,[37, 376, 36],⟨areaIndex (1,2,3),true,(214199/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(214199/500000)⟩, ⟨areaIndex (0,7,8),true,(179249/500000)⟩, ⟨areaIndex (0,4,9),true,(753769/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(408359/1000000)⟩, ⟨areaIndex (0,3,9),true,(240961/500000)⟩, ⟨areaIndex (0,3,5),true,(766551/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(53271/125000)⟩, ⟨areaIndex (0,4,8),false,(253437/1000000)⟩, ⟨areaIndex (0,3,4),true,(435141/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(4079/6250)⟩, ⟨areaIndex (0,2,4),true,(153013/200000)⟩, ⟨areaIndex (0,4,5),true,(133087/250000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 35,[38, 23, 369],⟨areaIndex (1,2,4),true,(276263/500000)⟩⟩, .regular ⟨.polynomial 65,[38, 366, 27],⟨areaIndex (2,3,8),true,(230543/500000)⟩⟩,
   .regular ⟨.polynomial 36,[74, 369, 73],⟨areaIndex (2,4,5),false,(783193/1000000)⟩⟩, .regular ⟨.polynomial 98,[88, 369, 30],⟨areaIndex (2,4,5),true,(354527/500000)⟩⟩,
   .regular ⟨.polynomial 37,[373, 39, 22],⟨areaIndex (2,4,6),true,(25119/62500)⟩⟩, .regular ⟨.polynomial 38,[374, 370, 35],⟨areaIndex (2,4,8),true,(82689/200000)⟩⟩,
   .regular ⟨.polynomial 99,[371, 35, 359],⟨areaIndex (2,8,9),true,(281917/1000000)⟩⟩, .regular ⟨.polynomial 41,[34, 37, 363],⟨areaIndex (4,5,7),true,(429529/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[41],⟨areaIndex (2,3,5),false,(866303/1000000)⟩⟩, .regular ⟨.polynomial 43,[5],⟨areaIndex (2,3,4),false,(145473/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 6,0,2, true⟩,[358, 5, 398, 56, 358],⟨areaIndex (0,2,6),false,(78717/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[359, 380, 14, 51, 359],⟨areaIndex (0,2,7),false,(308413/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(308413/1000000)⟩, ⟨areaIndex (0,2,6),false,(78717/250000)⟩, ⟨areaIndex (2,3,4),false,(145473/500000)⟩,
   ⟨areaIndex (2,3,5),false,(866303/1000000)⟩, ⟨areaIndex (4,5,7),true,(429529/1000000)⟩, ⟨areaIndex (2,8,9),true,(281917/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(82689/200000)⟩, ⟨areaIndex (2,4,6),true,(25119/62500)⟩, ⟨areaIndex (2,4,5),true,(354527/500000)⟩,
   ⟨areaIndex (2,4,5),false,(783193/1000000)⟩, ⟨areaIndex (2,3,8),true,(230543/500000)⟩, ⟨areaIndex (1,2,4),true,(276263/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[359, 379, 88, 58, 13, 377, 368],⟨areaIndex (6,7,8),true,(31931/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,0,2, false⟩,[356, 33, 401, 405, 25, 23],⟨areaIndex (0,2,6),true,(267127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,0,5, true⟩,[357, 34, 402, 406, 19, 25],⟨areaIndex (0,5,6),true,(260141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,0,9, false⟩,[358, 35, 403, 407, 19, 17],⟨areaIndex (0,6,9),true,(123741/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,1,2, false⟩,[359, 36, 404, 408, 419, 16, 15],⟨areaIndex (1,2,6),true,(126103/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,2,3, true⟩,[360, 37, 405, 409, 30, 7],⟨areaIndex (2,3,6),false,(93061/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,2,4, true⟩,[361, 38, 406, 410, 366, 52],⟨areaIndex (2,4,6),false,(221209/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,4,5, true⟩,[362, 39, 407, 411, 28, 299],⟨areaIndex (4,5,6),false,(86703/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,0,8, true⟩,[360, 36, 4, 408, 51, 401],⟨areaIndex (0,6,8),true,(58407/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[359, 58, 398, 59, 421, 7, 413],⟨areaIndex (0,6,7),true,(119911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[13, 381, 388, 20, 34, 364],⟨areaIndex (0,3,8),false,(525471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[5, 44, 58, 60, 426, 71, 423],⟨areaIndex (0,1,7),true,(117057/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(117057/1000000)⟩, ⟨areaIndex (0,3,8),false,(525471/1000000)⟩, ⟨areaIndex (0,6,7),true,(119911/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(58407/500000)⟩, ⟨areaIndex (4,5,6),false,(86703/200000)⟩, ⟨areaIndex (2,4,6),false,(221209/500000)⟩,
   ⟨areaIndex (2,3,6),false,(93061/200000)⟩, ⟨areaIndex (1,2,6),true,(126103/500000)⟩, ⟨areaIndex (0,6,9),true,(123741/500000)⟩,
   ⟨areaIndex (0,5,6),true,(260141/1000000)⟩, ⟨areaIndex (0,2,6),true,(267127/1000000)⟩, ⟨areaIndex (6,7,8),true,(31931/250000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[21, 16, 60, 393, 58, 397],⟨areaIndex (2,3,7),true,(70657/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, false⟩,[22, 52, 391, 19, 372, 34],⟨areaIndex (0,5,8),false,(12853/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[356, 56, 391, 395, 36, 70],⟨areaIndex (0,2,7),true,(267161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,4, false⟩,[357, 57, 392, 396, 375, 58],⟨areaIndex (0,4,7),false,(55889/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[358, 58, 393, 397, 27, 67],⟨areaIndex (1,2,7),true,(197951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[359, 59, 394, 398, 25, 395],⟨areaIndex (2,5,7),true,(23071/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,6, true⟩,[360, 60, 395, 399, 25, 87],⟨areaIndex (2,6,7),true,(356/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,9, false⟩,[361, 61, 396, 400, 48, 24],⟨areaIndex (2,7,9),true,(96059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[362, 62, 397, 401, 29, 356],⟨areaIndex (4,5,7),false,(491839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[0, 389, 63, 60, 28, 400, 2],⟨areaIndex (2,6,8),true,(156049/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[7, 48, 9],⟨areaIndex (0,2,3),true,(17811/31250)⟩⟩, .regular ⟨.polynomial 67,[8, 38, 404],⟨areaIndex (0,2,4),true,(19213/25000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(19213/25000)⟩, ⟨areaIndex (0,2,3),true,(17811/31250)⟩, ⟨areaIndex (2,6,8),true,(156049/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(491839/1000000)⟩, ⟨areaIndex (2,7,9),true,(96059/1000000)⟩, ⟨areaIndex (2,6,7),true,(356/3125)⟩,
   ⟨areaIndex (2,5,7),true,(23071/125000)⟩, ⟨areaIndex (1,2,7),true,(197951/1000000)⟩, ⟨areaIndex (0,4,7),false,(55889/125000)⟩,
   ⟨areaIndex (0,2,7),true,(267161/1000000)⟩, ⟨areaIndex (0,5,8),false,(12853/40000)⟩, ⟨areaIndex (2,3,7),true,(70657/500000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 45,[424, 14, 54],⟨areaIndex (0,4,7),true,(408659/1000000)⟩⟩, .regular ⟨.polynomial 45,[9, 425, 15],⟨areaIndex (4,6,7),false,(234201/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[16, 17, 25],⟨areaIndex (0,7,8),true,(364449/1000000)⟩⟩, .regular ⟨.polynomial 68,[10, 62, 408],⟨areaIndex (1,2,4),true,(277709/500000)⟩⟩,
   .regular ⟨.polynomial 100,[34, 406, 67],⟨areaIndex (2,4,5),true,(22349/31250)⟩⟩, .regular ⟨.polynomial 50,[410, 10, 59],⟨areaIndex (2,4,6),true,(100667/250000)⟩⟩,
   .regular ⟨.polynomial 82,[407, 10, 395],⟨areaIndex (2,8,9),true,(282059/1000000)⟩⟩, .regular ⟨.polynomial 101,[446, 435, 443, 8, 32],⟨areaIndex (0,1,3),true,(19581/100000)⟩⟩,
   .regular ⟨.polynomial 3,[9, 432, 8, 436, 387],⟨areaIndex (0,2,6),true,(268067/1000000)⟩⟩, .regular ⟨.polynomial 51,[64, 426, 70, 428, 384],⟨areaIndex (0,2,8),true,(1698/3125)⟩⟩,
   .regular ⟨.polynomial 84,[54, 427, 50, 77, 386],⟨areaIndex (0,3,8),true,(428969/1000000)⟩⟩, .regular ⟨.polynomial 10,[11, 412, 1, 416, 377],⟨areaIndex (0,2,7),true,(268529/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(268529/1000000)⟩, ⟨areaIndex (0,3,8),true,(428969/1000000)⟩, ⟨areaIndex (0,2,8),true,(1698/3125)⟩,
   ⟨areaIndex (0,2,6),true,(268067/1000000)⟩, ⟨areaIndex (0,1,3),true,(19581/100000)⟩, ⟨areaIndex (2,8,9),true,(282059/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(100667/250000)⟩, ⟨areaIndex (2,4,5),true,(22349/31250)⟩, ⟨areaIndex (1,2,4),true,(277709/500000)⟩,
   ⟨areaIndex (0,7,8),true,(364449/1000000)⟩, ⟨areaIndex (4,6,7),false,(234201/1000000)⟩, ⟨areaIndex (0,4,7),true,(408659/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 85,[8, 14, 31, 42, 29],⟨areaIndex (1,2,8),true,(86319/200000)⟩⟩, .regular ⟨.polynomial 13,[9, 414, 0, 418, 379],⟨areaIndex (1,2,7),true,(12627/62500)⟩⟩,
   .regular ⟨.polynomial 14,[84, 20, 423, 419, 47],⟨areaIndex (2,3,7),true,(141503/1000000)⟩⟩, .regular ⟨.polynomial 15,[10, 416, 420, 417, 381],⟨areaIndex (2,5,7),true,(185819/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 417, 421, 18, 382],⟨areaIndex (2,6,7),true,(28591/250000)⟩⟩, .regular ⟨.polynomial 70,[61, 426, 66, 333, 395],⟨areaIndex (2,3,4),true,(43371/200000)⟩⟩,
   .regular ⟨.polynomial 71,[62, 13, 63, 44, 402],⟨areaIndex (3,4,5),true,(74907/500000)⟩⟩, .regular ⟨.polynomial 72,[63, 49, 62, 45, 403],⟨areaIndex (3,4,8),true,(131111/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[64, 50, 404, 382, 46],⟨areaIndex (0,4,8),true,(679/4000)⟩⟩, .regular ⟨.polynomial 86,[445, 51, 0, 15, 405],⟨areaIndex (4,6,8),true,(131893/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[43, 424, 441, 425, 405],⟨areaIndex (5,6,8),true,(6427/62500)⟩⟩, .regular ⟨.polynomial 87,[447, 46, 37, 1, 21],⟨areaIndex (0,6,8),true,(118247/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(118247/1000000)⟩, ⟨areaIndex (5,6,8),true,(6427/62500)⟩, ⟨areaIndex (4,6,8),true,(131893/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(679/4000)⟩, ⟨areaIndex (3,4,8),true,(131111/1000000)⟩, ⟨areaIndex (3,4,5),true,(74907/500000)⟩,
   ⟨areaIndex (2,3,4),true,(43371/200000)⟩, ⟨areaIndex (2,6,7),true,(28591/250000)⟩, ⟨areaIndex (2,5,7),true,(185819/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(141503/1000000)⟩, ⟨areaIndex (1,2,7),true,(12627/62500)⟩, ⟨areaIndex (1,2,8),true,(86319/200000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 73,[23, 425, 21, 429, 48],⟨areaIndex (4,7,8),true,(373/1600)⟩⟩, .regular ⟨.polynomial 88,[430, 414, 426, 76, 382],⟨areaIndex (2,7,9),true,(48307/500000)⟩⟩,
   .regular ⟨.polynomial 89,[15, 416, 443, 421, 36],⟨areaIndex (3,8,9),true,(325017/1000000)⟩⟩, .regular ⟨.polynomial 74,[57, 422, 429, 7, 395],⟨areaIndex (4,5,8),true,(14119/125000)⟩⟩,
   .regular ⟨.polynomial 102,[8, 420, 423, 3, 388],⟨areaIndex (3,7,8),true,(118443/500000)⟩⟩, .regular ⟨.polynomial 90,[11, 41, 73, 15, 29, 442, 78],⟨areaIndex (1,4,7),true,(272111/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[22, 435, 443, 30, 42, 12, 403],⟨areaIndex (0,3,7),true,(162911/1000000)⟩⟩, .regular ⟨.polynomial 92,[459, 436, 45, 13, 0, 25, 415],⟨areaIndex (3,6,7),true,(123801/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[76, 435, 456, 441, 460, 27, 415],⟨areaIndex (3,4,6),true,(50117/200000)⟩⟩, .regular ⟨.polynomial 25,[77, 436, 457, 442, 461, 28, 391],⟨areaIndex (0,2,5),true,(160031/250000)⟩⟩,
   .regular ⟨.polynomial 27,[458, 18, 48, 29, 33, 437, 417],⟨areaIndex (4,6,7),true,(39671/200000)⟩⟩, .regular ⟨.polynomial 93,[79, 28, 14, 442, 397, 415, 48],⟨areaIndex (2,4,9),true,(96431/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(96431/500000)⟩, ⟨areaIndex (4,6,7),true,(39671/200000)⟩, ⟨areaIndex (0,2,5),true,(160031/250000)⟩,
   ⟨areaIndex (3,4,6),true,(50117/200000)⟩, ⟨areaIndex (3,6,7),true,(123801/1000000)⟩, ⟨areaIndex (0,3,7),true,(162911/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(272111/1000000)⟩, ⟨areaIndex (3,7,8),true,(118443/500000)⟩, ⟨areaIndex (4,5,8),true,(14119/125000)⟩,
   ⟨areaIndex (3,8,9),true,(325017/1000000)⟩, ⟨areaIndex (2,7,9),true,(48307/500000)⟩, ⟨areaIndex (4,7,8),true,(373/1600)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 104,[85, 406, 475, 9, 28, 29, 453],⟨areaIndex (1,2,3),false,(298713/500000)⟩⟩, .regular ⟨.polynomial 103,[29, 426, 450, 454, 49, 10, 407],⟨areaIndex (0,3,7),true,(6561/40000)⟩⟩,
   .regular ⟨.polynomial 59,[422, 82, 64],⟨areaIndex (0,2,3),false,(665577/1000000)⟩⟩, .regular ⟨.polynomial 60,[27, 1, 24],⟨areaIndex (0,2,3),true,(574057/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[424, 6, 35],⟨areaIndex (0,4,5),true,(6819/12500)⟩⟩, .regular ⟨.polynomial 78,[29, 40, 446],⟨areaIndex (0,2,4),true,(192547/250000)⟩⟩,
   .regular ⟨.polynomial 63,[86, 420, 358],⟨areaIndex (0,4,5),false,(325541/500000)⟩⟩, .regular ⟨.polynomial 31,[471, 467, 10],⟨areaIndex (0,3,4),true,(87317/200000)⟩⟩,
   .regular ⟨.polynomial 64,[0, 23, 406],⟨areaIndex (0,3,8),true,(89031/200000)⟩⟩, .regular ⟨.polynomial 94,[0, 464, 440],⟨areaIndex (0,3,5),true,(392769/500000)⟩⟩,
   .regular ⟨.polynomial 33,[470, 60, 11],⟨areaIndex (0,4,7),true,(205633/500000)⟩⟩, .regular ⟨.polynomial 96,[61, 23, 70],⟨areaIndex (0,7,8),true,(182941/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(182941/500000)⟩, ⟨areaIndex (0,4,7),true,(205633/500000)⟩, ⟨areaIndex (0,3,5),true,(392769/500000)⟩,
   ⟨areaIndex (0,3,8),true,(89031/200000)⟩, ⟨areaIndex (0,3,4),true,(87317/200000)⟩, ⟨areaIndex (0,4,5),false,(325541/500000)⟩,
   ⟨areaIndex (0,2,4),true,(192547/250000)⟩, ⟨areaIndex (0,4,5),true,(6819/12500)⟩, ⟨areaIndex (0,2,3),true,(574057/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(665577/1000000)⟩, ⟨areaIndex (0,3,7),true,(6561/40000)⟩, ⟨areaIndex (1,2,3),false,(298713/500000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 97,[34, 461, 33],⟨areaIndex (1,2,3),true,(87307/200000)⟩⟩, .regular ⟨.polynomial 35,[35, 19, 454],⟨areaIndex (1,2,4),true,(567143/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[35, 451, 21],⟨areaIndex (2,3,8),true,(471389/1000000)⟩⟩, .regular ⟨.polynomial 36,[68, 454, 67],⟨areaIndex (2,4,5),false,(782933/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[47, 69, 455],⟨areaIndex (4,5,6),true,(1463/4000)⟩⟩, .regular ⟨.polynomial 98,[83, 455, 25],⟨areaIndex (2,4,5),true,(179759/250000)⟩⟩,
   .regular ⟨.polynomial 37,[459, 37, 19],⟨areaIndex (2,4,6),true,(405719/1000000)⟩⟩, .regular ⟨.polynomial 38,[460, 456, 30],⟨areaIndex (2,4,8),true,(3353/8000)⟩⟩,
   .regular ⟨.polynomial 99,[457, 30, 445],⟨areaIndex (2,8,9),true,(141307/500000)⟩⟩, .regular ⟨.polynomial 105,[24, 419, 35],⟨areaIndex (3,6,8),true,(110649/500000)⟩⟩,
   .regular ⟨.polynomial 106,[453, 0, 35],⟨areaIndex (3,5,6),true,(41713/100000)⟩⟩, .regular ⟨.polynomial 107,[454, 32, 449],⟨areaIndex (3,5,9),true,(511017/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(511017/1000000)⟩, ⟨areaIndex (3,5,6),true,(41713/100000)⟩, ⟨areaIndex (3,6,8),true,(110649/500000)⟩,
   ⟨areaIndex (2,8,9),true,(141307/500000)⟩, ⟨areaIndex (2,4,8),true,(3353/8000)⟩, ⟨areaIndex (2,4,6),true,(405719/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(179759/250000)⟩, ⟨areaIndex (4,5,6),true,(1463/4000)⟩, ⟨areaIndex (2,4,5),false,(782933/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(471389/1000000)⟩, ⟨areaIndex (1,2,4),true,(567143/1000000)⟩, ⟨areaIndex (1,2,3),true,(87307/200000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 41,[32, 35, 452],⟨areaIndex (4,5,7),true,(439077/1000000)⟩⟩, .regular ⟨.polynomial 80,[42],⟨areaIndex (2,3,5),false,(425093/500000)⟩⟩,
   .regular ⟨.polynomial 43,[8],⟨areaIndex (2,3,4),false,(70241/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 6,0,2, true⟩,[447, 8, 487, 54, 447],⟨areaIndex (0,2,6),false,(311053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[448, 469, 17, 52, 448],⟨areaIndex (0,2,7),false,(152753/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[448, 468, 86, 56, 17, 466, 457],⟨areaIndex (6,7,8),true,(12869/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,0,2, false⟩,[445, 33, 490, 494, 26, 24],⟨areaIndex (0,2,6),true,(269223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,0,8, true⟩,[446, 34, 491, 495, 22, 46],⟨areaIndex (0,6,8),true,(7697/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,1,2, false⟩,[447, 35, 492, 496, 507, 19, 18],⟨areaIndex (1,2,6),true,(256763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,2,3, true⟩,[448, 36, 493, 497, 30, 6],⟨areaIndex (2,3,6),false,(455247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,2,4, true⟩,[449, 37, 494, 498, 454, 52],⟨areaIndex (2,4,6),false,(441981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[34, 56, 484, 57, 507, 4, 499],⟨areaIndex (0,6,7),true,(7527/62500)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(7527/62500)⟩, ⟨areaIndex (2,4,6),false,(441981/1000000)⟩, ⟨areaIndex (2,3,6),false,(455247/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(256763/1000000)⟩, ⟨areaIndex (0,6,8),true,(7697/62500)⟩, ⟨areaIndex (0,2,6),true,(269223/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(12869/100000)⟩, ⟨areaIndex (0,2,7),false,(152753/500000)⟩, ⟨areaIndex (0,2,6),false,(311053/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(70241/250000)⟩, ⟨areaIndex (2,3,5),false,(425093/500000)⟩, ⟨areaIndex (4,5,7),true,(439077/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,4, true⟩,[10, 467, 474, 21, 30, 28, 29],⟨areaIndex (0,4,8),false,(249163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[11, 468, 475, 22, 39, 27],⟨areaIndex (0,5,8),true,(248013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,5,6, false⟩,[12, 469, 476, 23, 477, 15],⟨areaIndex (5,6,8),true,(6543/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[5, 43, 58, 60, 514, 67, 511],⟨areaIndex (0,1,7),true,(118827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[24, 15, 60, 481, 58, 485],⟨areaIndex (2,3,7),true,(142411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, false⟩,[25, 49, 479, 21, 460, 34],⟨areaIndex (0,5,8),false,(157827/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[444, 53, 479, 483, 36, 68],⟨areaIndex (0,2,7),true,(26887/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,4, false⟩,[445, 54, 480, 484, 463, 58],⟨areaIndex (0,4,7),false,(443521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[446, 55, 481, 485, 30, 67],⟨areaIndex (1,2,7),true,(12777/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[447, 56, 482, 486, 27, 483],⟨areaIndex (2,5,7),true,(186611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,6, true⟩,[448, 57, 483, 487, 27, 84],⟨areaIndex (2,6,7),true,(28747/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,9, false⟩,[449, 58, 484, 488, 47, 26],⟨areaIndex (2,7,9),true,(3893/40000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(3893/40000)⟩, ⟨areaIndex (2,6,7),true,(28747/250000)⟩, ⟨areaIndex (2,5,7),true,(186611/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(12777/62500)⟩, ⟨areaIndex (0,4,7),false,(443521/1000000)⟩, ⟨areaIndex (0,2,7),true,(26887/100000)⟩,
   ⟨areaIndex (0,5,8),false,(157827/500000)⟩, ⟨areaIndex (2,3,7),true,(142411/1000000)⟩, ⟨areaIndex (0,1,7),true,(118827/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(6543/62500)⟩, ⟨areaIndex (0,5,8),true,(248013/1000000)⟩, ⟨areaIndex (0,4,8),false,(249163/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[450, 59, 485, 489, 22, 65, 445],⟨areaIndex (3,5,7),false,(498227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,8, true⟩,[451, 60, 486, 490, 453, 65],⟨areaIndex (3,7,8),false,(61257/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[452, 61, 487, 491, 34, 446],⟨areaIndex (4,5,7),false,(245843/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,5,6, false⟩,[453, 62, 488, 492, 490, 34, 12],⟨areaIndex (5,6,7),true,(151221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,3, true⟩,[3, 480, 59, 483, 466, 50],⟨areaIndex (0,3,8),false,(258877/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[4, 481, 60, 484, 30, 1],⟨areaIndex (5,6,8),true,(106089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[3, 482, 65, 62, 35, 493, 7],⟨areaIndex (2,6,8),true,(393/2500)⟩⟩, .regular ⟨.polynomial 81,[12, 53, 14],⟨areaIndex (0,2,3),true,(287653/500000)⟩⟩,
   .regular ⟨.polynomial 67,[13, 45, 497],⟨areaIndex (0,2,4),true,(48321/62500)⟩⟩, .regular ⟨.polynomial 108,[48, 19, 488],⟨areaIndex (0,3,5),true,(98271/125000)⟩⟩,
   .regular ⟨.polynomial 45,[518, 22, 59],⟨areaIndex (0,4,7),true,(411787/1000000)⟩⟩, .regular ⟨.polynomial 45,[15, 519, 23],⟨areaIndex (4,6,7),false,(230089/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,6,7),false,(230089/1000000)⟩, ⟨areaIndex (0,4,7),true,(411787/1000000)⟩, ⟨areaIndex (0,3,5),true,(98271/125000)⟩,
   ⟨areaIndex (0,2,4),true,(48321/62500)⟩, ⟨areaIndex (0,2,3),true,(287653/500000)⟩, ⟨areaIndex (2,6,8),true,(393/2500)⟩,
   ⟨areaIndex (5,6,8),true,(106089/1000000)⟩, ⟨areaIndex (0,3,8),false,(258877/500000)⟩, ⟨areaIndex (5,6,7),true,(151221/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(245843/500000)⟩, ⟨areaIndex (3,7,8),false,(61257/200000)⟩, ⟨areaIndex (3,5,7),false,(498227/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 48,[24, 28, 30],⟨areaIndex (0,7,8),true,(186137/500000)⟩⟩, .regular ⟨.polynomial 68,[16, 67, 502],⟨areaIndex (1,2,4),true,(569543/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[42, 500, 70],⟨areaIndex (2,4,5),true,(181179/250000)⟩⟩, .regular ⟨.polynomial 50,[504, 16, 64],⟨areaIndex (2,4,6),true,(406343/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[501, 16, 489],⟨areaIndex (2,8,9),true,(11333/40000)⟩⟩, .regular ⟨.polynomial 109,[496, 43, 11],⟨areaIndex (3,5,6),true,(420387/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[541, 530, 538, 10, 38],⟨areaIndex (0,1,3),true,(199813/1000000)⟩⟩, .regular ⟨.polynomial 3,[11, 527, 10, 531, 482],⟨areaIndex (0,2,6),true,(270063/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 528, 532, 63, 483],⟨areaIndex (0,5,6),true,(66677/250000)⟩⟩, .regular ⟨.polynomial 85,[7, 14, 36, 49, 34],⟨areaIndex (1,2,8),true,(89211/200000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 507, 0, 511, 472],⟨areaIndex (1,2,7),true,(207883/1000000)⟩⟩, .regular ⟨.polynomial 14,[89, 25, 516, 512, 55],⟨areaIndex (2,3,7),true,(14263/100000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(14263/100000)⟩, ⟨areaIndex (1,2,7),true,(207883/1000000)⟩, ⟨areaIndex (1,2,8),true,(89211/200000)⟩,
   ⟨areaIndex (0,5,6),true,(66677/250000)⟩, ⟨areaIndex (0,2,6),true,(270063/1000000)⟩, ⟨areaIndex (0,1,3),true,(199813/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(420387/1000000)⟩, ⟨areaIndex (2,8,9),true,(11333/40000)⟩, ⟨areaIndex (2,4,6),true,(406343/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(181179/250000)⟩, ⟨areaIndex (1,2,4),true,(569543/1000000)⟩, ⟨areaIndex (0,7,8),true,(186137/500000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 15,[9, 509, 513, 510, 474],⟨areaIndex (2,5,7),true,(93887/500000)⟩⟩, .regular ⟨.polynomial 16,[9, 510, 514, 18, 475],⟨areaIndex (2,6,7),true,(115351/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[66, 11, 67, 47, 494],⟨areaIndex (3,4,5),true,(164823/1000000)⟩⟩, .regular ⟨.polynomial 71,[67, 12, 495, 427, 68],⟨areaIndex (2,3,4),true,(13957/62500)⟩⟩,
   .regular ⟨.polynomial 72,[68, 56, 39, 49, 496],⟨areaIndex (3,4,8),true,(69759/500000)⟩⟩, .regular ⟨.polynomial 72,[69, 57, 497, 475, 50],⟨areaIndex (0,4,8),true,(46683/250000)⟩⟩,
   .regular ⟨.polynomial 86,[538, 58, 0, 14, 498],⟨areaIndex (4,6,8),true,(141837/1000000)⟩⟩, .regular ⟨.polynomial 19,[53, 475, 517, 4, 16],⟨areaIndex (3,5,8),false,(61971/500000)⟩⟩,
   .regular ⟨.polynomial 110,[14, 508, 511, 28, 31],⟨areaIndex (5,6,8),true,(106697/1000000)⟩⟩, .regular ⟨.polynomial 87,[541, 51, 45, 2, 21],⟨areaIndex (0,6,8),true,(63127/500000)⟩⟩,
   .regular ⟨.polynomial 73,[23, 519, 21, 523, 475],⟨areaIndex (0,2,7),true,(271731/1000000)⟩⟩, .regular ⟨.polynomial 73,[24, 520, 22, 524, 54],⟨areaIndex (4,7,8),true,(119339/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(119339/500000)⟩, ⟨areaIndex (0,2,7),true,(271731/1000000)⟩, ⟨areaIndex (0,6,8),true,(63127/500000)⟩,
   ⟨areaIndex (5,6,8),true,(106697/1000000)⟩, ⟨areaIndex (3,5,8),false,(61971/500000)⟩, ⟨areaIndex (4,6,8),true,(141837/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(46683/250000)⟩, ⟨areaIndex (3,4,8),true,(69759/500000)⟩, ⟨areaIndex (2,3,4),true,(13957/62500)⟩,
   ⟨areaIndex (3,4,5),true,(164823/1000000)⟩, ⟨areaIndex (2,6,7),true,(115351/1000000)⟩, ⟨areaIndex (2,5,7),true,(93887/500000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 111,[75, 512, 23, 515, 34],⟨areaIndex (0,5,8),true,(248203/1000000)⟩⟩, .regular ⟨.polynomial 89,[76, 511, 538, 516, 43],⟨areaIndex (3,8,9),true,(537/1600)⟩⟩,
   .regular ⟨.polynomial 74,[66, 517, 524, 9, 490],⟨areaIndex (4,5,8),true,(2919/25000)⟩⟩, .regular ⟨.polynomial 102,[10, 515, 518, 3, 483],⟨areaIndex (3,7,8),true,(49193/200000)⟩⟩,
   .regular ⟨.polynomial 25,[80, 527, 548, 533, 552, 25, 507],⟨areaIndex (3,4,6),true,(126011/500000)⟩⟩, .regular ⟨.polynomial 25,[81, 528, 549, 534, 553, 26, 483],⟨areaIndex (0,2,5),true,(643797/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[550, 17, 54, 27, 31, 529, 509],⟨areaIndex (4,6,7),true,(201161/1000000)⟩⟩, .regular ⟨.polynomial 93,[83, 26, 13, 534, 489, 507, 38],⟨areaIndex (2,4,9),true,(200641/1000000)⟩⟩,
   .regular ⟨.polynomial 112,[72, 68, 27, 17, 0, 523, 66],⟨areaIndex (4,8,9),true,(82199/250000)⟩⟩, .regular ⟨.polynomial 104,[90, 499, 568, 7, 26, 28, 546],⟨areaIndex (1,2,3),false,(579747/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[27, 519, 543, 547, 54, 8, 500],⟨areaIndex (0,3,7),true,(167023/1000000)⟩⟩, .regular ⟨.polynomial 59,[515, 87, 68],⟨areaIndex (0,2,3),false,(654151/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(654151/1000000)⟩, ⟨areaIndex (0,3,7),true,(167023/1000000)⟩, ⟨areaIndex (1,2,3),false,(579747/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(82199/250000)⟩, ⟨areaIndex (2,4,9),true,(200641/1000000)⟩, ⟨areaIndex (4,6,7),true,(201161/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(643797/1000000)⟩, ⟨areaIndex (3,4,6),true,(126011/500000)⟩, ⟨areaIndex (3,7,8),true,(49193/200000)⟩,
   ⟨areaIndex (4,5,8),true,(2919/25000)⟩, ⟨areaIndex (3,8,9),true,(537/1600)⟩, ⟨areaIndex (0,5,8),true,(248203/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 60,[13, 1, 24],⟨areaIndex (0,2,3),true,(72673/125000)⟩⟩, .regular ⟨.polynomial 61,[517, 7, 34],⟨areaIndex (0,4,5),true,(558741/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[15, 39, 539],⟨areaIndex (0,2,4),true,(388259/500000)⟩⟩, .regular ⟨.polynomial 113,[31, 17, 44],⟨areaIndex (0,2,8),true,(553517/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[92, 514, 452],⟨areaIndex (0,4,5),false,(324819/500000)⟩⟩, .regular ⟨.polynomial 31,[565, 561, 12],⟨areaIndex (0,3,4),true,(219011/500000)⟩⟩,
   .regular ⟨.polynomial 64,[0, 49, 500],⟨areaIndex (0,4,8),false,(15057/62500)⟩⟩, .regular ⟨.polynomial 64,[1, 25, 501],⟨areaIndex (0,3,8),true,(231787/500000)⟩⟩,
   .regular ⟨.polynomial 94,[0, 19, 535],⟨areaIndex (0,3,5),true,(804777/1000000)⟩⟩, .regular ⟨.polynomial 33,[565, 69, 14],⟨areaIndex (0,4,7),true,(414593/1000000)⟩⟩,
   .regular ⟨.polynomial 114,[3, 559, 13],⟨areaIndex (0,4,9),true,(195471/250000)⟩⟩, .regular ⟨.polynomial 34,[38, 71, 55],⟨areaIndex (0,5,7),true,(538361/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(538361/1000000)⟩, ⟨areaIndex (0,4,9),true,(195471/250000)⟩, ⟨areaIndex (0,4,7),true,(414593/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(804777/1000000)⟩, ⟨areaIndex (0,3,8),true,(231787/500000)⟩, ⟨areaIndex (0,4,8),false,(15057/62500)⟩,
   ⟨areaIndex (0,3,4),true,(219011/500000)⟩, ⟨areaIndex (0,4,5),false,(324819/500000)⟩, ⟨areaIndex (0,2,8),true,(553517/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(388259/500000)⟩, ⟨areaIndex (0,4,5),true,(558741/1000000)⟩, ⟨areaIndex (0,2,3),true,(72673/125000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 96,[72, 26, 78],⟨areaIndex (0,7,8),true,(23461/62500)⟩⟩, .regular ⟨.polynomial 115,[33, 89, 507],⟨areaIndex (2,3,8),true,(481257/1000000)⟩⟩,
   .regular ⟨.polynomial 116,[0, 548, 541],⟨areaIndex (2,3,5),true,(47931/62500)⟩⟩, .regular ⟨.polynomial 65,[39, 548, 23],⟨areaIndex (2,3,8),true,(96319/200000)⟩⟩,
   .regular ⟨.polynomial 98,[92, 550, 25],⟨areaIndex (2,4,5),true,(182131/250000)⟩⟩, .regular ⟨.polynomial 37,[554, 39, 22],⟨areaIndex (2,4,6),true,(51189/125000)⟩⟩,
   .regular ⟨.polynomial 38,[555, 551, 30],⟨areaIndex (2,4,8),true,(212339/500000)⟩⟩, .regular ⟨.polynomial 105,[26, 513, 36],⟨areaIndex (3,6,8),true,(232679/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[547, 0, 35],⟨areaIndex (3,5,6),true,(54047/125000)⟩⟩, .regular ⟨.polynomial 117,[548, 29, 545],⟨areaIndex (3,5,7),true,(86393/200000)⟩⟩,
   .regular ⟨.polynomial 107,[549, 32, 544],⟨areaIndex (3,5,9),true,(4173/8000)⟩⟩, .regular ⟨.polynomial 41,[32, 35, 547],⟨areaIndex (4,5,7),true,(224219/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(224219/500000)⟩, ⟨areaIndex (3,5,9),true,(4173/8000)⟩, ⟨areaIndex (3,5,7),true,(86393/200000)⟩,
   ⟨areaIndex (3,5,6),true,(54047/125000)⟩, ⟨areaIndex (3,6,8),true,(232679/1000000)⟩, ⟨areaIndex (2,4,8),true,(212339/500000)⟩,
   ⟨areaIndex (2,4,6),true,(51189/125000)⟩, ⟨areaIndex (2,4,5),true,(182131/250000)⟩, ⟨areaIndex (2,3,8),true,(96319/200000)⟩,
   ⟨areaIndex (2,3,5),true,(47931/62500)⟩, ⟨areaIndex (2,3,8),true,(481257/1000000)⟩, ⟨areaIndex (0,7,8),true,(23461/62500)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 80,[45],⟨areaIndex (2,3,5),false,(835177/1000000)⟩⟩, .regular ⟨.polynomial 43,[45],⟨areaIndex (2,4,5),false,(48543/62500)⟩⟩,
   .regular ⟨.polynomial 43,[9],⟨areaIndex (2,3,4),false,(67869/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 6,0,2, true⟩,[543, 9, 583, 55, 543],⟨areaIndex (0,2,6),false,(15363/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[544, 565, 18, 41, 544],⟨areaIndex (0,2,7),false,(302179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,8, false⟩,[545, 566, 19, 42, 47, 10],⟨areaIndex (4,7,8),true,(1911/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[545, 565, 57, 58, 17, 563, 554],⟨areaIndex (6,7,8),true,(32483/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,0,2, false⟩,[542, 38, 587, 591, 30, 28],⟨areaIndex (0,2,6),true,(135979/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,0,5, true⟩,[543, 39, 588, 592, 23, 30],⟨areaIndex (0,5,6),true,(273083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,0,8, true⟩,[544, 40, 589, 593, 25, 51],⟨areaIndex (0,6,8),true,(65121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,2,3, true⟩,[545, 41, 590, 594, 34, 7],⟨areaIndex (2,3,6),false,(223249/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,3,7, true⟩,[545, 14, 2, 595, 36, 13],⟨areaIndex (3,6,7),true,(64219/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,6,7),true,(64219/500000)⟩, ⟨areaIndex (2,3,6),false,(223249/500000)⟩, ⟨areaIndex (0,6,8),true,(65121/500000)⟩,
   ⟨areaIndex (0,5,6),true,(273083/1000000)⟩, ⟨areaIndex (0,2,6),true,(135979/500000)⟩, ⟨areaIndex (6,7,8),true,(32483/250000)⟩,
   ⟨areaIndex (4,7,8),true,(1911/8000)⟩, ⟨areaIndex (0,2,7),false,(302179/1000000)⟩, ⟨areaIndex (0,2,6),false,(15363/50000)⟩,
   ⟨areaIndex (2,3,4),false,(67869/250000)⟩, ⟨areaIndex (2,4,5),false,(48543/62500)⟩, ⟨areaIndex (2,3,5),false,(835177/1000000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,3,7, true⟩,[546, 563, 47, 28, 37, 14],⟨areaIndex (3,7,8),true,(246593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[39, 61, 582, 62, 605, 5, 597],⟨areaIndex (0,6,7),true,(121707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[13, 565, 572, 22, 13],⟨areaIndex (2,3,8),false,(274769/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[14, 566, 573, 23, 22, 60],⟨areaIndex (4,5,8),true,(119141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,5,6, false⟩,[15, 567, 574, 24, 575, 19],⟨areaIndex (5,6,8),true,(55043/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[6, 5, 63, 65, 612, 70, 609],⟨areaIndex (0,1,7),true,(60297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[3, 5, 575, 66, 577, 21, 1],⟨areaIndex (5,6,7),true,(38717/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[17, 19, 66, 580, 63, 28],⟨areaIndex (2,3,7),true,(29163/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[542, 14, 577, 581, 41, 40],⟨areaIndex (0,2,7),true,(54449/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,4, false⟩,[543, 15, 578, 582, 561, 63],⟨areaIndex (0,4,7),false,(88009/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,9, false⟩,[544, 16, 579, 583, 558, 35, 595],⟨areaIndex (0,7,9),true,(20733/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,6, true⟩,[545, 17, 580, 584, 29, 88],⟨areaIndex (2,6,7),true,(29/250)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(29/250)⟩, ⟨areaIndex (0,7,9),true,(20733/125000)⟩, ⟨areaIndex (0,4,7),false,(88009/200000)⟩,
   ⟨areaIndex (0,2,7),true,(54449/200000)⟩, ⟨areaIndex (2,3,7),true,(29163/200000)⟩, ⟨areaIndex (5,6,7),true,(38717/250000)⟩,
   ⟨areaIndex (0,1,7),true,(60297/500000)⟩, ⟨areaIndex (5,6,8),true,(55043/500000)⟩, ⟨areaIndex (4,5,8),true,(119141/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(274769/500000)⟩, ⟨areaIndex (0,6,7),true,(121707/1000000)⟩, ⟨areaIndex (3,7,8),true,(246593/1000000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[546, 18, 581, 585, 21, 542],⟨areaIndex (3,4,7),false,(193331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[547, 19, 582, 586, 24, 70, 65],⟨areaIndex (3,5,7),false,(60613/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,8, true⟩,[548, 20, 583, 587, 11, 69],⟨areaIndex (3,7,8),false,(29601/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,3, true⟩,[1, 575, 14, 578, 561, 52],⟨areaIndex (0,3,8),false,(253681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,4, true⟩,[2, 576, 15, 579, 46, 47, 42],⟨areaIndex (0,4,8),false,(118463/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[3, 577, 16, 580, 44, 41],⟨areaIndex (0,5,8),true,(257601/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[9, 55, 10],⟨areaIndex (0,2,3),true,(585083/1000000)⟩⟩, .regular ⟨.polynomial 108,[47, 1, 582],⟨areaIndex (0,3,5),true,(32567/40000)⟩⟩,
   .regular ⟨.polynomial 45,[612, 18, 61],⟨areaIndex (0,4,7),true,(103967/250000)⟩⟩, .regular ⟨.polynomial 45,[11, 613, 19],⟨areaIndex (4,6,7),false,(112669/500000)⟩⟩,
   .regular ⟨.polynomial 46,[25, 20, 15],⟨areaIndex (0,5,7),true,(274829/500000)⟩⟩, .regular ⟨.polynomial 47,[0, 12, 582],⟨areaIndex (0,5,9),true,(404261/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(404261/500000)⟩, ⟨areaIndex (0,5,7),true,(274829/500000)⟩, ⟨areaIndex (4,6,7),false,(112669/500000)⟩,
   ⟨areaIndex (0,4,7),true,(103967/250000)⟩, ⟨areaIndex (0,3,5),true,(32567/40000)⟩, ⟨areaIndex (0,2,3),true,(585083/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(257601/1000000)⟩, ⟨areaIndex (0,4,8),false,(118463/500000)⟩, ⟨areaIndex (0,3,8),false,(253681/500000)⟩,
   ⟨areaIndex (3,7,8),false,(29601/100000)⟩, ⟨areaIndex (3,5,7),false,(60613/125000)⟩, ⟨areaIndex (3,4,7),false,(193331/1000000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 48,[22, 26, 29],⟨areaIndex (0,7,8),true,(381881/1000000)⟩⟩, .regular ⟨.polynomial 118,[45, 595, 588],⟨areaIndex (2,3,5),true,(383617/500000)⟩⟩,
   .regular ⟨.polynomial 100,[43, 596, 22],⟨areaIndex (2,4,5),true,(368229/500000)⟩⟩, .regular ⟨.polynomial 50,[600, 15, 68],⟨areaIndex (2,4,6),true,(410161/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[601, 597, 34],⟨areaIndex (2,4,8),true,(3399/8000)⟩⟩, .regular ⟨.polynomial 119,[592, 28, 589],⟨areaIndex (3,5,7),true,(432593/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[637, 626, 634, 11, 38],⟨areaIndex (0,1,3),true,(102619/500000)⟩⟩, .regular ⟨.polynomial 120,[0, 1, 11, 612, 571],⟨areaIndex (0,3,7),true,(41783/250000)⟩⟩,
   .regular ⟨.polynomial 71,[62, 5, 63, 41, 584],⟨areaIndex (3,4,5),true,(180573/1000000)⟩⟩, .regular ⟨.polynomial 72,[63, 4, 16, 42, 585],⟨areaIndex (3,4,8),true,(75197/500000)⟩⟩,
   .regular ⟨.polynomial 72,[64, 5, 586, 564, 43],⟨areaIndex (0,4,8),true,(102377/500000)⟩⟩, .regular ⟨.polynomial 72,[65, 6, 587, 565, 18],⟨areaIndex (2,3,4),true,(234613/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(234613/1000000)⟩, ⟨areaIndex (0,4,8),true,(102377/500000)⟩, ⟨areaIndex (3,4,8),true,(75197/500000)⟩,
   ⟨areaIndex (3,4,5),true,(180573/1000000)⟩, ⟨areaIndex (0,3,7),true,(41783/250000)⟩, ⟨areaIndex (0,1,3),true,(102619/500000)⟩,
   ⟨areaIndex (3,5,7),true,(432593/1000000)⟩, ⟨areaIndex (2,4,8),true,(3399/8000)⟩, ⟨areaIndex (2,4,6),true,(410161/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(368229/500000)⟩, ⟨areaIndex (2,3,5),true,(383617/500000)⟩, ⟨areaIndex (0,7,8),true,(381881/1000000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 86,[628, 7, 1, 8, 588],⟨areaIndex (4,6,8),true,(76253/500000)⟩⟩, .regular ⟨.polynomial 121,[27, 567, 20, 24, 67],⟨areaIndex (4,7,8),false,(266497/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[630, 43, 36, 1, 16],⟨areaIndex (0,6,8),true,(67997/500000)⟩⟩, .regular ⟨.polynomial 73,[18, 608, 14, 612, 1],⟨areaIndex (0,2,7),true,(34799/125000)⟩⟩,
   .regular ⟨.polynomial 73,[19, 609, 15, 613, 47],⟨areaIndex (4,7,8),true,(122759/500000)⟩⟩, .regular ⟨.polynomial 111,[69, 601, 16, 604, 26],⟨areaIndex (0,5,8),true,(265623/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[13, 605, 612, 8, 39],⟨areaIndex (4,5,8),true,(124623/1000000)⟩⟩, .regular ⟨.polynomial 122,[48, 73, 2, 639, 6, 11, 27],⟨areaIndex (4,6,7),true,(41483/200000)⟩⟩,
   .regular ⟨.polynomial 122,[49, 74, 3, 640, 7, 12, 22],⟨areaIndex (0,3,8),true,(467009/1000000)⟩⟩, .regular ⟨.polynomial 123,[15, 10, 605, 75, 608, 24, 76],⟨areaIndex (3,7,8),true,(51717/200000)⟩⟩,
   .regular ⟨.polynomial 25,[76, 617, 638, 20, 642, 19, 597],⟨areaIndex (3,4,6),true,(253957/1000000)⟩⟩, .regular ⟨.polynomial 124,[77, 616, 2, 620, 577, 54, 30],⟨areaIndex (2,3,7),true,(74839/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(74839/500000)⟩, ⟨areaIndex (3,4,6),true,(253957/1000000)⟩, ⟨areaIndex (3,7,8),true,(51717/200000)⟩,
   ⟨areaIndex (0,3,8),true,(467009/1000000)⟩, ⟨areaIndex (4,6,7),true,(41483/200000)⟩, ⟨areaIndex (4,5,8),true,(124623/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(265623/1000000)⟩, ⟨areaIndex (4,7,8),true,(122759/500000)⟩, ⟨areaIndex (0,2,7),true,(34799/125000)⟩,
   ⟨areaIndex (0,6,8),true,(67997/500000)⟩, ⟨areaIndex (4,7,8),false,(266497/1000000)⟩, ⟨areaIndex (4,6,8),true,(76253/500000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 57,[17, 607, 629, 24, 42, 61, 587],⟨areaIndex (0,3,7),true,(85537/500000)⟩⟩, .regular ⟨.polynomial 63,[79, 595, 533],⟨areaIndex (0,4,5),false,(648201/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[646, 642, 3],⟨areaIndex (0,3,4),true,(439957/1000000)⟩⟩, .regular ⟨.polynomial 64,[0, 16, 581],⟨areaIndex (0,3,8),true,(483531/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[644, 50, 8],⟨areaIndex (0,4,7),true,(211061/500000)⟩⟩, .regular ⟨.polynomial 96,[51, 14, 58],⟨areaIndex (0,7,8),true,(387633/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[6, 623, 8],⟨areaIndex (2,3,8),true,(501263/1000000)⟩⟩, .regular ⟨.polynomial 98,[26, 625, 12],⟨areaIndex (2,4,5),true,(742137/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[629, 625, 15],⟨areaIndex (2,4,8),true,(215759/500000)⟩⟩, .regular ⟨.polynomial 117,[620, 11, 617],⟨areaIndex (3,5,7),true,(88917/200000)⟩⟩,
   .regular ⟨.polynomial 80,[25],⟨areaIndex (2,3,5),false,(819427/1000000)⟩⟩, .regular ⟨.polynomial 43,[23],⟨areaIndex (2,4,5),false,(765387/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(765387/1000000)⟩, ⟨areaIndex (2,3,5),false,(819427/1000000)⟩, ⟨areaIndex (3,5,7),true,(88917/200000)⟩,
   ⟨areaIndex (2,4,8),true,(215759/500000)⟩, ⟨areaIndex (2,4,5),true,(742137/1000000)⟩, ⟨areaIndex (2,3,8),true,(501263/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(387633/1000000)⟩, ⟨areaIndex (0,4,7),true,(211061/500000)⟩, ⟨areaIndex (0,3,8),true,(483531/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(439957/1000000)⟩, ⟨areaIndex (0,4,5),false,(648201/1000000)⟩, ⟨areaIndex (0,3,7),true,(85537/500000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,4,8, false⟩,[612, 633, 7, 20, 25, 3],⟨areaIndex (4,7,8),true,(248459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,7, true⟩,[607, 624, 19, 9, 12, 3],⟨areaIndex (3,7,8),true,(263849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[3, 625, 632, 7, 26, 2],⟨areaIndex (2,4,8),false,(44343/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[4, 626, 633, 8, 7, 30],⟨areaIndex (4,5,8),true,(126679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, false⟩,[4, 0, 634, 7, 615, 14],⟨areaIndex (0,5,8),false,(294351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[5, 1, 635, 8, 6, 32],⟨areaIndex (3,5,8),false,(105753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[3, 5, 635, 639, 7, 33, 0],⟨areaIndex (3,5,7),false,(460021/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(460021/1000000)⟩, ⟨areaIndex (3,5,8),false,(105753/1000000)⟩, ⟨areaIndex (0,5,8),false,(294351/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(126679/1000000)⟩, ⟨areaIndex (2,4,8),false,(44343/100000)⟩, ⟨areaIndex (3,7,8),true,(263849/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(248459/1000000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def zeroTest : BaryTest := ⟨(3,5,7), 8,0,8, true⟩

def zeroInputs : List Endpoint := [⟨areaIndex (3,5,7),false,(460021/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(263849/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(483531/1000000)⟩, ⟨areaIndex (0,5,8),false,(294351/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(387633/1000000)⟩]

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  have hsub : zeroInputs.all (state49.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb50 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-359896629/460021000000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhmpmpStage1
