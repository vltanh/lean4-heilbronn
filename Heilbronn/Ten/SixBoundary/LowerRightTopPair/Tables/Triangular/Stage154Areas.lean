module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage153Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage154Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 154 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage154Areas

open Cover SignTrace IntervalCertificate LowerUpperPairSide.AreaReplay LowerUpperPairSide.FastAreaReplay
open LowerUpperPairSide (physical cloud pointAt)
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index Relation SignedPoly)
open OneCorner.Pentagon (triangleCost quadCost σ)

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option linter.unusedVariables false

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X
local notation "facts" => Context54.facts

theorem previous153 (hg : AllHold (SFact.Holds W) Context54.given) :
    AllHold (SFact.Holds W) Context54.given := by
  have hn : Context54.given.all (Context54.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),false,(14719707/25000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,3) true false [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0])] (14719707/25000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),false,(32315984429/62500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,7) true false [((1),[1,9]),
    ((-1),[0,1]),
    ((1),[0,8])] (32315984429/62500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,8),true,(94111/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound12 S ht (previous153 hg)

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,8),false,(348915269/500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,8) true false [((1),[1,11]),
    ((-1),[0,1]),
    ((1),[0,10])] (348915269/500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),true,(47611/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound14 S ht (previous153 hg)

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),false,(502239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound282 S ht (previous153 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),true,(313951/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound342 S ht (previous153 hg)

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),true,(191369/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound355 S ht (previous153 hg)

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(384377/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound303 S ht (previous153 hg)

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(1796/15625)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound22 S ht (previous153 hg)

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),true,(105639/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound24 S ht (previous153 hg)

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,9),true,(395781/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound347 S ht (previous153 hg)

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,9),false,(82171/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound283 S ht (previous153 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),true,(41091/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound350 S ht (previous153 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),false,(30323/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound251 S ht (previous153 hg)

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(322621/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound263 S ht (previous153 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(691678559039/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (691678559039/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),true,(136621/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound240 S ht (previous153 hg)

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),false,(17229/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound284 S ht (previous153 hg)

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(87397/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound351 S ht (previous153 hg)

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(82123/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound356 S ht (previous153 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(8919/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound277 S ht (previous153 hg)

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,9),true,(119671/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound334 S ht (previous153 hg)

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(176433/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound273 S ht (previous153 hg)

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,7),true,(25387/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound304 S ht (previous153 hg)

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),true,(30107/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound56 S ht (previous153 hg)

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,9),false,(161763/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound286 S ht (previous153 hg)

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(338897/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound264 S ht (previous153 hg)

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),false,(10523/20000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound253 S ht (previous153 hg)

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(152897/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound261 S ht (previous153 hg)

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),false,(305937/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound69 S ht (previous153 hg)

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),false,(280253/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound265 S ht (previous153 hg)

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(347309/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound326 S ht (previous153 hg)

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(32193/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound78 S ht (previous153 hg)

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),false,(584959/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound241 S ht (previous153 hg)

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),true,(1793/5000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound327 S ht (previous153 hg)

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(383143/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound328 S ht (previous153 hg)

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),true,(31239/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound335 S ht (previous153 hg)

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(5753/15625)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound94 S ht (previous153 hg)

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),false,(136459770941/200000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,8) true false [((1),[11]),
    ((-1),[1,11]),
    ((-1),[3,10]),
    ((1),[1,3])] (136459770941/200000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(321879/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound96 S ht (previous153 hg)

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(112223/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound314 S ht (previous153 hg)

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),true,(87011/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound349 S ht (previous153 hg)

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),true,(34619/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound330 S ht (previous153 hg)

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,9),false,(128031/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound107 S ht (previous153 hg)

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(125537/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound315 S ht (previous153 hg)

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,7),true,(11103/31250)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound331 S ht (previous153 hg)

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),true,(192749/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound267 S ht (previous153 hg)

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,9),true,(99749/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound262 S ht (previous153 hg)

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,9),false,(716371/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound287 S ht (previous153 hg)

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),true,(54861/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound268 S ht (previous153 hg)

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),false,(83030548727/100000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,7,8) true false [((1),[8,11]),
    ((-1),[1,11]),
    ((-1),[9,10]),
    ((1),[1,9])] (83030548727/100000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),true,(86977/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound124 S ht (previous153 hg)

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,4),true,(37213/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound318 S ht (previous153 hg)

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,5),true,(191397/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound312 S ht (previous153 hg)

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,6),false,(34439/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound295 S ht (previous153 hg)

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(15373/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound136 S ht (previous153 hg)

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),false,(38751/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound296 S ht (previous153 hg)

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,7),true,(64933/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound345 S ht (previous153 hg)

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,8),true,(370171/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound343 S ht (previous153 hg)

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,7),true,(138941/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound152 S ht (previous153 hg)

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,8),true,(412043/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound332 S ht (previous153 hg)

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,9),false,(561769/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound289 S ht (previous153 hg)

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,7),true,(98411/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound158 S ht (previous153 hg)

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,8),true,(38579/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound333 S ht (previous153 hg)

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,8),false,(207111/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound299 S ht (previous153 hg)

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(132701/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound164 S ht (previous153 hg)

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,9),true,(27509/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound166 S ht (previous153 hg)

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,8,9),true,(149741/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound272 S ht (previous153 hg)

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,8,9),false,(94289/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound359 S ht (previous153 hg)

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,6),false,(590639/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound259 S ht (previous153 hg)

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),true,(189461/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound174 S ht (previous153 hg)

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,6),true,(82303/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound276 S ht (previous153 hg)

theorem seed75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,6),false,(159657/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound260 S ht (previous153 hg)

theorem seed76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,7),true,(103643/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound182 S ht (previous153 hg)

theorem seed77 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,7),true,(35299/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound188 S ht (previous153 hg)

theorem seed78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,7),false,(314379/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound300 S ht (previous153 hg)

theorem seed79 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),true,(11387/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound190 S ht (previous153 hg)

theorem seed80 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,9),true,(135879/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound192 S ht (previous153 hg)

theorem seed81 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,9),true,(71457/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound196 S ht (previous153 hg)

theorem seed82 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed83 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93113/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound202 S ht (previous153 hg)

theorem seed84 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(23253/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound206 S ht (previous153 hg)

theorem seed85 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(142821/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound346 S ht (previous153 hg)

theorem seed86 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),false,(398737/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound301 S ht (previous153 hg)

theorem seed87 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(11753/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound311 S ht (previous153 hg)

theorem seed88 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),true,(4853/12500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound344 S ht (previous153 hg)

theorem seed89 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,9),true,(32019/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound340 S ht (previous153 hg)

theorem seed90 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(136759/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound275 S ht (previous153 hg)

theorem seed91 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),false,(78387/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound302 S ht (previous153 hg)

theorem seed92 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),true,(336651/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound222 S ht (previous153 hg)

theorem seed93 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,9),false,(465707/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound292 S ht (previous153 hg)

theorem seed94 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),true,(109251/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound226 S ht (previous153 hg)

theorem seed95 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),true,(4421/25000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound228 S ht (previous153 hg)

theorem seed96 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),false,(467793/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound323 S ht (previous153 hg)

theorem seed97 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,8),true,(31611/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound243 S ht (previous153 hg)

theorem seed98 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,8),false,(440141/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound271 S ht (previous153 hg)

theorem seed99 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,9),false,(67027/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound294 S ht (previous153 hg)

theorem seed100 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage154Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (7,8,9),true,(41791/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage153Areas.bound238 S ht (previous153 hg)

def seeds : List Endpoint := [⟨areaIndex (7,8,9),true,(41791/250000)⟩,
    ⟨areaIndex (6,7,9),false,(67027/250000)⟩,
    ⟨areaIndex (6,7,8),false,(440141/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(31611/125000)⟩,
    ⟨areaIndex (5,7,9),false,(467793/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(4421/25000)⟩,
    ⟨areaIndex (5,7,8),true,(109251/250000)⟩,
    ⟨areaIndex (5,6,9),false,(465707/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(336651/1000000)⟩,
    ⟨areaIndex (5,6,7),false,(78387/200000)⟩,
    ⟨areaIndex (5,6,7),true,(136759/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(32019/250000)⟩,
    ⟨areaIndex (4,7,8),true,(4853/12500)⟩,
    ⟨areaIndex (4,6,8),true,(11753/40000)⟩,
    ⟨areaIndex (4,6,7),false,(398737/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(142821/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(23253/250000)⟩,
    ⟨areaIndex (4,5,7),true,(93113/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,9),true,(71457/500000)⟩,
    ⟨areaIndex (3,6,9),true,(135879/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(11387/62500)⟩,
    ⟨areaIndex (3,6,7),false,(314379/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(35299/250000)⟩,
    ⟨areaIndex (3,5,7),true,(103643/500000)⟩,
    ⟨areaIndex (3,5,6),false,(159657/250000)⟩,
    ⟨areaIndex (3,5,6),true,(82303/500000)⟩,
    ⟨areaIndex (3,4,7),true,(189461/1000000)⟩,
    ⟨areaIndex (3,4,6),false,(590639/1000000)⟩,
    ⟨areaIndex (2,8,9),false,(94289/250000)⟩,
    ⟨areaIndex (2,8,9),true,(149741/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(27509/250000)⟩,
    ⟨areaIndex (2,7,8),true,(132701/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(207111/500000)⟩,
    ⟨areaIndex (2,6,8),true,(38579/250000)⟩,
    ⟨areaIndex (2,6,7),true,(98411/1000000)⟩,
    ⟨areaIndex (2,5,9),false,(561769/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(412043/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(138941/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(370171/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(64933/500000)⟩,
    ⟨areaIndex (2,4,6),false,(38751/125000)⟩,
    ⟨areaIndex (2,3,8),true,(15373/125000)⟩,
    ⟨areaIndex (2,3,6),false,(34439/100000)⟩,
    ⟨areaIndex (2,3,5),true,(191397/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(37213/200000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,7,9),true,(86977/250000)⟩,
    ⟨areaIndex (1,7,8),false,(83030548727/100000000000)⟩,
    ⟨areaIndex (1,7,8),true,(54861/125000)⟩,
    ⟨areaIndex (1,5,9),false,(716371/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(99749/500000)⟩,
    ⟨areaIndex (1,5,8),true,(192749/500000)⟩,
    ⟨areaIndex (1,5,7),true,(11103/31250)⟩,
    ⟨areaIndex (1,5,6),true,(125537/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(128031/200000)⟩,
    ⟨areaIndex (1,4,8),true,(34619/100000)⟩,
    ⟨areaIndex (1,4,7),true,(87011/250000)⟩,
    ⟨areaIndex (1,4,6),true,(112223/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(321879/1000000)⟩,
    ⟨areaIndex (1,3,8),false,(136459770941/200000000000)⟩,
    ⟨areaIndex (1,3,8),true,(5753/15625)⟩,
    ⟨areaIndex (1,3,7),true,(31239/250000)⟩,
    ⟨areaIndex (1,3,5),true,(383143/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(1793/5000)⟩,
    ⟨areaIndex (1,2,9),false,(584959/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(32193/250000)⟩,
    ⟨areaIndex (1,2,5),true,(347309/1000000)⟩,
    ⟨areaIndex (0,8,9),false,(280253/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),false,(305937/500000)⟩,
    ⟨areaIndex (0,6,9),true,(152897/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(10523/20000)⟩,
    ⟨areaIndex (0,6,8),true,(338897/1000000)⟩,
    ⟨areaIndex (0,5,9),false,(161763/250000)⟩,
    ⟨areaIndex (0,5,8),true,(30107/200000)⟩,
    ⟨areaIndex (0,5,7),true,(25387/62500)⟩,
    ⟨areaIndex (0,5,6),true,(176433/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(119671/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(8919/62500)⟩,
    ⟨areaIndex (0,4,7),true,(82123/200000)⟩,
    ⟨areaIndex (0,4,6),true,(87397/500000)⟩,
    ⟨areaIndex (0,3,9),false,(17229/40000)⟩,
    ⟨areaIndex (0,3,9),true,(136621/1000000)⟩,
    ⟨areaIndex (0,3,8),false,(691678559039/1000000000000)⟩,
    ⟨areaIndex (0,3,8),true,(322621/1000000)⟩,
    ⟨areaIndex (0,3,6),false,(30323/100000)⟩,
    ⟨areaIndex (0,3,4),true,(41091/200000)⟩,
    ⟨areaIndex (0,2,9),false,(82171/125000)⟩,
    ⟨areaIndex (0,2,9),true,(395781/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(105639/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(1796/15625)⟩,
    ⟨areaIndex (0,2,5),true,(384377/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(191369/500000)⟩,
    ⟨areaIndex (0,2,3),true,(313951/1000000)⟩,
    ⟨areaIndex (0,1,9),false,(502239/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(47611/250000)⟩,
    ⟨areaIndex (0,1,8),false,(348915269/500000000)⟩,
    ⟨areaIndex (0,1,8),true,(94111/250000)⟩,
    ⟨areaIndex (0,1,7),false,(32315984429/62500000000)⟩,
    ⟨areaIndex (0,1,3),false,(14719707/25000000)⟩]

def clauses : List Clause := []

def steps0 : List Step := [.regular ⟨.barycentric ⟨(0,1,8),9,1,7,true⟩,[97,
    46,
    69,
    96,
    99,
    48],⟨areaIndex (1,7,9),false,(42369/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,8),9,1,3,true⟩,[85,
    19,
    70,
    84,
    101,
    61],⟨areaIndex (1,3,9),false,(577987/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (1,3,9),false,(577987/1000000)⟩,
    ⟨areaIndex (1,7,9),false,(42369/62500)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def bounds : List Endpoint := state0

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage154Coordinates.final_holds S ht hg
  have hs := Context54.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed100 S ht hg hbox hs,
      seed99 S ht hg hbox hs,
      seed98 S ht hg hbox hs,
      seed97 S ht hg hbox hs,
      seed96 S ht hg hbox hs,
      seed95 S ht hg hbox hs,
      seed94 S ht hg hbox hs,
      seed93 S ht hg hbox hs,
      seed92 S ht hg hbox hs,
      seed91 S ht hg hbox hs,
      seed90 S ht hg hbox hs,
      seed89 S ht hg hbox hs,
      seed88 S ht hg hbox hs,
      seed87 S ht hg hbox hs,
      seed86 S ht hg hbox hs,
      seed85 S ht hg hbox hs,
      seed84 S ht hg hbox hs,
      seed83 S ht hg hbox hs,
      seed82 S ht hg hbox hs,
      seed81 S ht hg hbox hs,
      seed80 S ht hg hbox hs,
      seed79 S ht hg hbox hs,
      seed78 S ht hg hbox hs,
      seed77 S ht hg hbox hs,
      seed76 S ht hg hbox hs,
      seed75 S ht hg hbox hs,
      seed74 S ht hg hbox hs,
      seed73 S ht hg hbox hs,
      seed72 S ht hg hbox hs,
      seed71 S ht hg hbox hs,
      seed70 S ht hg hbox hs,
      seed69 S ht hg hbox hs,
      seed68 S ht hg hbox hs,
      seed67 S ht hg hbox hs,
      seed66 S ht hg hbox hs,
      seed65 S ht hg hbox hs,
      seed64 S ht hg hbox hs,
      seed63 S ht hg hbox hs,
      seed62 S ht hg hbox hs,
      seed61 S ht hg hbox hs,
      seed60 S ht hg hbox hs,
      seed59 S ht hg hbox hs,
      seed58 S ht hg hbox hs,
      seed57 S ht hg hbox hs,
      seed56 S ht hg hbox hs,
      seed55 S ht hg hbox hs,
      seed54 S ht hg hbox hs,
      seed53 S ht hg hbox hs,
      seed52 S ht hg hbox hs,
      seed51 S ht hg hbox hs,
      seed50 S ht hg hbox hs,
      seed49 S ht hg hbox hs,
      seed48 S ht hg hbox hs,
      seed47 S ht hg hbox hs,
      seed46 S ht hg hbox hs,
      seed45 S ht hg hbox hs,
      seed44 S ht hg hbox hs,
      seed43 S ht hg hbox hs,
      seed42 S ht hg hbox hs,
      seed41 S ht hg hbox hs,
      seed40 S ht hg hbox hs,
      seed39 S ht hg hbox hs,
      seed38 S ht hg hbox hs,
      seed37 S ht hg hbox hs,
      seed36 S ht hg hbox hs,
      seed35 S ht hg hbox hs,
      seed34 S ht hg hbox hs,
      seed33 S ht hg hbox hs,
      seed32 S ht hg hbox hs,
      seed31 S ht hg hbox hs,
      seed30 S ht hg hbox hs,
      seed29 S ht hg hbox hs,
      seed28 S ht hg hbox hs,
      seed27 S ht hg hbox hs,
      seed26 S ht hg hbox hs,
      seed25 S ht hg hbox hs,
      seed24 S ht hg hbox hs,
      seed23 S ht hg hbox hs,
      seed22 S ht hg hbox hs,
      seed21 S ht hg hbox hs,
      seed20 S ht hg hbox hs,
      seed19 S ht hg hbox hs,
      seed18 S ht hg hbox hs,
      seed17 S ht hg hbox hs,
      seed16 S ht hg hbox hs,
      seed15 S ht hg hbox hs,
      seed14 S ht hg hbox hs,
      seed13 S ht hg hbox hs,
      seed12 S ht hg hbox hs,
      seed11 S ht hg hbox hs,
      seed10 S ht hg hbox hs,
      seed9 S ht hg hbox hs,
      seed8 S ht hg hbox hs,
      seed7 S ht hg hbox hs,
      seed6 S ht hg hbox hs,
      seed5 S ht hg hbox hs,
      seed4 S ht hg hbox hs,
      seed3 S ht hg hbox hs,
      seed2 S ht hg hbox hs,
      seed1 S ht hg hbox hs,
      seed0 S ht hg hbox hs,
      List.forall_mem_nil _⟩
  have hc : ∀ c ∈ clauses, c.Holds (areaVars W) := by
    exact List.forall_mem_nil _
  have h1 := replayFast_sound hs S.domain.area_vars hc h0 checked0
  exact h1

theorem bound12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,1,8),true,(94111/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,1,9),true,(47611/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,1,9),false,(502239/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,2,3),true,(313951/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,2,4),true,(191369/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,2,5),true,(384377/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,2,6),true,(1796/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,2,7),true,(105639/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,2,9),true,(395781/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,2,9),false,(82171/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,3,4),true,(41091/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,3,6),false,(30323/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,3,8),true,(322621/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,3,9),false,(17229/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,4,6),true,(87397/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,4,7),true,(82123/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,4,8),true,(8919/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,4,9),true,(119671/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,5,6),true,(176433/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,5,7),true,(25387/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,5,8),true,(30107/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,5,9),false,(161763/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,6,8),true,(338897/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,6,8),false,(10523/20000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,6,9),true,(152897/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,7,9),false,(305937/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,8,9),false,(280253/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,2,5),true,(347309/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,2,6),true,(32193/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound85 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,2,9),false,(584959/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound86 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,3,4),true,(1793/5000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound88 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,3,5),true,(383143/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound92 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,3,7),true,(31239/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound94 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,3,8),true,(5753/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound96 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,3,9),true,(321879/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound100 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,4,6),true,(112223/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound102 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,4,7),true,(87011/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound104 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,4,8),true,(34619/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound107 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,4,9),false,(128031/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound108 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,5,6),true,(125537/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound110 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,5,7),true,(11103/31250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound112 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,5,8),true,(192749/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound114 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,5,9),true,(99749/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound115 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,5,9),false,(716371/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound122 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,7,8),true,(54861/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound124 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,7,9),true,(86977/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound128 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,3,4),true,(37213/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound130 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,3,5),true,(191397/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound133 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,3,6),false,(34439/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound136 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,3,8),true,(15373/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound143 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,4,6),false,(38751/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound144 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,4,7),true,(64933/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound146 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,4,8),true,(370171/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound152 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,5,7),true,(138941/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound154 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,5,8),true,(412043/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound157 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,5,9),false,(561769/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound158 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,6,7),true,(98411/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound160 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,6,8),true,(38579/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound161 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,6,8),false,(207111/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound164 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,7,8),true,(132701/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound166 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,7,9),true,(27509/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound168 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,8,9),true,(149741/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound169 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,8,9),false,(94289/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound173 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,4,6),false,(590639/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound174 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,4,7),true,(189461/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound180 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,5,6),true,(82303/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound181 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,5,6),false,(159657/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound182 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,5,7),true,(103643/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound188 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,6,7),true,(35299/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound189 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,6,7),false,(314379/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound190 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,6,8),true,(11387/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound192 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,6,9),true,(135879/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound196 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,7,9),true,(71457/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound202 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,5,7),true,(93113/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound206 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,5,9),true,(23253/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound208 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,6,7),true,(142821/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound209 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,6,7),false,(398737/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound210 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,6,8),true,(11753/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound214 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,7,8),true,(4853/12500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound216 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,7,9),true,(32019/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound220 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,6,7),true,(136759/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound221 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,6,7),false,(78387/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound222 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,6,8),true,(336651/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound225 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,6,9),false,(465707/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound226 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,7,8),true,(109251/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound228 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,7,9),true,(4421/25000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound229 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,7,9),false,(467793/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound232 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (6,7,8),true,(31611/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound233 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (6,7,8),false,(440141/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound235 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (6,7,9),false,(67027/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound238 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (7,8,9),true,(41791/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound241 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,7,9),false,(42369/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound243 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,3,9),false,(577987/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage154Areas
