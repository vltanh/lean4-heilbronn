module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage85Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage86Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 86 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage86Areas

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
local notation "facts" => Context30.facts

theorem previous85 (hg : AllHold (SFact.Holds W) Context30.given) :
    AllHold (SFact.Holds W) Context29.given := by
  have hn : Context29.given.all (Context30.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,4)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage85Areas.bound20 S ht (previous85 hg)

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(145447813/200000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (145447813/200000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),false,(98266730223/200000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,6) true false [((1),[2,7]),
    ((-1),[0,2]),
    ((1),[0,6])] (98266730223/200000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,9),true,(69929/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage85Areas.bound28 S ht (previous85 hg)

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage85Areas.bound32 S ht (previous85 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(140683831857/200000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (140683831857/200000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(78247/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage85Areas.bound46 S ht (previous85 hg)

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(330823/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage85Areas.bound48 S ht (previous85 hg)

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),false,(50435417727/62500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,8) false false [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10])] (50435417727/62500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage85Areas.bound52 S ht (previous85 hg)

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),false,(21803/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,5,8) false false [((1),[5,10]),
    ((-1),[0,10])] (21803/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),true,(19107/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage85Areas.bound68 S ht (previous85 hg)

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),true,(15809/50000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage85Areas.bound74 S ht (previous85 hg)

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(15809/50000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage85Areas.bound76 S ht (previous85 hg)

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(727239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (727239/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),false,(94405076307/200000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,6) true false [((1),[2,7]),
    ((-1),[1,7])] (94405076307/200000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),false,(727239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,8) true false [((1),[2,11]),
    ((-1),[1,11])] (727239/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(28349/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage85Areas.bound84 S ht (previous85 hg)

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),true,(92833/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage85Areas.bound86 S ht (previous85 hg)

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(149739/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage85Areas.bound90 S ht (previous85 hg)

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(306999/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage85Areas.bound94 S ht (previous85 hg)

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),false,(694294634193/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,8) true false [((1),[11]),
    ((-1),[1,11]),
    ((-1),[3,10]),
    ((1),[1,3])] (694294634193/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),true,(71757/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage85Areas.bound102 S ht (previous85 hg)

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),false,(223341/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,7) false false [((-1),[4,9]),
    ((1),[1,9]),
    ((1),[8]),
    ((-1),[1])] (223341/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,9),true,(338747/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage85Areas.bound106 S ht (previous85 hg)

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,9),false,(91751/125000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,9) false false [((-1),[4,13]),
    ((1),[1,13]),
    ((1),[12]),
    ((-1),[1])] (91751/125000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(121321/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage85Areas.bound120 S ht (previous85 hg)

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),false,(20805713407/25000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,7,8) true false [((1),[8,11]),
    ((-1),[1,11]),
    ((-1),[9,10]),
    ((1),[1,9])] (20805713407/25000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),true,(32433/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage85Areas.bound124 S ht (previous85 hg)

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),false,(440215175497/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,8) true false [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])] (440215175497/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,9),true,(52381/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage85Areas.bound156 S ht (previous85 hg)

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,9),true,(52583/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage85Areas.bound162 S ht (previous85 hg)

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),false,(11313384903/25000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,7,8) true false [((1),[8,11]),
    ((-1),[2,11]),
    ((-1),[9,10]),
    ((1),[2,9])] (11313384903/25000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),false,(130341137577/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,8) false false [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1),[]),
    ((-1),[3,10])] (130341137577/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),false,(583597/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,8) false false [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10])] (583597/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,7),false,(56007271719/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,6,7) true false [((1),[6,9]),
    ((-1),[3,6]),
    ((-1),[9]),
    ((-1),[7,8]),
    ((1),[7]),
    ((1),[3,8])] (56007271719/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),false,(15374359039/31250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,6,8) false false [((-1),[6,11]),
    ((1),[3,6]),
    ((1),[11]),
    ((1),[7,10]),
    ((-1),[7]),
    ((-1),[3,10])] (15374359039/31250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(31747/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage85Areas.bound206 S ht (previous85 hg)

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage85Areas.bound217 S ht (previous85 hg)

theorem seed76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed77 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),true,(55629/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage85Areas.bound226 S ht (previous85 hg)

theorem seed79 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed80 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,8),false,(4362584073/6250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (6,7,8) true false [((1),[8,11]),
    ((-1),[7,8]),
    ((-1),[6,11]),
    ((-1),[9,10]),
    ((1),[6,9]),
    ((1),[7,10])] (4362584073/6250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed81 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,9),true,(117817/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage85Areas.bound232 S ht (previous85 hg)

theorem seed82 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (6,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (6,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (6,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed83 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage86Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (7,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (7,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (7,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,7,9),true,(117817/1000000)⟩,
    ⟨areaIndex (6,7,8),false,(4362584073/6250000000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),true,(55629/500000)⟩,
    ⟨areaIndex (5,6,8),true,(93/1000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),false,(67073/200000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,6,7),true,(31747/250000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,6,8),false,(15374359039/31250000000)⟩,
    ⟨areaIndex (3,6,7),false,(56007271719/125000000000)⟩,
    ⟨areaIndex (3,6,7),true,(93/1000)⟩,
    ⟨areaIndex (3,5,8),false,(583597/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(130341137577/250000000000)⟩,
    ⟨areaIndex (3,4,7),true,(93/1000)⟩,
    ⟨areaIndex (3,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,8,9),true,(93/1000)⟩,
    ⟨areaIndex (2,7,8),false,(11313384903/25000000000)⟩,
    ⟨areaIndex (2,6,9),true,(52583/500000)⟩,
    ⟨areaIndex (2,5,9),true,(52381/500000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),true,(279/1000)⟩,
    ⟨areaIndex (2,4,7),true,(93/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,3,9),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),false,(440215175497/1000000000000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,7,9),true,(32433/200000)⟩,
    ⟨areaIndex (1,7,8),false,(20805713407/25000000000)⟩,
    ⟨areaIndex (1,6,9),true,(121321/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,9),false,(91751/125000)⟩,
    ⟨areaIndex (1,4,9),true,(338747/1000000)⟩,
    ⟨areaIndex (1,4,7),false,(223341/250000)⟩,
    ⟨areaIndex (1,4,7),true,(71757/200000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,8),false,(694294634193/1000000000000)⟩,
    ⟨areaIndex (1,3,8),true,(306999/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,3,6),true,(149739/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(92833/250000)⟩,
    ⟨areaIndex (1,2,9),true,(28349/200000)⟩,
    ⟨areaIndex (1,2,8),false,(727239/1000000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,6),false,(94405076307/200000000000)⟩,
    ⟨areaIndex (1,2,5),false,(727239/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(15809/50000)⟩,
    ⟨areaIndex (1,2,4),true,(15809/50000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),true,(19107/125000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,8),false,(21803/25000)⟩,
    ⟨areaIndex (0,5,6),true,(120273/1000000)⟩,
    ⟨areaIndex (0,4,8),false,(50435417727/62500000000)⟩,
    ⟨areaIndex (0,4,8),true,(330823/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(78247/250000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,8),false,(140683831857/200000000000)⟩,
    ⟨areaIndex (0,3,7),true,(93/1000)⟩,
    ⟨areaIndex (0,3,5),true,(306273/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(69929/500000)⟩,
    ⟨areaIndex (0,2,7),true,(93/1000)⟩,
    ⟨areaIndex (0,2,6),false,(98266730223/200000000000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(145447813/200000000)⟩,
    ⟨areaIndex (0,2,5),true,(306273/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(279/1000)⟩,
    ⟨areaIndex (0,1,9),true,(93/1000)⟩,
    ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,3),true,(93/1000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .fan (0,2,8) 9
def clause0 : Clause := [(relation0.index facts true).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel)

def relation1 : Relation := .fan (0,7,8) 9
def clause1 : Clause := [(relation1.index facts true).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel)

def relation2 : Relation := .fan (1,2,8) 9
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def relation3 : Relation := .fan (1,7,8) 9
def clause3 : Clause := [(relation3.index facts true).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel)

def relation4 : Relation := .fan (2,5,8) 9
def clause4 : Clause := [(relation4.index facts false).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel)

def relation5 : Relation := .fan (2,6,8) 9
def clause5 : Clause := [(relation5.index facts false).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel)

def relation6 : Relation := .fan (5,7,8) 9
def clause6 : Clause := [(relation6.index facts true).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel)

def relation7 : Relation := .fan (6,7,8) 9
def clause7 : Clause := [(relation7.index facts true).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel)

def terms8 : SignedPoly := [((1),[(0,2,8),
    (0,3,8)]),
    ((-1023/1000),[(0,2,8)]),
    ((1023/1000),[(0,2,3)])]
def clause8 : Clause := [(terms8.index facts).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms9 : SignedPoly := [((1),[(1,2,8),
    (1,3,8)]),
    ((-1023/1000),[(1,2,8)]),
    ((1023/1000),[(1,2,3)])]
def clause9 : Clause := [(terms9.index facts).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms10 : SignedPoly := [((1),[(2,4,8),
    (3,4,8)]),
    ((1023/1000),[(2,4,8)]),
    ((1023/1000),[(2,3,4)])]
def clause10 : Clause := [(terms10.index facts).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms11 : SignedPoly := [((1),[(2,5,8),
    (3,5,8)]),
    ((1023/1000),[(2,5,8)]),
    ((1023/1000),[(2,3,5)])]
def clause11 : Clause := [(terms11.index facts).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms12 : SignedPoly := [((1),[(2,6,8),
    (3,6,8)]),
    ((1023/1000),[(2,6,8)]),
    ((1023/1000),[(2,3,6)])]
def clause12 : Clause := [(terms12.index facts).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 6) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation13 : Relation := .affine (0,2,8,9)
def clause13 : Clause := [(relation13.index facts true).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel)

def relation14 : Relation := .affine (0,4,6,8)
def clause14 : Clause := [(relation14.index facts true).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel)

def relation15 : Relation := .affine (0,7,8,9)
def clause15 : Clause := [(relation15.index facts true).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel)

def relation16 : Relation := .affine (1,2,4,6)
def clause16 : Clause := [(relation16.index facts true).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 :=
  UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel)

def relation17 : Relation := .affine (1,2,5,6)
def clause17 : Clause := [(relation17.index facts true).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 :=
  UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel)

def relation18 : Relation := .affine (1,2,8,9)
def clause18 : Clause := [(relation18.index facts true).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 :=
  UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel)

def relation19 : Relation := .affine (1,3,4,6)
def clause19 : Clause := [(relation19.index facts true).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 :=
  UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel)

def relation20 : Relation := .affine (1,4,6,7)
def clause20 : Clause := [(relation20.index facts true).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 :=
  UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel)

def relation21 : Relation := .affine (1,5,6,7)
def clause21 : Clause := [(relation21.index facts true).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 :=
  UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel)

def relation22 : Relation := .affine (1,7,8,9)
def clause22 : Clause := [(relation22.index facts true).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel)

def relation23 : Relation := .affine (2,5,8,9)
def clause23 : Clause := [(relation23.index facts false).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel)

def relation24 : Relation := .affine (2,6,8,9)
def clause24 : Clause := [(relation24.index facts false).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel)

def relation25 : Relation := .affine (5,7,8,9)
def clause25 : Clause := [(relation25.index facts true).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel)

def relation26 : Relation := .affine (6,7,8,9)
def clause26 : Clause := [(relation26.index facts true).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel)

def relation27 : Relation := .plucker ⟨7,0,2,3,8⟩
def clause27 : Clause := [(relation27.index facts false).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel)

def relation28 : Relation := .plucker ⟨6,0,2,5,8⟩
def clause28 : Clause := [(relation28.index facts false).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 :=
  UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel)

def relation29 : Relation := .plucker ⟨9,1,2,3,4⟩
def clause29 : Clause := [(relation29.index facts true).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 :=
  UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel)

def relation30 : Relation := .plucker ⟨7,1,2,3,8⟩
def clause30 : Clause := [(relation30.index facts false).getD []]
theorem clause30_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause30 :=
  UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel)

def relation31 : Relation := .plucker ⟨3,1,4,8,9⟩
def clause31 : Clause := [(relation31.index facts true).getD []]
theorem clause31_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause31 :=
  UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel)

def terms32 : SignedPoly := [((-1),[(2,6,8),
    (1,2,8)]),
    ((1023/1000),[(2,6,8)]),
    ((-1023/1000),[(1,6,8)])]
def clause32 : Clause := [(terms32.index facts).getD []]
theorem clause32_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause32 := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 6) (c := 0) (d := 1) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation33 : Relation := .affine (0,4,6,7)
def clause33 : Clause := [(relation33.index facts true).getD []]
theorem clause33_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause33 :=
  UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel)

def relation34 : Relation := .affine (1,3,8,9)
def clause34 : Clause := [(relation34.index facts true).getD []]
theorem clause34_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause34 :=
  UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel)

def relation35 : Relation := .affine (1,4,6,9)
def clause35 : Clause := [(relation35.index facts true).getD []]
theorem clause35_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause35 :=
  UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel)

def relation36 : Relation := .affine (2,4,8,9)
def clause36 : Clause := [(relation36.index facts false).getD []]
theorem clause36_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause36 :=
  UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel)

def relation37 : Relation := .affine (3,6,8,9)
def clause37 : Clause := [(relation37.index facts false).getD []]
theorem clause37_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause37 :=
  UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel)

def relation38 : Relation := .plucker ⟨1,0,2,6,8⟩
def clause38 : Clause := [(relation38.index facts false).getD []]
theorem clause38_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause38 :=
  UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel)

def relation39 : Relation := .plucker ⟨3,2,6,7,8⟩
def clause39 : Clause := [(relation39.index facts false).getD []]
theorem clause39_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause39 :=
  UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel)

def relation40 : Relation := .affine (0,5,6,8)
def clause40 : Clause := [(relation40.index facts true).getD []]
theorem clause40_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause40 :=
  UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel)

def relation41 : Relation := .affine (1,5,6,8)
def clause41 : Clause := [(relation41.index facts true).getD []]
theorem clause41_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause41 :=
  UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel)

def relation42 : Relation := .affine (1,4,6,8)
def clause42 : Clause := [(relation42.index facts true).getD []]
theorem clause42_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause42 :=
  UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel)

def clauses : List Clause := [clause0,
    clause1,
    clause2,
    clause3,
    clause4,
    clause5,
    clause6,
    clause7,
    clause8,
    clause9,
    clause10,
    clause11,
    clause12,
    clause13,
    clause14,
    clause15,
    clause16,
    clause17,
    clause18,
    clause19,
    clause20,
    clause21,
    clause22,
    clause23,
    clause24,
    clause25,
    clause26,
    clause27,
    clause28,
    clause29,
    clause30,
    clause31,
    clause32,
    clause33,
    clause34,
    clause35,
    clause36,
    clause37,
    clause38,
    clause39,
    clause40,
    clause41,
    clause42]

def steps0 : List Step := [.regular ⟨.polynomial 0,[72,
    25,
    59],⟨areaIndex (0,2,8),true,(162929/500000)⟩⟩,
    .regular ⟨.polynomial 1,[61,
    1,
    60],⟨areaIndex (0,7,8),true,(42357/125000)⟩⟩,
    .regular ⟨.polynomial 2,[54,
    27,
    39],⟨areaIndex (1,2,8),true,(65549/200000)⟩⟩,
    .regular ⟨.polynomial 2,[56,
    28,
    40],⟨areaIndex (1,2,9),false,(541239/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[42,
    4,
    41],⟨areaIndex (1,7,8),true,(69633/200000)⟩⟩,
    .regular ⟨.polynomial 4,[33,
    9,
    30],⟨areaIndex (2,5,8),true,(145381/500000)⟩⟩,
    .regular ⟨.polynomial 5,[33,
    7,
    31],⟨areaIndex (2,6,8),true,(145583/500000)⟩⟩,
    .regular ⟨.polynomial 6,[12,
    7,
    11],⟨areaIndex (5,7,8),true,(148629/500000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (5,7,8),true,(148629/500000)⟩,
    ⟨areaIndex (2,6,8),true,(145583/500000)⟩,
    ⟨areaIndex (2,5,8),true,(145381/500000)⟩,
    ⟨areaIndex (1,7,8),true,(69633/200000)⟩,
    ⟨areaIndex (1,2,9),false,(541239/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(65549/200000)⟩,
    ⟨areaIndex (0,7,8),true,(42357/125000)⟩,
    ⟨areaIndex (0,2,8),true,(162929/500000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 7,[10,
    8,
    9],⟨areaIndex (6,7,8),true,(303817/1000000)⟩⟩,
    .support 8 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [8,
    78] ⟨areaIndex (0,2,3),true,(25449/250000)⟩,
    .support 9 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [7,
    57] ⟨areaIndex (1,2,3),true,(105309/1000000)⟩,
    .support 10 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [41,
    33] ⟨areaIndex (2,3,4),true,(136809/1000000)⟩,
    .support 11 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [6,
    31] ⟨areaIndex (2,3,5),true,(124889/1000000)⟩,
    .support 12 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [6,
    29] ⟨areaIndex (2,3,6),true,(75569/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[90,
    43,
    78,
    89,
    80,
    44,
    26],⟨areaIndex (4,6,8),true,(77087/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,7,false⟩,[80,
    0,
    76,
    83,
    95,
    60,
    10],⟨areaIndex (1,6,7),true,(153037/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (1,6,7),true,(153037/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(77087/500000)⟩,
    ⟨areaIndex (2,3,6),true,(75569/500000)⟩,
    ⟨areaIndex (2,3,5),true,(124889/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(136809/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(105309/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(25449/250000)⟩,
    ⟨areaIndex (6,7,8),true,(303817/1000000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.barycentric ⟨(0,8,5),6,1,2,false⟩,[79,
    22,
    77,
    80,
    99,
    73,
    13],⟨areaIndex (1,2,6),true,(37293/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[73,
    46,
    58,
    0,
    68,
    5,
    41],⟨areaIndex (3,4,6),true,(26839/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),9,1,3,true⟩,[71,
    43,
    55,
    70,
    7,
    65],⟨areaIndex (1,3,9),false,(251627/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),9,1,7,true⟩,[72,
    44,
    56,
    71,
    73,
    58],⟨areaIndex (1,7,9),false,(151871/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[42,
    29,
    34,
    41,
    10,
    98,
    19],⟨areaIndex (0,2,9),true,(173373/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[43,
    30,
    35,
    42,
    91,
    88,
    19],⟨areaIndex (0,7,9),true,(5503/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,2,false⟩,[44,
    31,
    36,
    43,
    11,
    80,
    19],⟨areaIndex (1,2,9),true,(182601/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,7,false⟩,[45,
    32,
    37,
    44,
    72,
    68,
    18],⟨areaIndex (1,7,9),true,(92963/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (1,7,9),true,(92963/500000)⟩,
    ⟨areaIndex (1,2,9),true,(182601/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(5503/31250)⟩,
    ⟨areaIndex (0,2,9),true,(173373/1000000)⟩,
    ⟨areaIndex (1,7,9),false,(151871/250000)⟩,
    ⟨areaIndex (1,3,9),false,(251627/500000)⟩,
    ⟨areaIndex (3,4,6),true,(26839/200000)⟩,
    ⟨areaIndex (1,2,6),true,(37293/250000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[46,
    33,
    38,
    45,
    11,
    57,
    18],⟨areaIndex (2,5,9),true,(33491/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[47,
    34,
    39,
    46,
    11,
    57,
    18],⟨areaIndex (2,6,9),true,(138719/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[48,
    35,
    40,
    47,
    46,
    39,
    18],⟨areaIndex (5,7,9),true,(25887/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[49,
    36,
    41,
    48,
    45,
    37,
    18],⟨areaIndex (6,7,9),true,(136667/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[87,
    7,
    53],⟨areaIndex (0,2,8),true,(359373/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[97,
    90,
    14],⟨areaIndex (0,4,8),true,(170087/500000)⟩⟩,
    .regular ⟨.polynomial 15,[89,
    8,
    30],⟨areaIndex (0,7,8),true,(22631/62500)⟩⟩,
    .regular ⟨.polynomial 16,[77,
    14,
    63],⟨areaIndex (1,2,4),true,(83793/250000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (1,2,4),true,(83793/250000)⟩,
    ⟨areaIndex (0,7,8),true,(22631/62500)⟩,
    ⟨areaIndex (0,4,8),true,(170087/500000)⟩,
    ⟨areaIndex (0,2,8),true,(359373/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(136667/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(25887/200000)⟩,
    ⟨areaIndex (2,6,9),true,(138719/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(33491/250000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.polynomial 17,[73,
    15,
    61],⟨areaIndex (1,2,5),true,(83793/250000)⟩⟩,
    .regular ⟨.polynomial 18,[70,
    10,
    58],⟨areaIndex (1,2,8),true,(368601/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[80,
    84,
    16],⟨areaIndex (1,3,4),true,(188467/500000)⟩⟩,
    .regular ⟨.polynomial 20,[81,
    19,
    45],⟨areaIndex (1,4,7),true,(14921/40000)⟩⟩,
    .regular ⟨.polynomial 21,[77,
    20,
    43],⟨areaIndex (1,5,7),true,(339037/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[74,
    13,
    37],⟨areaIndex (1,7,8),true,(185963/500000)⟩⟩,
    .regular ⟨.polynomial 23,[63,
    13,
    42],⟨areaIndex (2,5,8),true,(79991/250000)⟩⟩,
    .regular ⟨.polynomial 24,[64,
    13,
    40],⟨areaIndex (2,6,8),true,(324719/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,6,8),true,(324719/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(79991/250000)⟩,
    ⟨areaIndex (1,7,8),true,(185963/500000)⟩,
    ⟨areaIndex (1,5,7),true,(339037/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(14921/40000)⟩,
    ⟨areaIndex (1,3,4),true,(188467/500000)⟩,
    ⟨areaIndex (1,2,8),true,(368601/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(83793/250000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 25,[44,
    13,
    40],⟨areaIndex (5,7,8),true,(63087/200000)⟩⟩,
    .regular ⟨.polynomial 26,[42,
    13,
    41],⟨areaIndex (6,7,8),true,(322667/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[115,
    57,
    11,
    78,
    68],⟨areaIndex (0,3,7),true,(46763/500000)⟩⟩,
    .regular ⟨.polynomial 28,[107,
    3,
    104,
    72,
    117],⟨areaIndex (5,6,8),true,(9709/100000)⟩⟩,
    .regular ⟨.polynomial 29,[21,
    65,
    87,
    78,
    25],⟨areaIndex (2,4,9),true,(96343/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[99,
    60,
    7,
    81,
    71],⟨areaIndex (1,3,7),true,(47773/500000)⟩⟩,
    .regular ⟨.polynomial 31,[11,
    60,
    94,
    67,
    68],⟨areaIndex (1,3,9),true,(60999/500000)⟩⟩,
    .support 32 ⟨areaIndex (2,6,8),areaIndex (1,2,8),areaIndex (1,6,8),(1023/1000)⟩ [7,
    100] ⟨areaIndex (1,6,8),true,(93879/1000000)⟩]
def state5 : List Endpoint := [⟨areaIndex (1,6,8),true,(93879/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(60999/500000)⟩,
    ⟨areaIndex (1,3,7),true,(47773/500000)⟩,
    ⟨areaIndex (2,4,9),true,(96343/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(9709/100000)⟩,
    ⟨areaIndex (0,3,7),true,(46763/500000)⟩,
    ⟨areaIndex (6,7,8),true,(322667/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(63087/200000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.support 8 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [19,
    117] ⟨areaIndex (0,2,3),true,(56133/500000)⟩,
    .support 9 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [15,
    96] ⟨areaIndex (1,2,3),true,(118437/1000000)⟩,
    .support 11 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [11,
    69] ⟨areaIndex (2,3,5),true,(17179/125000)⟩,
    .support 12 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [11,
    67] ⟨areaIndex (2,3,6),true,(33711/200000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[128,
    81,
    116,
    127,
    22,
    82,
    64],⟨areaIndex (4,6,8),true,(15537/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,3,false⟩,[118,
    0,
    114,
    121,
    135,
    18,
    101],⟨areaIndex (1,3,6),true,(9399/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,2,false⟩,[117,
    10,
    115,
    118,
    137,
    21,
    20],⟨areaIndex (1,2,6),true,(4901/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[118,
    11,
    116,
    119,
    135,
    18,
    17],⟨areaIndex (1,6,7),true,(78851/500000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (1,6,7),true,(78851/500000)⟩,
    ⟨areaIndex (1,2,6),true,(4901/31250)⟩,
    ⟨areaIndex (1,3,6),true,(9399/62500)⟩,
    ⟨areaIndex (4,6,8),true,(15537/100000)⟩,
    ⟨areaIndex (2,3,6),true,(33711/200000)⟩,
    ⟨areaIndex (2,3,5),true,(17179/125000)⟩,
    ⟨areaIndex (1,2,3),true,(118437/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(56133/500000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[112,
    85,
    97,
    1,
    21,
    44,
    80],⟨areaIndex (3,4,6),true,(2108/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[113,
    86,
    98,
    2,
    21,
    88,
    70],⟨areaIndex (4,6,7),true,(128809/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[114,
    87,
    99,
    3,
    101,
    13,
    69],⟨areaIndex (4,6,9),true,(124853/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),9,1,3,true⟩,[112,
    84,
    96,
    36,
    9,
    106],⟨areaIndex (1,3,9),false,(20063/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),9,3,7,true⟩,[113,
    85,
    97,
    37,
    14,
    96,
    75],⟨areaIndex (3,7,9),true,(3733/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[105,
    3,
    5,
    107,
    14,
    82,
    0],⟨areaIndex (3,6,9),true,(48607/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,9,4),6,3,7,true⟩,[104,
    3,
    102,
    108,
    16,
    85,
    1],⟨areaIndex (3,6,7),true,(46737/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[85,
    72,
    77,
    84,
    14,
    141,
    34],⟨areaIndex (0,2,9),true,(93043/500000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,2,9),true,(93043/500000)⟩,
    ⟨areaIndex (3,6,7),true,(46737/500000)⟩,
    ⟨areaIndex (3,6,9),true,(48607/500000)⟩,
    ⟨areaIndex (3,7,9),true,(3733/40000)⟩,
    ⟨areaIndex (1,3,9),false,(20063/40000)⟩,
    ⟨areaIndex (4,6,9),true,(124853/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(128809/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(2108/15625)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[86,
    73,
    78,
    85,
    21,
    131,
    33],⟨areaIndex (0,7,9),true,(9029/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,2,false⟩,[87,
    74,
    79,
    86,
    15,
    33,
    31],⟨areaIndex (1,2,9),true,(201721/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,7,false⟩,[88,
    75,
    80,
    87,
    20,
    30,
    28],⟨areaIndex (1,7,9),true,(97171/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[89,
    76,
    81,
    88,
    16,
    100,
    28],⟨areaIndex (2,5,9),true,(141411/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[90,
    77,
    82,
    89,
    16,
    100,
    28],⟨areaIndex (2,6,9),true,(14781/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[91,
    78,
    83,
    90,
    89,
    82,
    28],⟨areaIndex (5,7,9),true,(132677/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[92,
    79,
    84,
    91,
    7,
    12,
    28],⟨areaIndex (6,7,9),true,(140659/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[130,
    7,
    96],⟨areaIndex (0,2,8),true,(186043/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,2,8),true,(186043/500000)⟩,
    ⟨areaIndex (6,7,9),true,(140659/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(132677/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(14781/100000)⟩,
    ⟨areaIndex (2,5,9),true,(141411/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(97171/500000)⟩,
    ⟨areaIndex (1,2,9),true,(201721/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(9029/50000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.polynomial 33,[140,
    134,
    14],⟨areaIndex (0,4,7),true,(314809/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[141,
    134,
    20],⟨areaIndex (0,4,8),true,(34137/100000)⟩⟩,
    .regular ⟨.polynomial 15,[133,
    9,
    74],⟨areaIndex (0,7,8),true,(18329/50000)⟩⟩,
    .regular ⟨.polynomial 16,[121,
    20,
    107],⟨areaIndex (1,2,4),true,(21427/62500)⟩⟩,
    .regular ⟨.polynomial 17,[117,
    21,
    105],⟨areaIndex (1,2,5),true,(21427/62500)⟩⟩,
    .regular ⟨.polynomial 18,[114,
    11,
    102],⟨areaIndex (1,2,8),true,(387721/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[124,
    24,
    21],⟨areaIndex (1,3,4),true,(47287/125000)⟩⟩,
    .regular ⟨.polynomial 34,[116,
    32,
    93],⟨areaIndex (1,3,8),true,(153999/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (1,3,8),true,(153999/500000)⟩,
    ⟨areaIndex (1,3,4),true,(47287/125000)⟩,
    ⟨areaIndex (1,2,8),true,(387721/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(21427/62500)⟩,
    ⟨areaIndex (1,2,4),true,(21427/62500)⟩,
    ⟨areaIndex (0,7,8),true,(18329/50000)⟩,
    ⟨areaIndex (0,4,8),true,(34137/100000)⟩,
    ⟨areaIndex (0,4,7),true,(314809/1000000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.polynomial 20,[126,
    24,
    22],⟨areaIndex (1,4,7),true,(379511/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[127,
    121,
    22],⟨areaIndex (1,4,9),true,(169587/500000)⟩⟩,
    .regular ⟨.polynomial 21,[123,
    26,
    89],⟨areaIndex (1,5,7),true,(171851/500000)⟩⟩,
    .regular ⟨.polynomial 22,[120,
    16,
    83],⟨areaIndex (1,7,8),true,(190171/500000)⟩⟩,
    .regular ⟨.polynomial 36,[109,
    39,
    93],⟨areaIndex (2,4,8),true,(282343/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[110,
    17,
    89],⟨areaIndex (2,5,8),true,(327411/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[111,
    17,
    87],⟨areaIndex (2,6,8),true,(33381/100000)⟩⟩,
    .regular ⟨.polynomial 37,[101,
    25,
    88],⟨areaIndex (3,6,8),true,(141607/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,6,8),true,(141607/500000)⟩,
    ⟨areaIndex (2,6,8),true,(33381/100000)⟩,
    ⟨areaIndex (2,5,8),true,(327411/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(282343/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(190171/500000)⟩,
    ⟨areaIndex (1,5,7),true,(171851/500000)⟩,
    ⟨areaIndex (1,4,9),true,(169587/500000)⟩,
    ⟨areaIndex (1,4,7),true,(379511/1000000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.polynomial 25,[92,
    18,
    88],⟨areaIndex (5,7,8),true,(318677/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[90,
    18,
    89],⟨areaIndex (6,7,8),true,(326659/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[173,
    42,
    171,
    12,
    145],⟨areaIndex (0,1,8),true,(47443/500000)⟩⟩,
    .regular ⟨.polynomial 27,[164,
    106,
    16,
    127,
    117],⟨areaIndex (0,3,7),true,(94447/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[156,
    5,
    153,
    121,
    166],⟨areaIndex (5,6,8),true,(24829/250000)⟩⟩,
    .regular ⟨.polynomial 29,[27,
    114,
    11,
    127,
    33],⟨areaIndex (2,4,9),true,(10029/100000)⟩⟩,
    .regular ⟨.polynomial 30,[148,
    109,
    10,
    130,
    120],⟨areaIndex (1,3,7),true,(3891/40000)⟩⟩,
    .regular ⟨.polynomial 31,[16,
    109,
    15,
    116,
    117],⟨areaIndex (1,3,9),true,(122419/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (1,3,9),true,(122419/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(3891/40000)⟩,
    ⟨areaIndex (2,4,9),true,(10029/100000)⟩,
    ⟨areaIndex (5,6,8),true,(24829/250000)⟩,
    ⟨areaIndex (0,3,7),true,(94447/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(47443/500000)⟩,
    ⟨areaIndex (6,7,8),true,(326659/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(318677/1000000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.polynomial 39,[44,
    111,
    132,
    8,
    131],⟨areaIndex (3,6,7),true,(1193/12500)⟩⟩,
    .support 32 ⟨areaIndex (2,6,8),areaIndex (1,2,8),areaIndex (1,6,8),(1023/1000)⟩ [10,
    150] ⟨areaIndex (1,6,8),true,(24127/250000)⟩,
    .support 8 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [26,
    167] ⟨areaIndex (0,2,3),true,(58119/500000)⟩,
    .support 9 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [21,
    146] ⟨areaIndex (1,2,3),true,(6229/50000)⟩,
    .support 10 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [15,
    122] ⟨areaIndex (2,3,4),true,(8653/62500)⟩,
    .support 11 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [15,
    120] ⟨areaIndex (2,3,5),true,(14063/100000)⟩,
    .support 12 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [15,
    118] ⟨areaIndex (2,3,6),true,(86637/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[179,
    132,
    167,
    178,
    29,
    18,
    115],⟨areaIndex (4,6,8),true,(6243/40000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (4,6,8),true,(6243/40000)⟩,
    ⟨areaIndex (2,3,6),true,(86637/500000)⟩,
    ⟨areaIndex (2,3,5),true,(14063/100000)⟩,
    ⟨areaIndex (2,3,4),true,(8653/62500)⟩,
    ⟨areaIndex (1,2,3),true,(6229/50000)⟩,
    ⟨areaIndex (0,2,3),true,(58119/500000)⟩,
    ⟨areaIndex (1,6,8),true,(24127/250000)⟩,
    ⟨areaIndex (3,6,7),true,(1193/12500)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.barycentric ⟨(0,8,4),6,1,3,false⟩,[169,
    0,
    165,
    172,
    186,
    25,
    24],⟨areaIndex (1,3,6),true,(150657/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,9,false⟩,[170,
    1,
    166,
    173,
    184,
    23,
    142],⟨areaIndex (1,6,9),true,(12137/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,2,false⟩,[169,
    13,
    167,
    170,
    189,
    29,
    28],⟨areaIndex (1,2,6),true,(32057/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[170,
    14,
    168,
    171,
    187,
    24,
    23],⟨areaIndex (1,6,7),true,(159361/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[164,
    137,
    149,
    1,
    29,
    7,
    132],⟨areaIndex (3,4,6),true,(27059/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[165,
    138,
    150,
    2,
    28,
    140,
    122],⟨areaIndex (4,6,7),true,(129639/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[166,
    139,
    151,
    3,
    28,
    16,
    121],⟨areaIndex (4,6,9),true,(125413/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),9,1,3,true⟩,[164,
    136,
    148,
    45,
    11,
    158],⟨areaIndex (1,3,9),false,(50079/100000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (1,3,9),false,(50079/100000)⟩,
    ⟨areaIndex (4,6,9),true,(125413/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(129639/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(27059/200000)⟩,
    ⟨areaIndex (1,6,7),true,(159361/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(32057/200000)⟩,
    ⟨areaIndex (1,6,9),true,(12137/100000)⟩,
    ⟨areaIndex (1,3,6),true,(150657/1000000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.barycentric ⟨(1,2,8),9,3,7,true⟩,[165,
    137,
    149,
    46,
    17,
    148,
    127],⟨areaIndex (3,7,9),true,(46773/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[157,
    3,
    5,
    159,
    17,
    134,
    0],⟨areaIndex (3,6,9),true,(3893/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[136,
    123,
    128,
    135,
    15,
    192,
    42],⟨areaIndex (0,2,9),true,(47727/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[137,
    124,
    129,
    136,
    23,
    42,
    40],⟨areaIndex (0,7,9),true,(182297/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,2,false⟩,[138,
    125,
    130,
    137,
    16,
    40,
    38],⟨areaIndex (1,2,9),true,(210449/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,7,false⟩,[139,
    126,
    131,
    138,
    22,
    36,
    33],⟨areaIndex (1,7,9),true,(6191/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[140,
    127,
    132,
    139,
    16,
    151,
    32],⟨areaIndex (2,5,9),true,(143309/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[141,
    128,
    133,
    140,
    16,
    151,
    32],⟨areaIndex (2,6,9),true,(75137/500000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,6,9),true,(75137/500000)⟩,
    ⟨areaIndex (2,5,9),true,(143309/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(6191/31250)⟩,
    ⟨areaIndex (1,2,9),true,(210449/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(182297/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(47727/250000)⟩,
    ⟨areaIndex (3,6,9),true,(3893/40000)⟩,
    ⟨areaIndex (3,7,9),true,(46773/500000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[142,
    129,
    134,
    141,
    140,
    133,
    31],⟨areaIndex (5,7,9),true,(26651/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[143,
    130,
    135,
    142,
    24,
    11,
    31],⟨areaIndex (6,7,9),true,(2231/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(6,7,8),9,0,1,false⟩,[125,
    122,
    123,
    0,
    203,
    202,
    31],⟨areaIndex (0,1,9),true,(18677/200000)⟩⟩,
    .regular ⟨.polynomial 13,[182,
    8,
    148],⟨areaIndex (0,2,8),true,(94227/250000)⟩⟩,
    .regular ⟨.polynomial 33,[192,
    186,
    14],⟨areaIndex (0,4,7),true,(315639/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[193,
    186,
    21],⟨areaIndex (0,4,8),true,(13683/40000)⟩⟩,
    .regular ⟨.polynomial 15,[185,
    10,
    126],⟨areaIndex (0,7,8),true,(368297/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[173,
    20,
    159],⟨areaIndex (1,2,4),true,(69257/200000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (1,2,4),true,(69257/200000)⟩,
    ⟨areaIndex (0,7,8),true,(368297/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(13683/40000)⟩,
    ⟨areaIndex (0,4,7),true,(315639/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(94227/250000)⟩,
    ⟨areaIndex (0,1,9),true,(18677/200000)⟩,
    ⟨areaIndex (6,7,9),true,(2231/15625)⟩,
    ⟨areaIndex (5,7,9),true,(26651/200000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.polynomial 17,[169,
    21,
    157],⟨areaIndex (1,2,5),true,(69257/200000)⟩⟩,
    .regular ⟨.polynomial 18,[166,
    12,
    154],⟨areaIndex (1,2,8),true,(396449/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[176,
    25,
    21],⟨areaIndex (1,3,4),true,(47369/125000)⟩⟩,
    .regular ⟨.polynomial 34,[168,
    35,
    145],⟨areaIndex (1,3,8),true,(308419/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[178,
    24,
    22],⟨areaIndex (1,4,7),true,(191/500)⟩⟩,
    .regular ⟨.polynomial 35,[179,
    27,
    22],⟨areaIndex (1,4,9),true,(339783/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[175,
    26,
    141],⟨areaIndex (1,5,7),true,(345361/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[172,
    17,
    135],⟨areaIndex (1,7,8),true,(24007/62500)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (1,7,8),true,(24007/62500)⟩,
    ⟨areaIndex (1,5,7),true,(345361/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(339783/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(191/500)⟩,
    ⟨areaIndex (1,3,8),true,(308419/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(47369/125000)⟩,
    ⟨areaIndex (1,2,8),true,(396449/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(69257/200000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.polynomial 36,[161,
    42,
    145],⟨areaIndex (2,4,8),true,(28629/100000)⟩⟩,
    .regular ⟨.polynomial 23,[162,
    18,
    141],⟨areaIndex (2,5,8),true,(329309/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[163,
    18,
    139],⟨areaIndex (2,6,8),true,(168137/500000)⟩⟩,
    .regular ⟨.polynomial 37,[153,
    25,
    140],⟨areaIndex (3,6,8),true,(11333/40000)⟩⟩,
    .regular ⟨.polynomial 25,[144,
    19,
    140],⟨areaIndex (5,7,8),true,(63851/200000)⟩⟩,
    .regular ⟨.polynomial 26,[142,
    19,
    141],⟨areaIndex (6,7,8),true,(20549/62500)⟩⟩,
    .regular ⟨.polynomial 38,[225,
    44,
    223,
    12,
    197],⟨areaIndex (0,1,8),true,(24281/250000)⟩⟩,
    .regular ⟨.polynomial 27,[216,
    158,
    16,
    179,
    169],⟨areaIndex (0,3,7),true,(237/2500)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,3,7),true,(237/2500)⟩,
    ⟨areaIndex (0,1,8),true,(24281/250000)⟩,
    ⟨areaIndex (6,7,8),true,(20549/62500)⟩,
    ⟨areaIndex (5,7,8),true,(63851/200000)⟩,
    ⟨areaIndex (3,6,8),true,(11333/40000)⟩,
    ⟨areaIndex (2,6,8),true,(168137/500000)⟩,
    ⟨areaIndex (2,5,8),true,(329309/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(28629/100000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.polynomial 28,[208,
    5,
    205,
    173,
    218],⟨areaIndex (5,6,8),true,(99919/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[28,
    166,
    11,
    179,
    33],⟨areaIndex (2,4,9),true,(102181/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[200,
    161,
    10,
    182,
    172],⟨areaIndex (1,3,7),true,(1961/20000)⟩⟩,
    .regular ⟨.polynomial 31,[16,
    161,
    15,
    168,
    169],⟨areaIndex (1,3,9),true,(122611/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[45,
    163,
    184,
    8,
    183],⟨areaIndex (3,6,7),true,(96461/1000000)⟩⟩,
    .support 32 ⟨areaIndex (2,6,8),areaIndex (1,2,8),areaIndex (1,6,8),(1023/1000)⟩ [10,
    202] ⟨areaIndex (1,6,8),true,(4861/50000)⟩,
    .support 8 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [26,
    219] ⟨areaIndex (0,2,3),true,(7359/62500)⟩,
    .support 9 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [21,
    198] ⟨areaIndex (1,2,3),true,(25477/200000)⟩]
def state18 : List Endpoint := [⟨areaIndex (1,2,3),true,(25477/200000)⟩,
    ⟨areaIndex (0,2,3),true,(7359/62500)⟩,
    ⟨areaIndex (1,6,8),true,(4861/50000)⟩,
    ⟨areaIndex (3,6,7),true,(96461/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(122611/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(1961/20000)⟩,
    ⟨areaIndex (2,4,9),true,(102181/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(99919/1000000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.support 10 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [15,
    174] ⟨areaIndex (2,3,4),true,(4387/31250)⟩,
    .support 11 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [15,
    172] ⟨areaIndex (2,3,5),true,(70723/500000)⟩,
    .support 12 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [15,
    170] ⟨areaIndex (2,3,6),true,(174553/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[231,
    184,
    219,
    230,
    29,
    18,
    167],⟨areaIndex (4,6,8),true,(78409/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,3,false⟩,[221,
    0,
    217,
    224,
    238,
    25,
    24],⟨areaIndex (1,3,6),true,(150781/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,9,false⟩,[222,
    1,
    218,
    225,
    34,
    23,
    194],⟨areaIndex (1,6,9),true,(24303/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,2,false⟩,[221,
    13,
    219,
    222,
    241,
    29,
    28],⟨areaIndex (1,2,6),true,(161857/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[222,
    14,
    220,
    223,
    239,
    24,
    23],⟨areaIndex (1,6,7),true,(160057/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (1,6,7),true,(160057/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(161857/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(24303/200000)⟩,
    ⟨areaIndex (1,3,6),true,(150781/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(78409/500000)⟩,
    ⟨areaIndex (2,3,6),true,(174553/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(70723/500000)⟩,
    ⟨areaIndex (2,3,4),true,(4387/31250)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[216,
    189,
    201,
    1,
    29,
    7,
    184],⟨areaIndex (3,4,6),true,(135627/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[217,
    190,
    202,
    2,
    28,
    192,
    174],⟨areaIndex (4,6,7),true,(129957/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[218,
    191,
    203,
    3,
    28,
    16,
    173],⟨areaIndex (4,6,9),true,(31433/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),9,1,3,true⟩,[216,
    188,
    200,
    46,
    11,
    210],⟨areaIndex (1,3,9),false,(500431/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),9,3,7,true⟩,[217,
    189,
    201,
    47,
    17,
    200,
    179],⟨areaIndex (3,7,9),true,(18729/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[209,
    3,
    5,
    211,
    17,
    186,
    0],⟨areaIndex (3,6,9),true,(48687/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[188,
    175,
    180,
    187,
    15,
    244,
    42],⟨areaIndex (0,2,9),true,(192737/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[189,
    176,
    181,
    188,
    23,
    42,
    40],⟨areaIndex (0,7,9),true,(91489/500000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,7,9),true,(91489/500000)⟩,
    ⟨areaIndex (0,2,9),true,(192737/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(48687/500000)⟩,
    ⟨areaIndex (3,7,9),true,(18729/200000)⟩,
    ⟨areaIndex (1,3,9),false,(500431/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(31433/250000)⟩,
    ⟨areaIndex (4,6,7),true,(129957/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(135627/1000000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,2,false⟩,[190,
    177,
    182,
    189,
    16,
    40,
    38],⟨areaIndex (1,2,9),true,(214427/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,7,false⟩,[191,
    178,
    183,
    190,
    22,
    36,
    33],⟨areaIndex (1,7,9),true,(199727/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[192,
    179,
    184,
    191,
    16,
    203,
    32],⟨areaIndex (2,5,9),true,(71897/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[193,
    180,
    185,
    192,
    16,
    203,
    32],⟨areaIndex (2,6,9),true,(75471/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[194,
    181,
    186,
    193,
    192,
    185,
    31],⟨areaIndex (5,7,9),true,(66679/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[195,
    182,
    187,
    194,
    24,
    11,
    31],⟨areaIndex (6,7,9),true,(143877/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(6,7,8),9,0,1,false⟩,[177,
    174,
    175,
    0,
    255,
    254,
    31],⟨areaIndex (0,1,9),true,(1877/20000)⟩⟩,
    .regular ⟨.polynomial 13,[234,
    8,
    200],⟨areaIndex (0,2,8),true,(378737/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,2,8),true,(378737/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(1877/20000)⟩,
    ⟨areaIndex (6,7,9),true,(143877/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(66679/500000)⟩,
    ⟨areaIndex (2,6,9),true,(75471/500000)⟩,
    ⟨areaIndex (2,5,9),true,(71897/500000)⟩,
    ⟨areaIndex (1,7,9),true,(199727/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(214427/1000000)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.polynomial 33,[244,
    238,
    14],⟨areaIndex (0,4,7),true,(315957/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[245,
    238,
    21],⟨areaIndex (0,4,8),true,(171409/500000)⟩⟩,
    .regular ⟨.polynomial 15,[237,
    10,
    178],⟨areaIndex (0,7,8),true,(184489/500000)⟩⟩,
    .regular ⟨.polynomial 16,[225,
    20,
    211],⟨areaIndex (1,2,4),true,(347857/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[221,
    21,
    209],⟨areaIndex (1,2,5),true,(347857/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[218,
    12,
    206],⟨areaIndex (1,2,8),true,(400427/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[228,
    25,
    21],⟨areaIndex (1,3,4),true,(23713/62500)⟩⟩,
    .regular ⟨.polynomial 34,[220,
    35,
    197],⟨areaIndex (1,3,8),true,(308611/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (1,3,8),true,(308611/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(23713/62500)⟩,
    ⟨areaIndex (1,2,8),true,(400427/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(347857/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(347857/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(184489/500000)⟩,
    ⟨areaIndex (0,4,8),true,(171409/500000)⟩,
    ⟨areaIndex (0,4,7),true,(315957/1000000)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.regular ⟨.polynomial 20,[230,
    24,
    22],⟨areaIndex (1,4,7),true,(191507/500000)⟩⟩,
    .regular ⟨.polynomial 35,[231,
    27,
    22],⟨areaIndex (1,4,9),true,(340247/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[227,
    26,
    193],⟨areaIndex (1,5,7),true,(346057/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[224,
    17,
    187],⟨areaIndex (1,7,8),true,(385727/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[213,
    42,
    197],⟨areaIndex (2,4,8),true,(288181/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[214,
    18,
    193],⟨areaIndex (2,5,8),true,(164897/500000)⟩⟩,
    .regular ⟨.polynomial 24,[215,
    18,
    191],⟨areaIndex (2,6,8),true,(168471/500000)⟩⟩,
    .regular ⟨.polynomial 37,[205,
    25,
    192],⟨areaIndex (3,6,8),true,(141687/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (3,6,8),true,(141687/500000)⟩,
    ⟨areaIndex (2,6,8),true,(168471/500000)⟩,
    ⟨areaIndex (2,5,8),true,(164897/500000)⟩,
    ⟨areaIndex (2,4,8),true,(288181/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(385727/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(346057/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(340247/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(191507/500000)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.polynomial 25,[196,
    19,
    192],⟨areaIndex (5,7,8),true,(159679/500000)⟩⟩,
    .regular ⟨.polynomial 26,[194,
    19,
    193],⟨areaIndex (6,7,8),true,(329877/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[277,
    44,
    275,
    12,
    249],⟨areaIndex (0,1,8),true,(1532/15625)⟩⟩,
    .regular ⟨.polynomial 27,[268,
    210,
    16,
    231,
    221],⟨areaIndex (0,3,7),true,(4747/50000)⟩⟩,
    .regular ⟨.polynomial 28,[260,
    5,
    257,
    225,
    270],⟨areaIndex (5,6,8),true,(50041/500000)⟩⟩,
    .regular ⟨.polynomial 29,[28,
    218,
    11,
    231,
    33],⟨areaIndex (2,4,9),true,(2577/25000)⟩⟩,
    .regular ⟨.polynomial 30,[252,
    213,
    10,
    234,
    224],⟨areaIndex (1,3,7),true,(49191/500000)⟩⟩,
    .regular ⟨.polynomial 31,[16,
    213,
    15,
    220,
    221],⟨areaIndex (1,3,9),true,(122727/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (1,3,9),true,(122727/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(49191/500000)⟩,
    ⟨areaIndex (2,4,9),true,(2577/25000)⟩,
    ⟨areaIndex (5,6,8),true,(50041/500000)⟩,
    ⟨areaIndex (0,3,7),true,(4747/50000)⟩,
    ⟨areaIndex (0,1,8),true,(1532/15625)⟩,
    ⟨areaIndex (6,7,8),true,(329877/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(159679/500000)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step := [.regular ⟨.polynomial 39,[45,
    215,
    236,
    8,
    235],⟨areaIndex (3,6,7),true,(96741/1000000)⟩⟩,
    .support 32 ⟨areaIndex (2,6,8),areaIndex (1,2,8),areaIndex (1,6,8),(1023/1000)⟩ [10,
    254] ⟨areaIndex (1,6,8),true,(97413/1000000)⟩,
    .support 8 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [26,
    271] ⟨areaIndex (0,2,3),true,(23663/200000)⟩,
    .support 9 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [21,
    250] ⟨areaIndex (1,2,3),true,(128663/1000000)⟩,
    .support 10 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [15,
    226] ⟨areaIndex (2,3,4),true,(141311/1000000)⟩,
    .support 11 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [15,
    224] ⟨areaIndex (2,3,5),true,(70827/500000)⟩,
    .support 12 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [15,
    222] ⟨areaIndex (2,3,6),true,(1749/10000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[283,
    236,
    271,
    282,
    29,
    18,
    219],⟨areaIndex (4,6,8),true,(78613/500000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (4,6,8),true,(78613/500000)⟩,
    ⟨areaIndex (2,3,6),true,(1749/10000)⟩,
    ⟨areaIndex (2,3,5),true,(70827/500000)⟩,
    ⟨areaIndex (2,3,4),true,(141311/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(128663/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(23663/200000)⟩,
    ⟨areaIndex (1,6,8),true,(97413/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(96741/1000000)⟩] ++ state24
theorem checked25 : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step := [.regular ⟨.barycentric ⟨(0,8,4),6,1,3,false⟩,[273,
    0,
    269,
    276,
    290,
    25,
    24],⟨areaIndex (1,3,6),true,(30171/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,9,false⟩,[274,
    1,
    270,
    277,
    34,
    23,
    246],⟨areaIndex (1,6,9),true,(121659/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,2,false⟩,[273,
    13,
    271,
    274,
    293,
    29,
    28],⟨areaIndex (1,2,6),true,(162573/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[274,
    14,
    272,
    275,
    291,
    24,
    23],⟨areaIndex (1,6,7),true,(80177/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[268,
    241,
    253,
    1,
    29,
    7,
    236],⟨areaIndex (3,4,6),true,(33951/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[269,
    242,
    254,
    2,
    28,
    244,
    226],⟨areaIndex (4,6,7),true,(130087/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[270,
    243,
    255,
    3,
    28,
    16,
    225],⟨areaIndex (4,6,9),true,(125907/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),9,1,3,true⟩,[268,
    240,
    252,
    46,
    11,
    262],⟨areaIndex (1,3,9),false,(125067/250000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (1,3,9),false,(125067/250000)⟩,
    ⟨areaIndex (4,6,9),true,(125907/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(130087/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(33951/250000)⟩,
    ⟨areaIndex (1,6,7),true,(80177/500000)⟩,
    ⟨areaIndex (1,2,6),true,(162573/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(121659/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(30171/200000)⟩] ++ state25
theorem checked26 : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step := [.regular ⟨.barycentric ⟨(1,2,8),9,3,7,true⟩,[269,
    241,
    253,
    47,
    17,
    252,
    231],⟨areaIndex (3,7,9),true,(11711/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[261,
    3,
    5,
    263,
    17,
    238,
    0],⟨areaIndex (3,6,9),true,(487/5000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[240,
    227,
    232,
    239,
    15,
    296,
    42],⟨areaIndex (0,2,9),true,(193431/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[241,
    228,
    233,
    240,
    23,
    42,
    40],⟨areaIndex (0,7,9),true,(91623/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,2,false⟩,[242,
    229,
    234,
    241,
    16,
    40,
    38],⟨areaIndex (1,2,9),true,(216239/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,7,false⟩,[243,
    230,
    235,
    242,
    22,
    36,
    33],⟨areaIndex (1,7,9),true,(20041/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[244,
    231,
    236,
    243,
    16,
    255,
    32],⟨areaIndex (2,5,9),true,(143917/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[245,
    232,
    237,
    244,
    16,
    255,
    32],⟨areaIndex (2,6,9),true,(151123/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,6,9),true,(151123/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(143917/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(20041/100000)⟩,
    ⟨areaIndex (1,2,9),true,(216239/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(91623/500000)⟩,
    ⟨areaIndex (0,2,9),true,(193431/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(487/5000)⟩,
    ⟨areaIndex (3,7,9),true,(11711/125000)⟩] ++ state26
theorem checked27 : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[246,
    233,
    238,
    245,
    244,
    237,
    31],⟨areaIndex (5,7,9),true,(133377/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[247,
    234,
    239,
    246,
    24,
    11,
    31],⟨areaIndex (6,7,9),true,(5771/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(6,7,8),9,0,1,false⟩,[229,
    226,
    227,
    0,
    307,
    306,
    31],⟨areaIndex (0,1,9),true,(94043/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[286,
    8,
    252],⟨areaIndex (0,2,8),true,(379431/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[296,
    290,
    14],⟨areaIndex (0,4,7),true,(316087/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[297,
    290,
    21],⟨areaIndex (0,4,8),true,(171613/500000)⟩⟩,
    .regular ⟨.polynomial 15,[289,
    10,
    230],⟨areaIndex (0,7,8),true,(184623/500000)⟩⟩,
    .regular ⟨.polynomial 16,[277,
    20,
    263],⟨areaIndex (1,2,4),true,(348573/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (1,2,4),true,(348573/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(184623/500000)⟩,
    ⟨areaIndex (0,4,8),true,(171613/500000)⟩,
    ⟨areaIndex (0,4,7),true,(316087/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(379431/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(94043/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(5771/40000)⟩,
    ⟨areaIndex (5,7,9),true,(133377/1000000)⟩] ++ state27
theorem checked28 : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step := [.regular ⟨.polynomial 17,[273,
    21,
    261],⟨areaIndex (1,2,5),true,(348573/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[270,
    12,
    258],⟨areaIndex (1,2,8),true,(402239/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[280,
    25,
    21],⟨areaIndex (1,3,4),true,(379659/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[272,
    35,
    249],⟨areaIndex (1,3,8),true,(308727/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[282,
    24,
    22],⟨areaIndex (1,4,7),true,(383441/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[283,
    27,
    22],⟨areaIndex (1,4,9),true,(170283/500000)⟩⟩,
    .regular ⟨.polynomial 21,[279,
    26,
    245],⟨areaIndex (1,5,7),true,(173177/500000)⟩⟩,
    .regular ⟨.polynomial 22,[276,
    17,
    239],⟨areaIndex (1,7,8),true,(38641/100000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (1,7,8),true,(38641/100000)⟩,
    ⟨areaIndex (1,5,7),true,(173177/500000)⟩,
    ⟨areaIndex (1,4,9),true,(170283/500000)⟩,
    ⟨areaIndex (1,4,7),true,(383441/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(308727/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(379659/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(402239/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(348573/1000000)⟩] ++ state28
theorem checked29 : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step := [.regular ⟨.polynomial 36,[265,
    42,
    249],⟨areaIndex (2,4,8),true,(7227/25000)⟩⟩,
    .regular ⟨.polynomial 23,[266,
    18,
    245],⟨areaIndex (2,5,8),true,(329917/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[267,
    18,
    243],⟨areaIndex (2,6,8),true,(337123/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[257,
    25,
    244],⟨areaIndex (3,6,8),true,(1417/5000)⟩⟩,
    .regular ⟨.polynomial 25,[248,
    19,
    244],⟨areaIndex (5,7,8),true,(319377/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[246,
    19,
    245],⟨areaIndex (6,7,8),true,(13211/40000)⟩⟩,
    .regular ⟨.polynomial 38,[329,
    44,
    327,
    12,
    301],⟨areaIndex (0,1,8),true,(98443/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[320,
    262,
    16,
    283,
    273],⟨areaIndex (0,3,7),true,(18999/200000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,3,7),true,(18999/200000)⟩,
    ⟨areaIndex (0,1,8),true,(98443/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(13211/40000)⟩,
    ⟨areaIndex (5,7,8),true,(319377/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(1417/5000)⟩,
    ⟨areaIndex (2,6,8),true,(337123/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(329917/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(7227/25000)⟩] ++ state29
theorem checked30 : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step := [.regular ⟨.polynomial 28,[312,
    5,
    309,
    277,
    322],⟨areaIndex (5,6,8),true,(100127/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[28,
    270,
    11,
    283,
    33],⟨areaIndex (2,4,9),true,(10351/100000)⟩⟩,
    .regular ⟨.polynomial 30,[304,
    265,
    10,
    286,
    276],⟨areaIndex (1,3,7),true,(49261/500000)⟩⟩,
    .regular ⟨.polynomial 31,[16,
    265,
    15,
    272,
    273],⟨areaIndex (1,3,9),true,(15349/125000)⟩⟩,
    .regular ⟨.polynomial 39,[45,
    267,
    288,
    8,
    287],⟨areaIndex (3,6,7),true,(4841/50000)⟩⟩,
    .support 32 ⟨areaIndex (2,6,8),areaIndex (1,2,8),areaIndex (1,6,8),(1023/1000)⟩ [10,
    306] ⟨areaIndex (1,6,8),true,(48733/500000)⟩,
    .support 8 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [26,
    323] ⟨areaIndex (0,2,3),true,(29633/250000)⟩,
    .support 9 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [21,
    302] ⟨areaIndex (1,2,3),true,(25849/200000)⟩]
def state31 : List Endpoint := [⟨areaIndex (1,2,3),true,(25849/200000)⟩,
    ⟨areaIndex (0,2,3),true,(29633/250000)⟩,
    ⟨areaIndex (1,6,8),true,(48733/500000)⟩,
    ⟨areaIndex (3,6,7),true,(4841/50000)⟩,
    ⟨areaIndex (1,3,9),true,(15349/125000)⟩,
    ⟨areaIndex (1,3,7),true,(49261/500000)⟩,
    ⟨areaIndex (2,4,9),true,(10351/100000)⟩,
    ⟨areaIndex (5,6,8),true,(100127/1000000)⟩] ++ state30
theorem checked31 : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step := [.support 10 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [15,
    278] ⟨areaIndex (2,3,4),true,(17719/125000)⟩,
    .support 11 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [15,
    276] ⟨areaIndex (2,3,5),true,(141707/1000000)⟩,
    .support 12 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [15,
    274] ⟨areaIndex (2,3,6),true,(87497/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[335,
    288,
    323,
    334,
    29,
    18,
    271],⟨areaIndex (4,6,8),true,(157427/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,3,false⟩,[325,
    0,
    321,
    328,
    342,
    25,
    24],⟨areaIndex (1,3,6),true,(75449/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,9,false⟩,[326,
    1,
    322,
    329,
    34,
    23,
    298],⟨areaIndex (1,6,9),true,(60867/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,2,false⟩,[325,
    13,
    323,
    326,
    345,
    29,
    28],⟨areaIndex (1,2,6),true,(1629/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[326,
    14,
    324,
    327,
    343,
    24,
    23],⟨areaIndex (1,6,7),true,(1003/6250)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (1,6,7),true,(1003/6250)⟩,
    ⟨areaIndex (1,2,6),true,(1629/10000)⟩,
    ⟨areaIndex (1,6,9),true,(60867/500000)⟩,
    ⟨areaIndex (1,3,6),true,(75449/500000)⟩,
    ⟨areaIndex (4,6,8),true,(157427/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(87497/500000)⟩,
    ⟨areaIndex (2,3,5),true,(141707/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(17719/125000)⟩] ++ state31
theorem checked32 : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[320,
    293,
    305,
    1,
    29,
    7,
    288],⟨areaIndex (3,4,6),true,(33973/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[321,
    294,
    306,
    2,
    28,
    296,
    278],⟨areaIndex (4,6,7),true,(130141/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[322,
    295,
    307,
    3,
    28,
    16,
    277],⟨areaIndex (4,6,9),true,(63001/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),9,1,3,true⟩,[320,
    292,
    304,
    46,
    11,
    314],⟨areaIndex (1,3,9),false,(500193/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),9,3,7,true⟩,[321,
    293,
    305,
    47,
    17,
    304,
    283],⟨areaIndex (3,7,9),true,(46853/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[313,
    3,
    5,
    315,
    17,
    290,
    0],⟨areaIndex (3,6,9),true,(97413/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[292,
    279,
    284,
    291,
    15,
    348,
    42],⟨areaIndex (0,2,9),true,(96847/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[293,
    280,
    285,
    292,
    23,
    42,
    40],⟨areaIndex (0,7,9),true,(183353/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (0,7,9),true,(183353/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(96847/500000)⟩,
    ⟨areaIndex (3,6,9),true,(97413/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(46853/500000)⟩,
    ⟨areaIndex (1,3,9),false,(500193/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(63001/500000)⟩,
    ⟨areaIndex (4,6,7),true,(130141/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(33973/250000)⟩] ++ state32
theorem checked33 : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,2,false⟩,[294,
    281,
    286,
    293,
    16,
    40,
    38],⟨areaIndex (1,2,9),true,(27133/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,7,false⟩,[295,
    282,
    287,
    294,
    22,
    36,
    33],⟨areaIndex (1,7,9),true,(100349/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[296,
    283,
    288,
    295,
    16,
    307,
    32],⟨areaIndex (2,5,9),true,(143949/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[297,
    284,
    289,
    296,
    16,
    307,
    32],⟨areaIndex (2,6,9),true,(37793/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[298,
    285,
    290,
    297,
    296,
    289,
    31],⟨areaIndex (5,7,9),true,(6669/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[299,
    286,
    291,
    298,
    24,
    11,
    31],⟨areaIndex (6,7,9),true,(72203/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(6,7,8),9,0,1,false⟩,[281,
    278,
    279,
    0,
    359,
    358,
    31],⟨areaIndex (0,1,9),true,(47063/500000)⟩⟩,
    .regular ⟨.polynomial 13,[338,
    8,
    304],⟨areaIndex (0,2,8),true,(189847/500000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,2,8),true,(189847/500000)⟩,
    ⟨areaIndex (0,1,9),true,(47063/500000)⟩,
    ⟨areaIndex (6,7,9),true,(72203/500000)⟩,
    ⟨areaIndex (5,7,9),true,(6669/50000)⟩,
    ⟨areaIndex (2,6,9),true,(37793/250000)⟩,
    ⟨areaIndex (2,5,9),true,(143949/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(100349/500000)⟩,
    ⟨areaIndex (1,2,9),true,(27133/125000)⟩] ++ state33
theorem checked34 : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step := [.regular ⟨.polynomial 33,[348,
    342,
    14],⟨areaIndex (0,4,7),true,(316141/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[349,
    342,
    21],⟨areaIndex (0,4,8),true,(343427/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[341,
    10,
    282],⟨areaIndex (0,7,8),true,(369353/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[329,
    20,
    315],⟨areaIndex (1,2,4),true,(3489/10000)⟩⟩,
    .regular ⟨.polynomial 17,[325,
    21,
    313],⟨areaIndex (1,2,5),true,(3489/10000)⟩⟩,
    .regular ⟨.polynomial 18,[322,
    12,
    310],⟨areaIndex (1,2,8),true,(50383/125000)⟩⟩,
    .regular ⟨.polynomial 19,[332,
    25,
    21],⟨areaIndex (1,3,4),true,(37979/100000)⟩⟩,
    .regular ⟨.polynomial 34,[324,
    35,
    301],⟨areaIndex (1,3,8),true,(38599/125000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (1,3,8),true,(38599/125000)⟩,
    ⟨areaIndex (1,3,4),true,(37979/100000)⟩,
    ⟨areaIndex (1,2,8),true,(50383/125000)⟩,
    ⟨areaIndex (1,2,5),true,(3489/10000)⟩,
    ⟨areaIndex (1,2,4),true,(3489/10000)⟩,
    ⟨areaIndex (0,7,8),true,(369353/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(343427/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(316141/1000000)⟩] ++ state34
theorem checked35 : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step := [.regular ⟨.polynomial 20,[334,
    24,
    22],⟨areaIndex (1,4,7),true,(383621/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[335,
    27,
    22],⟨areaIndex (1,4,9),true,(5324/15625)⟩⟩,
    .regular ⟨.polynomial 21,[331,
    26,
    297],⟨areaIndex (1,5,7),true,(4331/12500)⟩⟩,
    .regular ⟨.polynomial 22,[328,
    17,
    291],⟨areaIndex (1,7,8),true,(193349/500000)⟩⟩,
    .regular ⟨.polynomial 36,[317,
    42,
    301],⟨areaIndex (2,4,8),true,(28951/100000)⟩⟩,
    .regular ⟨.polynomial 23,[318,
    18,
    297],⟨areaIndex (2,5,8),true,(329949/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[319,
    18,
    295],⟨areaIndex (2,6,8),true,(84293/250000)⟩⟩,
    .regular ⟨.polynomial 37,[309,
    25,
    296],⟨areaIndex (3,6,8),true,(283413/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (3,6,8),true,(283413/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(84293/250000)⟩,
    ⟨areaIndex (2,5,8),true,(329949/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(28951/100000)⟩,
    ⟨areaIndex (1,7,8),true,(193349/500000)⟩,
    ⟨areaIndex (1,5,7),true,(4331/12500)⟩,
    ⟨areaIndex (1,4,9),true,(5324/15625)⟩,
    ⟨areaIndex (1,4,7),true,(383621/1000000)⟩] ++ state35
theorem checked36 : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step := [.regular ⟨.polynomial 25,[300,
    19,
    296],⟨areaIndex (5,7,8),true,(15969/50000)⟩⟩,
    .regular ⟨.polynomial 26,[298,
    19,
    297],⟨areaIndex (6,7,8),true,(165203/500000)⟩⟩,
    .regular ⟨.polynomial 38,[381,
    44,
    379,
    12,
    353],⟨areaIndex (0,1,8),true,(12327/125000)⟩⟩,
    .regular ⟨.polynomial 27,[372,
    314,
    16,
    335,
    325],⟨areaIndex (0,3,7),true,(95017/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[364,
    5,
    361,
    329,
    374],⟨areaIndex (5,6,8),true,(100139/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[28,
    322,
    11,
    335,
    33],⟨areaIndex (2,4,9),true,(10371/100000)⟩⟩,
    .regular ⟨.polynomial 30,[356,
    317,
    10,
    338,
    328],⟨areaIndex (1,3,7),true,(49291/500000)⟩⟩,
    .regular ⟨.polynomial 31,[16,
    317,
    15,
    324,
    325],⟨areaIndex (1,3,9),true,(122827/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (1,3,9),true,(122827/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(49291/500000)⟩,
    ⟨areaIndex (2,4,9),true,(10371/100000)⟩,
    ⟨areaIndex (5,6,8),true,(100139/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(95017/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(12327/125000)⟩,
    ⟨areaIndex (6,7,8),true,(165203/500000)⟩,
    ⟨areaIndex (5,7,8),true,(15969/50000)⟩] ++ state36
theorem checked37 : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step := [.regular ⟨.polynomial 39,[45,
    319,
    340,
    8,
    339],⟨areaIndex (3,6,7),true,(96843/1000000)⟩⟩,
    .support 32 ⟨areaIndex (2,6,8),areaIndex (1,2,8),areaIndex (1,6,8),(1023/1000)⟩ [10,
    358] ⟨areaIndex (1,6,8),true,(2437/25000)⟩,
    .support 8 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [26,
    375] ⟨areaIndex (0,2,3),true,(59307/500000)⟩,
    .support 9 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [21,
    354] ⟨areaIndex (1,2,3),true,(12951/100000)⟩,
    .support 10 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [15,
    330] ⟨areaIndex (2,3,4),true,(141963/1000000)⟩,
    .support 11 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [15,
    328] ⟨areaIndex (2,3,5),true,(3543/25000)⟩,
    .support 12 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [15,
    326] ⟨areaIndex (2,3,6),true,(175019/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[387,
    340,
    375,
    386,
    29,
    18,
    323],⟨areaIndex (4,6,8),true,(39381/250000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (4,6,8),true,(39381/250000)⟩,
    ⟨areaIndex (2,3,6),true,(175019/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(3543/25000)⟩,
    ⟨areaIndex (2,3,4),true,(141963/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(12951/100000)⟩,
    ⟨areaIndex (0,2,3),true,(59307/500000)⟩,
    ⟨areaIndex (1,6,8),true,(2437/25000)⟩,
    ⟨areaIndex (3,6,7),true,(96843/1000000)⟩] ++ state37
theorem checked38 : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step := [.regular ⟨.barycentric ⟨(0,8,4),6,1,3,false⟩,[377,
    0,
    373,
    380,
    394,
    25,
    24],⟨areaIndex (1,3,6),true,(3773/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,9,false⟩,[378,
    1,
    374,
    381,
    34,
    23,
    350],⟨areaIndex (1,6,9),true,(12177/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,2,false⟩,[377,
    13,
    375,
    378,
    397,
    29,
    28],⟨areaIndex (1,2,6),true,(20381/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[378,
    14,
    376,
    379,
    395,
    24,
    23],⟨areaIndex (1,6,7),true,(160533/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[372,
    345,
    357,
    1,
    29,
    7,
    340],⟨areaIndex (3,4,6),true,(2124/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[373,
    346,
    358,
    2,
    28,
    348,
    330],⟨areaIndex (4,6,7),true,(32541/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[374,
    347,
    359,
    3,
    28,
    16,
    329],⟨areaIndex (4,6,9),true,(2521/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),9,1,3,true⟩,[372,
    344,
    356,
    46,
    11,
    366],⟨areaIndex (1,3,9),false,(500159/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (1,3,9),false,(500159/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(2521/20000)⟩,
    ⟨areaIndex (4,6,7),true,(32541/250000)⟩,
    ⟨areaIndex (3,4,6),true,(2124/15625)⟩,
    ⟨areaIndex (1,6,7),true,(160533/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(20381/125000)⟩,
    ⟨areaIndex (1,6,9),true,(12177/100000)⟩,
    ⟨areaIndex (1,3,6),true,(3773/25000)⟩] ++ state38
theorem checked39 : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step := [.regular ⟨.barycentric ⟨(1,2,8),9,3,7,true⟩,[373,
    345,
    357,
    47,
    17,
    356,
    335],⟨areaIndex (3,7,9),true,(93713/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[365,
    3,
    5,
    367,
    17,
    342,
    0],⟨areaIndex (3,6,9),true,(4871/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[344,
    331,
    336,
    343,
    15,
    400,
    42],⟨areaIndex (0,2,9),true,(96897/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[345,
    332,
    337,
    344,
    23,
    42,
    40],⟨areaIndex (0,7,9),true,(45849/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,2,false⟩,[346,
    333,
    338,
    345,
    16,
    40,
    38],⟨areaIndex (1,2,9),true,(1359/6250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,7,false⟩,[347,
    334,
    339,
    346,
    22,
    36,
    33],⟨areaIndex (1,7,9),true,(10041/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[348,
    335,
    340,
    347,
    16,
    359,
    32],⟨areaIndex (2,5,9),true,(143957/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[349,
    336,
    341,
    348,
    16,
    359,
    32],⟨areaIndex (2,6,9),true,(30237/200000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (2,6,9),true,(30237/200000)⟩,
    ⟨areaIndex (2,5,9),true,(143957/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(10041/50000)⟩,
    ⟨areaIndex (1,2,9),true,(1359/6250)⟩,
    ⟨areaIndex (0,7,9),true,(45849/250000)⟩,
    ⟨areaIndex (0,2,9),true,(96897/500000)⟩,
    ⟨areaIndex (3,6,9),true,(4871/50000)⟩,
    ⟨areaIndex (3,7,9),true,(93713/1000000)⟩] ++ state39
theorem checked40 : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[350,
    337,
    342,
    349,
    348,
    341,
    31],⟨areaIndex (5,7,9),true,(133381/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[351,
    338,
    343,
    350,
    24,
    11,
    31],⟨areaIndex (6,7,9),true,(144449/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(6,7,8),9,0,1,false⟩,[333,
    330,
    331,
    0,
    411,
    410,
    31],⟨areaIndex (0,1,9),true,(47081/500000)⟩⟩,
    .regular ⟨.polynomial 13,[390,
    8,
    356],⟨areaIndex (0,2,8),true,(189897/500000)⟩⟩,
    .regular ⟨.polynomial 33,[400,
    394,
    14],⟨areaIndex (0,4,7),true,(79041/250000)⟩⟩,
    .regular ⟨.polynomial 14,[401,
    394,
    21],⟨areaIndex (0,4,8),true,(85881/250000)⟩⟩,
    .regular ⟨.polynomial 15,[393,
    10,
    334],⟨areaIndex (0,7,8),true,(92349/250000)⟩⟩,
    .regular ⟨.polynomial 16,[381,
    20,
    367],⟨areaIndex (1,2,4),true,(43631/125000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (1,2,4),true,(43631/125000)⟩,
    ⟨areaIndex (0,7,8),true,(92349/250000)⟩,
    ⟨areaIndex (0,4,8),true,(85881/250000)⟩,
    ⟨areaIndex (0,4,7),true,(79041/250000)⟩,
    ⟨areaIndex (0,2,8),true,(189897/500000)⟩,
    ⟨areaIndex (0,1,9),true,(47081/500000)⟩,
    ⟨areaIndex (6,7,9),true,(144449/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(133381/1000000)⟩] ++ state40
theorem checked41 : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step := [.regular ⟨.polynomial 17,[377,
    21,
    365],⟨areaIndex (1,2,5),true,(43631/125000)⟩⟩,
    .regular ⟨.polynomial 18,[374,
    12,
    362],⟨areaIndex (1,2,8),true,(5043/12500)⟩⟩,
    .regular ⟨.polynomial 19,[384,
    25,
    21],⟨areaIndex (1,3,4),true,(23741/62500)⟩⟩,
    .regular ⟨.polynomial 34,[376,
    35,
    353],⟨areaIndex (1,3,8),true,(308827/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[386,
    24,
    22],⟨areaIndex (1,4,7),true,(383697/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[387,
    27,
    22],⟨areaIndex (1,4,9),true,(17041/50000)⟩⟩,
    .regular ⟨.polynomial 21,[383,
    26,
    349],⟨areaIndex (1,5,7),true,(346533/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[380,
    17,
    343],⟨areaIndex (1,7,8),true,(19341/50000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (1,7,8),true,(19341/50000)⟩,
    ⟨areaIndex (1,5,7),true,(346533/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(17041/50000)⟩,
    ⟨areaIndex (1,4,7),true,(383697/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(308827/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(23741/62500)⟩,
    ⟨areaIndex (1,2,8),true,(5043/12500)⟩,
    ⟨areaIndex (1,2,5),true,(43631/125000)⟩] ++ state41
theorem checked42 : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step := [.regular ⟨.polynomial 36,[369,
    42,
    353],⟨areaIndex (2,4,8),true,(28971/100000)⟩⟩,
    .regular ⟨.polynomial 23,[370,
    18,
    349],⟨areaIndex (2,5,8),true,(329957/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[371,
    18,
    347],⟨areaIndex (2,6,8),true,(67437/200000)⟩⟩,
    .regular ⟨.polynomial 37,[361,
    25,
    348],⟨areaIndex (3,6,8),true,(14171/50000)⟩⟩,
    .regular ⟨.polynomial 25,[352,
    19,
    348],⟨areaIndex (5,7,8),true,(319381/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[350,
    19,
    349],⟨areaIndex (6,7,8),true,(330449/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[433,
    44,
    431,
    12,
    405],⟨areaIndex (0,1,8),true,(24673/250000)⟩⟩,
    .regular ⟨.polynomial 27,[424,
    366,
    16,
    387,
    377],⟨areaIndex (0,3,7),true,(47513/500000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,3,7),true,(47513/500000)⟩,
    ⟨areaIndex (0,1,8),true,(24673/250000)⟩,
    ⟨areaIndex (6,7,8),true,(330449/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(319381/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(14171/50000)⟩,
    ⟨areaIndex (2,6,8),true,(67437/200000)⟩,
    ⟨areaIndex (2,5,8),true,(329957/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(28971/100000)⟩] ++ state42
theorem checked43 : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step := [.regular ⟨.polynomial 28,[416,
    5,
    413,
    381,
    426],⟨areaIndex (5,6,8),true,(50071/500000)⟩⟩,
    .regular ⟨.polynomial 29,[28,
    374,
    11,
    387,
    33],⟨areaIndex (2,4,9),true,(103803/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[408,
    369,
    10,
    390,
    380],⟨areaIndex (1,3,7),true,(98607/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[16,
    369,
    15,
    376,
    377],⟨areaIndex (1,3,9),true,(24569/200000)⟩⟩,
    .regular ⟨.polynomial 39,[45,
    371,
    392,
    8,
    391],⟨areaIndex (3,6,7),true,(96849/1000000)⟩⟩,
    .support 32 ⟨areaIndex (2,6,8),areaIndex (1,2,8),areaIndex (1,6,8),(1023/1000)⟩ [10,
    410] ⟨areaIndex (1,6,8),true,(24371/250000)⟩,
    .support 8 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [26,
    427] ⟨areaIndex (0,2,3),true,(59323/500000)⟩,
    .support 9 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [21,
    406] ⟨areaIndex (1,2,3),true,(129631/1000000)⟩]
def state44 : List Endpoint := [⟨areaIndex (1,2,3),true,(129631/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(59323/500000)⟩,
    ⟨areaIndex (1,6,8),true,(24371/250000)⟩,
    ⟨areaIndex (3,6,7),true,(96849/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(24569/200000)⟩,
    ⟨areaIndex (1,3,7),true,(98607/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(103803/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(50071/500000)⟩] ++ state43
theorem checked44 : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step := [.support 10 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [15,
    382] ⟨areaIndex (2,3,4),true,(142061/1000000)⟩,
    .support 11 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [15,
    380] ⟨areaIndex (2,3,5),true,(35431/250000)⟩,
    .support 12 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [15,
    378] ⟨areaIndex (2,3,6),true,(87513/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[439,
    392,
    427,
    438,
    29,
    18,
    375],⟨areaIndex (4,6,8),true,(157569/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,3,false⟩,[429,
    0,
    425,
    432,
    446,
    25,
    24],⟨areaIndex (1,3,6),true,(37733/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,9,false⟩,[430,
    1,
    426,
    433,
    34,
    23,
    402],⟨areaIndex (1,6,9),true,(121787/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,2,false⟩,[429,
    13,
    427,
    430,
    449,
    29,
    28],⟨areaIndex (1,2,6),true,(40779/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[430,
    14,
    428,
    431,
    447,
    24,
    23],⟨areaIndex (1,6,7),true,(40139/250000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (1,6,7),true,(40139/250000)⟩,
    ⟨areaIndex (1,2,6),true,(40779/250000)⟩,
    ⟨areaIndex (1,6,9),true,(121787/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(37733/250000)⟩,
    ⟨areaIndex (4,6,8),true,(157569/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(87513/500000)⟩,
    ⟨areaIndex (2,3,5),true,(35431/250000)⟩,
    ⟨areaIndex (2,3,4),true,(142061/1000000)⟩] ++ state44
theorem checked45 : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[424,
    397,
    409,
    1,
    29,
    7,
    392],⟨areaIndex (3,4,6),true,(135957/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[425,
    398,
    410,
    2,
    28,
    400,
    382],⟨areaIndex (4,6,7),true,(65087/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[426,
    399,
    411,
    3,
    28,
    16,
    381],⟨areaIndex (4,6,9),true,(15759/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),9,1,3,true⟩,[424,
    396,
    408,
    46,
    11,
    418],⟨areaIndex (1,3,9),false,(31259/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),9,3,7,true⟩,[425,
    397,
    409,
    47,
    17,
    408,
    387],⟨areaIndex (3,7,9),true,(93717/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[417,
    3,
    5,
    419,
    17,
    394,
    0],⟨areaIndex (3,6,9),true,(97423/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[396,
    383,
    388,
    395,
    15,
    452,
    42],⟨areaIndex (0,2,9),true,(24229/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[397,
    384,
    389,
    396,
    23,
    42,
    40],⟨areaIndex (0,7,9),true,(183413/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (0,7,9),true,(183413/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(24229/125000)⟩,
    ⟨areaIndex (3,6,9),true,(97423/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(93717/1000000)⟩,
    ⟨areaIndex (1,3,9),false,(31259/62500)⟩,
    ⟨areaIndex (4,6,9),true,(15759/125000)⟩,
    ⟨areaIndex (4,6,7),true,(65087/500000)⟩,
    ⟨areaIndex (3,4,6),true,(135957/1000000)⟩] ++ state45
theorem checked46 : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,2,false⟩,[398,
    385,
    390,
    397,
    16,
    40,
    38],⟨areaIndex (1,2,9),true,(217611/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,7,false⟩,[399,
    386,
    391,
    398,
    22,
    36,
    33],⟨areaIndex (1,7,9),true,(200871/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[400,
    387,
    392,
    399,
    16,
    411,
    32],⟨areaIndex (2,5,9),true,(143959/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[401,
    388,
    393,
    400,
    16,
    411,
    32],⟨areaIndex (2,6,9),true,(37797/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[402,
    389,
    394,
    401,
    23,
    10,
    30],⟨areaIndex (6,7,9),true,(72231/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(6,7,8),9,0,1,false⟩,[384,
    381,
    382,
    0,
    462,
    461,
    30],⟨areaIndex (0,1,9),true,(47089/500000)⟩⟩,
    .regular ⟨.polynomial 13,[441,
    7,
    407],⟨areaIndex (0,2,8),true,(47479/125000)⟩⟩,
    .regular ⟨.polynomial 33,[451,
    445,
    13],⟨areaIndex (0,4,7),true,(158087/500000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (0,4,7),true,(158087/500000)⟩,
    ⟨areaIndex (0,2,8),true,(47479/125000)⟩,
    ⟨areaIndex (0,1,9),true,(47089/500000)⟩,
    ⟨areaIndex (6,7,9),true,(72231/500000)⟩,
    ⟨areaIndex (2,6,9),true,(37797/250000)⟩,
    ⟨areaIndex (2,5,9),true,(143959/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(200871/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(217611/1000000)⟩] ++ state46
theorem checked47 : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step := [.regular ⟨.polynomial 14,[452,
    445,
    20],⟨areaIndex (0,4,8),true,(343569/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[444,
    9,
    385],⟨areaIndex (0,7,8),true,(369413/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[432,
    19,
    418],⟨areaIndex (1,2,4),true,(87279/250000)⟩⟩,
    .regular ⟨.polynomial 17,[428,
    20,
    416],⟨areaIndex (1,2,5),true,(87279/250000)⟩⟩,
    .regular ⟨.polynomial 18,[425,
    11,
    413],⟨areaIndex (1,2,8),true,(403611/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[435,
    24,
    20],⟨areaIndex (1,3,4),true,(379889/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[427,
    34,
    404],⟨areaIndex (1,3,8),true,(61769/200000)⟩⟩,
    .regular ⟨.polynomial 20,[437,
    23,
    21],⟨areaIndex (1,4,7),true,(38373/100000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (1,4,7),true,(38373/100000)⟩,
    ⟨areaIndex (1,3,8),true,(61769/200000)⟩,
    ⟨areaIndex (1,3,4),true,(379889/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(403611/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(87279/250000)⟩,
    ⟨areaIndex (1,2,4),true,(87279/250000)⟩,
    ⟨areaIndex (0,7,8),true,(369413/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(343569/1000000)⟩] ++ state47
theorem checked48 : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step := [.regular ⟨.polynomial 35,[438,
    26,
    21],⟨areaIndex (1,4,9),true,(340859/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[434,
    25,
    400],⟨areaIndex (1,5,7),true,(86639/250000)⟩⟩,
    .regular ⟨.polynomial 22,[431,
    16,
    394],⟨areaIndex (1,7,8),true,(386871/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[420,
    41,
    404],⟨areaIndex (2,4,8),true,(289803/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[421,
    17,
    400],⟨areaIndex (2,5,8),true,(329959/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[422,
    17,
    398],⟨areaIndex (2,6,8),true,(84297/250000)⟩⟩,
    .regular ⟨.polynomial 37,[412,
    24,
    399],⟨areaIndex (3,6,8),true,(283423/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[400,
    18,
    399],⟨areaIndex (6,7,8),true,(165231/500000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (6,7,8),true,(165231/500000)⟩,
    ⟨areaIndex (3,6,8),true,(283423/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(84297/250000)⟩,
    ⟨areaIndex (2,5,8),true,(329959/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(289803/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(386871/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(86639/250000)⟩,
    ⟨areaIndex (1,4,9),true,(340859/1000000)⟩] ++ state48
theorem checked49 : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step := [.regular ⟨.polynomial 38,[483,
    42,
    481,
    11,
    455],⟨areaIndex (0,1,8),true,(98727/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[474,
    416,
    15,
    437,
    427],⟨areaIndex (0,3,7),true,(95029/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[25,
    423,
    9,
    436,
    30],⟨areaIndex (2,4,9),true,(20769/200000)⟩⟩,
    .regular ⟨.polynomial 30,[457,
    418,
    8,
    439,
    429],⟨areaIndex (1,3,7),true,(98617/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[14,
    418,
    13,
    425,
    426],⟨areaIndex (1,3,9),true,(24571/200000)⟩⟩,
    .regular ⟨.polynomial 39,[42,
    420,
    441,
    6,
    440],⟨areaIndex (3,6,7),true,(24213/250000)⟩⟩,
    .support 8 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [23,
    475] ⟨areaIndex (0,2,3),true,(118657/1000000)⟩,
    .support 9 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [18,
    454] ⟨areaIndex (1,2,3),true,(64843/500000)⟩]
def state50 : List Endpoint := [⟨areaIndex (1,2,3),true,(64843/500000)⟩,
    ⟨areaIndex (0,2,3),true,(118657/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(24213/250000)⟩,
    ⟨areaIndex (1,3,9),true,(24571/200000)⟩,
    ⟨areaIndex (1,3,7),true,(98617/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(20769/200000)⟩,
    ⟨areaIndex (0,3,7),true,(95029/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(98727/1000000)⟩] ++ state49
theorem checked50 : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step := [.support 10 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [12,
    430] ⟨areaIndex (2,3,4),true,(71053/500000)⟩,
    .support 11 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [12,
    428] ⟨areaIndex (2,3,5),true,(5669/40000)⟩,
    .support 12 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [12,
    426] ⟨areaIndex (2,3,6),true,(43757/250000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[487,
    440,
    475,
    486,
    26,
    15,
    423],⟨areaIndex (4,6,8),true,(15759/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,3,false⟩,[477,
    0,
    473,
    480,
    494,
    22,
    21],⟨areaIndex (1,3,6),true,(75469/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,9,false⟩,[478,
    1,
    474,
    481,
    31,
    20,
    450],⟨areaIndex (1,6,9),true,(60897/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,2,false⟩,[477,
    61,
    475,
    478,
    497,
    26,
    25],⟨areaIndex (1,2,6),true,(163147/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[478,
    62,
    476,
    479,
    495,
    21,
    20],⟨areaIndex (1,6,7),true,(32113/200000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (1,6,7),true,(32113/200000)⟩,
    ⟨areaIndex (1,2,6),true,(163147/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(60897/500000)⟩,
    ⟨areaIndex (1,3,6),true,(75469/500000)⟩,
    ⟨areaIndex (4,6,8),true,(15759/100000)⟩,
    ⟨areaIndex (2,3,6),true,(43757/250000)⟩,
    ⟨areaIndex (2,3,5),true,(5669/40000)⟩,
    ⟨areaIndex (2,3,4),true,(71053/500000)⟩] ++ state50
theorem checked51 : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[472,
    445,
    457,
    1,
    26,
    7,
    440],⟨areaIndex (3,4,6),true,(135967/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[473,
    446,
    458,
    2,
    25,
    448,
    430],⟨areaIndex (4,6,7),true,(65089/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[474,
    447,
    459,
    3,
    25,
    15,
    429],⟨areaIndex (4,6,9),true,(126083/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),9,1,3,true⟩,[472,
    444,
    456,
    42,
    11,
    466],⟨areaIndex (1,3,9),false,(500137/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),9,3,7,true⟩,[473,
    445,
    457,
    43,
    16,
    456,
    435],⟨areaIndex (3,7,9),true,(46859/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[465,
    3,
    5,
    467,
    16,
    442,
    0],⟨areaIndex (3,6,9),true,(3897/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[444,
    431,
    436,
    443,
    15,
    500,
    39],⟨areaIndex (0,2,9),true,(96923/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[445,
    432,
    437,
    444,
    21,
    39,
    37],⟨areaIndex (0,7,9),true,(9171/50000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (0,7,9),true,(9171/50000)⟩,
    ⟨areaIndex (0,2,9),true,(96923/500000)⟩,
    ⟨areaIndex (3,6,9),true,(3897/40000)⟩,
    ⟨areaIndex (3,7,9),true,(46859/500000)⟩,
    ⟨areaIndex (1,3,9),false,(500137/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(126083/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(65089/500000)⟩,
    ⟨areaIndex (3,4,6),true,(135967/1000000)⟩] ++ state51
theorem checked52 : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,2,false⟩,[446,
    433,
    438,
    445,
    16,
    37,
    35],⟨areaIndex (1,2,9),true,(217689/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,7,false⟩,[447,
    434,
    439,
    446,
    21,
    33,
    30],⟨areaIndex (1,7,9),true,(200893/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[448,
    435,
    440,
    447,
    15,
    458,
    28],⟨areaIndex (2,6,9),true,(151189/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[449,
    436,
    441,
    448,
    21,
    9,
    27],⟨areaIndex (6,7,9),true,(144467/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(6,7,8),9,0,1,false⟩,[431,
    428,
    429,
    0,
    509,
    508,
    27],⟨areaIndex (0,1,9),true,(18837/200000)⟩⟩,
    .regular ⟨.polynomial 13,[488,
    6,
    454],⟨areaIndex (0,2,8),true,(189923/500000)⟩⟩,
    .regular ⟨.polynomial 33,[498,
    492,
    12],⟨areaIndex (0,4,7),true,(158089/500000)⟩⟩,
    .regular ⟨.polynomial 14,[499,
    492,
    19],⟨areaIndex (0,4,8),true,(34359/100000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (0,4,8),true,(34359/100000)⟩,
    ⟨areaIndex (0,4,7),true,(158089/500000)⟩,
    ⟨areaIndex (0,2,8),true,(189923/500000)⟩,
    ⟨areaIndex (0,1,9),true,(18837/200000)⟩,
    ⟨areaIndex (6,7,9),true,(144467/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(151189/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(200893/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(217689/1000000)⟩] ++ state52
theorem checked53 : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step := [.regular ⟨.polynomial 15,[491,
    8,
    432],⟨areaIndex (0,7,8),true,(18471/50000)⟩⟩,
    .regular ⟨.polynomial 16,[479,
    18,
    465],⟨areaIndex (1,2,4),true,(349147/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[475,
    19,
    463],⟨areaIndex (1,2,5),true,(349147/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[472,
    10,
    460],⟨areaIndex (1,2,8),true,(403689/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[482,
    23,
    19],⟨areaIndex (1,3,4),true,(75981/200000)⟩⟩,
    .regular ⟨.polynomial 34,[474,
    32,
    451],⟨areaIndex (1,3,8),true,(61771/200000)⟩⟩,
    .regular ⟨.polynomial 20,[484,
    22,
    20],⟨areaIndex (1,4,7),true,(383743/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[485,
    25,
    20],⟨areaIndex (1,4,9),true,(340877/1000000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (1,4,9),true,(340877/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(383743/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(61771/200000)⟩,
    ⟨areaIndex (1,3,4),true,(75981/200000)⟩,
    ⟨areaIndex (1,2,8),true,(403689/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(349147/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(349147/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(18471/50000)⟩] ++ state53
theorem checked54 : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step := [.regular ⟨.polynomial 21,[481,
    24,
    447],⟨areaIndex (1,5,7),true,(69313/200000)⟩⟩,
    .regular ⟨.polynomial 22,[478,
    15,
    441],⟨areaIndex (1,7,8),true,(386893/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[467,
    39,
    451],⟨areaIndex (2,4,8),true,(57969/200000)⟩⟩,
    .regular ⟨.polynomial 24,[468,
    16,
    444],⟨areaIndex (2,6,8),true,(337189/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[458,
    22,
    445],⟨areaIndex (3,6,8),true,(11337/40000)⟩⟩,
    .regular ⟨.polynomial 26,[446,
    17,
    445],⟨areaIndex (6,7,8),true,(330467/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[529,
    88,
    527,
    10,
    501],⟨areaIndex (0,1,8),true,(49371/500000)⟩⟩,
    .regular ⟨.polynomial 27,[520,
    462,
    14,
    483,
    473],⟨areaIndex (0,3,7),true,(95031/1000000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (0,3,7),true,(95031/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(49371/500000)⟩,
    ⟨areaIndex (6,7,8),true,(330467/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(11337/40000)⟩,
    ⟨areaIndex (2,6,8),true,(337189/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(57969/200000)⟩,
    ⟨areaIndex (1,7,8),true,(386893/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(69313/200000)⟩] ++ state54
theorem checked55 : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step := [.regular ⟨.polynomial 28,[512,
    4,
    509,
    477,
    522],⟨areaIndex (5,6,8),true,(100143/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[24,
    470,
    9,
    483,
    29],⟨areaIndex (2,4,9),true,(12983/125000)⟩⟩,
    .regular ⟨.polynomial 30,[504,
    465,
    8,
    486,
    476],⟨areaIndex (1,3,7),true,(49311/500000)⟩⟩,
    .regular ⟨.polynomial 31,[14,
    465,
    13,
    472,
    473],⟨areaIndex (1,3,9),true,(122859/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[41,
    467,
    488,
    7,
    469],⟨areaIndex (2,3,8),true,(95157/1000000)⟩⟩,
    .support 32 ⟨areaIndex (2,6,8),areaIndex (1,2,8),areaIndex (1,6,8),(1023/1000)⟩ [9,
    506] ⟨areaIndex (1,6,8),true,(19497/200000)⟩,
    .support 8 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [24,
    523] ⟨areaIndex (0,2,3),true,(59331/500000)⟩,
    .support 9 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [19,
    502] ⟨areaIndex (1,2,3),true,(129711/1000000)⟩]
def state56 : List Endpoint := [⟨areaIndex (1,2,3),true,(129711/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(59331/500000)⟩,
    ⟨areaIndex (1,6,8),true,(19497/200000)⟩,
    ⟨areaIndex (2,3,8),true,(95157/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(122859/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(49311/500000)⟩,
    ⟨areaIndex (2,4,9),true,(12983/125000)⟩,
    ⟨areaIndex (5,6,8),true,(100143/1000000)⟩] ++ state55
theorem checked56 : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step := [.support 10 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [13,
    478] ⟨areaIndex (2,3,4),true,(142127/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[533,
    486,
    521,
    532,
    25,
    14,
    469],⟨areaIndex (4,6,8),true,(197/1250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,3,false⟩,[523,
    0,
    519,
    526,
    540,
    21,
    20],⟨areaIndex (1,3,6),true,(150941/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,9,false⟩,[524,
    1,
    520,
    527,
    30,
    19,
    496],⟨areaIndex (1,6,9),true,(60899/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,2,false⟩,[523,
    11,
    521,
    524,
    543,
    25,
    24],⟨areaIndex (1,2,6),true,(163161/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[524,
    12,
    522,
    525,
    541,
    20,
    19],⟨areaIndex (1,6,7),true,(160569/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[518,
    491,
    503,
    1,
    25,
    5,
    486],⟨areaIndex (3,4,6),true,(33993/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[519,
    492,
    504,
    2,
    24,
    494,
    476],⟨areaIndex (4,6,7),true,(6509/50000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (4,6,7),true,(6509/50000)⟩,
    ⟨areaIndex (3,4,6),true,(33993/250000)⟩,
    ⟨areaIndex (1,6,7),true,(160569/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(163161/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(60899/500000)⟩,
    ⟨areaIndex (1,3,6),true,(150941/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(197/1250)⟩,
    ⟨areaIndex (2,3,4),true,(142127/1000000)⟩] ++ state56
theorem checked57 : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[520,
    493,
    505,
    3,
    24,
    14,
    475],⟨areaIndex (4,6,9),true,(15761/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),9,1,3,true⟩,[518,
    490,
    502,
    40,
    9,
    512],⟨areaIndex (1,3,9),false,(500133/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[488,
    475,
    480,
    487,
    11,
    544,
    36],⟨areaIndex (0,2,9),true,(48463/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[489,
    476,
    481,
    488,
    19,
    36,
    34],⟨areaIndex (0,7,9),true,(183423/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,2,false⟩,[490,
    477,
    482,
    489,
    12,
    34,
    32],⟨areaIndex (1,2,9),true,(8709/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,7,false⟩,[491,
    478,
    483,
    490,
    18,
    30,
    27],⟨areaIndex (1,7,9),true,(100451/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[492,
    479,
    484,
    491,
    64,
    6,
    24],⟨areaIndex (6,7,9),true,(36117/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(6,7,8),9,0,1,false⟩,[474,
    471,
    472,
    0,
    552,
    551,
    24],⟨areaIndex (0,1,9),true,(23547/250000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (0,1,9),true,(23547/250000)⟩,
    ⟨areaIndex (6,7,9),true,(36117/250000)⟩,
    ⟨areaIndex (1,7,9),true,(100451/500000)⟩,
    ⟨areaIndex (1,2,9),true,(8709/40000)⟩,
    ⟨areaIndex (0,7,9),true,(183423/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(48463/250000)⟩,
    ⟨areaIndex (1,3,9),false,(500133/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(15761/125000)⟩] ++ state57
theorem checked58 : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step := [.regular ⟨.polynomial 13,[531,
    5,
    497],⟨areaIndex (0,2,8),true,(94963/250000)⟩⟩,
    .regular ⟨.polynomial 33,[541,
    535,
    9],⟨areaIndex (0,4,7),true,(15809/50000)⟩⟩,
    .regular ⟨.polynomial 14,[542,
    535,
    16],⟨areaIndex (0,4,8),true,(859/2500)⟩⟩,
    .regular ⟨.polynomial 40,[539,
    536,
    26],⟨areaIndex (0,5,8),true,(39177/125000)⟩⟩,
    .regular ⟨.polynomial 15,[535,
    8,
    476],⟨areaIndex (0,7,8),true,(369423/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[523,
    16,
    509],⟨areaIndex (1,2,4),true,(349161/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[519,
    17,
    507],⟨areaIndex (1,2,5),true,(349161/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[516,
    10,
    504],⟨areaIndex (1,2,8),true,(16149/40000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (1,2,8),true,(16149/40000)⟩,
    ⟨areaIndex (1,2,5),true,(349161/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(349161/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(369423/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(39177/125000)⟩,
    ⟨areaIndex (0,4,8),true,(859/2500)⟩,
    ⟨areaIndex (0,4,7),true,(15809/50000)⟩,
    ⟨areaIndex (0,2,8),true,(94963/250000)⟩] ++ state58
theorem checked59 : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step := [.regular ⟨.polynomial 19,[526,
    21,
    17],⟨areaIndex (1,3,4),true,(379913/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[518,
    29,
    495],⟨areaIndex (1,3,8),true,(308859/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[528,
    20,
    18],⟨areaIndex (1,4,7),true,(383749/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[529,
    23,
    18],⟨areaIndex (1,4,9),true,(170443/500000)⟩⟩,
    .regular ⟨.polynomial 21,[525,
    22,
    491],⟨areaIndex (1,5,7),true,(346569/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[526,
    31,
    36],⟨areaIndex (1,5,8),true,(72657/250000)⟩⟩,
    .regular ⟨.polynomial 22,[523,
    16,
    486],⟨areaIndex (1,7,8),true,(193451/500000)⟩⟩,
    .regular ⟨.polynomial 36,[512,
    37,
    496],⟨areaIndex (2,4,8),true,(36233/125000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (2,4,8),true,(36233/125000)⟩,
    ⟨areaIndex (1,7,8),true,(193451/500000)⟩,
    ⟨areaIndex (1,5,8),true,(72657/250000)⟩,
    ⟨areaIndex (1,5,7),true,(346569/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(170443/500000)⟩,
    ⟨areaIndex (1,4,7),true,(383749/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(308859/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(379913/1000000)⟩] ++ state59
theorem checked60 : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step := [.regular ⟨.polynomial 26,[489,
    17,
    488],⟨areaIndex (6,7,8),true,(82617/250000)⟩⟩,
    .regular ⟨.polynomial 38,[572,
    35,
    570,
    9,
    544],⟨areaIndex (0,1,8),true,(79/800)⟩⟩,
    .regular ⟨.polynomial 29,[21,
    511,
    6,
    524,
    24],⟨areaIndex (2,4,9),true,(51937/500000)⟩⟩,
    .regular ⟨.polynomial 30,[545,
    506,
    4,
    527,
    517],⟨areaIndex (1,3,7),true,(1541/15625)⟩⟩,
    .regular ⟨.polynomial 31,[11,
    506,
    10,
    513,
    514],⟨areaIndex (1,3,9),true,(122861/1000000)⟩⟩,
    .support 8 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [20,
    562] ⟨areaIndex (0,2,3),true,(14833/125000)⟩,
    .support 9 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [14,
    541] ⟨areaIndex (1,2,3),true,(64861/500000)⟩,
    .support 10 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [7,
    517] ⟨areaIndex (2,3,4),true,(17767/125000)⟩]
def state61 : List Endpoint := [⟨areaIndex (2,3,4),true,(17767/125000)⟩,
    ⟨areaIndex (1,2,3),true,(64861/500000)⟩,
    ⟨areaIndex (0,2,3),true,(14833/125000)⟩,
    ⟨areaIndex (1,3,9),true,(122861/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(1541/15625)⟩,
    ⟨areaIndex (2,4,9),true,(51937/500000)⟩,
    ⟨areaIndex (0,1,8),true,(79/800)⟩,
    ⟨areaIndex (6,7,8),true,(82617/250000)⟩] ++ state60
theorem checked61 : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[572,
    525,
    560,
    571,
    21,
    8,
    508],⟨areaIndex (4,6,8),true,(39401/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,3,false⟩,[562,
    0,
    558,
    565,
    579,
    16,
    15],⟨areaIndex (1,3,6),true,(75471/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,9,false⟩,[563,
    1,
    559,
    566,
    26,
    14,
    535],⟨areaIndex (1,6,9),true,(121799/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,2,false⟩,[562,
    50,
    560,
    563,
    582,
    20,
    19],⟨areaIndex (1,2,6),true,(163167/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[563,
    51,
    561,
    564,
    580,
    15,
    13],⟨areaIndex (1,6,7),true,(160571/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[557,
    530,
    542,
    1,
    20,
    5,
    525],⟨areaIndex (3,4,6),true,(67987/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[558,
    531,
    543,
    2,
    19,
    533,
    515],⟨areaIndex (4,6,7),true,(130181/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[559,
    532,
    544,
    3,
    19,
    12,
    514],⟨areaIndex (4,6,9),true,(12609/100000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (4,6,9),true,(12609/100000)⟩,
    ⟨areaIndex (4,6,7),true,(130181/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(67987/500000)⟩,
    ⟨areaIndex (1,6,7),true,(160571/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(163167/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(121799/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(75471/500000)⟩,
    ⟨areaIndex (4,6,8),true,(39401/250000)⟩] ++ state61
theorem checked62 : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step := [.regular ⟨.barycentric ⟨(1,2,8),9,1,3,true⟩,[557,
    529,
    541,
    35,
    9,
    551],⟨areaIndex (1,3,9),false,(125033/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),9,3,7,true⟩,[558,
    530,
    542,
    36,
    13,
    541,
    520],⟨areaIndex (3,7,9),true,(93719/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[550,
    3,
    5,
    552,
    13,
    527,
    0],⟨areaIndex (3,6,9),true,(48713/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[529,
    516,
    521,
    528,
    13,
    585,
    34],⟨areaIndex (0,2,9),true,(96927/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[530,
    517,
    522,
    529,
    60,
    34,
    31],⟨areaIndex (0,7,9),true,(2866/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,2,false⟩,[531,
    518,
    523,
    530,
    14,
    31,
    29],⟨areaIndex (1,2,9),true,(217741/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,7,false⟩,[532,
    519,
    524,
    531,
    18,
    27,
    23],⟨areaIndex (1,7,9),true,(100453/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[533,
    520,
    525,
    532,
    105,
    8,
    22],⟨areaIndex (6,7,9),true,(144469/1000000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (6,7,9),true,(144469/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(100453/500000)⟩,
    ⟨areaIndex (1,2,9),true,(217741/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(2866/15625)⟩,
    ⟨areaIndex (0,2,9),true,(96927/500000)⟩,
    ⟨areaIndex (3,6,9),true,(48713/500000)⟩,
    ⟨areaIndex (3,7,9),true,(93719/1000000)⟩,
    ⟨areaIndex (1,3,9),false,(125033/250000)⟩] ++ state62
theorem checked63 : replayFast facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step := [.regular ⟨.barycentric ⟨(6,7,8),9,0,1,false⟩,[515,
    512,
    513,
    0,
    593,
    592,
    22],⟨areaIndex (0,1,9),true,(9419/100000)⟩⟩,
    .regular ⟨.polynomial 13,[572,
    5,
    538],⟨areaIndex (0,2,8),true,(189927/500000)⟩⟩,
    .regular ⟨.polynomial 33,[582,
    576,
    11],⟨areaIndex (0,4,7),true,(316181/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[583,
    576,
    18],⟨areaIndex (0,4,8),true,(85901/250000)⟩⟩,
    .regular ⟨.polynomial 15,[575,
    7,
    516],⟨areaIndex (0,7,8),true,(23089/62500)⟩⟩,
    .regular ⟨.polynomial 16,[563,
    17,
    549],⟨areaIndex (1,2,4),true,(349167/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[559,
    18,
    547],⟨areaIndex (1,2,5),true,(349167/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[556,
    9,
    544],⟨areaIndex (1,2,8),true,(403741/1000000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (1,2,8),true,(403741/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(349167/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(349167/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(23089/62500)⟩,
    ⟨areaIndex (0,4,8),true,(85901/250000)⟩,
    ⟨areaIndex (0,4,7),true,(316181/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(189927/500000)⟩,
    ⟨areaIndex (0,1,9),true,(9419/100000)⟩] ++ state63
theorem checked64 : replayFast facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step := [.regular ⟨.polynomial 19,[566,
    22,
    18],⟨areaIndex (1,3,4),true,(94979/250000)⟩⟩,
    .regular ⟨.polynomial 34,[558,
    28,
    535],⟨areaIndex (1,3,8),true,(308861/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[568,
    21,
    19],⟨areaIndex (1,4,7),true,(47969/125000)⟩⟩,
    .regular ⟨.polynomial 35,[569,
    24,
    19],⟨areaIndex (1,4,9),true,(340889/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[565,
    23,
    531],⟨areaIndex (1,5,7),true,(346571/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[562,
    14,
    525],⟨areaIndex (1,7,8),true,(193453/500000)⟩⟩,
    .regular ⟨.polynomial 36,[551,
    35,
    535],⟨areaIndex (2,4,8),true,(144937/500000)⟩⟩,
    .regular ⟨.polynomial 37,[541,
    20,
    528],⟨areaIndex (3,6,8),true,(141713/500000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (3,6,8),true,(141713/500000)⟩,
    ⟨areaIndex (2,4,8),true,(144937/500000)⟩,
    ⟨areaIndex (1,7,8),true,(193453/500000)⟩,
    ⟨areaIndex (1,5,7),true,(346571/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(340889/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(47969/125000)⟩,
    ⟨areaIndex (1,3,8),true,(308861/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(94979/250000)⟩] ++ state64
theorem checked65 : replayFast facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step := [.regular ⟨.polynomial 27,[601,
    543,
    11,
    564,
    554],⟨areaIndex (0,3,7),true,(11879/125000)⟩⟩,
    .regular ⟨.polynomial 29,[19,
    550,
    5,
    563,
    24],⟨areaIndex (2,4,9),true,(103877/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[9,
    544,
    8,
    551,
    552],⟨areaIndex (1,3,9),true,(61431/500000)⟩⟩,
    .support 9 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [11,
    578] ⟨areaIndex (1,2,3),true,(2027/15625)⟩,
    .support 10 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [5,
    554] ⟨areaIndex (2,3,4),true,(142141/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[609,
    562,
    597,
    608,
    17,
    6,
    545],⟨areaIndex (4,6,8),true,(157607/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,3,false⟩,[599,
    0,
    595,
    602,
    616,
    13,
    12],⟨areaIndex (1,3,6),true,(150943/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,9,false⟩,[600,
    1,
    596,
    603,
    22,
    11,
    572],⟨areaIndex (1,6,9),true,(609/5000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (1,6,9),true,(609/5000)⟩,
    ⟨areaIndex (1,3,6),true,(150943/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(157607/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(142141/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(2027/15625)⟩,
    ⟨areaIndex (1,3,9),true,(61431/500000)⟩,
    ⟨areaIndex (2,4,9),true,(103877/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(11879/125000)⟩] ++ state65
theorem checked66 : replayFast facts clauses state65 steps66 = some state66 := by decide +kernel

def steps67 : List Step := [.regular ⟨.barycentric ⟨(0,8,5),6,1,2,false⟩,[599,
    87,
    597,
    600,
    619,
    17,
    16],⟨areaIndex (1,2,6),true,(16317/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[600,
    88,
    598,
    601,
    617,
    12,
    11],⟨areaIndex (1,6,7),true,(40143/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[594,
    567,
    579,
    1,
    17,
    5,
    562],⟨areaIndex (3,4,6),true,(5439/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[595,
    568,
    580,
    2,
    15,
    9,
    550],⟨areaIndex (4,6,9),true,(126091/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),9,1,3,true⟩,[593,
    565,
    577,
    30,
    8,
    587],⟨areaIndex (1,3,9),false,(500131/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,2,false⟩,[563,
    550,
    555,
    562,
    9,
    23,
    21],⟨areaIndex (1,2,9),true,(217749/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,7,false⟩,[564,
    551,
    556,
    563,
    50,
    19,
    16],⟨areaIndex (1,7,9),true,(200907/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[611,
    604,
    9],⟨areaIndex (0,4,8),true,(343607/1000000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (0,4,8),true,(343607/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(200907/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(217749/1000000)⟩,
    ⟨areaIndex (1,3,9),false,(500131/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(126091/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(5439/40000)⟩,
    ⟨areaIndex (1,6,7),true,(40143/250000)⟩,
    ⟨areaIndex (1,2,6),true,(16317/100000)⟩] ++ state66
theorem checked67 : replayFast facts clauses state66 steps67 = some state67 := by decide +kernel

def steps68 : List Step := [.regular ⟨.polynomial 16,[590,
    7,
    576],⟨areaIndex (1,2,4),true,(34917/100000)⟩⟩,
    .regular ⟨.polynomial 17,[586,
    8,
    574],⟨areaIndex (1,2,5),true,(34917/100000)⟩⟩,
    .regular ⟨.polynomial 18,[583,
    4,
    571],⟨areaIndex (1,2,8),true,(403749/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[593,
    12,
    8],⟨areaIndex (1,3,4),true,(189959/500000)⟩⟩,
    .regular ⟨.polynomial 34,[585,
    17,
    562],⟨areaIndex (1,3,8),true,(154431/500000)⟩⟩,
    .regular ⟨.polynomial 20,[595,
    11,
    46],⟨areaIndex (1,4,7),true,(383753/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[596,
    14,
    10],⟨areaIndex (1,4,9),true,(340891/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[588,
    8,
    551],⟨areaIndex (1,7,8),true,(386907/1000000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (1,7,8),true,(386907/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(340891/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(383753/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(154431/500000)⟩,
    ⟨areaIndex (1,3,4),true,(189959/500000)⟩,
    ⟨areaIndex (1,2,8),true,(403749/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(34917/100000)⟩,
    ⟨areaIndex (1,2,4),true,(34917/100000)⟩] ++ state67
theorem checked68 : replayFast facts clauses state67 steps68 = some state68 := by decide +kernel

def steps69 : List Step := [.regular ⟨.polynomial 29,[10,
    573,
    1,
    586,
    11],⟨areaIndex (2,4,9),true,(103879/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[607,
    568,
    1,
    589,
    579],⟨areaIndex (1,3,7),true,(789/8000)⟩⟩,
    .regular ⟨.polynomial 31,[6,
    568,
    5,
    575,
    576],⟨areaIndex (1,3,9),true,(122863/1000000)⟩⟩,
    .support 9 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [8,
    602] ⟨areaIndex (1,2,3),true,(12973/100000)⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,2,false⟩,[619,
    107,
    617,
    620,
    639,
    10,
    9],⟨areaIndex (1,2,6),true,(40793/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,2,false⟩,[579,
    566,
    571,
    578,
    1,
    12,
    10],⟨areaIndex (1,2,9),true,(27219/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,7,false⟩,[580,
    567,
    572,
    579,
    4,
    8,
    6],⟨areaIndex (1,7,9),true,(50227/250000)⟩⟩,
    .regular ⟨.polynomial 16,[605,
    2,
    591],⟨areaIndex (1,2,4),true,(87293/250000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (1,2,4),true,(87293/250000)⟩,
    ⟨areaIndex (1,7,9),true,(50227/250000)⟩,
    ⟨areaIndex (1,2,9),true,(27219/125000)⟩,
    ⟨areaIndex (1,2,6),true,(40793/250000)⟩,
    ⟨areaIndex (1,2,3),true,(12973/100000)⟩,
    ⟨areaIndex (1,3,9),true,(122863/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(789/8000)⟩,
    ⟨areaIndex (2,4,9),true,(103879/1000000)⟩] ++ state68
theorem checked69 : replayFast facts clauses state68 steps69 = some state69 := by decide +kernel

def steps70 : List Step := [.regular ⟨.polynomial 18,[597,
    2,
    585],⟨areaIndex (1,2,8),true,(50469/125000)⟩⟩,
    .regular ⟨.polynomial 34,[598,
    6,
    575],⟨areaIndex (1,3,8),true,(308863/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[587,
    9,
    571],⟨areaIndex (2,4,8),true,(289879/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[646,
    109,
    644,
    2,
    618],⟨areaIndex (0,1,8),true,(19751/200000)⟩⟩,
    .regular ⟨.polynomial 29,[6,
    585,
    13,
    598,
    23],⟨areaIndex (2,4,9),true,(2597/25000)⟩⟩,
    .support 9 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [4,
    612] ⟨areaIndex (1,2,3),true,(129731/1000000)⟩,
    .support 10 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [3,
    588] ⟨areaIndex (2,3,4),true,(2221/15625)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[643,
    596,
    631,
    642,
    23,
    4,
    579],⟨areaIndex (4,6,8),true,(19701/125000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (4,6,8),true,(19701/125000)⟩,
    ⟨areaIndex (2,3,4),true,(2221/15625)⟩,
    ⟨areaIndex (1,2,3),true,(129731/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(2597/25000)⟩,
    ⟨areaIndex (0,1,8),true,(19751/200000)⟩,
    ⟨areaIndex (2,4,8),true,(289879/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(308863/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(50469/125000)⟩] ++ state69
theorem checked70 : replayFast facts clauses state69 steps70 = some state70 := by decide +kernel

def steps71 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,2,false⟩,[590,
    577,
    582,
    589,
    2,
    8,
    7],⟨areaIndex (1,2,9),true,(217753/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(6,7,8),9,0,1,false⟩,[572,
    569,
    570,
    57,
    650,
    649,
    5],⟨areaIndex (0,1,9),true,(94191/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[638,
    631,
    2],⟨areaIndex (0,4,8),true,(42951/125000)⟩⟩,
    .regular ⟨.polynomial 18,[608,
    2,
    596],⟨areaIndex (1,2,8),true,(403753/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[618,
    118,
    4],⟨areaIndex (1,4,8),true,(348093/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,9,false⟩,[638,
    5,
    634,
    641,
    3,
    22,
    610],⟨areaIndex (1,6,9),true,(121801/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[620,
    0,
    34],⟨areaIndex (1,4,9),true,(85223/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[631,
    604,
    616,
    18,
    0,
    10,
    586],⟨areaIndex (4,6,9),true,(31523/250000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (4,6,9),true,(31523/250000)⟩,
    ⟨areaIndex (1,4,9),true,(85223/250000)⟩,
    ⟨areaIndex (1,6,9),true,(121801/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(348093/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(403753/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(42951/125000)⟩,
    ⟨areaIndex (0,1,9),true,(94191/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(217753/1000000)⟩] ++ state70
theorem checked71 : replayFast facts clauses state70 steps71 = some state71 := by decide +kernel

def steps72 : List Step := [.regular ⟨.polynomial 35,[622,
    2,
    0],⟨areaIndex (1,4,9),true,(340893/1000000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (1,4,9),true,(340893/1000000)⟩] ++ state71
theorem checked72 : replayFast facts clauses state71 steps72 = some state72 := by decide +kernel

def bounds : List Endpoint := state72

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage86Coordinates.final_holds S ht hg
  have hs := Context30.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed83 S ht hg hbox hs,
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
    simp only [clauses,List.forall_mem_cons]
    exact ⟨clause0_holds S hs,
      clause1_holds S hs,
      clause2_holds S hs,
      clause3_holds S hs,
      clause4_holds S hs,
      clause5_holds S hs,
      clause6_holds S hs,
      clause7_holds S hs,
      clause8_holds S hs,
      clause9_holds S hs,
      clause10_holds S hs,
      clause11_holds S hs,
      clause12_holds S hs,
      clause13_holds S hs,
      clause14_holds S hs,
      clause15_holds S hs,
      clause16_holds S hs,
      clause17_holds S hs,
      clause18_holds S hs,
      clause19_holds S hs,
      clause20_holds S hs,
      clause21_holds S hs,
      clause22_holds S hs,
      clause23_holds S hs,
      clause24_holds S hs,
      clause25_holds S hs,
      clause26_holds S hs,
      clause27_holds S hs,
      clause28_holds S hs,
      clause29_holds S hs,
      clause30_holds S hs,
      clause31_holds S hs,
      clause32_holds S hs,
      clause33_holds S hs,
      clause34_holds S hs,
      clause35_holds S hs,
      clause36_holds S hs,
      clause37_holds S hs,
      clause38_holds S hs,
      clause39_holds S hs,
      clause40_holds S hs,
      clause41_holds S hs,
      clause42_holds S hs,
      List.forall_mem_nil _⟩
  have h1 := replayFast_sound hs S.domain.area_vars hc h0 checked0
  have h2 := replayFast_sound hs S.domain.area_vars hc h1 checked1
  have h3 := replayFast_sound hs S.domain.area_vars hc h2 checked2
  have h4 := replayFast_sound hs S.domain.area_vars hc h3 checked3
  have h5 := replayFast_sound hs S.domain.area_vars hc h4 checked4
  have h6 := replayFast_sound hs S.domain.area_vars hc h5 checked5
  have h7 := replayFast_sound hs S.domain.area_vars hc h6 checked6
  have h8 := replayFast_sound hs S.domain.area_vars hc h7 checked7
  have h9 := replayFast_sound hs S.domain.area_vars hc h8 checked8
  have h10 := replayFast_sound hs S.domain.area_vars hc h9 checked9
  have h11 := replayFast_sound hs S.domain.area_vars hc h10 checked10
  have h12 := replayFast_sound hs S.domain.area_vars hc h11 checked11
  have h13 := replayFast_sound hs S.domain.area_vars hc h12 checked12
  have h14 := replayFast_sound hs S.domain.area_vars hc h13 checked13
  have h15 := replayFast_sound hs S.domain.area_vars hc h14 checked14
  have h16 := replayFast_sound hs S.domain.area_vars hc h15 checked15
  have h17 := replayFast_sound hs S.domain.area_vars hc h16 checked16
  have h18 := replayFast_sound hs S.domain.area_vars hc h17 checked17
  have h19 := replayFast_sound hs S.domain.area_vars hc h18 checked18
  have h20 := replayFast_sound hs S.domain.area_vars hc h19 checked19
  have h21 := replayFast_sound hs S.domain.area_vars hc h20 checked20
  have h22 := replayFast_sound hs S.domain.area_vars hc h21 checked21
  have h23 := replayFast_sound hs S.domain.area_vars hc h22 checked22
  have h24 := replayFast_sound hs S.domain.area_vars hc h23 checked23
  have h25 := replayFast_sound hs S.domain.area_vars hc h24 checked24
  have h26 := replayFast_sound hs S.domain.area_vars hc h25 checked25
  have h27 := replayFast_sound hs S.domain.area_vars hc h26 checked26
  have h28 := replayFast_sound hs S.domain.area_vars hc h27 checked27
  have h29 := replayFast_sound hs S.domain.area_vars hc h28 checked28
  have h30 := replayFast_sound hs S.domain.area_vars hc h29 checked29
  have h31 := replayFast_sound hs S.domain.area_vars hc h30 checked30
  have h32 := replayFast_sound hs S.domain.area_vars hc h31 checked31
  have h33 := replayFast_sound hs S.domain.area_vars hc h32 checked32
  have h34 := replayFast_sound hs S.domain.area_vars hc h33 checked33
  have h35 := replayFast_sound hs S.domain.area_vars hc h34 checked34
  have h36 := replayFast_sound hs S.domain.area_vars hc h35 checked35
  have h37 := replayFast_sound hs S.domain.area_vars hc h36 checked36
  have h38 := replayFast_sound hs S.domain.area_vars hc h37 checked37
  have h39 := replayFast_sound hs S.domain.area_vars hc h38 checked38
  have h40 := replayFast_sound hs S.domain.area_vars hc h39 checked39
  have h41 := replayFast_sound hs S.domain.area_vars hc h40 checked40
  have h42 := replayFast_sound hs S.domain.area_vars hc h41 checked41
  have h43 := replayFast_sound hs S.domain.area_vars hc h42 checked42
  have h44 := replayFast_sound hs S.domain.area_vars hc h43 checked43
  have h45 := replayFast_sound hs S.domain.area_vars hc h44 checked44
  have h46 := replayFast_sound hs S.domain.area_vars hc h45 checked45
  have h47 := replayFast_sound hs S.domain.area_vars hc h46 checked46
  have h48 := replayFast_sound hs S.domain.area_vars hc h47 checked47
  have h49 := replayFast_sound hs S.domain.area_vars hc h48 checked48
  have h50 := replayFast_sound hs S.domain.area_vars hc h49 checked49
  have h51 := replayFast_sound hs S.domain.area_vars hc h50 checked50
  have h52 := replayFast_sound hs S.domain.area_vars hc h51 checked51
  have h53 := replayFast_sound hs S.domain.area_vars hc h52 checked52
  have h54 := replayFast_sound hs S.domain.area_vars hc h53 checked53
  have h55 := replayFast_sound hs S.domain.area_vars hc h54 checked54
  have h56 := replayFast_sound hs S.domain.area_vars hc h55 checked55
  have h57 := replayFast_sound hs S.domain.area_vars hc h56 checked56
  have h58 := replayFast_sound hs S.domain.area_vars hc h57 checked57
  have h59 := replayFast_sound hs S.domain.area_vars hc h58 checked58
  have h60 := replayFast_sound hs S.domain.area_vars hc h59 checked59
  have h61 := replayFast_sound hs S.domain.area_vars hc h60 checked60
  have h62 := replayFast_sound hs S.domain.area_vars hc h61 checked61
  have h63 := replayFast_sound hs S.domain.area_vars hc h62 checked62
  have h64 := replayFast_sound hs S.domain.area_vars hc h63 checked63
  have h65 := replayFast_sound hs S.domain.area_vars hc h64 checked64
  have h66 := replayFast_sound hs S.domain.area_vars hc h65 checked65
  have h67 := replayFast_sound hs S.domain.area_vars hc h66 checked66
  have h68 := replayFast_sound hs S.domain.area_vars hc h67 checked67
  have h69 := replayFast_sound hs S.domain.area_vars hc h68 checked68
  have h70 := replayFast_sound hs S.domain.area_vars hc h69 checked69
  have h71 := replayFast_sound hs S.domain.area_vars hc h70 checked70
  have h72 := replayFast_sound hs S.domain.area_vars hc h71 checked71
  have h73 := replayFast_sound hs S.domain.area_vars hc h72 checked72
  exact h73

theorem bound20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (0,2,5),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (0,3,5),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (0,5,6),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound219 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound245 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (1,2,9),false,(541239/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound270 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (1,7,9),false,(151871/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound809 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (5,7,8),true,(319381/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound883 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (2,5,8),true,(329959/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound900 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (2,3,5),true,(5669/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound901 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (2,3,6),true,(43757/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound955 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (2,6,8),true,(337189/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound961 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (5,6,8),true,(100143/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound967 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (2,3,8),true,(95157/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound968 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (1,6,8),true,(19497/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1006 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (0,5,8),true,(39177/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1020 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (1,5,8),true,(72657/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1032 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (0,2,3),true,(14833/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1048 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (3,7,9),true,(93719/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1049 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (3,6,9),true,(48713/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1051 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (0,2,9),true,(96927/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1062 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (0,2,8),true,(189927/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1065 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (0,4,7),true,(316181/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1083 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (3,6,8),true,(141713/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1087 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (0,3,7),true,(11879/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1101 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (3,4,6),true,(5439/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1103 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (1,3,9),false,(500131/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1123 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (1,3,4),true,(189959/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1126 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (1,4,7),true,(383753/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1136 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (1,3,7),true,(789/8000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1141 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (1,2,6),true,(40793/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1145 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (1,7,9),true,(50227/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1151 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (1,3,8),true,(308863/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1155 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (0,1,8),true,(19751/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1157 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (1,2,3),true,(129731/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1158 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (2,3,4),true,(2221/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1159 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (4,6,8),true,(19701/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1161 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (1,2,9),true,(217753/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1163 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (0,1,9),true,(94191/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1164 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (0,4,8),true,(42951/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1165 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (1,2,8),true,(403753/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1167 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (1,4,8),true,(348093/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1173 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (4,6,9),true,(31523/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1175 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (1,4,9),true,(340893/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage86Areas
