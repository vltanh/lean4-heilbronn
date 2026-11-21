module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage44Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage45Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 45 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage45Areas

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
local notation "facts" => Context16.facts

theorem previous44 (hg : AllHold (SFact.Holds W) Context16.given) :
    AllHold (SFact.Holds W) Context16.given := by
  have hn : Context16.given.all (Context16.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(8925802791/12500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (8925802791/12500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),true,(102171/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1895 S ht (previous44 hg)

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(85633/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1896 S ht (previous44 hg)

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),true,(323441/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1978 S ht (previous44 hg)

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),false,(25750283997/40000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,9) true false [((1),[13]),
    ((-1),[0]),
    ((-1),[3,12]),
    ((1),[0,12])] (25750283997/40000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(72793/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1992 S ht (previous44 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),false,(870329/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,7) false false [((-1),[4,9]),
    ((1),[0,4]),
    ((1),[8]),
    ((-1),[0,8])] (870329/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(68141/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1979 S ht (previous44 hg)

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(20209/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1809 S ht (previous44 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),true,(388031/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1829 S ht (previous44 hg)

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(35013/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1980 S ht (previous44 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),true,(111131/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1702 S ht (previous44 hg)

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),true,(74439/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1958 S ht (previous44 hg)

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(714065321327/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (714065321327/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(31943/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1904 S ht (previous44 hg)

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),true,(399033/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1959 S ht (previous44 hg)

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),false,(13947/15625)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,4) true false [((1),[]),
    ((-1),[1]),
    ((-1),[3,4]),
    ((1),[1,3])] (13947/15625)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(20417/50000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1906 S ht (previous44 hg)

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),false,(599735479/625000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,5) true false [((1),[5]),
    ((-1),[1,5]),
    ((1),[1,3])] (599735479/625000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),false,(924281637/1953125000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,7) false false [((-1),[9]),
    ((1),[1,9]),
    ((1),[3,8]),
    ((-1),[1,3])] (924281637/1953125000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(37653/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1926 S ht (previous44 hg)

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(323441/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1981 S ht (previous44 hg)

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),false,(33335166321/50000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,9) true false [((1),[13]),
    ((-1),[1,13]),
    ((-1),[3,12]),
    ((1),[1,3])] (33335166321/50000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),true,(429109/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1960 S ht (previous44 hg)

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),true,(13857/20000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,8)) (sg := false)
    (ps := [6,
    9]) (by decide +kernel)
  rw [signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((13857/20000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),false,(13947/15625)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,8) false false [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1])] (13947/15625)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(10083/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1695 S ht (previous44 hg)

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),false,(51716870061/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,5,6) false false [((1),[1,7]),
    ((1),[5,6]),
    ((-1),[1,5])] (51716870061/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),true,(13857/20000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,8)) (sg := false)
    (ps := [6,
    9]) (by decide +kernel)
  rw [signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((13857/20000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),false,(997092577993/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,5,8) false false [((1),[1,11]),
    ((1),[5,10]),
    ((-1),[1,5])] (997092577993/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,9),true,(25639/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1954 S ht (previous44 hg)

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),true,(8669/50000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound2001 S ht (previous44 hg)

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),true,(372779/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1997 S ht (previous44 hg)

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),false,(30330223767/40000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,7,9) true false [((1),[8,13]),
    ((-1),[1,13]),
    ((-1),[9,12]),
    ((1),[1,9])] (30330223767/40000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(1499/5000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1911 S ht (previous44 hg)

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),false,(547201/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1889 S ht (previous44 hg)

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,4),true,(153343/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1971 S ht (previous44 hg)

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,5),true,(1007/6250)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1989 S ht (previous44 hg)

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),false,(77621864161/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,8) true false [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])] (77621864161/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,9),true,(28787/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1879 S ht (previous44 hg)

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,8),true,(7811/25000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1982 S ht (previous44 hg)

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,8),true,(74987/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1983 S ht (previous44 hg)

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,9),true,(1977/20000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1975 S ht (previous44 hg)

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,9),false,(426546217339/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,7,9) true false [((1),[8,13]),
    ((-1),[2,13]),
    ((-1),[9,12]),
    ((1),[2,9])] (426546217339/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),true,(34077/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1969 S ht (previous44 hg)

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(303631/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1914 S ht (previous44 hg)

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),false,(2033626017/3906250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,8) false false [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1),[]),
    ((-1),[3,10])] (2033626017/3906250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),true,(159227/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1984 S ht (previous44 hg)

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),false,(145811/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,8) false false [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10])] (145811/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),true,(39133/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1874 S ht (previous44 hg)

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,9),true,(109107/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1991 S ht (previous44 hg)

theorem seed76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed77 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(143153/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1937 S ht (previous44 hg)

theorem seed78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(316119/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1916 S ht (previous44 hg)

theorem seed79 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),false,(12138478563/15625000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,7,8) true false [((1),[8,11]),
    ((-1),[8]),
    ((-1),[4,11]),
    ((-1),[9,10]),
    ((1),[4,9]),
    ((1),[10])] (12138478563/15625000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed80 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed81 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed82 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),true,(71679/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1918 S ht (previous44 hg)

theorem seed83 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,9),true,(30319/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1814 S ht (previous44 hg)

theorem seed84 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),true,(192137/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1999 S ht (previous44 hg)

theorem seed85 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),true,(31313/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage44Areas.bound1977 S ht (previous44 hg)

theorem seed86 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage45Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),true,(31313/200000)⟩,
    ⟨areaIndex (5,7,8),true,(192137/500000)⟩,
    ⟨areaIndex (5,6,9),true,(30319/200000)⟩,
    ⟨areaIndex (5,6,8),true,(71679/200000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),false,(12138478563/15625000000)⟩,
    ⟨areaIndex (4,6,8),true,(316119/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(143153/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,9),true,(109107/1000000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,6,8),true,(39133/250000)⟩,
    ⟨areaIndex (3,5,8),false,(145811/250000)⟩,
    ⟨areaIndex (3,5,8),true,(159227/500000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(2033626017/3906250000)⟩,
    ⟨areaIndex (3,4,8),true,(303631/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(34077/250000)⟩,
    ⟨areaIndex (2,7,9),false,(426546217339/1000000000000)⟩,
    ⟨areaIndex (2,7,9),true,(1977/20000)⟩,
    ⟨areaIndex (2,7,8),true,(93/1000)⟩,
    ⟨areaIndex (2,5,8),true,(74987/200000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,9),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),true,(7811/25000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,3,9),true,(28787/250000)⟩,
    ⟨areaIndex (2,3,8),false,(77621864161/250000000000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,5),true,(1007/6250)⟩,
    ⟨areaIndex (2,3,4),true,(153343/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(547201/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(1499/5000)⟩,
    ⟨areaIndex (1,7,9),false,(30330223767/40000000000)⟩,
    ⟨areaIndex (1,7,9),true,(372779/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(8669/50000)⟩,
    ⟨areaIndex (1,6,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,5,9),true,(25639/100000)⟩,
    ⟨areaIndex (1,5,8),false,(997092577993/1000000000000)⟩,
    ⟨areaIndex (1,5,8),true,(13857/20000)⟩,
    ⟨areaIndex (1,5,6),false,(51716870061/125000000000)⟩,
    ⟨areaIndex (1,5,6),true,(10083/62500)⟩,
    ⟨areaIndex (1,4,8),false,(13947/15625)⟩,
    ⟨areaIndex (1,4,8),true,(13857/20000)⟩,
    ⟨areaIndex (1,4,7),true,(429109/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(93/1000)⟩,
    ⟨areaIndex (1,3,9),false,(33335166321/50000000000)⟩,
    ⟨areaIndex (1,3,9),true,(323441/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(37653/250000)⟩,
    ⟨areaIndex (1,3,7),false,(924281637/1953125000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),false,(599735479/625000000)⟩,
    ⟨areaIndex (1,3,5),true,(20417/50000)⟩,
    ⟨areaIndex (1,3,4),false,(13947/15625)⟩,
    ⟨areaIndex (1,3,4),true,(399033/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(31943/100000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,5),false,(714065321327/1000000000000)⟩,
    ⟨areaIndex (1,2,4),true,(74439/200000)⟩,
    ⟨areaIndex (1,2,3),true,(111131/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,8),true,(35013/100000)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,8),true,(388031/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(20209/125000)⟩,
    ⟨areaIndex (0,4,8),true,(68141/200000)⟩,
    ⟨areaIndex (0,4,7),false,(870329/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(72793/500000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,9),false,(25750283997/40000000000)⟩,
    ⟨areaIndex (0,3,9),true,(323441/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(85633/250000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,5),true,(102171/250000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(8925802791/12500000000)⟩,
    ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,1,5),true,(93/1000)⟩,
    ⟨areaIndex (0,1,4),true,(93/1000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .fan (1,4,8) 9
def clause0 : Clause := [(relation0.index facts false).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel)

def relation1 : Relation := .fan (1,5,8) 9
def clause1 : Clause := [(relation1.index facts false).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel)

def relation2 : Relation := .plucker ⟨7,1,2,3,4⟩
def clause2 : Clause := [(relation2.index facts false).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel)

def relation3 : Relation := .plucker ⟨1,2,3,4,8⟩
def clause3 : Clause := [(relation3.index facts true).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel)

def relation4 : Relation := .plucker ⟨7,1,2,3,9⟩
def clause4 : Clause := [(relation4.index facts false).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel)

def relation5 : Relation := .plucker ⟨8,1,2,5,9⟩
def clause5 : Clause := [(relation5.index facts false).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨9,1,3,4,5⟩
def clause6 : Clause := [(relation6.index facts false).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel)

def relation7 : Relation := .plucker ⟨8,1,3,4,7⟩
def clause7 : Clause := [(relation7.index facts true).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel)

def relation8 : Relation := .plucker ⟨4,1,3,8,9⟩
def clause8 : Clause := [(relation8.index facts true).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel)

def relation9 : Relation := .plucker ⟨8,1,3,4,9⟩
def clause9 : Clause := [(relation9.index facts false).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel)

def relation10 : Relation := .plucker ⟨4,1,5,7,9⟩
def clause10 : Clause := [(relation10.index facts true).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel)

def relation11 : Relation := .plucker ⟨1,4,6,8,9⟩
def clause11 : Clause := [(relation11.index facts false).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel)

def relation12 : Relation := .plucker ⟨6,1,5,8,9⟩
def clause12 : Clause := [(relation12.index facts false).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel)

def relation13 : Relation := .plucker ⟨9,1,5,7,8⟩
def clause13 : Clause := [(relation13.index facts false).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel)

def relation14 : Relation := .plucker ⟨3,2,4,7,8⟩
def clause14 : Clause := [(relation14.index facts false).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel)

def relation15 : Relation := .plucker ⟨3,2,5,7,8⟩
def clause15 : Clause := [(relation15.index facts false).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel)

def terms16 : SignedPoly := [((-1),[(3,6,8),
    (2,3,8)]),
    ((1023/1000),[(3,6,8)]),
    ((-1023/1000),[(2,6,8)])]
def clause16 : Clause := [(terms16.index facts).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 6) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms17 : SignedPoly := [((1),[(1,2,9),
    (1,3,9)]),
    ((-1023/1000),[(1,2,9)]),
    ((1023/1000),[(1,2,3)])]
def clause17 : Clause := [(terms17.index facts).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 7) (d := 3) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms18 : SignedPoly := [((-1),[(4,6,8),
    (3,4,8)]),
    ((-1023/1000),[(4,6,8)]),
    ((1023/1000),[(3,4,6)])]
def clause18 : Clause := [(terms18.index facts).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 6) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms19 : SignedPoly := [((1),[(2,4,8),
    (3,4,8)]),
    ((1023/1000),[(2,4,8)]),
    ((1023/1000),[(2,3,4)])]
def clause19 : Clause := [(terms19.index facts).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms20 : SignedPoly := [((-1),[(5,6,8),
    (3,5,8)]),
    ((-1023/1000),[(5,6,8)]),
    ((1023/1000),[(3,5,6)])]
def clause20 : Clause := [(terms20.index facts).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 6) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms21 : SignedPoly := [((1),[(2,5,8),
    (3,5,8)]),
    ((1023/1000),[(2,5,8)]),
    ((1023/1000),[(2,3,5)])]
def clause21 : Clause := [(terms21.index facts).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation22 : Relation := .affine (0,3,5,6)
def clause22 : Clause := [(relation22.index facts true).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel)

def relation23 : Relation := .affine (0,3,6,8)
def clause23 : Clause := [(relation23.index facts false).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel)

def relation24 : Relation := .affine (0,3,6,9)
def clause24 : Clause := [(relation24.index facts false).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel)

def relation25 : Relation := .affine (0,5,8,9)
def clause25 : Clause := [(relation25.index facts false).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel)

def relation26 : Relation := .affine (0,6,7,8)
def clause26 : Clause := [(relation26.index facts true).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel)

def relation27 : Relation := .affine (1,2,4,6)
def clause27 : Clause := [(relation27.index facts true).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel)

def relation28 : Relation := .affine (1,2,6,9)
def clause28 : Clause := [(relation28.index facts false).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 :=
  UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel)

def relation29 : Relation := .affine (1,3,4,6)
def clause29 : Clause := [(relation29.index facts true).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 :=
  UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel)

def relation30 : Relation := .affine (1,3,5,6)
def clause30 : Clause := [(relation30.index facts true).getD []]
theorem clause30_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause30 :=
  UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel)

def relation31 : Relation := .affine (1,3,6,9)
def clause31 : Clause := [(relation31.index facts false).getD []]
theorem clause31_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause31 :=
  UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel)

def relation32 : Relation := .affine (1,4,6,7)
def clause32 : Clause := [(relation32.index facts true).getD []]
theorem clause32_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause32 :=
  UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel)

def relation33 : Relation := .affine (1,6,7,9)
def clause33 : Clause := [(relation33.index facts true).getD []]
theorem clause33_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause33 :=
  UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel)

def relation34 : Relation := .affine (1,6,8,9)
def clause34 : Clause := [(relation34.index facts true).getD []]
theorem clause34_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause34 :=
  UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel)

def relation35 : Relation := .affine (2,4,8,9)
def clause35 : Clause := [(relation35.index facts false).getD []]
theorem clause35_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause35 :=
  UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel)

def relation36 : Relation := .affine (2,5,8,9)
def clause36 : Clause := [(relation36.index facts false).getD []]
theorem clause36_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause36 :=
  UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel)

def relation37 : Relation := .affine (3,4,8,9)
def clause37 : Clause := [(relation37.index facts false).getD []]
theorem clause37_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause37 :=
  UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel)

def relation38 : Relation := .affine (3,5,8,9)
def clause38 : Clause := [(relation38.index facts false).getD []]
theorem clause38_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause38 :=
  UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel)

def relation39 : Relation := .affine (4,6,8,9)
def clause39 : Clause := [(relation39.index facts true).getD []]
theorem clause39_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause39 :=
  UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel)

def relation40 : Relation := .affine (5,6,8,9)
def clause40 : Clause := [(relation40.index facts true).getD []]
theorem clause40_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause40 :=
  UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel)

def relation41 : Relation := .affine (5,7,8,9)
def clause41 : Clause := [(relation41.index facts true).getD []]
theorem clause41_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause41 :=
  UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel)

def relation42 : Relation := .plucker ⟨9,0,3,4,5⟩
def clause42 : Clause := [(relation42.index facts false).getD []]
theorem clause42_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause42 :=
  UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel)

def relation43 : Relation := .plucker ⟨1,5,6,8,9⟩
def clause43 : Clause := [(relation43.index facts false).getD []]
theorem clause43_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause43 :=
  UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel)

def terms44 : SignedPoly := [((1),[(1,7,9),
    (1,8,9)]),
    ((-1023/1000),[(1,7,9)]),
    ((1023/1000),[(1,7,8)])]
def clause44 : Clause := [(terms44.index facts).getD []]
theorem clause44_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause44 := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 7) (c := 3) (d := 8) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation45 : Relation := .affine (0,4,8,9)
def clause45 : Clause := [(relation45.index facts false).getD []]
theorem clause45_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause45 :=
  UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel)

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
    clause42,
    clause43,
    clause44,
    clause45]

def steps0 : List Step := [.regular ⟨.polynomial 0,[47,
    5,
    36],⟨areaIndex (1,4,9),false,(15619/31250)⟩⟩,
    .regular ⟨.polynomial 1,[44,
    1,
    37],⟨areaIndex (1,5,9),false,(604293/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[63,
    21,
    51,
    34,
    56],⟨areaIndex (2,4,7),true,(27779/250000)⟩⟩,
    .regular ⟨.polynomial 3,[67,
    51,
    66,
    56,
    61],⟨areaIndex (1,2,8),true,(74531/500000)⟩⟩,
    .regular ⟨.polynomial 4,[65,
    15,
    42,
    36,
    24],⟨areaIndex (1,3,7),true,(21013/200000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    5,
    41,
    28,
    48],⟨areaIndex (2,8,9),true,(31659/250000)⟩⟩,
    .regular ⟨.polynomial 6,[58,
    16,
    48,
    22,
    5],⟨areaIndex (3,5,9),true,(107889/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[55,
    19,
    46,
    25,
    14],⟨areaIndex (1,3,8),true,(75353/500000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (1,3,8),true,(75353/500000)⟩,
    ⟨areaIndex (3,5,9),true,(107889/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(31659/250000)⟩,
    ⟨areaIndex (1,3,7),true,(21013/200000)⟩,
    ⟨areaIndex (1,2,8),true,(74531/500000)⟩,
    ⟨areaIndex (2,4,7),true,(27779/250000)⟩,
    ⟨areaIndex (1,5,9),false,(604293/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(15619/31250)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 8,[67,
    13,
    56,
    24,
    25],⟨areaIndex (1,4,9),true,(3901/20000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    14,
    45,
    27,
    56],⟨areaIndex (3,8,9),true,(58841/500000)⟩⟩,
    .regular ⟨.polynomial 10,[60,
    16,
    59,
    20,
    9],⟨areaIndex (4,5,7),true,(97149/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[59,
    51,
    2,
    52,
    46],⟨areaIndex (1,4,6),true,(150903/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[53,
    15,
    52,
    16,
    57],⟨areaIndex (6,8,9),true,(28659/250000)⟩⟩,
    .regular ⟨.polynomial 13,[51,
    13,
    49,
    14,
    11],⟨areaIndex (7,8,9),true,(33761/250000)⟩⟩,
    .regular ⟨.polynomial 14,[48,
    26,
    46,
    32,
    44],⟨areaIndex (3,4,7),true,(34219/250000)⟩⟩,
    .regular ⟨.polynomial 15,[48,
    27,
    47,
    30,
    45],⟨areaIndex (3,5,7),true,(71823/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,5,7),true,(71823/500000)⟩,
    ⟨areaIndex (3,4,7),true,(34219/250000)⟩,
    ⟨areaIndex (7,8,9),true,(33761/250000)⟩,
    ⟨areaIndex (6,8,9),true,(28659/250000)⟩,
    ⟨areaIndex (1,4,6),true,(150903/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(97149/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(58841/500000)⟩,
    ⟨areaIndex (1,4,9),true,(3901/20000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [29,
    46] ⟨areaIndex (2,6,8),true,(109023/1000000)⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [77,
    68] ⟨areaIndex (1,2,3),true,(111253/1000000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [26,
    35] ⟨areaIndex (3,4,6),true,(38811/250000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [45,
    36] ⟨areaIndex (2,3,4),true,(76719/500000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    34] ⟨areaIndex (3,5,6),true,(77031/500000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [44,
    35] ⟨areaIndex (2,3,5),true,(40293/250000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[104,
    46,
    93,
    103,
    99,
    51,
    15],⟨areaIndex (3,6,9),true,(68803/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[105,
    47,
    94,
    104,
    89,
    45,
    25],⟨areaIndex (6,7,8),true,(20553/125000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (6,7,8),true,(20553/125000)⟩,
    ⟨areaIndex (3,6,9),true,(68803/500000)⟩,
    ⟨areaIndex (2,3,5),true,(40293/250000)⟩,
    ⟨areaIndex (3,5,6),true,(77031/500000)⟩,
    ⟨areaIndex (2,3,4),true,(76719/500000)⟩,
    ⟨areaIndex (3,4,6),true,(38811/250000)⟩,
    ⟨areaIndex (1,2,3),true,(111253/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(109023/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[100,
    1,
    91,
    103,
    110,
    6,
    84],⟨areaIndex (1,2,6),true,(128347/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[101,
    2,
    92,
    104,
    108,
    20,
    63],⟨areaIndex (1,6,7),true,(135161/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[99,
    35,
    95,
    100,
    104,
    44,
    38],⟨areaIndex (3,6,8),true,(3131/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[89,
    51,
    73,
    2,
    76,
    24,
    16],⟨areaIndex (4,6,7),true,(143539/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[90,
    52,
    74,
    3,
    66,
    49,
    29],⟨areaIndex (6,7,9),true,(1449/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[85,
    8,
    75,
    84,
    20,
    45,
    39],⟨areaIndex (4,6,9),true,(13673/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[77,
    35,
    66,
    21,
    12,
    10,
    61],⟨areaIndex (2,3,9),true,(115201/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[78,
    36,
    67,
    22,
    92,
    28,
    53],⟨areaIndex (2,7,9),true,(24771/250000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,7,9),true,(24771/250000)⟩,
    ⟨areaIndex (2,3,9),true,(115201/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(13673/125000)⟩,
    ⟨areaIndex (6,7,9),true,(1449/10000)⟩,
    ⟨areaIndex (4,6,7),true,(143539/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(3131/20000)⟩,
    ⟨areaIndex (1,6,7),true,(135161/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(128347/1000000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[75,
    36,
    73,
    78,
    14,
    10,
    63],⟨areaIndex (2,3,6),true,(105919/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[76,
    33,
    69,
    75,
    90,
    47],⟨areaIndex (3,5,9),false,(4928/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[77,
    34,
    70,
    76,
    29,
    18,
    46],⟨areaIndex (3,7,9),true,(109353/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[72,
    6,
    75,
    9,
    85,
    24,
    45],⟨areaIndex (4,5,6),true,(23377/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[53,
    41,
    26,
    52,
    116,
    111,
    106],⟨areaIndex (0,5,9),true,(12631/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[54,
    42,
    27,
    53,
    94,
    87,
    81],⟨areaIndex (1,5,9),true,(128243/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[55,
    43,
    28,
    54,
    30,
    85],⟨areaIndex (1,8,9),false,(546781/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[56,
    44,
    29,
    55,
    17,
    67,
    62],⟨areaIndex (2,5,9),true,(77771/500000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,5,9),true,(77771/500000)⟩,
    ⟨areaIndex (1,8,9),false,(546781/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(128243/500000)⟩,
    ⟨areaIndex (0,5,9),true,(12631/62500)⟩,
    ⟨areaIndex (4,5,6),true,(23377/250000)⟩,
    ⟨areaIndex (3,7,9),true,(109353/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(4928/15625)⟩,
    ⟨areaIndex (2,3,6),true,(105919/1000000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[57,
    45,
    30,
    56,
    7,
    67,
    23],⟨areaIndex (2,6,9),true,(9817/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[58,
    46,
    31,
    57,
    20,
    5,
    45],⟨areaIndex (5,6,9),true,(151643/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[59,
    47,
    32,
    58,
    26,
    31,
    44],⟨areaIndex (5,7,9),true,(78373/500000)⟩⟩,
    .regular ⟨.polynomial 22,[114,
    122,
    22],⟨areaIndex (0,3,5),true,(204367/500000)⟩⟩,
    .regular ⟨.polynomial 23,[123,
    112,
    17],⟨areaIndex (0,3,8),true,(6851/20000)⟩⟩,
    .regular ⟨.polynomial 24,[124,
    112,
    22],⟨areaIndex (0,3,9),true,(161803/500000)⟩⟩,
    .regular ⟨.polynomial 25,[111,
    9,
    46],⟨areaIndex (0,5,8),true,(6064/15625)⟩⟩,
    .regular ⟨.polynomial 26,[116,
    115,
    23],⟨areaIndex (0,7,8),true,(43803/125000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,7,8),true,(43803/125000)⟩,
    ⟨areaIndex (0,5,8),true,(6064/15625)⟩,
    ⟨areaIndex (0,3,9),true,(161803/500000)⟩,
    ⟨areaIndex (0,3,8),true,(6851/20000)⟩,
    ⟨areaIndex (0,3,5),true,(204367/500000)⟩,
    ⟨areaIndex (5,7,9),true,(78373/500000)⟩,
    ⟨areaIndex (5,6,9),true,(151643/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(9817/100000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 27,[36,
    23,
    75],⟨areaIndex (1,2,4),true,(1489/4000)⟩⟩,
    .regular ⟨.polynomial 28,[24,
    89,
    8],⟨areaIndex (1,2,9),true,(319517/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[38,
    105,
    31],⟨areaIndex (1,3,4),true,(399147/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[97,
    106,
    30],⟨areaIndex (1,3,5),true,(40839/100000)⟩⟩,
    .regular ⟨.polynomial 31,[107,
    92,
    29],⟨areaIndex (1,3,9),true,(161803/500000)⟩⟩,
    .regular ⟨.polynomial 32,[41,
    27,
    25],⟨areaIndex (1,4,7),true,(429603/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[28,
    94,
    25],⟨areaIndex (1,7,9),true,(373061/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[96,
    95,
    42],⟨areaIndex (1,8,9),true,(75159/250000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (1,8,9),true,(75159/250000)⟩,
    ⟨areaIndex (1,7,9),true,(373061/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(429603/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(161803/500000)⟩,
    ⟨areaIndex (1,3,5),true,(40839/100000)⟩,
    ⟨areaIndex (1,3,4),true,(399147/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(319517/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(1489/4000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 35,[50,
    81,
    61],⟨areaIndex (2,4,8),true,(78159/250000)⟩⟩,
    .regular ⟨.polynomial 36,[51,
    17,
    57],⟨areaIndex (2,5,8),true,(187589/500000)⟩⟩,
    .regular ⟨.polynomial 37,[48,
    74,
    63],⟨areaIndex (3,4,8),true,(151841/500000)⟩⟩,
    .regular ⟨.polynomial 38,[49,
    52,
    59],⟨areaIndex (3,5,8),true,(318571/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[65,
    30,
    47],⟨areaIndex (4,6,8),true,(15851/50000)⟩⟩,
    .regular ⟨.polynomial 40,[61,
    19,
    48],⟨areaIndex (5,6,8),true,(359279/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[62,
    19,
    48],⟨areaIndex (5,7,8),true,(38479/100000)⟩⟩,
    .regular ⟨.polynomial 0,[110,
    68,
    7],⟨areaIndex (1,4,9),false,(124743/250000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (1,4,9),false,(124743/250000)⟩,
    ⟨areaIndex (5,7,8),true,(38479/100000)⟩,
    ⟨areaIndex (5,6,8),true,(359279/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(15851/50000)⟩,
    ⟨areaIndex (3,5,8),true,(318571/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(151841/500000)⟩,
    ⟨areaIndex (2,5,8),true,(187589/500000)⟩,
    ⟨areaIndex (2,4,8),true,(78159/250000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 1,[107,
    64,
    8],⟨areaIndex (1,5,9),false,(603457/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[19,
    75,
    28,
    81,
    31],⟨areaIndex (0,4,9),true,(77507/500000)⟩⟩,
    .regular ⟨.polynomial 2,[127,
    51,
    12,
    98,
    120],⟨areaIndex (2,4,7),true,(27831/250000)⟩⟩,
    .regular ⟨.polynomial 3,[49,
    115,
    18,
    59,
    125],⟨areaIndex (1,2,8),true,(29841/200000)⟩⟩,
    .regular ⟨.polynomial 4,[129,
    33,
    13,
    100,
    88],⟨areaIndex (1,3,7),true,(5259/50000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    69,
    13,
    11,
    112],⟨areaIndex (2,8,9),true,(127037/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[17,
    80,
    32,
    86,
    6],⟨areaIndex (3,5,9),true,(108119/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[119,
    83,
    110,
    12,
    78],⟨areaIndex (1,3,8),true,(75359/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (1,3,8),true,(75359/500000)⟩,
    ⟨areaIndex (3,5,9),true,(108119/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(127037/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(5259/50000)⟩,
    ⟨areaIndex (1,2,8),true,(29841/200000)⟩,
    ⟨areaIndex (2,4,7),true,(27831/250000)⟩,
    ⟨areaIndex (0,4,9),true,(77507/500000)⟩,
    ⟨areaIndex (1,5,9),false,(603457/1000000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.polynomial 8,[21,
    77,
    120,
    88,
    89],⟨areaIndex (1,4,9),true,(195071/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    78,
    17,
    14,
    120],⟨areaIndex (3,8,9),true,(23597/200000)⟩⟩,
    .regular ⟨.polynomial 10,[124,
    80,
    20,
    84,
    10],⟨areaIndex (4,5,7),true,(24351/250000)⟩⟩,
    .regular ⟨.polynomial 11,[123,
    115,
    2,
    116,
    36],⟨areaIndex (1,4,6),true,(151023/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[120,
    116,
    38,
    117,
    37],⟨areaIndex (1,5,6),true,(161469/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[118,
    35,
    117,
    15,
    122],⟨areaIndex (6,8,9),true,(22969/200000)⟩⟩,
    .regular ⟨.polynomial 13,[23,
    78,
    22,
    35,
    13],⟨areaIndex (7,8,9),true,(67791/500000)⟩⟩,
    .regular ⟨.polynomial 14,[59,
    91,
    111,
    20,
    109],⟨areaIndex (3,4,7),true,(3423/25000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,4,7),true,(3423/25000)⟩,
    ⟨areaIndex (7,8,9),true,(67791/500000)⟩,
    ⟨areaIndex (6,8,9),true,(22969/200000)⟩,
    ⟨areaIndex (1,5,6),true,(161469/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(151023/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(24351/250000)⟩,
    ⟨areaIndex (3,8,9),true,(23597/200000)⟩,
    ⟨areaIndex (1,4,9),true,(195071/1000000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.polynomial 15,[58,
    92,
    112,
    20,
    110],⟨areaIndex (3,5,7),true,(8981/62500)⟩⟩,
    .support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [54,
    111] ⟨areaIndex (2,6,8),true,(27259/250000)⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [32,
    133] ⟨areaIndex (1,2,3),true,(111283/1000000)⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [28,
    44] ⟨areaIndex (1,7,8),true,(5427/31250)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [23,
    101] ⟨areaIndex (3,4,6),true,(155687/1000000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [28,
    102] ⟨areaIndex (2,3,4),true,(76767/500000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    100] ⟨areaIndex (3,5,6),true,(77221/500000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    101] ⟨areaIndex (2,3,5),true,(161277/1000000)⟩]
def state10 : List Endpoint := [⟨areaIndex (2,3,5),true,(161277/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(77221/500000)⟩,
    ⟨areaIndex (2,3,4),true,(76767/500000)⟩,
    ⟨areaIndex (3,4,6),true,(155687/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(5427/31250)⟩,
    ⟨areaIndex (1,2,3),true,(111283/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(27259/250000)⟩,
    ⟨areaIndex (3,5,7),true,(8981/62500)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[170,
    112,
    159,
    169,
    42,
    57,
    17],⟨areaIndex (3,6,9),true,(137787/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[171,
    113,
    160,
    170,
    41,
    111,
    26],⟨areaIndex (6,7,8),true,(164529/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[166,
    1,
    157,
    169,
    176,
    7,
    40],⟨areaIndex (1,2,6),true,(32091/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[167,
    2,
    158,
    170,
    174,
    22,
    36],⟨areaIndex (1,6,7),true,(67609/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[165,
    64,
    161,
    166,
    47,
    33,
    104],⟨areaIndex (3,6,8),true,(156669/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[155,
    117,
    16,
    2,
    39,
    26,
    18],⟨areaIndex (4,6,7),true,(143817/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[156,
    118,
    17,
    3,
    39,
    62,
    51],⟨areaIndex (6,7,9),true,(36283/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[151,
    8,
    18,
    150,
    22,
    111,
    105],⟨areaIndex (4,6,9),true,(27357/250000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (4,6,9),true,(27357/250000)⟩,
    ⟨areaIndex (6,7,9),true,(36283/250000)⟩,
    ⟨areaIndex (4,6,7),true,(143817/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(156669/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(67609/500000)⟩,
    ⟨areaIndex (1,2,6),true,(32091/250000)⟩,
    ⟨areaIndex (6,7,8),true,(164529/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(137787/1000000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[143,
    101,
    40,
    23,
    13,
    10,
    127],⟨areaIndex (2,3,9),true,(115293/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[144,
    102,
    41,
    24,
    158,
    30,
    119],⟨areaIndex (2,7,9),true,(99171/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[141,
    36,
    139,
    21,
    15,
    10,
    129],⟨areaIndex (2,3,6),true,(26489/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[142,
    99,
    43,
    61,
    47,
    113],⟨areaIndex (3,5,9),false,(157449/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[143,
    100,
    44,
    62,
    31,
    19,
    112],⟨areaIndex (3,7,9),true,(109421/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[138,
    6,
    141,
    9,
    151,
    26,
    111],⟨areaIndex (4,5,6),true,(4677/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[63,
    24,
    142,
    143,
    187,
    174,
    36],⟨areaIndex (0,4,6),true,(72839/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[64,
    25,
    143,
    144,
    187,
    56,
    66],⟨areaIndex (0,5,6),true,(161747/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,5,6),true,(161747/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(72839/500000)⟩,
    ⟨areaIndex (4,5,6),true,(4677/50000)⟩,
    ⟨areaIndex (3,7,9),true,(109421/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(157449/500000)⟩,
    ⟨areaIndex (2,3,6),true,(26489/250000)⟩,
    ⟨areaIndex (2,7,9),true,(99171/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(115293/1000000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[121,
    109,
    30,
    120,
    60,
    179,
    57],⟨areaIndex (0,5,9),true,(50529/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[122,
    110,
    31,
    121,
    53,
    155,
    149],⟨areaIndex (1,5,9),true,(51299/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[123,
    111,
    32,
    122,
    34,
    153],⟨areaIndex (1,8,9),false,(546779/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[124,
    112,
    33,
    123,
    19,
    135,
    49],⟨areaIndex (2,5,9),true,(38901/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[125,
    113,
    34,
    124,
    9,
    135,
    26],⟨areaIndex (2,6,9),true,(98179/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[126,
    114,
    35,
    125,
    22,
    7,
    47],⟨areaIndex (5,6,9),true,(15189/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[127,
    115,
    36,
    126,
    29,
    35,
    47],⟨areaIndex (5,7,9),true,(157011/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[7,
    190,
    24],⟨areaIndex (0,3,5),true,(409189/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,3,5),true,(409189/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(157011/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(15189/100000)⟩,
    ⟨areaIndex (2,6,9),true,(98179/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(38901/250000)⟩,
    ⟨areaIndex (1,8,9),false,(546779/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(51299/200000)⟩,
    ⟨areaIndex (0,5,9),true,(50529/250000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.polynomial 23,[191,
    180,
    19],⟨areaIndex (0,3,8),true,(342669/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[192,
    180,
    24],⟨areaIndex (0,3,9),true,(323787/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[179,
    48,
    119],⟨areaIndex (0,4,8),true,(170507/500000)⟩⟩,
    .regular ⟨.polynomial 25,[180,
    10,
    115],⟨areaIndex (0,5,8),true,(97029/250000)⟩⟩,
    .regular ⟨.polynomial 26,[185,
    184,
    26],⟨areaIndex (0,7,8),true,(350529/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[41,
    26,
    144],⟨areaIndex (1,2,4),true,(372387/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[27,
    158,
    9],⟨areaIndex (1,2,9),true,(319543/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[43,
    174,
    34],⟨areaIndex (1,3,4),true,(39971/100000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (1,3,4),true,(39971/100000)⟩,
    ⟨areaIndex (1,2,9),true,(319543/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(372387/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(350529/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(97029/250000)⟩,
    ⟨areaIndex (0,4,8),true,(170507/500000)⟩,
    ⟨areaIndex (0,3,9),true,(323787/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(342669/1000000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.polynomial 30,[43,
    175,
    33],⟨areaIndex (1,3,5),true,(408911/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[176,
    161,
    32],⟨areaIndex (1,3,9),true,(323787/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[46,
    30,
    28],⟨areaIndex (1,4,7),true,(215029/500000)⟩⟩,
    .regular ⟨.polynomial 33,[31,
    163,
    28],⟨areaIndex (1,7,9),true,(7467/20000)⟩⟩,
    .regular ⟨.polynomial 34,[165,
    164,
    46],⟨areaIndex (1,8,9),true,(60169/200000)⟩⟩,
    .regular ⟨.polynomial 35,[55,
    150,
    130],⟨areaIndex (2,4,8),true,(313037/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[56,
    18,
    126],⟨areaIndex (2,5,8),true,(375641/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[53,
    143,
    132],⟨areaIndex (3,4,8),true,(60797/200000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (3,4,8),true,(60797/200000)⟩,
    ⟨areaIndex (2,5,8),true,(375641/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(313037/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(60169/200000)⟩,
    ⟨areaIndex (1,7,9),true,(7467/20000)⟩,
    ⟨areaIndex (1,4,7),true,(215029/500000)⟩,
    ⟨areaIndex (1,3,9),true,(323787/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(408911/1000000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.polynomial 38,[54,
    57,
    128],⟨areaIndex (3,5,8),true,(4986/15625)⟩⟩,
    .regular ⟨.polynomial 39,[134,
    33,
    51],⟨areaIndex (4,6,8),true,(317273/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[130,
    20,
    52],⟨areaIndex (5,6,8),true,(71947/200000)⟩⟩,
    .regular ⟨.polynomial 41,[131,
    20,
    52],⟨areaIndex (5,7,8),true,(385593/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[179,
    137,
    7],⟨areaIndex (1,4,9),false,(498763/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[176,
    133,
    8],⟨areaIndex (1,5,9),false,(37703/62500)⟩⟩,
    .regular ⟨.polynomial 42,[20,
    144,
    29,
    150,
    34],⟨areaIndex (0,4,9),true,(38829/250000)⟩⟩,
    .regular ⟨.polynomial 2,[196,
    55,
    12,
    167,
    189],⟨areaIndex (2,4,7),true,(111423/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (2,4,7),true,(111423/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(38829/250000)⟩,
    ⟨areaIndex (1,5,9),false,(37703/62500)⟩,
    ⟨areaIndex (1,4,9),false,(498763/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(385593/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(71947/200000)⟩,
    ⟨areaIndex (4,6,8),true,(317273/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(4986/15625)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.polynomial 3,[53,
    184,
    18,
    64,
    194],⟨areaIndex (1,2,8),true,(18657/125000)⟩⟩,
    .regular ⟨.polynomial 4,[198,
    36,
    13,
    169,
    157],⟨areaIndex (1,3,7),true,(52629/500000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    138,
    13,
    11,
    181],⟨areaIndex (2,8,9),true,(6363/50000)⟩⟩,
    .regular ⟨.polynomial 6,[17,
    149,
    33,
    155,
    6],⟨areaIndex (3,5,9),true,(541/5000)⟩⟩,
    .regular ⟨.polynomial 7,[188,
    152,
    56,
    12,
    147],⟨areaIndex (1,3,8),true,(150897/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[21,
    146,
    189,
    157,
    158],⟨areaIndex (1,4,9),true,(195171/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    147,
    17,
    14,
    189],⟨areaIndex (3,8,9),true,(118177/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[193,
    149,
    20,
    153,
    10],⟨areaIndex (4,5,7),true,(9753/100000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (4,5,7),true,(9753/100000)⟩,
    ⟨areaIndex (3,8,9),true,(118177/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(195171/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(150897/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(541/5000)⟩,
    ⟨areaIndex (2,8,9),true,(6363/50000)⟩,
    ⟨areaIndex (1,3,7),true,(52629/500000)⟩,
    ⟨areaIndex (1,2,8),true,(18657/125000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.polynomial 11,[192,
    184,
    2,
    185,
    37],⟨areaIndex (1,4,6),true,(472/3125)⟩⟩,
    .regular ⟨.polynomial 43,[189,
    185,
    39,
    186,
    38],⟨areaIndex (1,5,6),true,(161471/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[187,
    36,
    186,
    15,
    191],⟨areaIndex (6,8,9),true,(115003/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[23,
    147,
    22,
    36,
    13],⟨areaIndex (7,8,9),true,(6793/50000)⟩⟩,
    .regular ⟨.polynomial 14,[62,
    160,
    180,
    20,
    178],⟨areaIndex (3,4,7),true,(1713/12500)⟩⟩,
    .regular ⟨.polynomial 15,[61,
    161,
    181,
    20,
    179],⟨areaIndex (3,5,7),true,(8993/62500)⟩⟩,
    .support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [57,
    180] ⟨areaIndex (2,6,8),true,(54559/500000)⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [32,
    202] ⟨areaIndex (1,2,3),true,(27823/250000)⟩]
def state18 : List Endpoint := [⟨areaIndex (1,2,3),true,(27823/250000)⟩,
    ⟨areaIndex (2,6,8),true,(54559/500000)⟩,
    ⟨areaIndex (3,5,7),true,(8993/62500)⟩,
    ⟨areaIndex (3,4,7),true,(1713/12500)⟩,
    ⟨areaIndex (7,8,9),true,(6793/50000)⟩,
    ⟨areaIndex (6,8,9),true,(115003/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(161471/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(472/3125)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [28,
    45] ⟨areaIndex (1,7,8),true,(173799/1000000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [23,
    170] ⟨areaIndex (3,4,6),true,(155811/1000000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [28,
    171] ⟨areaIndex (2,3,4),true,(153731/1000000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    169] ⟨areaIndex (3,5,6),true,(77319/500000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    170] ⟨areaIndex (2,3,5),true,(40369/250000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[239,
    181,
    53,
    238,
    43,
    60,
    17],⟨areaIndex (3,6,9),true,(34471/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[240,
    182,
    54,
    239,
    41,
    180,
    26],⟨areaIndex (6,7,8),true,(20581/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[235,
    1,
    226,
    238,
    245,
    7,
    40],⟨areaIndex (1,2,6),true,(128369/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (1,2,6),true,(128369/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(20581/125000)⟩,
    ⟨areaIndex (3,6,9),true,(34471/250000)⟩,
    ⟨areaIndex (2,3,5),true,(40369/250000)⟩,
    ⟨areaIndex (3,5,6),true,(77319/500000)⟩,
    ⟨areaIndex (2,3,4),true,(153731/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(155811/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(173799/1000000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[236,
    2,
    227,
    239,
    243,
    22,
    36],⟨areaIndex (1,6,7),true,(135271/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[234,
    67,
    230,
    58,
    48,
    33,
    173],⟨areaIndex (3,6,8),true,(156801/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[224,
    186,
    16,
    2,
    39,
    26,
    18],⟨areaIndex (4,6,7),true,(7199/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[225,
    187,
    17,
    3,
    39,
    65,
    52],⟨areaIndex (6,7,9),true,(72639/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[220,
    8,
    18,
    219,
    22,
    180,
    174],⟨areaIndex (4,6,9),true,(21893/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[212,
    170,
    40,
    23,
    13,
    10,
    196],⟨areaIndex (2,3,9),true,(57687/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[213,
    171,
    41,
    24,
    227,
    30,
    188],⟨areaIndex (2,7,9),true,(99209/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[210,
    36,
    208,
    21,
    15,
    10,
    198],⟨areaIndex (2,3,6),true,(52993/500000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,3,6),true,(52993/500000)⟩,
    ⟨areaIndex (2,7,9),true,(99209/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(57687/500000)⟩,
    ⟨areaIndex (4,6,9),true,(21893/200000)⟩,
    ⟨areaIndex (6,7,9),true,(72639/500000)⟩,
    ⟨areaIndex (4,6,7),true,(7199/50000)⟩,
    ⟨areaIndex (3,6,8),true,(156801/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(135271/1000000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[211,
    168,
    43,
    62,
    47,
    182],⟨areaIndex (3,5,9),false,(314727/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[212,
    169,
    44,
    63,
    31,
    19,
    181],⟨areaIndex (3,7,9),true,(109497/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[207,
    6,
    210,
    9,
    220,
    26,
    180],⟨areaIndex (4,5,6),true,(18711/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[64,
    24,
    211,
    212,
    256,
    56,
    36],⟨areaIndex (0,4,6),true,(145783/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[65,
    25,
    212,
    213,
    256,
    56,
    67],⟨areaIndex (0,5,6),true,(80877/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[190,
    178,
    30,
    189,
    61,
    248,
    57],⟨areaIndex (0,5,9),true,(202201/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[191,
    179,
    31,
    190,
    53,
    224,
    218],⟨areaIndex (1,5,9),true,(64147/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[192,
    180,
    32,
    191,
    34,
    222],⟨areaIndex (1,8,9),false,(546747/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (1,8,9),false,(546747/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(64147/250000)⟩,
    ⟨areaIndex (0,5,9),true,(202201/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(80877/500000)⟩,
    ⟨areaIndex (0,4,6),true,(145783/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(18711/200000)⟩,
    ⟨areaIndex (3,7,9),true,(109497/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(314727/1000000)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[193,
    181,
    33,
    192,
    19,
    204,
    49],⟨areaIndex (2,5,9),true,(77861/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[194,
    182,
    34,
    193,
    9,
    204,
    26],⟨areaIndex (2,6,9),true,(98199/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[195,
    183,
    35,
    194,
    22,
    7,
    47],⟨areaIndex (5,6,9),true,(9501/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[196,
    184,
    36,
    195,
    29,
    35,
    47],⟨areaIndex (5,7,9),true,(15727/100000)⟩⟩,
    .regular ⟨.polynomial 22,[7,
    259,
    24],⟨areaIndex (0,3,5),true,(25587/62500)⟩⟩,
    .regular ⟨.polynomial 23,[260,
    249,
    19],⟨areaIndex (0,3,8),true,(342801/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[261,
    249,
    24],⟨areaIndex (0,3,9),true,(80971/250000)⟩⟩,
    .regular ⟨.polynomial 45,[248,
    48,
    188],⟨areaIndex (0,4,8),true,(85329/250000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,4,8),true,(85329/250000)⟩,
    ⟨areaIndex (0,3,9),true,(80971/250000)⟩,
    ⟨areaIndex (0,3,8),true,(342801/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(25587/62500)⟩,
    ⟨areaIndex (5,7,9),true,(15727/100000)⟩,
    ⟨areaIndex (5,6,9),true,(9501/62500)⟩,
    ⟨areaIndex (2,6,9),true,(98199/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(77861/500000)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.regular ⟨.polynomial 25,[249,
    10,
    184],⟨areaIndex (0,5,8),true,(388201/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[254,
    253,
    26],⟨areaIndex (0,7,8),true,(43831/125000)⟩⟩,
    .regular ⟨.polynomial 27,[41,
    26,
    213],⟨areaIndex (1,2,4),true,(372409/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[27,
    227,
    9],⟨areaIndex (1,2,9),true,(19973/62500)⟩⟩,
    .regular ⟨.polynomial 29,[43,
    243,
    34],⟨areaIndex (1,3,4),true,(399851/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[43,
    244,
    33],⟨areaIndex (1,3,5),true,(409109/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[245,
    230,
    32],⟨areaIndex (1,3,9),true,(80971/250000)⟩⟩,
    .regular ⟨.polynomial 32,[46,
    30,
    28],⟨areaIndex (1,4,7),true,(430291/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (1,4,7),true,(430291/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(80971/250000)⟩,
    ⟨areaIndex (1,3,5),true,(409109/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(399851/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(19973/62500)⟩,
    ⟨areaIndex (1,2,4),true,(372409/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(43831/125000)⟩,
    ⟨areaIndex (0,5,8),true,(388201/1000000)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.polynomial 33,[31,
    232,
    28],⟨areaIndex (1,7,9),true,(373549/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[234,
    233,
    46],⟨areaIndex (1,8,9),true,(301003/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[55,
    219,
    199],⟨areaIndex (2,4,8),true,(15663/50000)⟩⟩,
    .regular ⟨.polynomial 36,[56,
    18,
    195],⟨areaIndex (2,5,8),true,(187991/500000)⟩⟩,
    .regular ⟨.polynomial 37,[53,
    212,
    201],⟨areaIndex (3,4,8),true,(304177/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[54,
    57,
    197],⟨areaIndex (3,5,8),true,(319377/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[203,
    33,
    51],⟨areaIndex (4,6,8),true,(79367/250000)⟩⟩,
    .regular ⟨.polynomial 40,[199,
    20,
    52],⟨areaIndex (5,6,8),true,(360019/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (5,6,8),true,(360019/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(79367/250000)⟩,
    ⟨areaIndex (3,5,8),true,(319377/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(304177/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(187991/500000)⟩,
    ⟨areaIndex (2,4,8),true,(15663/50000)⟩,
    ⟨areaIndex (1,8,9),true,(301003/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(373549/1000000)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step := [.regular ⟨.polynomial 41,[200,
    20,
    52],⟨areaIndex (5,7,8),true,(38613/100000)⟩⟩,
    .regular ⟨.polynomial 0,[248,
    206,
    7],⟨areaIndex (1,4,9),false,(99721/200000)⟩⟩,
    .regular ⟨.polynomial 1,[245,
    202,
    8],⟨areaIndex (1,5,9),false,(60309/100000)⟩⟩,
    .regular ⟨.polynomial 42,[20,
    213,
    29,
    219,
    34],⟨areaIndex (0,4,9),true,(31091/200000)⟩⟩,
    .regular ⟨.polynomial 2,[265,
    55,
    12,
    236,
    258],⟨areaIndex (2,4,7),true,(27873/250000)⟩⟩,
    .regular ⟨.polynomial 3,[53,
    253,
    18,
    64,
    263],⟨areaIndex (1,2,8),true,(74671/500000)⟩⟩,
    .regular ⟨.polynomial 4,[267,
    36,
    13,
    238,
    226],⟨areaIndex (1,3,7),true,(52659/500000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    207,
    13,
    11,
    250],⟨areaIndex (2,8,9),true,(127431/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (2,8,9),true,(127431/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(52659/500000)⟩,
    ⟨areaIndex (1,2,8),true,(74671/500000)⟩,
    ⟨areaIndex (2,4,7),true,(27873/250000)⟩,
    ⟨areaIndex (0,4,9),true,(31091/200000)⟩,
    ⟨areaIndex (1,5,9),false,(60309/100000)⟩,
    ⟨areaIndex (1,4,9),false,(99721/200000)⟩,
    ⟨areaIndex (5,7,8),true,(38613/100000)⟩] ++ state24
theorem checked25 : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step := [.regular ⟨.polynomial 6,[17,
    218,
    33,
    224,
    6],⟨areaIndex (3,5,9),true,(108269/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[257,
    221,
    56,
    12,
    216],⟨areaIndex (1,3,8),true,(9437/62500)⟩⟩,
    .regular ⟨.polynomial 8,[21,
    215,
    258,
    226,
    227],⟨areaIndex (1,4,9),true,(195197/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    216,
    17,
    14,
    258],⟨areaIndex (3,8,9),true,(23661/200000)⟩⟩,
    .regular ⟨.polynomial 10,[262,
    218,
    20,
    222,
    10],⟨areaIndex (4,5,7),true,(24401/250000)⟩⟩,
    .regular ⟨.polynomial 11,[261,
    253,
    2,
    254,
    37],⟨areaIndex (1,4,6),true,(75527/500000)⟩⟩,
    .regular ⟨.polynomial 43,[258,
    254,
    39,
    255,
    38],⟨areaIndex (1,5,6),true,(20187/125000)⟩⟩,
    .regular ⟨.polynomial 12,[256,
    36,
    255,
    15,
    260],⟨areaIndex (6,8,9),true,(14387/125000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (6,8,9),true,(14387/125000)⟩,
    ⟨areaIndex (1,5,6),true,(20187/125000)⟩,
    ⟨areaIndex (1,4,6),true,(75527/500000)⟩,
    ⟨areaIndex (4,5,7),true,(24401/250000)⟩,
    ⟨areaIndex (3,8,9),true,(23661/200000)⟩,
    ⟨areaIndex (1,4,9),true,(195197/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(9437/62500)⟩,
    ⟨areaIndex (3,5,9),true,(108269/1000000)⟩] ++ state25
theorem checked26 : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step := [.regular ⟨.polynomial 13,[23,
    216,
    22,
    36,
    13],⟨areaIndex (7,8,9),true,(136097/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[62,
    229,
    249,
    20,
    247],⟨areaIndex (3,4,7),true,(34289/250000)⟩⟩,
    .regular ⟨.polynomial 15,[61,
    230,
    250,
    20,
    248],⟨areaIndex (3,5,7),true,(144029/1000000)⟩⟩,
    .support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [57,
    249] ⟨areaIndex (2,6,8),true,(10921/100000)⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [32,
    271] ⟨areaIndex (1,2,3),true,(111301/1000000)⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [28,
    45] ⟨areaIndex (1,7,8),true,(10869/62500)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [23,
    239] ⟨areaIndex (3,4,6),true,(155907/1000000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [28,
    240] ⟨areaIndex (2,3,4),true,(1923/12500)⟩]
def state27 : List Endpoint := [⟨areaIndex (2,3,4),true,(1923/12500)⟩,
    ⟨areaIndex (3,4,6),true,(155907/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(10869/62500)⟩,
    ⟨areaIndex (1,2,3),true,(111301/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(10921/100000)⟩,
    ⟨areaIndex (3,5,7),true,(144029/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(34289/250000)⟩,
    ⟨areaIndex (7,8,9),true,(136097/1000000)⟩] ++ state26
theorem checked27 : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step := [.support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    238] ⟨areaIndex (3,5,6),true,(154761/1000000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    239] ⟨areaIndex (2,3,5),true,(161623/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[308,
    250,
    53,
    307,
    43,
    60,
    17],⟨areaIndex (3,6,9),true,(3449/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[309,
    251,
    54,
    308,
    41,
    249,
    26],⟨areaIndex (6,7,8),true,(164733/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[304,
    1,
    295,
    307,
    314,
    7,
    40],⟨areaIndex (1,2,6),true,(64187/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[305,
    2,
    296,
    308,
    312,
    22,
    36],⟨areaIndex (1,6,7),true,(33827/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[303,
    67,
    299,
    58,
    48,
    33,
    242],⟨areaIndex (3,6,8),true,(15689/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[293,
    255,
    16,
    2,
    39,
    26,
    18],⟨areaIndex (4,6,7),true,(72037/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (4,6,7),true,(72037/500000)⟩,
    ⟨areaIndex (3,6,8),true,(15689/100000)⟩,
    ⟨areaIndex (1,6,7),true,(33827/250000)⟩,
    ⟨areaIndex (1,2,6),true,(64187/500000)⟩,
    ⟨areaIndex (6,7,8),true,(164733/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(3449/25000)⟩,
    ⟨areaIndex (2,3,5),true,(161623/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(154761/1000000)⟩] ++ state27
theorem checked28 : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[294,
    256,
    17,
    3,
    39,
    65,
    52],⟨areaIndex (6,7,9),true,(145377/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[289,
    8,
    18,
    288,
    22,
    249,
    243],⟨areaIndex (4,6,9),true,(54741/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[281,
    239,
    40,
    23,
    13,
    10,
    265],⟨areaIndex (2,3,9),true,(115423/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[282,
    240,
    41,
    24,
    296,
    30,
    257],⟨areaIndex (2,7,9),true,(19847/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[279,
    36,
    277,
    21,
    15,
    10,
    267],⟨areaIndex (2,3,6),true,(13251/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[280,
    237,
    43,
    62,
    47,
    251],⟨areaIndex (3,5,9),false,(39327/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[281,
    238,
    44,
    63,
    31,
    19,
    250],⟨areaIndex (3,7,9),true,(109553/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[276,
    6,
    279,
    9,
    289,
    26,
    249],⟨areaIndex (4,5,6),true,(23391/250000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (4,5,6),true,(23391/250000)⟩,
    ⟨areaIndex (3,7,9),true,(109553/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(39327/125000)⟩,
    ⟨areaIndex (2,3,6),true,(13251/125000)⟩,
    ⟨areaIndex (2,7,9),true,(19847/200000)⟩,
    ⟨areaIndex (2,3,9),true,(115423/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(54741/500000)⟩,
    ⟨areaIndex (6,7,9),true,(145377/1000000)⟩] ++ state28
theorem checked29 : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step := [.regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[64,
    24,
    280,
    281,
    325,
    56,
    36],⟨areaIndex (0,4,6),true,(145861/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[65,
    25,
    281,
    282,
    325,
    56,
    67],⟨areaIndex (0,5,6),true,(161787/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[259,
    247,
    30,
    258,
    61,
    317,
    57],⟨areaIndex (0,5,9),true,(202253/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[260,
    248,
    31,
    259,
    53,
    293,
    287],⟨areaIndex (1,5,9),true,(16039/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[261,
    249,
    32,
    260,
    34,
    291],⟨areaIndex (1,8,9),false,(54673/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[262,
    250,
    33,
    261,
    19,
    273,
    49],⟨areaIndex (2,5,9),true,(155809/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[263,
    251,
    34,
    262,
    9,
    273,
    26],⟨areaIndex (2,6,9),true,(98219/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[264,
    252,
    35,
    263,
    22,
    7,
    47],⟨areaIndex (5,6,9),true,(76047/500000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (5,6,9),true,(76047/500000)⟩,
    ⟨areaIndex (2,6,9),true,(98219/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(155809/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(54673/100000)⟩,
    ⟨areaIndex (1,5,9),true,(16039/62500)⟩,
    ⟨areaIndex (0,5,9),true,(202253/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(161787/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(145861/1000000)⟩] ++ state29
theorem checked30 : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[265,
    253,
    36,
    264,
    29,
    35,
    47],⟨areaIndex (5,7,9),true,(78719/500000)⟩⟩,
    .regular ⟨.polynomial 22,[7,
    328,
    24],⟨areaIndex (0,3,5),true,(102387/250000)⟩⟩,
    .regular ⟨.polynomial 23,[329,
    318,
    19],⟨areaIndex (0,3,8),true,(34289/100000)⟩⟩,
    .regular ⟨.polynomial 24,[330,
    318,
    24],⟨areaIndex (0,3,9),true,(8099/25000)⟩⟩,
    .regular ⟨.polynomial 45,[317,
    48,
    257],⟨areaIndex (0,4,8),true,(68291/200000)⟩⟩,
    .regular ⟨.polynomial 25,[318,
    10,
    253],⟨areaIndex (0,5,8),true,(388253/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[323,
    322,
    26],⟨areaIndex (0,7,8),true,(350733/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[41,
    26,
    282],⟨areaIndex (1,2,4),true,(93107/250000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (1,2,4),true,(93107/250000)⟩,
    ⟨areaIndex (0,7,8),true,(350733/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(388253/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(68291/200000)⟩,
    ⟨areaIndex (0,3,9),true,(8099/25000)⟩,
    ⟨areaIndex (0,3,8),true,(34289/100000)⟩,
    ⟨areaIndex (0,3,5),true,(102387/250000)⟩,
    ⟨areaIndex (5,7,9),true,(78719/500000)⟩] ++ state30
theorem checked31 : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step := [.regular ⟨.polynomial 28,[27,
    296,
    9],⟨areaIndex (1,2,9),true,(319593/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[43,
    312,
    34],⟨areaIndex (1,3,4),true,(399961/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[43,
    313,
    33],⟨areaIndex (1,3,5),true,(409257/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[314,
    299,
    32],⟨areaIndex (1,3,9),true,(8099/25000)⟩⟩,
    .regular ⟨.polynomial 32,[46,
    30,
    28],⟨areaIndex (1,4,7),true,(107609/250000)⟩⟩,
    .regular ⟨.polynomial 33,[31,
    301,
    28],⟨areaIndex (1,7,9),true,(74737/200000)⟩⟩,
    .regular ⟨.polynomial 34,[303,
    302,
    46],⟨areaIndex (1,8,9),true,(37637/125000)⟩⟩,
    .regular ⟨.polynomial 35,[55,
    288,
    268],⟨areaIndex (2,4,8),true,(313431/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (2,4,8),true,(313431/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(37637/125000)⟩,
    ⟨areaIndex (1,7,9),true,(74737/200000)⟩,
    ⟨areaIndex (1,4,7),true,(107609/250000)⟩,
    ⟨areaIndex (1,3,9),true,(8099/25000)⟩,
    ⟨areaIndex (1,3,5),true,(409257/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(399961/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(319593/1000000)⟩] ++ state31
theorem checked32 : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step := [.regular ⟨.polynomial 36,[56,
    18,
    264],⟨areaIndex (2,5,8),true,(4703/12500)⟩⟩,
    .regular ⟨.polynomial 37,[53,
    281,
    270],⟨areaIndex (3,4,8),true,(60861/200000)⟩⟩,
    .regular ⟨.polynomial 38,[54,
    57,
    266],⟨areaIndex (3,5,8),true,(159787/500000)⟩⟩,
    .regular ⟨.polynomial 39,[272,
    33,
    51],⟨areaIndex (4,6,8),true,(158789/500000)⟩⟩,
    .regular ⟨.polynomial 40,[268,
    20,
    52],⟨areaIndex (5,6,8),true,(36019/100000)⟩⟩,
    .regular ⟨.polynomial 41,[269,
    20,
    52],⟨areaIndex (5,7,8),true,(77307/200000)⟩⟩,
    .regular ⟨.polynomial 0,[317,
    275,
    7],⟨areaIndex (1,4,9),false,(31157/62500)⟩⟩,
    .regular ⟨.polynomial 1,[314,
    271,
    8],⟨areaIndex (1,5,9),false,(602997/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (1,5,9),false,(602997/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(31157/62500)⟩,
    ⟨areaIndex (5,7,8),true,(77307/200000)⟩,
    ⟨areaIndex (5,6,8),true,(36019/100000)⟩,
    ⟨areaIndex (4,6,8),true,(158789/500000)⟩,
    ⟨areaIndex (3,5,8),true,(159787/500000)⟩,
    ⟨areaIndex (3,4,8),true,(60861/200000)⟩,
    ⟨areaIndex (2,5,8),true,(4703/12500)⟩] ++ state32
theorem checked33 : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step := [.regular ⟨.polynomial 42,[20,
    282,
    29,
    288,
    34],⟨areaIndex (0,4,9),true,(155547/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[334,
    55,
    12,
    305,
    327],⟨areaIndex (2,4,7),true,(111543/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[53,
    322,
    18,
    64,
    332],⟨areaIndex (1,2,8),true,(9337/62500)⟩⟩,
    .regular ⟨.polynomial 4,[336,
    36,
    13,
    307,
    295],⟨areaIndex (1,3,7),true,(1317/12500)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    276,
    13,
    11,
    319],⟨areaIndex (2,8,9),true,(31887/250000)⟩⟩,
    .regular ⟨.polynomial 6,[17,
    287,
    33,
    293,
    6],⟨areaIndex (3,5,9),true,(10831/100000)⟩⟩,
    .regular ⟨.polynomial 7,[326,
    290,
    56,
    12,
    285],⟨areaIndex (1,3,8),true,(75531/500000)⟩⟩,
    .regular ⟨.polynomial 8,[21,
    284,
    327,
    295,
    296],⟨areaIndex (1,4,9),true,(12201/62500)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (1,4,9),true,(12201/62500)⟩,
    ⟨areaIndex (1,3,8),true,(75531/500000)⟩,
    ⟨areaIndex (3,5,9),true,(10831/100000)⟩,
    ⟨areaIndex (2,8,9),true,(31887/250000)⟩,
    ⟨areaIndex (1,3,7),true,(1317/12500)⟩,
    ⟨areaIndex (1,2,8),true,(9337/62500)⟩,
    ⟨areaIndex (2,4,7),true,(111543/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(155547/1000000)⟩] ++ state33
theorem checked34 : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step := [.regular ⟨.polynomial 9,[1,
    285,
    17,
    14,
    327],⟨areaIndex (3,8,9),true,(118387/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[331,
    287,
    20,
    291,
    10],⟨areaIndex (4,5,7),true,(97649/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[330,
    322,
    2,
    323,
    37],⟨areaIndex (1,4,6),true,(75531/500000)⟩⟩,
    .regular ⟨.polynomial 43,[327,
    323,
    39,
    324,
    38],⟨areaIndex (1,5,6),true,(161507/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[325,
    36,
    324,
    15,
    329],⟨areaIndex (6,8,9),true,(7197/62500)⟩⟩,
    .regular ⟨.polynomial 13,[23,
    285,
    22,
    36,
    13],⟨areaIndex (7,8,9),true,(136247/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[62,
    298,
    318,
    20,
    316],⟨areaIndex (3,4,7),true,(137227/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[61,
    299,
    319,
    20,
    317],⟨areaIndex (3,5,7),true,(36033/250000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (3,5,7),true,(36033/250000)⟩,
    ⟨areaIndex (3,4,7),true,(137227/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(136247/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(7197/62500)⟩,
    ⟨areaIndex (1,5,6),true,(161507/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(75531/500000)⟩,
    ⟨areaIndex (4,5,7),true,(97649/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(118387/1000000)⟩] ++ state34
theorem checked35 : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step := [.support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [57,
    318] ⟨areaIndex (2,6,8),true,(13659/125000)⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [32,
    340] ⟨areaIndex (1,2,3),true,(111309/1000000)⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [28,
    45] ⟨areaIndex (1,7,8),true,(173973/1000000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [23,
    308] ⟨areaIndex (3,4,6),true,(155961/1000000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [28,
    309] ⟨areaIndex (2,3,4),true,(38481/250000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    307] ⟨areaIndex (3,5,6),true,(77417/500000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    308] ⟨areaIndex (2,3,5),true,(161733/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[377,
    319,
    53,
    376,
    43,
    60,
    17],⟨areaIndex (3,6,9),true,(138007/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (3,6,9),true,(138007/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(161733/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(77417/500000)⟩,
    ⟨areaIndex (2,3,4),true,(38481/250000)⟩,
    ⟨areaIndex (3,4,6),true,(155961/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(173973/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(111309/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(13659/125000)⟩] ++ state35
theorem checked36 : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[378,
    320,
    54,
    377,
    41,
    318,
    26],⟨areaIndex (6,7,8),true,(164797/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[373,
    1,
    364,
    376,
    383,
    7,
    40],⟨areaIndex (1,2,6),true,(128379/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[374,
    2,
    365,
    377,
    381,
    22,
    36],⟨areaIndex (1,6,7),true,(67667/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[372,
    67,
    368,
    58,
    48,
    33,
    311],⟨areaIndex (3,6,8),true,(31389/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[362,
    324,
    16,
    2,
    39,
    26,
    18],⟨areaIndex (4,6,7),true,(144133/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[363,
    325,
    17,
    3,
    39,
    65,
    52],⟨areaIndex (6,7,9),true,(145443/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[358,
    8,
    18,
    357,
    22,
    318,
    312],⟨areaIndex (4,6,9),true,(109493/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[350,
    308,
    40,
    23,
    364,
    29,
    325],⟨areaIndex (2,7,9),true,(49627/500000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (2,7,9),true,(49627/500000)⟩,
    ⟨areaIndex (4,6,9),true,(109493/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(145443/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(144133/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(31389/200000)⟩,
    ⟨areaIndex (1,6,7),true,(67667/500000)⟩,
    ⟨areaIndex (1,2,6),true,(128379/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(164797/1000000)⟩] ++ state36
theorem checked37 : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[347,
    35,
    345,
    20,
    14,
    9,
    335],⟨areaIndex (2,3,6),true,(13253/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[348,
    305,
    42,
    61,
    15,
    10,
    336],⟨areaIndex (2,3,9),true,(115463/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[349,
    306,
    43,
    62,
    47,
    320],⟨areaIndex (3,5,9),false,(78637/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[350,
    307,
    44,
    63,
    31,
    19,
    319],⟨areaIndex (3,7,9),true,(109593/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[345,
    6,
    348,
    9,
    358,
    26,
    318],⟨areaIndex (4,5,6),true,(9357/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[64,
    24,
    349,
    350,
    394,
    56,
    36],⟨areaIndex (0,4,6),true,(72951/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[65,
    25,
    350,
    351,
    394,
    56,
    67],⟨areaIndex (0,5,6),true,(161807/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[328,
    316,
    30,
    327,
    61,
    386,
    57],⟨areaIndex (0,5,9),true,(20229/100000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (0,5,9),true,(20229/100000)⟩,
    ⟨areaIndex (0,5,6),true,(161807/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(72951/500000)⟩,
    ⟨areaIndex (4,5,6),true,(9357/100000)⟩,
    ⟨areaIndex (3,7,9),true,(109593/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(78637/250000)⟩,
    ⟨areaIndex (2,3,9),true,(115463/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(13253/125000)⟩] ++ state37
theorem checked38 : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[329,
    317,
    31,
    328,
    53,
    362,
    356],⟨areaIndex (1,5,9),true,(5133/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[330,
    318,
    32,
    329,
    34,
    360],⟨areaIndex (1,8,9),false,(546717/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[331,
    319,
    33,
    330,
    19,
    342,
    49],⟨areaIndex (2,5,9),true,(1247/8000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[332,
    320,
    34,
    331,
    10,
    342,
    26],⟨areaIndex (2,6,9),true,(98233/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[333,
    321,
    35,
    332,
    22,
    7,
    47],⟨areaIndex (5,6,9),true,(76071/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[334,
    322,
    36,
    333,
    29,
    35,
    47],⟨areaIndex (5,7,9),true,(78779/500000)⟩⟩,
    .regular ⟨.polynomial 22,[7,
    397,
    24],⟨areaIndex (0,3,5),true,(409641/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[398,
    387,
    19],⟨areaIndex (0,3,8),true,(68589/200000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,3,8),true,(68589/200000)⟩,
    ⟨areaIndex (0,3,5),true,(409641/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(78779/500000)⟩,
    ⟨areaIndex (5,6,9),true,(76071/500000)⟩,
    ⟨areaIndex (2,6,9),true,(98233/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(1247/8000)⟩,
    ⟨areaIndex (1,8,9),false,(546717/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(5133/20000)⟩] ++ state38
theorem checked39 : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step := [.regular ⟨.polynomial 24,[399,
    387,
    24],⟨areaIndex (0,3,9),true,(324007/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[386,
    48,
    326],⟨areaIndex (0,4,8),true,(341547/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[387,
    10,
    322],⟨areaIndex (0,5,8),true,(38829/100000)⟩⟩,
    .regular ⟨.polynomial 26,[392,
    391,
    26],⟨areaIndex (0,7,8),true,(350797/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[41,
    26,
    351],⟨areaIndex (1,2,4),true,(372441/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[27,
    365,
    9],⟨areaIndex (1,2,9),true,(79903/250000)⟩⟩,
    .regular ⟨.polynomial 29,[43,
    381,
    34],⟨areaIndex (1,3,4),true,(400023/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[43,
    382,
    33],⟨areaIndex (1,3,5),true,(409341/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (1,3,5),true,(409341/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(400023/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(79903/250000)⟩,
    ⟨areaIndex (1,2,4),true,(372441/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(350797/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(38829/100000)⟩,
    ⟨areaIndex (0,4,8),true,(341547/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(324007/1000000)⟩] ++ state39
theorem checked40 : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step := [.regular ⟨.polynomial 31,[383,
    368,
    32],⟨areaIndex (1,3,9),true,(324007/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[46,
    30,
    28],⟨areaIndex (1,4,7),true,(430529/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[31,
    370,
    28],⟨areaIndex (1,7,9),true,(373777/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[372,
    371,
    46],⟨areaIndex (1,8,9),true,(9411/31250)⟩⟩,
    .regular ⟨.polynomial 35,[55,
    357,
    337],⟨areaIndex (2,4,8),true,(78387/250000)⟩⟩,
    .regular ⟨.polynomial 36,[56,
    18,
    333],⟨areaIndex (2,5,8),true,(376423/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[53,
    350,
    339],⟨areaIndex (3,4,8),true,(304387/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[54,
    57,
    335],⟨areaIndex (3,5,8),true,(319697/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (3,5,8),true,(319697/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(304387/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(376423/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(78387/250000)⟩,
    ⟨areaIndex (1,8,9),true,(9411/31250)⟩,
    ⟨areaIndex (1,7,9),true,(373777/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(430529/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(324007/1000000)⟩] ++ state40
theorem checked41 : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step := [.regular ⟨.polynomial 39,[341,
    33,
    51],⟨areaIndex (4,6,8),true,(63529/200000)⟩⟩,
    .regular ⟨.polynomial 40,[337,
    20,
    52],⟨areaIndex (5,6,8),true,(180147/500000)⟩⟩,
    .regular ⟨.polynomial 41,[338,
    20,
    52],⟨areaIndex (5,7,8),true,(77361/200000)⟩⟩,
    .regular ⟨.polynomial 0,[386,
    344,
    7],⟨areaIndex (1,4,9),false,(62307/125000)⟩⟩,
    .regular ⟨.polynomial 1,[383,
    340,
    8],⟨areaIndex (1,5,9),false,(602941/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[20,
    351,
    29,
    357,
    34],⟨areaIndex (0,4,9),true,(77803/500000)⟩⟩,
    .regular ⟨.polynomial 2,[403,
    55,
    12,
    374,
    396],⟨areaIndex (2,4,7),true,(4463/40000)⟩⟩,
    .regular ⟨.polynomial 3,[53,
    391,
    18,
    64,
    401],⟨areaIndex (1,2,8),true,(149429/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (1,2,8),true,(149429/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(4463/40000)⟩,
    ⟨areaIndex (0,4,9),true,(77803/500000)⟩,
    ⟨areaIndex (1,5,9),false,(602941/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(62307/125000)⟩,
    ⟨areaIndex (5,7,8),true,(77361/200000)⟩,
    ⟨areaIndex (5,6,8),true,(180147/500000)⟩,
    ⟨areaIndex (4,6,8),true,(63529/200000)⟩] ++ state41
theorem checked42 : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step := [.regular ⟨.polynomial 4,[405,
    36,
    13,
    376,
    364],⟨areaIndex (1,3,7),true,(105389/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    345,
    13,
    11,
    388],⟨areaIndex (2,8,9),true,(31907/250000)⟩⟩,
    .regular ⟨.polynomial 6,[17,
    356,
    33,
    362,
    6],⟨areaIndex (3,5,9),true,(6771/62500)⟩⟩,
    .regular ⟨.polynomial 7,[395,
    359,
    56,
    12,
    354],⟨areaIndex (1,3,8),true,(37777/250000)⟩⟩,
    .regular ⟨.polynomial 8,[21,
    353,
    396,
    364,
    365],⟨areaIndex (1,4,9),true,(195227/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    354,
    17,
    14,
    396],⟨areaIndex (3,8,9),true,(118439/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[400,
    356,
    20,
    360,
    10],⟨areaIndex (4,5,7),true,(48839/500000)⟩⟩,
    .regular ⟨.polynomial 11,[399,
    391,
    2,
    392,
    37],⟨areaIndex (1,4,6),true,(151067/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (1,4,6),true,(151067/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(48839/500000)⟩,
    ⟨areaIndex (3,8,9),true,(118439/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(195227/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(37777/250000)⟩,
    ⟨areaIndex (3,5,9),true,(6771/62500)⟩,
    ⟨areaIndex (2,8,9),true,(31907/250000)⟩,
    ⟨areaIndex (1,3,7),true,(105389/1000000)⟩] ++ state42
theorem checked43 : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step := [.regular ⟨.polynomial 43,[396,
    392,
    39,
    393,
    38],⟨areaIndex (1,5,6),true,(32303/200000)⟩⟩,
    .regular ⟨.polynomial 12,[394,
    36,
    393,
    15,
    398],⟨areaIndex (6,8,9),true,(57593/500000)⟩⟩,
    .regular ⟨.polynomial 13,[23,
    354,
    22,
    36,
    13],⟨areaIndex (7,8,9),true,(34087/250000)⟩⟩,
    .regular ⟨.polynomial 14,[62,
    367,
    387,
    20,
    385],⟨areaIndex (3,4,7),true,(137277/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[61,
    368,
    388,
    20,
    386],⟨areaIndex (3,5,7),true,(72101/500000)⟩⟩,
    .support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [57,
    387] ⟨areaIndex (2,6,8),true,(109311/1000000)⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [32,
    409] ⟨areaIndex (1,2,3),true,(27829/250000)⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [28,
    45] ⟨areaIndex (1,7,8),true,(174021/1000000)⟩]
def state44 : List Endpoint := [⟨areaIndex (1,7,8),true,(174021/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(27829/250000)⟩,
    ⟨areaIndex (2,6,8),true,(109311/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(72101/500000)⟩,
    ⟨areaIndex (3,4,7),true,(137277/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(34087/250000)⟩,
    ⟨areaIndex (6,8,9),true,(57593/500000)⟩,
    ⟨areaIndex (1,5,6),true,(32303/200000)⟩] ++ state43
theorem checked44 : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step := [.support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [23,
    377] ⟨areaIndex (3,4,6),true,(77997/500000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [28,
    378] ⟨areaIndex (2,3,4),true,(76991/500000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    376] ⟨areaIndex (3,5,6),true,(154879/1000000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    377] ⟨areaIndex (2,3,5),true,(40453/250000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[446,
    388,
    53,
    445,
    43,
    58,
    17],⟨areaIndex (3,6,9),true,(3451/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[447,
    389,
    54,
    446,
    41,
    387,
    26],⟨areaIndex (6,7,8),true,(4121/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[442,
    1,
    433,
    445,
    452,
    7,
    40],⟨areaIndex (1,2,6),true,(128383/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[443,
    2,
    434,
    446,
    450,
    22,
    36],⟨areaIndex (1,6,7),true,(16919/125000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (1,6,7),true,(16919/125000)⟩,
    ⟨areaIndex (1,2,6),true,(128383/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(4121/25000)⟩,
    ⟨areaIndex (3,6,9),true,(3451/25000)⟩,
    ⟨areaIndex (2,3,5),true,(40453/250000)⟩,
    ⟨areaIndex (3,5,6),true,(154879/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(76991/500000)⟩,
    ⟨areaIndex (3,4,6),true,(77997/500000)⟩] ++ state44
theorem checked45 : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step := [.regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[441,
    67,
    437,
    58,
    48,
    33,
    380],⟨areaIndex (3,6,8),true,(7849/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[431,
    393,
    16,
    2,
    39,
    26,
    18],⟨areaIndex (4,6,7),true,(144171/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[432,
    394,
    17,
    3,
    39,
    66,
    52],⟨areaIndex (6,7,9),true,(14549/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[427,
    8,
    18,
    426,
    22,
    387,
    381],⟨areaIndex (4,6,9),true,(109499/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[419,
    377,
    40,
    23,
    433,
    29,
    394],⟨areaIndex (2,7,9),true,(49633/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[416,
    35,
    414,
    20,
    14,
    9,
    404],⟨areaIndex (2,3,6),true,(26509/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[417,
    374,
    42,
    61,
    15,
    10,
    405],⟨areaIndex (2,3,9),true,(115491/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[418,
    375,
    43,
    62,
    47,
    389],⟨areaIndex (3,5,9),false,(78627/250000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (3,5,9),false,(78627/250000)⟩,
    ⟨areaIndex (2,3,9),true,(115491/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(26509/250000)⟩,
    ⟨areaIndex (2,7,9),true,(49633/500000)⟩,
    ⟨areaIndex (4,6,9),true,(109499/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(14549/100000)⟩,
    ⟨areaIndex (4,6,7),true,(144171/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(7849/50000)⟩] ++ state45
theorem checked46 : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[419,
    376,
    44,
    63,
    31,
    19,
    388],⟨areaIndex (3,7,9),true,(5481/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[414,
    6,
    417,
    9,
    427,
    26,
    387],⟨areaIndex (4,5,6),true,(93573/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[64,
    24,
    418,
    419,
    463,
    56,
    36],⟨areaIndex (0,4,6),true,(145929/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[65,
    25,
    419,
    420,
    463,
    56,
    67],⟨areaIndex (0,5,6),true,(161821/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[397,
    385,
    30,
    396,
    61,
    455,
    57],⟨areaIndex (0,5,9),true,(202313/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[398,
    386,
    31,
    397,
    53,
    431,
    425],⟨areaIndex (1,5,9),true,(51333/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[399,
    387,
    32,
    398,
    34,
    429],⟨areaIndex (1,8,9),false,(546709/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[400,
    388,
    33,
    399,
    19,
    411,
    49],⟨areaIndex (2,5,9),true,(77961/500000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (2,5,9),true,(77961/500000)⟩,
    ⟨areaIndex (1,8,9),false,(546709/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(51333/200000)⟩,
    ⟨areaIndex (0,5,9),true,(202313/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(161821/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(145929/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(93573/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(5481/50000)⟩] ++ state46
theorem checked47 : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[401,
    389,
    34,
    400,
    10,
    411,
    26],⟨areaIndex (2,6,9),true,(49121/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[402,
    390,
    35,
    401,
    22,
    7,
    47],⟨areaIndex (5,6,9),true,(15217/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[403,
    391,
    36,
    402,
    29,
    35,
    47],⟨areaIndex (5,7,9),true,(157637/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[7,
    466,
    24],⟨areaIndex (0,3,5),true,(4097/10000)⟩⟩,
    .regular ⟨.polynomial 23,[467,
    456,
    19],⟨areaIndex (0,3,8),true,(17149/50000)⟩⟩,
    .regular ⟨.polynomial 24,[468,
    456,
    24],⟨areaIndex (0,3,9),true,(8101/25000)⟩⟩,
    .regular ⟨.polynomial 45,[455,
    48,
    395],⟨areaIndex (0,4,8),true,(170803/500000)⟩⟩,
    .regular ⟨.polynomial 25,[456,
    10,
    391],⟨areaIndex (0,5,8),true,(388313/1000000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (0,5,8),true,(388313/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(170803/500000)⟩,
    ⟨areaIndex (0,3,9),true,(8101/25000)⟩,
    ⟨areaIndex (0,3,8),true,(17149/50000)⟩,
    ⟨areaIndex (0,3,5),true,(4097/10000)⟩,
    ⟨areaIndex (5,7,9),true,(157637/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(15217/100000)⟩,
    ⟨areaIndex (2,6,9),true,(49121/500000)⟩] ++ state47
theorem checked48 : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step := [.regular ⟨.polynomial 26,[461,
    460,
    26],⟨areaIndex (0,7,8),true,(8771/25000)⟩⟩,
    .regular ⟨.polynomial 27,[41,
    26,
    420],⟨areaIndex (1,2,4),true,(7449/20000)⟩⟩,
    .regular ⟨.polynomial 28,[27,
    434,
    9],⟨areaIndex (1,2,9),true,(2557/8000)⟩⟩,
    .regular ⟨.polynomial 29,[43,
    450,
    34],⟨areaIndex (1,3,4),true,(400061/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[43,
    451,
    33],⟨areaIndex (1,3,5),true,(204697/500000)⟩⟩,
    .regular ⟨.polynomial 31,[452,
    437,
    32],⟨areaIndex (1,3,9),true,(8101/25000)⟩⟩,
    .regular ⟨.polynomial 32,[46,
    30,
    28],⟨areaIndex (1,4,7),true,(43059/100000)⟩⟩,
    .regular ⟨.polynomial 33,[31,
    439,
    28],⟨areaIndex (1,7,9),true,(186921/500000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (1,7,9),true,(186921/500000)⟩,
    ⟨areaIndex (1,4,7),true,(43059/100000)⟩,
    ⟨areaIndex (1,3,9),true,(8101/25000)⟩,
    ⟨areaIndex (1,3,5),true,(204697/500000)⟩,
    ⟨areaIndex (1,3,4),true,(400061/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(2557/8000)⟩,
    ⟨areaIndex (1,2,4),true,(7449/20000)⟩,
    ⟨areaIndex (0,7,8),true,(8771/25000)⟩] ++ state48
theorem checked49 : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step := [.regular ⟨.polynomial 34,[441,
    440,
    46],⟨areaIndex (1,8,9),true,(150593/500000)⟩⟩,
    .regular ⟨.polynomial 35,[55,
    426,
    406],⟨areaIndex (2,4,8),true,(78407/250000)⟩⟩,
    .regular ⟨.polynomial 36,[56,
    18,
    402],⟨areaIndex (2,5,8),true,(7531/20000)⟩⟩,
    .regular ⟨.polynomial 37,[53,
    419,
    408],⟨areaIndex (3,4,8),true,(304439/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[54,
    57,
    404],⟨areaIndex (3,5,8),true,(12791/40000)⟩⟩,
    .regular ⟨.polynomial 39,[410,
    33,
    51],⟨areaIndex (4,6,8),true,(63537/200000)⟩⟩,
    .regular ⟨.polynomial 40,[406,
    20,
    52],⟨areaIndex (5,6,8),true,(90089/250000)⟩⟩,
    .regular ⟨.polynomial 41,[407,
    20,
    52],⟨areaIndex (5,7,8),true,(77397/200000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (5,7,8),true,(77397/200000)⟩,
    ⟨areaIndex (5,6,8),true,(90089/250000)⟩,
    ⟨areaIndex (4,6,8),true,(63537/200000)⟩,
    ⟨areaIndex (3,5,8),true,(12791/40000)⟩,
    ⟨areaIndex (3,4,8),true,(304439/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(7531/20000)⟩,
    ⟨areaIndex (2,4,8),true,(78407/250000)⟩,
    ⟨areaIndex (1,8,9),true,(150593/500000)⟩] ++ state49
theorem checked50 : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step := [.regular ⟨.polynomial 0,[455,
    413,
    7],⟨areaIndex (1,4,9),false,(249211/500000)⟩⟩,
    .regular ⟨.polynomial 1,[452,
    409,
    8],⟨areaIndex (1,5,9),false,(602907/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[20,
    420,
    29,
    426,
    34],⟨areaIndex (0,4,9),true,(77821/500000)⟩⟩,
    .regular ⟨.polynomial 2,[472,
    55,
    12,
    443,
    465],⟨areaIndex (2,4,7),true,(111597/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[53,
    460,
    18,
    64,
    470],⟨areaIndex (1,2,8),true,(29891/200000)⟩⟩,
    .regular ⟨.polynomial 4,[474,
    36,
    13,
    445,
    433],⟨areaIndex (1,3,7),true,(105409/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    414,
    13,
    11,
    457],⟨areaIndex (2,8,9),true,(63841/500000)⟩⟩,
    .regular ⟨.polynomial 6,[17,
    425,
    33,
    431,
    6],⟨areaIndex (3,5,9),true,(108353/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (3,5,9),true,(108353/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(63841/500000)⟩,
    ⟨areaIndex (1,3,7),true,(105409/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(29891/200000)⟩,
    ⟨areaIndex (2,4,7),true,(111597/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(77821/500000)⟩,
    ⟨areaIndex (1,5,9),false,(602907/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(249211/500000)⟩] ++ state50
theorem checked51 : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step := [.regular ⟨.polynomial 7,[464,
    428,
    56,
    12,
    423],⟨areaIndex (1,3,8),true,(75569/500000)⟩⟩,
    .regular ⟨.polynomial 8,[21,
    422,
    465,
    433,
    434],⟨areaIndex (1,4,9),true,(97617/500000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    423,
    17,
    14,
    465],⟨areaIndex (3,8,9),true,(118471/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[469,
    425,
    20,
    429,
    10],⟨areaIndex (4,5,7),true,(3053/31250)⟩⟩,
    .regular ⟨.polynomial 11,[468,
    460,
    2,
    461,
    37],⟨areaIndex (1,4,6),true,(15107/100000)⟩⟩,
    .regular ⟨.polynomial 43,[465,
    461,
    39,
    462,
    38],⟨areaIndex (1,5,6),true,(2019/12500)⟩⟩,
    .regular ⟨.polynomial 12,[463,
    36,
    462,
    15,
    467],⟨areaIndex (6,8,9),true,(57603/500000)⟩⟩,
    .regular ⟨.polynomial 13,[23,
    423,
    22,
    36,
    13],⟨areaIndex (7,8,9),true,(68207/500000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (7,8,9),true,(68207/500000)⟩,
    ⟨areaIndex (6,8,9),true,(57603/500000)⟩,
    ⟨areaIndex (1,5,6),true,(2019/12500)⟩,
    ⟨areaIndex (1,4,6),true,(15107/100000)⟩,
    ⟨areaIndex (4,5,7),true,(3053/31250)⟩,
    ⟨areaIndex (3,8,9),true,(118471/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(97617/500000)⟩,
    ⟨areaIndex (1,3,8),true,(75569/500000)⟩] ++ state51
theorem checked52 : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step := [.regular ⟨.polynomial 14,[62,
    436,
    456,
    20,
    454],⟨areaIndex (3,4,7),true,(13731/100000)⟩⟩,
    .regular ⟨.polynomial 15,[61,
    437,
    457,
    20,
    455],⟨areaIndex (3,5,7),true,(144249/1000000)⟩⟩,
    .support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [57,
    456] ⟨areaIndex (2,6,8),true,(21867/200000)⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [32,
    478] ⟨areaIndex (1,2,3),true,(2783/25000)⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [28,
    45] ⟨areaIndex (1,7,8),true,(87027/500000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [23,
    446] ⟨areaIndex (3,4,6),true,(156013/1000000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [28,
    447] ⟨areaIndex (2,3,4),true,(154021/1000000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    445] ⟨areaIndex (3,5,6),true,(30981/200000)⟩]
def state53 : List Endpoint := [⟨areaIndex (3,5,6),true,(30981/200000)⟩,
    ⟨areaIndex (2,3,4),true,(154021/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(156013/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(87027/500000)⟩,
    ⟨areaIndex (1,2,3),true,(2783/25000)⟩,
    ⟨areaIndex (2,6,8),true,(21867/200000)⟩,
    ⟨areaIndex (3,5,7),true,(144249/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(13731/100000)⟩] ++ state52
theorem checked53 : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step := [.support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    446] ⟨areaIndex (2,3,5),true,(161867/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[515,
    457,
    53,
    514,
    43,
    58,
    17],⟨areaIndex (3,6,9),true,(138061/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[516,
    458,
    54,
    515,
    41,
    456,
    26],⟨areaIndex (6,7,8),true,(164869/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[511,
    1,
    502,
    514,
    521,
    7,
    40],⟨areaIndex (1,2,6),true,(25677/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[512,
    2,
    503,
    515,
    519,
    22,
    36],⟨areaIndex (1,6,7),true,(33841/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[510,
    67,
    506,
    58,
    48,
    33,
    449],⟨areaIndex (3,6,8),true,(157003/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[500,
    462,
    16,
    2,
    39,
    26,
    18],⟨areaIndex (4,6,7),true,(36049/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[501,
    463,
    17,
    3,
    39,
    66,
    52],⟨areaIndex (6,7,9),true,(145521/1000000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (6,7,9),true,(145521/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(36049/250000)⟩,
    ⟨areaIndex (3,6,8),true,(157003/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(33841/250000)⟩,
    ⟨areaIndex (1,2,6),true,(25677/200000)⟩,
    ⟨areaIndex (6,7,8),true,(164869/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(138061/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(161867/1000000)⟩] ++ state53
theorem checked54 : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step := [.regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[496,
    8,
    18,
    495,
    22,
    456,
    450],⟨areaIndex (4,6,9),true,(109503/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[488,
    446,
    40,
    23,
    502,
    29,
    463],⟨areaIndex (2,7,9),true,(3971/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[485,
    35,
    483,
    20,
    14,
    9,
    473],⟨areaIndex (2,3,6),true,(26511/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[486,
    443,
    42,
    61,
    15,
    10,
    474],⟨areaIndex (2,3,9),true,(11551/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[487,
    444,
    43,
    62,
    47,
    458],⟨areaIndex (3,5,9),false,(314483/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[488,
    445,
    44,
    63,
    31,
    19,
    457],⟨areaIndex (3,7,9),true,(109637/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[483,
    6,
    486,
    9,
    496,
    26,
    456],⟨areaIndex (4,5,6),true,(3743/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[64,
    24,
    487,
    488,
    532,
    56,
    36],⟨areaIndex (0,4,6),true,(72973/500000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (0,4,6),true,(72973/500000)⟩,
    ⟨areaIndex (4,5,6),true,(3743/40000)⟩,
    ⟨areaIndex (3,7,9),true,(109637/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(314483/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(11551/100000)⟩,
    ⟨areaIndex (2,3,6),true,(26511/250000)⟩,
    ⟨areaIndex (2,7,9),true,(3971/40000)⟩,
    ⟨areaIndex (4,6,9),true,(109503/1000000)⟩] ++ state54
theorem checked55 : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step := [.regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[65,
    25,
    488,
    489,
    532,
    56,
    67],⟨areaIndex (0,5,6),true,(16183/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[466,
    454,
    30,
    465,
    61,
    524,
    57],⟨areaIndex (0,5,9),true,(25291/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[467,
    455,
    31,
    466,
    53,
    500,
    494],⟨areaIndex (1,5,9),true,(10267/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[468,
    456,
    32,
    467,
    34,
    498],⟨areaIndex (1,8,9),false,(34169/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[469,
    457,
    33,
    468,
    19,
    480,
    49],⟨areaIndex (2,5,9),true,(77977/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[470,
    458,
    34,
    469,
    10,
    480,
    26],⟨areaIndex (2,6,9),true,(12281/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[471,
    459,
    35,
    470,
    22,
    7,
    47],⟨areaIndex (5,6,9),true,(152187/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[472,
    460,
    36,
    471,
    29,
    35,
    47],⟨areaIndex (5,7,9),true,(157689/1000000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (5,7,9),true,(157689/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(152187/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(12281/125000)⟩,
    ⟨areaIndex (2,5,9),true,(77977/500000)⟩,
    ⟨areaIndex (1,8,9),false,(34169/62500)⟩,
    ⟨areaIndex (1,5,9),true,(10267/40000)⟩,
    ⟨areaIndex (0,5,9),true,(25291/125000)⟩,
    ⟨areaIndex (0,5,6),true,(16183/100000)⟩] ++ state55
theorem checked56 : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step := [.regular ⟨.polynomial 22,[7,
    535,
    24],⟨areaIndex (0,3,5),true,(81947/200000)⟩⟩,
    .regular ⟨.polynomial 23,[536,
    525,
    19],⟨areaIndex (0,3,8),true,(343003/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[537,
    525,
    24],⟨areaIndex (0,3,9),true,(324061/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[524,
    48,
    464],⟨areaIndex (0,4,8),true,(170821/500000)⟩⟩,
    .regular ⟨.polynomial 25,[525,
    10,
    460],⟨areaIndex (0,5,8),true,(48541/125000)⟩⟩,
    .regular ⟨.polynomial 26,[530,
    529,
    26],⟨areaIndex (0,7,8),true,(350869/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[41,
    26,
    489],⟨areaIndex (1,2,4),true,(74491/200000)⟩⟩,
    .regular ⟨.polynomial 28,[27,
    503,
    9],⟨areaIndex (1,2,9),true,(319633/1000000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (1,2,9),true,(319633/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(74491/200000)⟩,
    ⟨areaIndex (0,7,8),true,(350869/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(48541/125000)⟩,
    ⟨areaIndex (0,4,8),true,(170821/500000)⟩,
    ⟨areaIndex (0,3,9),true,(324061/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(343003/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(81947/200000)⟩] ++ state56
theorem checked57 : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step := [.regular ⟨.polynomial 29,[43,
    519,
    34],⟨areaIndex (1,3,4),true,(400083/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[43,
    520,
    33],⟨areaIndex (1,3,5),true,(16377/40000)⟩⟩,
    .regular ⟨.polynomial 31,[521,
    506,
    32],⟨areaIndex (1,3,9),true,(324061/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[46,
    30,
    28],⟨areaIndex (1,4,7),true,(43063/100000)⟩⟩,
    .regular ⟨.polynomial 33,[31,
    508,
    28],⟨areaIndex (1,7,9),true,(74777/200000)⟩⟩,
    .regular ⟨.polynomial 34,[510,
    509,
    46],⟨areaIndex (1,8,9),true,(150603/500000)⟩⟩,
    .regular ⟨.polynomial 35,[55,
    495,
    475],⟨areaIndex (2,4,8),true,(156841/500000)⟩⟩,
    .regular ⟨.polynomial 36,[56,
    18,
    471],⟨areaIndex (2,5,8),true,(94159/250000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (2,5,8),true,(94159/250000)⟩,
    ⟨areaIndex (2,4,8),true,(156841/500000)⟩,
    ⟨areaIndex (1,8,9),true,(150603/500000)⟩,
    ⟨areaIndex (1,7,9),true,(74777/200000)⟩,
    ⟨areaIndex (1,4,7),true,(43063/100000)⟩,
    ⟨areaIndex (1,3,9),true,(324061/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(16377/40000)⟩,
    ⟨areaIndex (1,3,4),true,(400083/1000000)⟩] ++ state57
theorem checked58 : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step := [.regular ⟨.polynomial 37,[53,
    488,
    477],⟨areaIndex (3,4,8),true,(304471/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[54,
    57,
    473],⟨areaIndex (3,5,8),true,(19989/62500)⟩⟩,
    .regular ⟨.polynomial 39,[479,
    33,
    51],⟨areaIndex (4,6,8),true,(317709/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[475,
    20,
    52],⟨areaIndex (5,6,8),true,(360393/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[476,
    20,
    52],⟨areaIndex (5,7,8),true,(387103/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[524,
    482,
    7],⟨areaIndex (1,4,9),false,(249201/500000)⟩⟩,
    .regular ⟨.polynomial 1,[521,
    478,
    8],⟨areaIndex (1,5,9),false,(602887/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[20,
    489,
    29,
    495,
    34],⟨areaIndex (0,4,9),true,(31133/200000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (0,4,9),true,(31133/200000)⟩,
    ⟨areaIndex (1,5,9),false,(602887/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(249201/500000)⟩,
    ⟨areaIndex (5,7,8),true,(387103/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(360393/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(317709/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(19989/62500)⟩,
    ⟨areaIndex (3,4,8),true,(304471/1000000)⟩] ++ state58
theorem checked59 : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step := [.regular ⟨.polynomial 2,[541,
    55,
    12,
    512,
    534],⟨areaIndex (2,4,7),true,(27903/250000)⟩⟩,
    .regular ⟨.polynomial 3,[53,
    529,
    18,
    64,
    539],⟨areaIndex (1,2,8),true,(4671/31250)⟩⟩,
    .regular ⟨.polynomial 4,[543,
    36,
    13,
    514,
    502],⟨areaIndex (1,3,7),true,(52711/500000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    483,
    13,
    11,
    526],⟨areaIndex (2,8,9),true,(127717/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[17,
    494,
    33,
    500,
    6],⟨areaIndex (3,5,9),true,(108363/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[533,
    497,
    56,
    12,
    492],⟨areaIndex (1,3,8),true,(75579/500000)⟩⟩,
    .regular ⟨.polynomial 8,[21,
    491,
    534,
    502,
    503],⟨areaIndex (1,4,9),true,(97619/500000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    492,
    17,
    14,
    534],⟨areaIndex (3,8,9),true,(118491/1000000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (3,8,9),true,(118491/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(97619/500000)⟩,
    ⟨areaIndex (1,3,8),true,(75579/500000)⟩,
    ⟨areaIndex (3,5,9),true,(108363/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(127717/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(52711/500000)⟩,
    ⟨areaIndex (1,2,8),true,(4671/31250)⟩,
    ⟨areaIndex (2,4,7),true,(27903/250000)⟩] ++ state59
theorem checked60 : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step := [.regular ⟨.polynomial 10,[538,
    494,
    20,
    498,
    10],⟨areaIndex (4,5,7),true,(97707/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[537,
    529,
    2,
    530,
    37],⟨areaIndex (1,4,6),true,(4721/31250)⟩⟩,
    .regular ⟨.polynomial 43,[534,
    530,
    39,
    531,
    38],⟨areaIndex (1,5,6),true,(40381/250000)⟩⟩,
    .regular ⟨.polynomial 12,[532,
    36,
    531,
    15,
    536],⟨areaIndex (6,8,9),true,(57609/500000)⟩⟩,
    .regular ⟨.polynomial 13,[23,
    492,
    22,
    36,
    13],⟨areaIndex (7,8,9),true,(136457/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[62,
    505,
    525,
    20,
    523],⟨areaIndex (3,4,7),true,(137331/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[61,
    506,
    526,
    20,
    524],⟨areaIndex (3,5,7),true,(3607/25000)⟩⟩,
    .support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [57,
    525] ⟨areaIndex (2,6,8),true,(109351/1000000)⟩]
def state61 : List Endpoint := [⟨areaIndex (2,6,8),true,(109351/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(3607/25000)⟩,
    ⟨areaIndex (3,4,7),true,(137331/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(136457/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(57609/500000)⟩,
    ⟨areaIndex (1,5,6),true,(40381/250000)⟩,
    ⟨areaIndex (1,4,6),true,(4721/31250)⟩,
    ⟨areaIndex (4,5,7),true,(97707/1000000)⟩] ++ state60
theorem checked61 : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step := [.support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [32,
    547] ⟨areaIndex (1,2,3),true,(111323/1000000)⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [28,
    45] ⟨areaIndex (1,7,8),true,(43519/250000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [23,
    515] ⟨areaIndex (3,4,6),true,(6241/40000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [28,
    516] ⟨areaIndex (2,3,4),true,(2407/15625)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    514] ⟨areaIndex (3,5,6),true,(154921/1000000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    515] ⟨areaIndex (2,3,5),true,(10119/62500)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[584,
    526,
    53,
    583,
    43,
    58,
    17],⟨areaIndex (3,6,9),true,(5523/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[585,
    527,
    54,
    584,
    41,
    525,
    26],⟨areaIndex (6,7,8),true,(164889/1000000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (6,7,8),true,(164889/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(5523/40000)⟩,
    ⟨areaIndex (2,3,5),true,(10119/62500)⟩,
    ⟨areaIndex (3,5,6),true,(154921/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(2407/15625)⟩,
    ⟨areaIndex (3,4,6),true,(6241/40000)⟩,
    ⟨areaIndex (1,7,8),true,(43519/250000)⟩,
    ⟨areaIndex (1,2,3),true,(111323/1000000)⟩] ++ state61
theorem checked62 : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[580,
    1,
    571,
    583,
    590,
    7,
    40],⟨areaIndex (1,2,6),true,(128387/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[581,
    2,
    572,
    584,
    588,
    22,
    36],⟨areaIndex (1,6,7),true,(33843/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[579,
    67,
    575,
    58,
    48,
    33,
    518],⟨areaIndex (3,6,8),true,(157017/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[569,
    531,
    16,
    2,
    39,
    26,
    18],⟨areaIndex (4,6,7),true,(36053/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[570,
    532,
    17,
    3,
    39,
    66,
    52],⟨areaIndex (6,7,9),true,(72771/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[565,
    8,
    18,
    564,
    22,
    525,
    519],⟨areaIndex (4,6,9),true,(54753/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[557,
    515,
    40,
    23,
    571,
    29,
    532],⟨areaIndex (2,7,9),true,(1241/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[554,
    35,
    552,
    20,
    14,
    9,
    542],⟨areaIndex (2,3,6),true,(106049/1000000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (2,3,6),true,(106049/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(1241/12500)⟩,
    ⟨areaIndex (4,6,9),true,(54753/500000)⟩,
    ⟨areaIndex (6,7,9),true,(72771/500000)⟩,
    ⟨areaIndex (4,6,7),true,(36053/250000)⟩,
    ⟨areaIndex (3,6,8),true,(157017/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(33843/250000)⟩,
    ⟨areaIndex (1,2,6),true,(128387/1000000)⟩] ++ state62
theorem checked63 : replayFast facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[555,
    512,
    42,
    61,
    15,
    10,
    543],⟨areaIndex (2,3,9),true,(115523/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[556,
    513,
    43,
    62,
    47,
    527],⟨areaIndex (3,5,9),false,(78617/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[557,
    514,
    44,
    63,
    31,
    19,
    526],⟨areaIndex (3,7,9),true,(109649/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[552,
    6,
    555,
    9,
    565,
    26,
    525],⟨areaIndex (4,5,6),true,(93577/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[64,
    24,
    556,
    557,
    601,
    56,
    36],⟨areaIndex (0,4,6),true,(36489/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[65,
    25,
    557,
    558,
    601,
    56,
    67],⟨areaIndex (0,5,6),true,(40459/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[535,
    523,
    30,
    534,
    61,
    593,
    57],⟨areaIndex (0,5,9),true,(202337/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[536,
    524,
    31,
    535,
    53,
    569,
    563],⟨areaIndex (1,5,9),true,(6417/25000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (1,5,9),true,(6417/25000)⟩,
    ⟨areaIndex (0,5,9),true,(202337/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(40459/250000)⟩,
    ⟨areaIndex (0,4,6),true,(36489/250000)⟩,
    ⟨areaIndex (4,5,6),true,(93577/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(109649/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(78617/250000)⟩,
    ⟨areaIndex (2,3,9),true,(115523/1000000)⟩] ++ state63
theorem checked64 : replayFast facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[537,
    525,
    32,
    536,
    34,
    567],⟨areaIndex (1,8,9),false,(5467/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[538,
    526,
    33,
    537,
    19,
    549,
    49],⟨areaIndex (2,5,9),true,(19497/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[539,
    527,
    34,
    538,
    10,
    549,
    26],⟨areaIndex (2,6,9),true,(98251/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[540,
    528,
    35,
    539,
    22,
    7,
    47],⟨areaIndex (5,6,9),true,(76099/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[541,
    529,
    36,
    540,
    29,
    35,
    47],⟨areaIndex (5,7,9),true,(157723/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[7,
    604,
    24],⟨areaIndex (0,3,5),true,(409757/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[605,
    594,
    19],⟨areaIndex (0,3,8),true,(343017/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[606,
    594,
    24],⟨areaIndex (0,3,9),true,(12963/40000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (0,3,9),true,(12963/40000)⟩,
    ⟨areaIndex (0,3,8),true,(343017/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(409757/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(157723/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(76099/500000)⟩,
    ⟨areaIndex (2,6,9),true,(98251/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(19497/125000)⟩,
    ⟨areaIndex (1,8,9),false,(5467/10000)⟩] ++ state64
theorem checked65 : replayFast facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step := [.regular ⟨.polynomial 45,[593,
    48,
    533],⟨areaIndex (0,4,8),true,(68333/200000)⟩⟩,
    .regular ⟨.polynomial 25,[594,
    10,
    529],⟨areaIndex (0,5,8),true,(388337/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[599,
    598,
    26],⟨areaIndex (0,7,8),true,(350889/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[41,
    26,
    558],⟨areaIndex (1,2,4),true,(372459/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[27,
    572,
    9],⟨areaIndex (1,2,9),true,(159819/500000)⟩⟩,
    .regular ⟨.polynomial 29,[43,
    588,
    34],⟨areaIndex (1,3,4),true,(400097/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[43,
    589,
    33],⟨areaIndex (1,3,5),true,(81889/200000)⟩⟩,
    .regular ⟨.polynomial 31,[590,
    575,
    32],⟨areaIndex (1,3,9),true,(12963/40000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (1,3,9),true,(12963/40000)⟩,
    ⟨areaIndex (1,3,5),true,(81889/200000)⟩,
    ⟨areaIndex (1,3,4),true,(400097/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(159819/500000)⟩,
    ⟨areaIndex (1,2,4),true,(372459/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(350889/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(388337/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(68333/200000)⟩] ++ state65
theorem checked66 : replayFast facts clauses state65 steps66 = some state66 := by decide +kernel

def steps67 : List Step := [.regular ⟨.polynomial 32,[46,
    30,
    28],⟨areaIndex (1,4,7),true,(6729/15625)⟩⟩,
    .regular ⟨.polynomial 33,[31,
    577,
    28],⟨areaIndex (1,7,9),true,(186957/500000)⟩⟩,
    .regular ⟨.polynomial 34,[579,
    578,
    46],⟨areaIndex (1,8,9),true,(150609/500000)⟩⟩,
    .regular ⟨.polynomial 35,[55,
    564,
    544],⟨areaIndex (2,4,8),true,(313717/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[56,
    18,
    540],⟨areaIndex (2,5,8),true,(376693/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[53,
    557,
    546],⟨areaIndex (3,4,8),true,(304491/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[54,
    57,
    542],⟨areaIndex (3,5,8),true,(159927/500000)⟩⟩,
    .regular ⟨.polynomial 39,[548,
    33,
    51],⟨areaIndex (4,6,8),true,(79431/250000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (4,6,8),true,(79431/250000)⟩,
    ⟨areaIndex (3,5,8),true,(159927/500000)⟩,
    ⟨areaIndex (3,4,8),true,(304491/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(376693/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(313717/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(150609/500000)⟩,
    ⟨areaIndex (1,7,9),true,(186957/500000)⟩,
    ⟨areaIndex (1,4,7),true,(6729/15625)⟩] ++ state66
theorem checked67 : replayFast facts clauses state66 steps67 = some state67 := by decide +kernel

def steps68 : List Step := [.regular ⟨.polynomial 40,[544,
    20,
    52],⟨areaIndex (5,6,8),true,(11263/31250)⟩⟩,
    .regular ⟨.polynomial 41,[545,
    20,
    52],⟨areaIndex (5,7,8),true,(19359/50000)⟩⟩,
    .regular ⟨.polynomial 0,[593,
    551,
    7],⟨areaIndex (1,4,9),false,(49839/100000)⟩⟩,
    .regular ⟨.polynomial 1,[590,
    547,
    8],⟨areaIndex (1,5,9),false,(4823/8000)⟩⟩,
    .regular ⟨.polynomial 42,[20,
    558,
    29,
    564,
    34],⟨areaIndex (0,4,9),true,(155679/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[610,
    55,
    12,
    581,
    603],⟨areaIndex (2,4,7),true,(111621/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[53,
    598,
    18,
    64,
    608],⟨areaIndex (1,2,8),true,(149483/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[612,
    36,
    13,
    583,
    571],⟨areaIndex (1,3,7),true,(105431/1000000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (1,3,7),true,(105431/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(149483/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(111621/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(155679/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(4823/8000)⟩,
    ⟨areaIndex (1,4,9),false,(49839/100000)⟩,
    ⟨areaIndex (5,7,8),true,(19359/50000)⟩,
    ⟨areaIndex (5,6,8),true,(11263/31250)⟩] ++ state67
theorem checked68 : replayFast facts clauses state67 steps68 = some state68 := by decide +kernel

def steps69 : List Step := [.regular ⟨.polynomial 5,[1,
    552,
    13,
    11,
    595],⟨areaIndex (2,8,9),true,(6387/50000)⟩⟩,
    .regular ⟨.polynomial 6,[17,
    563,
    33,
    569,
    6],⟨areaIndex (3,5,9),true,(108369/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[602,
    566,
    56,
    12,
    561],⟨areaIndex (1,3,8),true,(151171/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[21,
    560,
    603,
    571,
    572],⟨areaIndex (1,4,9),true,(4881/25000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    561,
    17,
    14,
    603],⟨areaIndex (3,8,9),true,(118503/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[607,
    563,
    20,
    567,
    10],⟨areaIndex (4,5,7),true,(48857/500000)⟩⟩,
    .regular ⟨.polynomial 11,[606,
    598,
    2,
    599,
    37],⟨areaIndex (1,4,6),true,(75537/500000)⟩⟩,
    .regular ⟨.polynomial 43,[603,
    599,
    39,
    600,
    38],⟨areaIndex (1,5,6),true,(80763/500000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (1,5,6),true,(80763/500000)⟩,
    ⟨areaIndex (1,4,6),true,(75537/500000)⟩,
    ⟨areaIndex (4,5,7),true,(48857/500000)⟩,
    ⟨areaIndex (3,8,9),true,(118503/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(4881/25000)⟩,
    ⟨areaIndex (1,3,8),true,(151171/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(108369/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(6387/50000)⟩] ++ state68
theorem checked69 : replayFast facts clauses state68 steps69 = some state69 := by decide +kernel

def steps70 : List Step := [.regular ⟨.polynomial 12,[601,
    36,
    600,
    15,
    605],⟨areaIndex (6,8,9),true,(57613/500000)⟩⟩,
    .regular ⟨.polynomial 13,[23,
    561,
    22,
    36,
    13],⟨areaIndex (7,8,9),true,(34121/250000)⟩⟩,
    .regular ⟨.polynomial 14,[62,
    574,
    594,
    20,
    592],⟨areaIndex (3,4,7),true,(27469/200000)⟩⟩,
    .regular ⟨.polynomial 15,[61,
    575,
    595,
    20,
    593],⟨areaIndex (3,5,7),true,(1443/10000)⟩⟩,
    .support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [57,
    594] ⟨areaIndex (2,6,8),true,(109361/1000000)⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [32,
    616] ⟨areaIndex (1,2,3),true,(4453/40000)⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [28,
    45] ⟨areaIndex (1,7,8),true,(174091/1000000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [23,
    584] ⟨areaIndex (3,4,6),true,(156033/1000000)⟩]
def state70 : List Endpoint := [⟨areaIndex (3,4,6),true,(156033/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(174091/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(4453/40000)⟩,
    ⟨areaIndex (2,6,8),true,(109361/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(1443/10000)⟩,
    ⟨areaIndex (3,4,7),true,(27469/200000)⟩,
    ⟨areaIndex (7,8,9),true,(34121/250000)⟩,
    ⟨areaIndex (6,8,9),true,(57613/500000)⟩] ++ state69
theorem checked70 : replayFast facts clauses state69 steps70 = some state70 := by decide +kernel

def steps71 : List Step := [.support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [28,
    585] ⟨areaIndex (2,3,4),true,(30813/200000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    583] ⟨areaIndex (3,5,6),true,(154931/1000000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    584] ⟨areaIndex (2,3,5),true,(20241/125000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[653,
    595,
    53,
    652,
    43,
    58,
    17],⟨areaIndex (3,6,9),true,(34521/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[654,
    596,
    54,
    653,
    41,
    594,
    26],⟨areaIndex (6,7,8),true,(164901/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[649,
    1,
    640,
    652,
    659,
    7,
    40],⟨areaIndex (1,2,6),true,(32097/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[650,
    2,
    641,
    653,
    657,
    22,
    36],⟨areaIndex (1,6,7),true,(135377/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[648,
    67,
    644,
    58,
    48,
    33,
    587],⟨areaIndex (3,6,8),true,(78513/500000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (3,6,8),true,(78513/500000)⟩,
    ⟨areaIndex (1,6,7),true,(135377/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(32097/250000)⟩,
    ⟨areaIndex (6,7,8),true,(164901/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(34521/250000)⟩,
    ⟨areaIndex (2,3,5),true,(20241/125000)⟩,
    ⟨areaIndex (3,5,6),true,(154931/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(30813/200000)⟩] ++ state70
theorem checked71 : replayFast facts clauses state70 steps71 = some state71 := by decide +kernel

def steps72 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[638,
    600,
    16,
    2,
    39,
    26,
    18],⟨areaIndex (4,6,7),true,(72111/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[639,
    601,
    17,
    3,
    39,
    66,
    52],⟨areaIndex (6,7,9),true,(36389/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[634,
    8,
    18,
    633,
    22,
    594,
    588],⟨areaIndex (4,6,9),true,(109507/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[626,
    584,
    40,
    23,
    640,
    29,
    601],⟨areaIndex (2,7,9),true,(99283/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[623,
    35,
    621,
    20,
    14,
    9,
    611],⟨areaIndex (2,3,6),true,(26513/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[624,
    581,
    42,
    61,
    15,
    10,
    612],⟨areaIndex (2,3,9),true,(28883/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[625,
    582,
    43,
    62,
    47,
    596],⟨areaIndex (3,5,9),false,(314459/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[626,
    583,
    44,
    63,
    31,
    19,
    595],⟨areaIndex (3,7,9),true,(13707/125000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (3,7,9),true,(13707/125000)⟩,
    ⟨areaIndex (3,5,9),false,(314459/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(28883/250000)⟩,
    ⟨areaIndex (2,3,6),true,(26513/250000)⟩,
    ⟨areaIndex (2,7,9),true,(99283/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(109507/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(36389/250000)⟩,
    ⟨areaIndex (4,6,7),true,(72111/500000)⟩] ++ state71
theorem checked72 : replayFast facts clauses state71 steps72 = some state72 := by decide +kernel

def steps73 : List Step := [.regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[621,
    6,
    624,
    9,
    634,
    26,
    594],⟨areaIndex (4,5,6),true,(46789/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[64,
    24,
    625,
    626,
    670,
    56,
    36],⟨areaIndex (0,4,6),true,(145963/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[65,
    25,
    626,
    627,
    670,
    56,
    67],⟨areaIndex (0,5,6),true,(161839/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[604,
    592,
    30,
    603,
    61,
    662,
    57],⟨areaIndex (0,5,9),true,(101171/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[605,
    593,
    31,
    604,
    53,
    638,
    632],⟨areaIndex (1,5,9),true,(64171/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[606,
    594,
    32,
    605,
    34,
    636],⟨areaIndex (1,8,9),false,(273349/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[607,
    595,
    33,
    606,
    19,
    618,
    49],⟨areaIndex (2,5,9),true,(155991/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[608,
    596,
    34,
    607,
    10,
    618,
    26],⟨areaIndex (2,6,9),true,(49127/500000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (2,6,9),true,(49127/500000)⟩,
    ⟨areaIndex (2,5,9),true,(155991/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(273349/500000)⟩,
    ⟨areaIndex (1,5,9),true,(64171/250000)⟩,
    ⟨areaIndex (0,5,9),true,(101171/500000)⟩,
    ⟨areaIndex (0,5,6),true,(161839/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(145963/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(46789/500000)⟩] ++ state72
theorem checked73 : replayFast facts clauses state72 steps73 = some state73 := by decide +kernel

def steps74 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[609,
    597,
    35,
    608,
    22,
    7,
    47],⟨areaIndex (5,6,9),true,(30441/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[610,
    598,
    36,
    609,
    29,
    35,
    47],⟨areaIndex (5,7,9),true,(31549/200000)⟩⟩,
    .regular ⟨.polynomial 22,[7,
    673,
    24],⟨areaIndex (0,3,5),true,(40977/100000)⟩⟩,
    .regular ⟨.polynomial 23,[674,
    663,
    19],⟨areaIndex (0,3,8),true,(171513/500000)⟩⟩,
    .regular ⟨.polynomial 24,[675,
    663,
    24],⟨areaIndex (0,3,9),true,(81021/250000)⟩⟩,
    .regular ⟨.polynomial 45,[662,
    48,
    602],⟨areaIndex (0,4,8),true,(341679/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[663,
    10,
    598],⟨areaIndex (0,5,8),true,(194171/500000)⟩⟩,
    .regular ⟨.polynomial 26,[668,
    667,
    26],⟨areaIndex (0,7,8),true,(350901/1000000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (0,7,8),true,(350901/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(194171/500000)⟩,
    ⟨areaIndex (0,4,8),true,(341679/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(81021/250000)⟩,
    ⟨areaIndex (0,3,8),true,(171513/500000)⟩,
    ⟨areaIndex (0,3,5),true,(40977/100000)⟩,
    ⟨areaIndex (5,7,9),true,(31549/200000)⟩,
    ⟨areaIndex (5,6,9),true,(30441/200000)⟩] ++ state73
theorem checked74 : replayFast facts clauses state73 steps74 = some state74 := by decide +kernel

def steps75 : List Step := [.regular ⟨.polynomial 27,[41,
    26,
    627],⟨areaIndex (1,2,4),true,(186231/500000)⟩⟩,
    .regular ⟨.polynomial 28,[27,
    641,
    9],⟨areaIndex (1,2,9),true,(159821/500000)⟩⟩,
    .regular ⟨.polynomial 29,[43,
    657,
    34],⟨areaIndex (1,3,4),true,(400107/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[43,
    658,
    33],⟨areaIndex (1,3,5),true,(409457/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[659,
    644,
    32],⟨areaIndex (1,3,9),true,(81021/250000)⟩⟩,
    .regular ⟨.polynomial 32,[46,
    30,
    28],⟨areaIndex (1,4,7),true,(430673/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[31,
    646,
    28],⟨areaIndex (1,7,9),true,(373933/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[648,
    647,
    46],⟨areaIndex (1,8,9),true,(150613/500000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (1,8,9),true,(150613/500000)⟩,
    ⟨areaIndex (1,7,9),true,(373933/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(430673/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(81021/250000)⟩,
    ⟨areaIndex (1,3,5),true,(409457/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(400107/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(159821/500000)⟩,
    ⟨areaIndex (1,2,4),true,(186231/500000)⟩] ++ state74
theorem checked75 : replayFast facts clauses state74 steps75 = some state75 := by decide +kernel

def steps76 : List Step := [.regular ⟨.polynomial 35,[55,
    633,
    613],⟨areaIndex (2,4,8),true,(15687/50000)⟩⟩,
    .regular ⟨.polynomial 36,[56,
    18,
    609],⟨areaIndex (2,5,8),true,(376731/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[53,
    626,
    615],⟨areaIndex (3,4,8),true,(304503/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[54,
    57,
    611],⟨areaIndex (3,5,8),true,(4998/15625)⟩⟩,
    .regular ⟨.polynomial 39,[617,
    33,
    51],⟨areaIndex (4,6,8),true,(317733/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[613,
    20,
    52],⟨areaIndex (5,6,8),true,(360431/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[614,
    20,
    52],⟨areaIndex (5,7,8),true,(387229/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[662,
    620,
    7],⟨areaIndex (1,4,9),false,(249191/500000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (1,4,9),false,(249191/500000)⟩,
    ⟨areaIndex (5,7,8),true,(387229/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(360431/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(317733/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(4998/15625)⟩,
    ⟨areaIndex (3,4,8),true,(304503/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(376731/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(15687/50000)⟩] ++ state75
theorem checked76 : replayFast facts clauses state75 steps76 = some state76 := by decide +kernel

def steps77 : List Step := [.regular ⟨.polynomial 1,[659,
    616,
    8],⟨areaIndex (1,5,9),false,(602867/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[20,
    627,
    29,
    633,
    34],⟨areaIndex (0,4,9),true,(19461/125000)⟩⟩,
    .regular ⟨.polynomial 2,[679,
    55,
    12,
    650,
    672],⟨areaIndex (2,4,7),true,(111627/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[53,
    667,
    18,
    64,
    677],⟨areaIndex (1,2,8),true,(149491/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[681,
    36,
    13,
    652,
    640],⟨areaIndex (1,3,7),true,(105437/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    621,
    13,
    11,
    664],⟨areaIndex (2,8,9),true,(25551/200000)⟩⟩,
    .regular ⟨.polynomial 6,[17,
    632,
    33,
    638,
    6],⟨areaIndex (3,5,9),true,(108373/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[671,
    635,
    56,
    12,
    630],⟨areaIndex (1,3,8),true,(7559/50000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (1,3,8),true,(7559/50000)⟩,
    ⟨areaIndex (3,5,9),true,(108373/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(25551/200000)⟩,
    ⟨areaIndex (1,3,7),true,(105437/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(149491/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(111627/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(19461/125000)⟩,
    ⟨areaIndex (1,5,9),false,(602867/1000000)⟩] ++ state76
theorem checked77 : replayFast facts clauses state76 steps77 = some state77 := by decide +kernel

def steps78 : List Step := [.regular ⟨.polynomial 8,[21,
    629,
    672,
    640,
    641],⟨areaIndex (1,4,9),true,(97621/500000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    630,
    17,
    14,
    672],⟨areaIndex (3,8,9),true,(118511/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[676,
    632,
    20,
    636,
    10],⟨areaIndex (4,5,7),true,(97719/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[675,
    667,
    2,
    668,
    37],⟨areaIndex (1,4,6),true,(6043/40000)⟩⟩,
    .regular ⟨.polynomial 43,[672,
    668,
    39,
    669,
    38],⟨areaIndex (1,5,6),true,(161527/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[670,
    36,
    669,
    15,
    674],⟨areaIndex (6,8,9),true,(115231/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[23,
    630,
    22,
    36,
    13],⟨areaIndex (7,8,9),true,(68251/500000)⟩⟩,
    .regular ⟨.polynomial 14,[62,
    643,
    663,
    20,
    661],⟨areaIndex (3,4,7),true,(68677/500000)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (3,4,7),true,(68677/500000)⟩,
    ⟨areaIndex (7,8,9),true,(68251/500000)⟩,
    ⟨areaIndex (6,8,9),true,(115231/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(161527/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(6043/40000)⟩,
    ⟨areaIndex (4,5,7),true,(97719/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(118511/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(97621/500000)⟩] ++ state77
theorem checked78 : replayFast facts clauses state77 steps78 = some state78 := by decide +kernel

def steps79 : List Step := [.regular ⟨.polynomial 15,[61,
    644,
    664,
    20,
    662],⟨areaIndex (3,5,7),true,(144313/1000000)⟩⟩,
    .support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [57,
    663] ⟨areaIndex (2,6,8),true,(109367/1000000)⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [32,
    685] ⟨areaIndex (1,2,3),true,(55663/500000)⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [28,
    45] ⟨areaIndex (1,7,8),true,(1741/10000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [23,
    653] ⟨areaIndex (3,4,6),true,(156037/1000000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [28,
    654] ⟨areaIndex (2,3,4),true,(38519/250000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    652] ⟨areaIndex (3,5,6),true,(77469/500000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    653] ⟨areaIndex (2,3,5),true,(20243/125000)⟩]
def state79 : List Endpoint := [⟨areaIndex (2,3,5),true,(20243/125000)⟩,
    ⟨areaIndex (3,5,6),true,(77469/500000)⟩,
    ⟨areaIndex (2,3,4),true,(38519/250000)⟩,
    ⟨areaIndex (3,4,6),true,(156037/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(1741/10000)⟩,
    ⟨areaIndex (1,2,3),true,(55663/500000)⟩,
    ⟨areaIndex (2,6,8),true,(109367/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(144313/1000000)⟩] ++ state78
theorem checked79 : replayFast facts clauses state78 steps79 = some state79 := by decide +kernel

def steps80 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[722,
    664,
    53,
    721,
    43,
    58,
    17],⟨areaIndex (3,6,9),true,(138089/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[723,
    665,
    54,
    722,
    41,
    663,
    26],⟨areaIndex (6,7,8),true,(164909/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[718,
    1,
    709,
    721,
    728,
    7,
    40],⟨areaIndex (1,2,6),true,(128389/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[719,
    2,
    710,
    722,
    726,
    22,
    36],⟨areaIndex (1,6,7),true,(135381/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[717,
    67,
    713,
    58,
    48,
    33,
    656],⟨areaIndex (3,6,8),true,(19629/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[707,
    669,
    16,
    2,
    39,
    26,
    18],⟨areaIndex (4,6,7),true,(144229/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[708,
    670,
    17,
    3,
    39,
    66,
    52],⟨areaIndex (6,7,9),true,(36391/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[703,
    8,
    18,
    702,
    22,
    663,
    657],⟨areaIndex (4,6,9),true,(27377/250000)⟩⟩]
def state80 : List Endpoint := [⟨areaIndex (4,6,9),true,(27377/250000)⟩,
    ⟨areaIndex (6,7,9),true,(36391/250000)⟩,
    ⟨areaIndex (4,6,7),true,(144229/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(19629/125000)⟩,
    ⟨areaIndex (1,6,7),true,(135381/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(128389/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(164909/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(138089/1000000)⟩] ++ state79
theorem checked80 : replayFast facts clauses state79 steps80 = some state80 := by decide +kernel

def steps81 : List Step := [.regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[695,
    653,
    40,
    23,
    709,
    29,
    670],⟨areaIndex (2,7,9),true,(49643/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[692,
    35,
    690,
    20,
    14,
    9,
    680],⟨areaIndex (2,3,6),true,(21211/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[693,
    650,
    42,
    61,
    15,
    10,
    681],⟨areaIndex (2,3,9),true,(115537/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[694,
    651,
    43,
    62,
    47,
    665],⟨areaIndex (3,5,9),false,(157227/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[695,
    652,
    44,
    63,
    31,
    19,
    664],⟨areaIndex (3,7,9),true,(109661/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[63,
    23,
    693,
    694,
    738,
    55,
    35],⟨areaIndex (0,4,6),true,(145967/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[64,
    24,
    694,
    695,
    738,
    55,
    66],⟨areaIndex (0,5,6),true,(161841/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[672,
    660,
    29,
    671,
    60,
    730,
    56],⟨areaIndex (0,5,9),true,(40469/200000)⟩⟩]
def state81 : List Endpoint := [⟨areaIndex (0,5,9),true,(40469/200000)⟩,
    ⟨areaIndex (0,5,6),true,(161841/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(145967/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(109661/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(157227/500000)⟩,
    ⟨areaIndex (2,3,9),true,(115537/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(21211/200000)⟩,
    ⟨areaIndex (2,7,9),true,(49643/500000)⟩] ++ state80
theorem checked81 : replayFast facts clauses state80 steps81 = some state81 := by decide +kernel

def steps82 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[673,
    661,
    30,
    672,
    52,
    706,
    700],⟨areaIndex (1,5,9),true,(128343/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[674,
    662,
    31,
    673,
    33,
    704],⟨areaIndex (1,8,9),false,(68337/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[675,
    663,
    32,
    674,
    18,
    686,
    48],⟨areaIndex (2,5,9),true,(39/250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[676,
    664,
    33,
    675,
    9,
    686,
    25],⟨areaIndex (2,6,9),true,(19651/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[677,
    665,
    34,
    676,
    21,
    75,
    46],⟨areaIndex (5,6,9),true,(152209/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[678,
    666,
    35,
    677,
    28,
    34,
    46],⟨areaIndex (5,7,9),true,(157759/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[7,
    741,
    23],⟨areaIndex (0,3,5),true,(409779/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[742,
    731,
    18],⟨areaIndex (0,3,8),true,(42879/125000)⟩⟩]
def state82 : List Endpoint := [⟨areaIndex (0,3,8),true,(42879/125000)⟩,
    ⟨areaIndex (0,3,5),true,(409779/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(157759/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(152209/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(19651/200000)⟩,
    ⟨areaIndex (2,5,9),true,(39/250)⟩,
    ⟨areaIndex (1,8,9),false,(68337/125000)⟩,
    ⟨areaIndex (1,5,9),true,(128343/500000)⟩] ++ state81
theorem checked82 : replayFast facts clauses state81 steps82 = some state82 := by decide +kernel

def steps83 : List Step := [.regular ⟨.polynomial 24,[743,
    731,
    23],⟨areaIndex (0,3,9),true,(324089/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[730,
    47,
    670],⟨areaIndex (0,4,8),true,(42711/125000)⟩⟩,
    .regular ⟨.polynomial 25,[731,
    10,
    666],⟨areaIndex (0,5,8),true,(77669/200000)⟩⟩,
    .regular ⟨.polynomial 26,[736,
    735,
    25],⟨areaIndex (0,7,8),true,(350909/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[40,
    25,
    695],⟨areaIndex (1,2,4),true,(23279/62500)⟩⟩,
    .regular ⟨.polynomial 28,[26,
    709,
    9],⟨areaIndex (1,2,9),true,(79911/250000)⟩⟩,
    .regular ⟨.polynomial 29,[42,
    725,
    33],⟨areaIndex (1,3,4),true,(25007/62500)⟩⟩,
    .regular ⟨.polynomial 30,[42,
    726,
    32],⟨areaIndex (1,3,5),true,(81893/200000)⟩⟩]
def state83 : List Endpoint := [⟨areaIndex (1,3,5),true,(81893/200000)⟩,
    ⟨areaIndex (1,3,4),true,(25007/62500)⟩,
    ⟨areaIndex (1,2,9),true,(79911/250000)⟩,
    ⟨areaIndex (1,2,4),true,(23279/62500)⟩,
    ⟨areaIndex (0,7,8),true,(350909/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(77669/200000)⟩,
    ⟨areaIndex (0,4,8),true,(42711/125000)⟩,
    ⟨areaIndex (0,3,9),true,(324089/1000000)⟩] ++ state82
theorem checked83 : replayFast facts clauses state82 steps83 = some state83 := by decide +kernel

def steps84 : List Step := [.regular ⟨.polynomial 31,[727,
    712,
    31],⟨areaIndex (1,3,9),true,(324089/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[45,
    29,
    27],⟨areaIndex (1,4,7),true,(86137/200000)⟩⟩,
    .regular ⟨.polynomial 33,[30,
    714,
    27],⟨areaIndex (1,7,9),true,(74789/200000)⟩⟩,
    .regular ⟨.polynomial 34,[716,
    715,
    45],⟨areaIndex (1,8,9),true,(301231/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[54,
    701,
    681],⟨areaIndex (2,4,8),true,(62751/200000)⟩⟩,
    .regular ⟨.polynomial 36,[55,
    18,
    677],⟨areaIndex (2,5,8),true,(75351/200000)⟩⟩,
    .regular ⟨.polynomial 37,[52,
    694,
    683],⟨areaIndex (3,4,8),true,(304511/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[53,
    56,
    679],⟨areaIndex (3,5,8),true,(79971/250000)⟩⟩]
def state84 : List Endpoint := [⟨areaIndex (3,5,8),true,(79971/250000)⟩,
    ⟨areaIndex (3,4,8),true,(304511/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(75351/200000)⟩,
    ⟨areaIndex (2,4,8),true,(62751/200000)⟩,
    ⟨areaIndex (1,8,9),true,(301231/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(74789/200000)⟩,
    ⟨areaIndex (1,4,7),true,(86137/200000)⟩,
    ⟨areaIndex (1,3,9),true,(324089/1000000)⟩] ++ state83
theorem checked84 : replayFast facts clauses state83 steps84 = some state84 := by decide +kernel

def steps85 : List Step := [.regular ⟨.polynomial 39,[685,
    32,
    50],⟨areaIndex (4,6,8),true,(317739/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[681,
    20,
    51],⟨areaIndex (5,6,8),true,(9011/25000)⟩⟩,
    .regular ⟨.polynomial 41,[682,
    20,
    51],⟨areaIndex (5,7,8),true,(387261/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[730,
    688,
    7],⟨areaIndex (1,4,9),false,(498377/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[727,
    684,
    8],⟨areaIndex (1,5,9),false,(301431/500000)⟩⟩,
    .regular ⟨.polynomial 42,[20,
    695,
    29,
    701,
    33],⟨areaIndex (0,4,9),true,(155693/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[747,
    54,
    12,
    718,
    740],⟨areaIndex (2,4,7),true,(111631/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[52,
    735,
    18,
    63,
    745],⟨areaIndex (1,2,8),true,(18687/125000)⟩⟩]
def state85 : List Endpoint := [⟨areaIndex (1,2,8),true,(18687/125000)⟩,
    ⟨areaIndex (2,4,7),true,(111631/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(155693/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(301431/500000)⟩,
    ⟨areaIndex (1,4,9),false,(498377/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(387261/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(9011/25000)⟩,
    ⟨areaIndex (4,6,8),true,(317739/1000000)⟩] ++ state84
theorem checked85 : replayFast facts clauses state84 steps85 = some state85 := by decide +kernel

def steps86 : List Step := [.regular ⟨.polynomial 4,[749,
    35,
    13,
    720,
    708],⟨areaIndex (1,3,7),true,(659/6250)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    689,
    13,
    11,
    732],⟨areaIndex (2,8,9),true,(31941/250000)⟩⟩,
    .regular ⟨.polynomial 6,[17,
    700,
    33,
    706,
    6],⟨areaIndex (3,5,9),true,(867/8000)⟩⟩,
    .regular ⟨.polynomial 7,[739,
    703,
    55,
    12,
    698],⟨areaIndex (1,3,8),true,(30237/200000)⟩⟩,
    .regular ⟨.polynomial 8,[21,
    697,
    740,
    708,
    709],⟨areaIndex (1,4,9),true,(195243/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    698,
    17,
    14,
    740],⟨areaIndex (3,8,9),true,(29629/250000)⟩⟩,
    .regular ⟨.polynomial 10,[744,
    700,
    20,
    704,
    10],⟨areaIndex (4,5,7),true,(48861/500000)⟩⟩,
    .regular ⟨.polynomial 11,[743,
    735,
    2,
    736,
    37],⟨areaIndex (1,4,6),true,(37769/250000)⟩⟩]
def state86 : List Endpoint := [⟨areaIndex (1,4,6),true,(37769/250000)⟩,
    ⟨areaIndex (4,5,7),true,(48861/500000)⟩,
    ⟨areaIndex (3,8,9),true,(29629/250000)⟩,
    ⟨areaIndex (1,4,9),true,(195243/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(30237/200000)⟩,
    ⟨areaIndex (3,5,9),true,(867/8000)⟩,
    ⟨areaIndex (2,8,9),true,(31941/250000)⟩,
    ⟨areaIndex (1,3,7),true,(659/6250)⟩] ++ state85
theorem checked86 : replayFast facts clauses state85 steps86 = some state86 := by decide +kernel

def steps87 : List Step := [.regular ⟨.polynomial 43,[740,
    736,
    39,
    737,
    38],⟨areaIndex (1,5,6),true,(20191/125000)⟩⟩,
    .regular ⟨.polynomial 12,[738,
    36,
    737,
    15,
    742],⟨areaIndex (6,8,9),true,(57617/500000)⟩⟩,
    .regular ⟨.polynomial 13,[23,
    698,
    22,
    36,
    13],⟨areaIndex (7,8,9),true,(136513/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[61,
    711,
    731,
    20,
    729],⟨areaIndex (3,4,7),true,(1717/12500)⟩⟩,
    .regular ⟨.polynomial 15,[60,
    712,
    732,
    20,
    730],⟨areaIndex (3,5,7),true,(144321/1000000)⟩⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [31,
    752] ⟨areaIndex (1,2,3),true,(111327/1000000)⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [27,
    44] ⟨areaIndex (1,7,8),true,(174107/1000000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [22,
    720] ⟨areaIndex (3,4,6),true,(3901/25000)⟩]
def state87 : List Endpoint := [⟨areaIndex (3,4,6),true,(3901/25000)⟩,
    ⟨areaIndex (1,7,8),true,(174107/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(111327/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(144321/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(1717/12500)⟩,
    ⟨areaIndex (7,8,9),true,(136513/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(57617/500000)⟩,
    ⟨areaIndex (1,5,6),true,(20191/125000)⟩] ++ state86
theorem checked87 : replayFast facts clauses state86 steps87 = some state87 := by decide +kernel

def steps88 : List Step := [.support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [27,
    721] ⟨areaIndex (2,3,4),true,(154083/1000000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [23,
    719] ⟨areaIndex (3,5,6),true,(154941/1000000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [28,
    720] ⟨areaIndex (2,3,5),true,(32391/200000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[789,
    731,
    52,
    788,
    42,
    56,
    16],⟨areaIndex (3,6,9),true,(34523/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[790,
    732,
    53,
    789,
    40,
    730,
    25],⟨areaIndex (6,7,8),true,(82457/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[785,
    1,
    776,
    788,
    792,
    20,
    34],⟨areaIndex (1,6,7),true,(135383/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[783,
    64,
    779,
    56,
    46,
    31,
    722],⟨areaIndex (3,6,8),true,(39259/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[773,
    735,
    14,
    68,
    37,
    24,
    16],⟨areaIndex (4,6,7),true,(144233/1000000)⟩⟩]
def state88 : List Endpoint := [⟨areaIndex (4,6,7),true,(144233/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(39259/250000)⟩,
    ⟨areaIndex (1,6,7),true,(135383/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(82457/500000)⟩,
    ⟨areaIndex (3,6,9),true,(34523/250000)⟩,
    ⟨areaIndex (2,3,5),true,(32391/200000)⟩,
    ⟨areaIndex (3,5,6),true,(154941/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(154083/1000000)⟩] ++ state87
theorem checked88 : replayFast facts clauses state87 steps88 = some state88 := by decide +kernel

def steps89 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[774,
    736,
    15,
    69,
    37,
    63,
    50],⟨areaIndex (6,7,9),true,(145571/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[760,
    718,
    37,
    20,
    774,
    26,
    735],⟨areaIndex (2,7,9),true,(99287/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[757,
    714,
    38,
    57,
    12,
    7,
    745],⟨areaIndex (2,3,9),true,(115541/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[758,
    715,
    39,
    58,
    43,
    729],⟨areaIndex (3,5,9),false,(6289/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[759,
    716,
    40,
    59,
    27,
    15,
    728],⟨areaIndex (3,7,9),true,(3427/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[754,
    4,
    757,
    7,
    767,
    22,
    727],⟨areaIndex (4,5,6),true,(93579/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[60,
    20,
    758,
    759,
    803,
    52,
    32],⟨areaIndex (0,4,6),true,(145969/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[61,
    21,
    759,
    760,
    803,
    52,
    63],⟨areaIndex (0,5,6),true,(80921/500000)⟩⟩]
def state89 : List Endpoint := [⟨areaIndex (0,5,6),true,(80921/500000)⟩,
    ⟨areaIndex (0,4,6),true,(145969/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(93579/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(3427/31250)⟩,
    ⟨areaIndex (3,5,9),false,(6289/20000)⟩,
    ⟨areaIndex (2,3,9),true,(115541/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(99287/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(145571/1000000)⟩] ++ state88
theorem checked89 : replayFast facts clauses state88 steps89 = some state89 := by decide +kernel

def steps90 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[737,
    725,
    26,
    736,
    57,
    795,
    53],⟨areaIndex (0,5,9),true,(50587/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[738,
    726,
    27,
    737,
    49,
    771,
    765],⟨areaIndex (1,5,9),true,(256687/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[739,
    727,
    28,
    738,
    30,
    769],⟨areaIndex (1,8,9),false,(109339/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[740,
    728,
    29,
    739,
    16,
    751,
    45],⟨areaIndex (2,5,9),true,(156007/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[741,
    729,
    30,
    740,
    18,
    6,
    42],⟨areaIndex (5,6,9),true,(152211/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[742,
    730,
    31,
    741,
    24,
    30,
    42],⟨areaIndex (5,7,9),true,(19721/125000)⟩⟩,
    .regular ⟨.polynomial 22,[6,
    805,
    20],⟨areaIndex (0,3,5),true,(409783/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[806,
    795,
    16],⟨areaIndex (0,3,8),true,(85759/250000)⟩⟩]
def state90 : List Endpoint := [⟨areaIndex (0,3,8),true,(85759/250000)⟩,
    ⟨areaIndex (0,3,5),true,(409783/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(19721/125000)⟩,
    ⟨areaIndex (5,6,9),true,(152211/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(156007/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(109339/200000)⟩,
    ⟨areaIndex (1,5,9),true,(256687/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(50587/250000)⟩] ++ state89
theorem checked90 : replayFast facts clauses state89 steps90 = some state90 := by decide +kernel

def steps91 : List Step := [.regular ⟨.polynomial 24,[807,
    795,
    20],⟨areaIndex (0,3,9),true,(81023/250000)⟩⟩,
    .regular ⟨.polynomial 45,[794,
    43,
    734],⟨areaIndex (0,4,8),true,(341693/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[795,
    9,
    730],⟨areaIndex (0,5,8),true,(97087/250000)⟩⟩,
    .regular ⟨.polynomial 26,[800,
    799,
    22],⟨areaIndex (0,7,8),true,(175457/500000)⟩⟩,
    .regular ⟨.polynomial 27,[36,
    89,
    759],⟨areaIndex (1,2,4),true,(74493/200000)⟩⟩,
    .regular ⟨.polynomial 29,[37,
    788,
    29],⟨areaIndex (1,3,4),true,(100029/250000)⟩⟩,
    .regular ⟨.polynomial 30,[37,
    789,
    28],⟨areaIndex (1,3,5),true,(409469/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[790,
    775,
    27],⟨areaIndex (1,3,9),true,(81023/250000)⟩⟩]
def state91 : List Endpoint := [⟨areaIndex (1,3,9),true,(81023/250000)⟩,
    ⟨areaIndex (1,3,5),true,(409469/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(100029/250000)⟩,
    ⟨areaIndex (1,2,4),true,(74493/200000)⟩,
    ⟨areaIndex (0,7,8),true,(175457/500000)⟩,
    ⟨areaIndex (0,5,8),true,(97087/250000)⟩,
    ⟨areaIndex (0,4,8),true,(341693/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(81023/250000)⟩] ++ state90
theorem checked91 : replayFast facts clauses state90 steps91 = some state91 := by decide +kernel

def steps92 : List Step := [.regular ⟨.polynomial 32,[40,
    26,
    24],⟨areaIndex (1,4,7),true,(107673/250000)⟩⟩,
    .regular ⟨.polynomial 33,[27,
    777,
    24],⟨areaIndex (1,7,9),true,(186977/500000)⟩⟩,
    .regular ⟨.polynomial 34,[779,
    778,
    40],⟨areaIndex (1,8,9),true,(150617/500000)⟩⟩,
    .regular ⟨.polynomial 35,[49,
    764,
    744],⟨areaIndex (2,4,8),true,(78441/250000)⟩⟩,
    .regular ⟨.polynomial 36,[50,
    16,
    740],⟨areaIndex (2,5,8),true,(376771/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[47,
    757,
    746],⟨areaIndex (3,4,8),true,(76129/250000)⟩⟩,
    .regular ⟨.polynomial 38,[48,
    51,
    742],⟨areaIndex (3,5,8),true,(319891/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[743,
    18,
    45],⟨areaIndex (5,6,8),true,(72089/200000)⟩⟩]
def state92 : List Endpoint := [⟨areaIndex (5,6,8),true,(72089/200000)⟩,
    ⟨areaIndex (3,5,8),true,(319891/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(76129/250000)⟩,
    ⟨areaIndex (2,5,8),true,(376771/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(78441/250000)⟩,
    ⟨areaIndex (1,8,9),true,(150617/500000)⟩,
    ⟨areaIndex (1,7,9),true,(186977/500000)⟩,
    ⟨areaIndex (1,4,7),true,(107673/250000)⟩] ++ state91
theorem checked92 : replayFast facts clauses state91 steps92 = some state92 := by decide +kernel

def steps93 : List Step := [.regular ⟨.polynomial 41,[744,
    18,
    45],⟨areaIndex (5,7,8),true,(387281/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[792,
    750,
    6],⟨areaIndex (1,4,9),false,(249187/500000)⟩⟩,
    .regular ⟨.polynomial 1,[789,
    746,
    7],⟨areaIndex (1,5,9),false,(602859/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[18,
    757,
    26,
    763,
    31],⟨areaIndex (0,4,9),true,(9731/62500)⟩⟩,
    .regular ⟨.polynomial 2,[809,
    48,
    11,
    780,
    802],⟨areaIndex (2,4,7),true,(55817/500000)⟩⟩,
    .regular ⟨.polynomial 3,[47,
    797,
    16,
    57,
    807],⟨areaIndex (1,2,8),true,(149499/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[811,
    33,
    12,
    782,
    770],⟨areaIndex (1,3,7),true,(105443/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    751,
    12,
    10,
    794],⟨areaIndex (2,8,9),true,(127771/1000000)⟩⟩]
def state93 : List Endpoint := [⟨areaIndex (2,8,9),true,(127771/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(105443/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(149499/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(55817/500000)⟩,
    ⟨areaIndex (0,4,9),true,(9731/62500)⟩,
    ⟨areaIndex (1,5,9),false,(602859/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(249187/500000)⟩,
    ⟨areaIndex (5,7,8),true,(387281/1000000)⟩] ++ state92
theorem checked93 : replayFast facts clauses state92 steps93 = some state93 := by decide +kernel

def steps94 : List Step := [.regular ⟨.polynomial 6,[16,
    762,
    30,
    768,
    6],⟨areaIndex (3,5,9),true,(108377/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[801,
    765,
    50,
    11,
    760],⟨areaIndex (1,3,8),true,(151189/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[20,
    759,
    802,
    770,
    771],⟨areaIndex (1,4,9),true,(48811/250000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    760,
    16,
    13,
    802],⟨areaIndex (3,8,9),true,(118519/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[806,
    762,
    19,
    766,
    10],⟨areaIndex (4,5,7),true,(24431/250000)⟩⟩,
    .regular ⟨.polynomial 12,[798,
    32,
    797,
    13,
    802],⟨areaIndex (6,8,9),true,(23047/200000)⟩⟩,
    .regular ⟨.polynomial 13,[20,
    758,
    19,
    32,
    11],⟨areaIndex (7,8,9),true,(3413/25000)⟩⟩,
    .regular ⟨.polynomial 14,[54,
    771,
    791,
    17,
    789],⟨areaIndex (3,4,7),true,(137363/1000000)⟩⟩]
def state94 : List Endpoint := [⟨areaIndex (3,4,7),true,(137363/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(3413/25000)⟩,
    ⟨areaIndex (6,8,9),true,(23047/200000)⟩,
    ⟨areaIndex (4,5,7),true,(24431/250000)⟩,
    ⟨areaIndex (3,8,9),true,(118519/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(48811/250000)⟩,
    ⟨areaIndex (1,3,8),true,(151189/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(108377/1000000)⟩] ++ state93
theorem checked94 : replayFast facts clauses state93 steps94 = some state94 := by decide +kernel

def steps95 : List Step := [.regular ⟨.polynomial 15,[53,
    772,
    792,
    17,
    790],⟨areaIndex (3,5,7),true,(72163/500000)⟩⟩,
    .support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [50,
    791] ⟨areaIndex (2,6,8),true,(54687/500000)⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [24,
    39] ⟨areaIndex (1,7,8),true,(174111/1000000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [23,
    780] ⟨areaIndex (2,3,4),true,(19261/125000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [20,
    778] ⟨areaIndex (3,5,6),true,(2421/15625)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [24,
    779] ⟨areaIndex (2,3,5),true,(80981/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[848,
    790,
    46,
    847,
    37,
    51,
    13],⟨areaIndex (3,6,9),true,(27619/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[849,
    791,
    47,
    848,
    35,
    789,
    22],⟨areaIndex (6,7,8),true,(82459/500000)⟩⟩]
def state95 : List Endpoint := [⟨areaIndex (6,7,8),true,(82459/500000)⟩,
    ⟨areaIndex (3,6,9),true,(27619/200000)⟩,
    ⟨areaIndex (2,3,5),true,(80981/500000)⟩,
    ⟨areaIndex (3,5,6),true,(2421/15625)⟩,
    ⟨areaIndex (2,3,4),true,(19261/125000)⟩,
    ⟨areaIndex (1,7,8),true,(174111/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(54687/500000)⟩,
    ⟨areaIndex (3,5,7),true,(72163/500000)⟩] ++ state94
theorem checked95 : replayFast facts clauses state94 steps95 = some state95 := by decide +kernel

def steps96 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[844,
    1,
    835,
    847,
    851,
    17,
    30],⟨areaIndex (1,6,7),true,(27077/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[842,
    57,
    838,
    50,
    41,
    27,
    781],⟨areaIndex (3,6,8),true,(78519/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[832,
    794,
    73,
    127,
    33,
    21,
    13],⟨areaIndex (4,6,7),true,(36059/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[833,
    795,
    74,
    128,
    33,
    57,
    45],⟨areaIndex (6,7,9),true,(72787/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[828,
    7,
    75,
    827,
    17,
    788,
    782],⟨areaIndex (4,6,9),true,(109509/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[820,
    778,
    34,
    18,
    834,
    24,
    795],⟨areaIndex (2,7,9),true,(12411/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[817,
    30,
    815,
    77,
    72,
    8,
    805],⟨areaIndex (2,3,6),true,(106057/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[818,
    775,
    36,
    53,
    73,
    9,
    806],⟨areaIndex (2,3,9),true,(115543/1000000)⟩⟩]
def state96 : List Endpoint := [⟨areaIndex (2,3,9),true,(115543/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(106057/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(12411/125000)⟩,
    ⟨areaIndex (4,6,9),true,(109509/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(72787/500000)⟩,
    ⟨areaIndex (4,6,7),true,(36059/250000)⟩,
    ⟨areaIndex (3,6,8),true,(78519/500000)⟩,
    ⟨areaIndex (1,6,7),true,(27077/200000)⟩] ++ state95
theorem checked96 : replayFast facts clauses state95 steps96 = some state96 := by decide +kernel

def steps97 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[819,
    776,
    37,
    54,
    41,
    790],⟨areaIndex (3,5,9),false,(19653/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[820,
    777,
    38,
    55,
    26,
    16,
    789],⟨areaIndex (3,7,9),true,(54833/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[55,
    20,
    818,
    819,
    863,
    48,
    30],⟨areaIndex (0,4,6),true,(145971/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[56,
    21,
    819,
    820,
    863,
    48,
    58],⟨areaIndex (0,5,6),true,(40461/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[797,
    785,
    24,
    796,
    53,
    855,
    49],⟨areaIndex (0,5,9),true,(202349/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[798,
    786,
    25,
    797,
    46,
    831,
    825],⟨areaIndex (1,5,9),true,(16043/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[799,
    787,
    26,
    798,
    16,
    810,
    41],⟨areaIndex (2,5,9),true,(156011/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[800,
    788,
    27,
    799,
    8,
    810,
    21],⟨areaIndex (2,6,9),true,(98257/1000000)⟩⟩]
def state97 : List Endpoint := [⟨areaIndex (2,6,9),true,(98257/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(156011/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(16043/62500)⟩,
    ⟨areaIndex (0,5,9),true,(202349/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(40461/250000)⟩,
    ⟨areaIndex (0,4,6),true,(145971/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(54833/500000)⟩,
    ⟨areaIndex (3,5,9),false,(19653/62500)⟩] ++ state96
theorem checked97 : replayFast facts clauses state96 steps97 = some state97 := by decide +kernel

def steps98 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[801,
    789,
    28,
    800,
    19,
    66,
    40],⟨areaIndex (5,6,9),true,(152213/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[802,
    790,
    29,
    801,
    24,
    28,
    40],⟨areaIndex (5,7,9),true,(78887/500000)⟩⟩,
    .regular ⟨.polynomial 22,[6,
    865,
    21],⟨areaIndex (0,3,5),true,(102447/250000)⟩⟩,
    .regular ⟨.polynomial 23,[866,
    855,
    17],⟨areaIndex (0,3,8),true,(171519/500000)⟩⟩,
    .regular ⟨.polynomial 24,[867,
    855,
    21],⟨areaIndex (0,3,9),true,(64819/200000)⟩⟩,
    .regular ⟨.polynomial 45,[854,
    41,
    794],⟨areaIndex (0,4,8),true,(5339/15625)⟩⟩,
    .regular ⟨.polynomial 25,[855,
    9,
    790],⟨areaIndex (0,5,8),true,(388349/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[860,
    859,
    23],⟨areaIndex (0,7,8),true,(175459/500000)⟩⟩]
def state98 : List Endpoint := [⟨areaIndex (0,7,8),true,(175459/500000)⟩,
    ⟨areaIndex (0,5,8),true,(388349/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(5339/15625)⟩,
    ⟨areaIndex (0,3,9),true,(64819/200000)⟩,
    ⟨areaIndex (0,3,8),true,(171519/500000)⟩,
    ⟨areaIndex (0,3,5),true,(102447/250000)⟩,
    ⟨areaIndex (5,7,9),true,(78887/500000)⟩,
    ⟨areaIndex (5,6,9),true,(152213/1000000)⟩] ++ state97
theorem checked98 : replayFast facts clauses state97 steps98 = some state98 := by decide +kernel

def steps99 : List Step := [.regular ⟨.polynomial 28,[149,
    832,
    8],⟨areaIndex (1,2,9),true,(159823/500000)⟩⟩,
    .regular ⟨.polynomial 30,[96,
    848,
    28],⟨areaIndex (1,3,5),true,(6398/15625)⟩⟩,
    .regular ⟨.polynomial 31,[849,
    834,
    27],⟨areaIndex (1,3,9),true,(64819/200000)⟩⟩,
    .regular ⟨.polynomial 32,[99,
    26,
    24],⟨areaIndex (1,4,7),true,(430697/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[27,
    836,
    24],⟨areaIndex (1,7,9),true,(373959/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[838,
    837,
    39],⟨areaIndex (1,8,9),true,(60247/200000)⟩⟩,
    .regular ⟨.polynomial 35,[46,
    823,
    803],⟨areaIndex (2,4,8),true,(313771/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[47,
    16,
    799],⟨areaIndex (2,5,8),true,(188391/500000)⟩⟩]
def state99 : List Endpoint := [⟨areaIndex (2,5,8),true,(188391/500000)⟩,
    ⟨areaIndex (2,4,8),true,(313771/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(60247/200000)⟩,
    ⟨areaIndex (1,7,9),true,(373959/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(430697/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(64819/200000)⟩,
    ⟨areaIndex (1,3,5),true,(6398/15625)⟩,
    ⟨areaIndex (1,2,9),true,(159823/500000)⟩] ++ state98
theorem checked99 : replayFast facts clauses state98 steps99 = some state99 := by decide +kernel

def steps100 : List Step := [.regular ⟨.polynomial 37,[44,
    816,
    805],⟨areaIndex (3,4,8),true,(304519/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[45,
    48,
    801],⟨areaIndex (3,5,8),true,(39987/125000)⟩⟩,
    .regular ⟨.polynomial 40,[802,
    17,
    44],⟨areaIndex (5,6,8),true,(5632/15625)⟩⟩,
    .regular ⟨.polynomial 41,[803,
    17,
    44],⟨areaIndex (5,7,8),true,(193647/500000)⟩⟩,
    .regular ⟨.polynomial 0,[851,
    809,
    6],⟨areaIndex (1,4,9),false,(498373/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[848,
    805,
    7],⟨areaIndex (1,5,9),false,(301429/500000)⟩⟩,
    .regular ⟨.polynomial 42,[17,
    816,
    25,
    822,
    29],⟨areaIndex (0,4,9),true,(155699/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[868,
    47,
    11,
    839,
    861],⟨areaIndex (2,4,7),true,(22327/200000)⟩⟩]
def state100 : List Endpoint := [⟨areaIndex (2,4,7),true,(22327/200000)⟩,
    ⟨areaIndex (0,4,9),true,(155699/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(301429/500000)⟩,
    ⟨areaIndex (1,4,9),false,(498373/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(193647/500000)⟩,
    ⟨areaIndex (5,6,8),true,(5632/15625)⟩,
    ⟨areaIndex (3,5,8),true,(39987/125000)⟩,
    ⟨areaIndex (3,4,8),true,(304519/1000000)⟩] ++ state99
theorem checked100 : replayFast facts clauses state99 steps100 = some state100 := by decide +kernel

def steps101 : List Step := [.regular ⟨.polynomial 3,[106,
    856,
    75,
    54,
    866],⟨areaIndex (1,2,8),true,(299/2000)⟩⟩,
    .regular ⟨.polynomial 4,[870,
    31,
    12,
    841,
    829],⟨areaIndex (1,3,7),true,(26361/250000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    810,
    12,
    10,
    853],⟨areaIndex (2,8,9),true,(63887/500000)⟩⟩,
    .regular ⟨.polynomial 6,[16,
    821,
    29,
    827,
    6],⟨areaIndex (3,5,9),true,(54189/500000)⟩⟩,
    .regular ⟨.polynomial 7,[860,
    824,
    49,
    11,
    819],⟨areaIndex (1,3,8),true,(151191/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[0,
    818,
    15,
    12,
    860],⟨areaIndex (3,8,9),true,(2963/25000)⟩⟩,
    .regular ⟨.polynomial 10,[864,
    820,
    18,
    824,
    9],⟨areaIndex (4,5,7),true,(3909/40000)⟩⟩,
    .regular ⟨.polynomial 12,[856,
    30,
    855,
    12,
    860],⟨areaIndex (6,8,9),true,(28809/250000)⟩⟩]
def state101 : List Endpoint := [⟨areaIndex (6,8,9),true,(28809/250000)⟩,
    ⟨areaIndex (4,5,7),true,(3909/40000)⟩,
    ⟨areaIndex (3,8,9),true,(2963/25000)⟩,
    ⟨areaIndex (1,3,8),true,(151191/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(54189/500000)⟩,
    ⟨areaIndex (2,8,9),true,(63887/500000)⟩,
    ⟨areaIndex (1,3,7),true,(26361/250000)⟩,
    ⟨areaIndex (1,2,8),true,(299/2000)⟩] ++ state100
theorem checked101 : replayFast facts clauses state100 steps101 = some state101 := by decide +kernel

def steps102 : List Step := [.regular ⟨.polynomial 13,[19,
    816,
    18,
    30,
    10],⟨areaIndex (7,8,9),true,(5461/40000)⟩⟩,
    .regular ⟨.polynomial 14,[53,
    829,
    849,
    16,
    847],⟨areaIndex (3,4,7),true,(68683/500000)⟩⟩,
    .regular ⟨.polynomial 15,[52,
    830,
    850,
    16,
    848],⟨areaIndex (3,5,7),true,(14433/100000)⟩⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [26,
    870] ⟨areaIndex (1,2,3),true,(3479/31250)⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [23,
    97] ⟨areaIndex (1,7,8),true,(174113/1000000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [22,
    838] ⟨areaIndex (2,3,4),true,(154091/1000000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [19,
    836] ⟨areaIndex (3,5,6),true,(30989/200000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [23,
    837] ⟨areaIndex (2,3,5),true,(80983/500000)⟩]
def state102 : List Endpoint := [⟨areaIndex (2,3,5),true,(80983/500000)⟩,
    ⟨areaIndex (3,5,6),true,(30989/200000)⟩,
    ⟨areaIndex (2,3,4),true,(154091/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(174113/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(3479/31250)⟩,
    ⟨areaIndex (3,5,7),true,(14433/100000)⟩,
    ⟨areaIndex (3,4,7),true,(68683/500000)⟩,
    ⟨areaIndex (7,8,9),true,(5461/40000)⟩] ++ state101
theorem checked102 : replayFast facts clauses state101 steps102 = some state102 := by decide +kernel

def steps103 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[906,
    848,
    44,
    905,
    35,
    48,
    12],⟨areaIndex (3,6,9),true,(138097/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[907,
    849,
    45,
    906,
    33,
    847,
    21],⟨areaIndex (6,7,8),true,(4123/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[902,
    1,
    893,
    905,
    912,
    6,
    33],⟨areaIndex (1,2,6),true,(12839/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[903,
    2,
    894,
    906,
    910,
    17,
    30],⟨areaIndex (1,6,7),true,(67693/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[901,
    57,
    897,
    49,
    40,
    27,
    840],⟨areaIndex (3,6,8),true,(157039/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[891,
    853,
    132,
    2,
    33,
    21,
    14],⟨areaIndex (4,6,7),true,(144237/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[892,
    854,
    133,
    3,
    33,
    56,
    44],⟨areaIndex (6,7,9),true,(145577/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[874,
    28,
    872,
    134,
    11,
    7,
    862],⟨areaIndex (2,3,6),true,(53029/500000)⟩⟩]
def state103 : List Endpoint := [⟨areaIndex (2,3,6),true,(53029/500000)⟩,
    ⟨areaIndex (6,7,9),true,(145577/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(144237/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(157039/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(67693/500000)⟩,
    ⟨areaIndex (1,2,6),true,(12839/100000)⟩,
    ⟨areaIndex (6,7,8),true,(4123/25000)⟩,
    ⟨areaIndex (3,6,9),true,(138097/1000000)⟩] ++ state102
theorem checked103 : replayFast facts clauses state102 steps103 = some state103 := by decide +kernel

def steps104 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[875,
    832,
    34,
    50,
    12,
    8,
    863],⟨areaIndex (2,3,9),true,(23109/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[876,
    833,
    35,
    51,
    39,
    847],⟨areaIndex (3,5,9),false,(314447/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[877,
    834,
    36,
    52,
    24,
    15,
    846],⟨areaIndex (3,7,9),true,(27417/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[112,
    19,
    875,
    876,
    920,
    45,
    28],⟨areaIndex (0,4,6),true,(36493/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[853,
    841,
    22,
    852,
    49,
    911,
    45],⟨areaIndex (0,5,9),true,(4047/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[854,
    842,
    23,
    853,
    43,
    887,
    881],⟨areaIndex (1,5,9),true,(256689/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[855,
    843,
    24,
    854,
    25,
    885],⟨areaIndex (1,8,9),false,(273347/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[856,
    844,
    25,
    855,
    15,
    867,
    39],⟨areaIndex (2,5,9),true,(156013/1000000)⟩⟩]
def state104 : List Endpoint := [⟨areaIndex (2,5,9),true,(156013/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(273347/500000)⟩,
    ⟨areaIndex (1,5,9),true,(256689/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(4047/20000)⟩,
    ⟨areaIndex (0,4,6),true,(36493/250000)⟩,
    ⟨areaIndex (3,7,9),true,(27417/250000)⟩,
    ⟨areaIndex (3,5,9),false,(314447/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(23109/200000)⟩] ++ state103
theorem checked104 : replayFast facts clauses state103 steps104 = some state104 := by decide +kernel

def steps105 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[857,
    845,
    26,
    856,
    21,
    25,
    36],⟨areaIndex (5,7,9),true,(78889/500000)⟩⟩,
    .regular ⟨.polynomial 23,[920,
    909,
    12],⟨areaIndex (0,3,8),true,(343039/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[921,
    909,
    17],⟨areaIndex (0,3,9),true,(324097/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[908,
    36,
    848],⟨areaIndex (0,4,8),true,(341699/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[909,
    7,
    844],⟨areaIndex (0,5,8),true,(7767/20000)⟩⟩,
    .regular ⟨.polynomial 26,[914,
    913,
    19],⟨areaIndex (0,7,8),true,(8773/25000)⟩⟩,
    .regular ⟨.polynomial 27,[150,
    19,
    873],⟨areaIndex (1,2,4),true,(186233/500000)⟩⟩,
    .regular ⟨.polynomial 31,[902,
    887,
    22],⟨areaIndex (1,3,9),true,(324097/1000000)⟩⟩]
def state105 : List Endpoint := [⟨areaIndex (1,3,9),true,(324097/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(186233/500000)⟩,
    ⟨areaIndex (0,7,8),true,(8773/25000)⟩,
    ⟨areaIndex (0,5,8),true,(7767/20000)⟩,
    ⟨areaIndex (0,4,8),true,(341699/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(324097/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(343039/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(78889/500000)⟩] ++ state104
theorem checked105 : replayFast facts clauses state104 steps105 = some state105 := by decide +kernel

def steps106 : List Step := [.regular ⟨.polynomial 32,[152,
    20,
    18],⟨areaIndex (1,4,7),true,(430699/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[21,
    889,
    18],⟨areaIndex (1,7,9),true,(373963/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[891,
    890,
    34],⟨areaIndex (1,8,9),true,(75309/250000)⟩⟩,
    .regular ⟨.polynomial 36,[40,
    11,
    851],⟨areaIndex (2,5,8),true,(376787/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[38,
    868,
    857],⟨areaIndex (3,4,8),true,(7613/25000)⟩⟩,
    .regular ⟨.polynomial 38,[39,
    41,
    853],⟨areaIndex (3,5,8),true,(159949/500000)⟩⟩,
    .regular ⟨.polynomial 39,[859,
    81,
    38],⟨areaIndex (4,6,8),true,(63549/200000)⟩⟩,
    .regular ⟨.polynomial 40,[855,
    70,
    39],⟨areaIndex (5,6,8),true,(360449/1000000)⟩⟩]
def state106 : List Endpoint := [⟨areaIndex (5,6,8),true,(360449/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(63549/200000)⟩,
    ⟨areaIndex (3,5,8),true,(159949/500000)⟩,
    ⟨areaIndex (3,4,8),true,(7613/25000)⟩,
    ⟨areaIndex (2,5,8),true,(376787/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(75309/250000)⟩,
    ⟨areaIndex (1,7,9),true,(373963/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(430699/1000000)⟩] ++ state105
theorem checked106 : replayFast facts clauses state105 steps106 = some state106 := by decide +kernel

def steps107 : List Step := [.regular ⟨.polynomial 41,[856,
    15,
    39],⟨areaIndex (5,7,8),true,(387303/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[904,
    862,
    6],⟨areaIndex (1,4,9),false,(124593/250000)⟩⟩,
    .regular ⟨.polynomial 1,[901,
    858,
    7],⟨areaIndex (1,5,9),false,(602857/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[16,
    869,
    22,
    875,
    25],⟨areaIndex (0,4,9),true,(1557/10000)⟩⟩,
    .regular ⟨.polynomial 2,[921,
    42,
    11,
    892,
    914],⟨areaIndex (2,4,7),true,(27909/250000)⟩⟩,
    .regular ⟨.polynomial 3,[41,
    909,
    14,
    48,
    919],⟨areaIndex (1,2,8),true,(74751/500000)⟩⟩,
    .regular ⟨.polynomial 4,[923,
    27,
    12,
    894,
    882],⟨areaIndex (1,3,7),true,(52723/500000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    863,
    12,
    11,
    906],⟨areaIndex (2,8,9),true,(3993/31250)⟩⟩]
def state107 : List Endpoint := [⟨areaIndex (2,8,9),true,(3993/31250)⟩,
    ⟨areaIndex (1,3,7),true,(52723/500000)⟩,
    ⟨areaIndex (1,2,8),true,(74751/500000)⟩,
    ⟨areaIndex (2,4,7),true,(27909/250000)⟩,
    ⟨areaIndex (0,4,9),true,(1557/10000)⟩,
    ⟨areaIndex (1,5,9),false,(602857/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(124593/250000)⟩,
    ⟨areaIndex (5,7,8),true,(387303/1000000)⟩] ++ state106
theorem checked107 : replayFast facts clauses state106 steps107 = some state107 := by decide +kernel

def steps108 : List Step := [.regular ⟨.polynomial 6,[16,
    874,
    26,
    880,
    6],⟨areaIndex (3,5,9),true,(108379/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[913,
    877,
    44,
    12,
    872],⟨areaIndex (1,3,8),true,(18899/125000)⟩⟩,
    .regular ⟨.polynomial 9,[0,
    871,
    15,
    13,
    913],⟨areaIndex (3,8,9),true,(118521/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[917,
    873,
    18,
    877,
    9],⟨areaIndex (4,5,7),true,(48863/500000)⟩⟩,
    .regular ⟨.polynomial 43,[912,
    908,
    30,
    909,
    29],⟨areaIndex (1,5,6),true,(161529/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[19,
    869,
    18,
    28,
    10],⟨areaIndex (7,8,9),true,(8533/62500)⟩⟩,
    .regular ⟨.polynomial 14,[48,
    882,
    902,
    17,
    900],⟨areaIndex (3,4,7),true,(137367/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[47,
    883,
    903,
    17,
    901],⟨areaIndex (3,5,7),true,(36083/250000)⟩⟩]
def state108 : List Endpoint := [⟨areaIndex (3,5,7),true,(36083/250000)⟩,
    ⟨areaIndex (3,4,7),true,(137367/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(8533/62500)⟩,
    ⟨areaIndex (1,5,6),true,(161529/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(48863/500000)⟩,
    ⟨areaIndex (3,8,9),true,(118521/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(18899/125000)⟩,
    ⟨areaIndex (3,5,9),true,(108379/1000000)⟩] ++ state107
theorem checked108 : replayFast facts clauses state107 steps108 = some state108 := by decide +kernel

def steps109 : List Step := [.support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [43,
    902] ⟨areaIndex (2,6,8),true,(1709/15625)⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [23,
    34] ⟨areaIndex (1,7,8),true,(43529/250000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [19,
    891] ⟨areaIndex (3,4,6),true,(156043/1000000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [23,
    889] ⟨areaIndex (2,3,5),true,(161969/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[958,
    900,
    96,
    957,
    33,
    43,
    11],⟨areaIndex (3,6,9),true,(69049/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[959,
    901,
    97,
    958,
    31,
    899,
    20],⟨areaIndex (6,7,8),true,(164921/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[954,
    1,
    945,
    957,
    961,
    15,
    28],⟨areaIndex (1,6,7),true,(135387/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[952,
    49,
    948,
    43,
    37,
    26,
    891],⟨areaIndex (3,6,8),true,(1963/12500)⟩⟩]
def state109 : List Endpoint := [⟨areaIndex (3,6,8),true,(1963/12500)⟩,
    ⟨areaIndex (1,6,7),true,(135387/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(164921/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(69049/500000)⟩,
    ⟨areaIndex (2,3,5),true,(161969/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(156043/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(43529/250000)⟩,
    ⟨areaIndex (2,6,8),true,(1709/15625)⟩] ++ state108
theorem checked109 : replayFast facts clauses state108 steps109 = some state109 := by decide +kernel

def steps110 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[942,
    904,
    11,
    53,
    31,
    19,
    12],⟨areaIndex (4,6,7),true,(144239/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[943,
    905,
    12,
    54,
    31,
    107,
    40],⟨areaIndex (6,7,9),true,(72789/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[929,
    887,
    31,
    127,
    943,
    21,
    904],⟨areaIndex (2,7,9),true,(99289/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[44,
    67,
    923,
    924,
    968,
    39,
    23],⟨areaIndex (0,4,6),true,(145973/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[901,
    889,
    17,
    900,
    8,
    912,
    32],⟨areaIndex (2,5,9),true,(31203/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[902,
    890,
    18,
    901,
    53,
    912,
    12],⟨areaIndex (2,6,9),true,(49129/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[903,
    891,
    19,
    902,
    63,
    168,
    30],⟨areaIndex (5,6,9),true,(76107/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[904,
    892,
    20,
    903,
    15,
    19,
    30],⟨areaIndex (5,7,9),true,(7889/50000)⟩⟩]
def state110 : List Endpoint := [⟨areaIndex (5,7,9),true,(7889/50000)⟩,
    ⟨areaIndex (5,6,9),true,(76107/500000)⟩,
    ⟨areaIndex (2,6,9),true,(49129/500000)⟩,
    ⟨areaIndex (2,5,9),true,(31203/200000)⟩,
    ⟨areaIndex (0,4,6),true,(145973/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(99289/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(72789/500000)⟩,
    ⟨areaIndex (4,6,7),true,(144239/1000000)⟩] ++ state109
theorem checked110 : replayFast facts clauses state109 steps110 = some state110 := by decide +kernel

def steps111 : List Step := [.regular ⟨.polynomial 23,[967,
    956,
    8],⟨areaIndex (0,3,8),true,(1072/3125)⟩⟩,
    .regular ⟨.polynomial 24,[968,
    956,
    12],⟨areaIndex (0,3,9),true,(162049/500000)⟩⟩,
    .regular ⟨.polynomial 26,[959,
    958,
    12],⟨areaIndex (0,7,8),true,(350921/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[64,
    931,
    5],⟨areaIndex (1,2,9),true,(9989/31250)⟩⟩,
    .regular ⟨.polynomial 31,[947,
    932,
    15],⟨areaIndex (1,3,9),true,(162049/500000)⟩⟩,
    .regular ⟨.polynomial 32,[197,
    14,
    12],⟨areaIndex (1,4,7),true,(215351/500000)⟩⟩,
    .regular ⟨.polynomial 33,[15,
    934,
    12],⟨areaIndex (1,7,9),true,(74793/200000)⟩⟩,
    .regular ⟨.polynomial 36,[31,
    10,
    895],⟨areaIndex (2,5,8),true,(376791/1000000)⟩⟩]
def state111 : List Endpoint := [⟨areaIndex (2,5,8),true,(376791/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(74793/200000)⟩,
    ⟨areaIndex (1,4,7),true,(215351/500000)⟩,
    ⟨areaIndex (1,3,9),true,(162049/500000)⟩,
    ⟨areaIndex (1,2,9),true,(9989/31250)⟩,
    ⟨areaIndex (0,7,8),true,(350921/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(162049/500000)⟩,
    ⟨areaIndex (0,3,8),true,(1072/3125)⟩] ++ state110
theorem checked111 : replayFast facts clauses state110 steps111 = some state111 := by decide +kernel

def steps112 : List Step := [.regular ⟨.polynomial 37,[29,
    912,
    901],⟨areaIndex (3,4,8),true,(304521/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[30,
    32,
    897],⟨areaIndex (3,5,8),true,(3199/10000)⟩⟩,
    .regular ⟨.polynomial 40,[898,
    11,
    82],⟨areaIndex (5,6,8),true,(7209/20000)⟩⟩,
    .regular ⟨.polynomial 41,[899,
    11,
    29],⟨areaIndex (5,7,8),true,(96827/250000)⟩⟩,
    .regular ⟨.polynomial 2,[961,
    29,
    6,
    932,
    954],⟨areaIndex (2,4,7),true,(111637/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[39,
    901,
    50,
    5,
    944],⟨areaIndex (2,8,9),true,(63889/500000)⟩⟩,
    .regular ⟨.polynomial 7,[950,
    914,
    28,
    5,
    909],⟨areaIndex (1,3,8),true,(75597/500000)⟩⟩,
    .regular ⟨.polynomial 9,[0,
    908,
    52,
    6,
    950],⟨areaIndex (3,8,9),true,(59261/500000)⟩⟩]
def state112 : List Endpoint := [⟨areaIndex (3,8,9),true,(59261/500000)⟩,
    ⟨areaIndex (1,3,8),true,(75597/500000)⟩,
    ⟨areaIndex (2,8,9),true,(63889/500000)⟩,
    ⟨areaIndex (2,4,7),true,(111637/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(96827/250000)⟩,
    ⟨areaIndex (5,6,8),true,(7209/20000)⟩,
    ⟨areaIndex (3,5,8),true,(3199/10000)⟩,
    ⟨areaIndex (3,4,8),true,(304521/1000000)⟩] ++ state111
theorem checked112 : replayFast facts clauses state111 steps112 = some state112 := by decide +kernel

def steps113 : List Step := [.regular ⟨.polynomial 12,[945,
    17,
    944,
    5,
    949],⟨areaIndex (6,8,9),true,(115237/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[10,
    905,
    54,
    17,
    46],⟨areaIndex (7,8,9),true,(136529/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[30,
    918,
    938,
    8,
    936],⟨areaIndex (3,5,7),true,(144333/1000000)⟩⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [8,
    921] ⟨areaIndex (3,5,6),true,(77473/500000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [12,
    922] ⟨areaIndex (2,3,5),true,(16197/100000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[991,
    933,
    129,
    990,
    18,
    931,
    9],⟨areaIndex (6,7,8),true,(82461/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[983,
    29,
    979,
    26,
    21,
    13,
    922],⟨areaIndex (3,6,8),true,(157041/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[973,
    935,
    42,
    84,
    16,
    28,
    23],⟨areaIndex (6,7,9),true,(145579/1000000)⟩⟩]
def state113 : List Endpoint := [⟨areaIndex (6,7,9),true,(145579/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(157041/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(82461/500000)⟩,
    ⟨areaIndex (2,3,5),true,(16197/100000)⟩,
    ⟨areaIndex (3,5,6),true,(77473/500000)⟩,
    ⟨areaIndex (3,5,7),true,(144333/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(136529/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(115237/1000000)⟩] ++ state112
theorem checked113 : replayFast facts clauses state112 steps113 = some state113 := by decide +kernel

def steps114 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[955,
    912,
    61,
    74,
    49,
    5,
    924],⟨areaIndex (3,7,9),true,(109669/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[930,
    918,
    9,
    929,
    4,
    941,
    17],⟨areaIndex (2,5,9),true,(9751/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[931,
    919,
    10,
    930,
    7,
    46,
    14],⟨areaIndex (5,7,9),true,(157781/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[994,
    983,
    4],⟨areaIndex (0,3,8),true,(343041/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[985,
    984,
    6],⟨areaIndex (0,7,8),true,(175461/500000)⟩⟩,
    .regular ⟨.polynomial 30,[48,
    972,
    9],⟨areaIndex (1,3,5),true,(16379/40000)⟩⟩,
    .regular ⟨.polynomial 33,[39,
    958,
    6],⟨areaIndex (1,7,9),true,(186983/500000)⟩⟩,
    .regular ⟨.polynomial 34,[960,
    959,
    14],⟨areaIndex (1,8,9),true,(301237/1000000)⟩⟩]
def state114 : List Endpoint := [⟨areaIndex (1,8,9),true,(301237/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(186983/500000)⟩,
    ⟨areaIndex (1,3,5),true,(16379/40000)⟩,
    ⟨areaIndex (0,7,8),true,(175461/500000)⟩,
    ⟨areaIndex (0,3,8),true,(343041/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(157781/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(9751/62500)⟩,
    ⟨areaIndex (3,7,9),true,(109669/1000000)⟩] ++ state113
theorem checked114 : replayFast facts clauses state113 steps114 = some state114 := by decide +kernel

def steps115 : List Step := [.regular ⟨.polynomial 35,[18,
    945,
    925],⟨areaIndex (2,4,8),true,(156889/500000)⟩⟩,
    .regular ⟨.polynomial 36,[19,
    7,
    921],⟨areaIndex (2,5,8),true,(188397/500000)⟩⟩,
    .regular ⟨.polynomial 37,[18,
    938,
    927],⟨areaIndex (3,4,8),true,(152261/500000)⟩⟩,
    .regular ⟨.polynomial 38,[19,
    58,
    923],⟨areaIndex (3,5,8),true,(319901/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[929,
    151,
    19],⟨areaIndex (4,6,8),true,(158873/500000)⟩⟩,
    .regular ⟨.polynomial 40,[925,
    38,
    20],⟨areaIndex (5,6,8),true,(360451/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[926,
    11,
    20],⟨areaIndex (5,7,8),true,(38731/100000)⟩⟩,
    .regular ⟨.polynomial 0,[974,
    932,
    7],⟨areaIndex (1,4,9),false,(498371/1000000)⟩⟩]
def state115 : List Endpoint := [⟨areaIndex (1,4,9),false,(498371/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(38731/100000)⟩,
    ⟨areaIndex (5,6,8),true,(360451/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(158873/500000)⟩,
    ⟨areaIndex (3,5,8),true,(319901/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(152261/500000)⟩,
    ⟨areaIndex (2,5,8),true,(188397/500000)⟩,
    ⟨areaIndex (2,4,8),true,(156889/500000)⟩] ++ state114
theorem checked115 : replayFast facts clauses state114 steps115 = some state115 := by decide +kernel

def steps116 : List Step := [.regular ⟨.polynomial 1,[971,
    928,
    8],⟨areaIndex (1,5,9),false,(75357/125000)⟩⟩,
    .regular ⟨.polynomial 3,[109,
    977,
    82,
    26,
    987],⟨areaIndex (1,2,8),true,(149503/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[991,
    17,
    11,
    962,
    950],⟨areaIndex (1,3,7),true,(105447/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    931,
    11,
    9,
    974],⟨areaIndex (2,8,9),true,(127779/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[13,
    932,
    12,
    17,
    3],⟨areaIndex (7,8,9),true,(13653/100000)⟩⟩,
    .regular ⟨.polynomial 15,[24,
    945,
    965,
    9,
    963],⟨areaIndex (3,5,7),true,(72167/500000)⟩⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [13,
    951] ⟨areaIndex (2,3,4),true,(30819/200000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [13,
    949] ⟨areaIndex (2,3,5),true,(40493/250000)⟩]
def state116 : List Endpoint := [⟨areaIndex (2,3,5),true,(40493/250000)⟩,
    ⟨areaIndex (2,3,4),true,(30819/200000)⟩,
    ⟨areaIndex (3,5,7),true,(72167/500000)⟩,
    ⟨areaIndex (7,8,9),true,(13653/100000)⟩,
    ⟨areaIndex (2,8,9),true,(127779/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(105447/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(149503/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(75357/125000)⟩] ++ state115
theorem checked116 : replayFast facts clauses state115 steps116 = some state116 := by decide +kernel

def steps117 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[979,
    936,
    16,
    98,
    18,
    950],⟨areaIndex (3,5,9),false,(62889/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[954,
    942,
    33,
    953,
    1,
    965,
    15],⟨areaIndex (2,5,9),true,(156017/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[955,
    943,
    34,
    954,
    4,
    70,
    11],⟨areaIndex (5,7,9),true,(78891/500000)⟩⟩,
    .regular ⟨.polynomial 36,[7,
    1,
    939],⟨areaIndex (2,5,8),true,(94199/250000)⟩⟩,
    .regular ⟨.polynomial 41,[940,
    1,
    7],⟨areaIndex (5,7,8),true,(24207/62500)⟩⟩,
    .regular ⟨.polynomial 5,[11,
    941,
    21,
    1,
    984],⟨areaIndex (2,8,9),true,(6389/50000)⟩⟩,
    .regular ⟨.polynomial 13,[23,
    942,
    22,
    3,
    13],⟨areaIndex (7,8,9),true,(136531/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[8,
    955,
    975,
    20,
    973],⟨areaIndex (3,4,7),true,(137369/1000000)⟩⟩]
def state117 : List Endpoint := [⟨areaIndex (3,4,7),true,(137369/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(136531/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(6389/50000)⟩,
    ⟨areaIndex (5,7,8),true,(24207/62500)⟩,
    ⟨areaIndex (2,5,8),true,(94199/250000)⟩,
    ⟨areaIndex (5,7,9),true,(78891/500000)⟩,
    ⟨areaIndex (2,5,9),true,(156017/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(62889/200000)⟩] ++ state116
theorem checked117 : replayFast facts clauses state116 steps117 = some state117 := by decide +kernel

def steps118 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[1026,
    968,
    164,
    1025,
    27,
    966,
    3],⟨areaIndex (6,7,8),true,(164923/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[1007,
    969,
    76,
    118,
    26,
    62,
    6],⟨areaIndex (6,7,9),true,(7279/50000)⟩⟩,
    .regular ⟨.polynomial 26,[1015,
    1014,
    1],⟨areaIndex (0,7,8),true,(350923/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[68,
    987,
    1],⟨areaIndex (1,7,9),true,(373967/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[6,
    973,
    953],⟨areaIndex (2,4,8),true,(15689/50000)⟩⟩,
    .regular ⟨.polynomial 36,[7,
    11,
    949],⟨areaIndex (2,5,8),true,(376797/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[950,
    11,
    7],⟨areaIndex (5,7,8),true,(387313/1000000)⟩⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [3,
    112] ⟨areaIndex (1,7,8),true,(87059/500000)⟩]
def state118 : List Endpoint := [⟨areaIndex (1,7,8),true,(87059/500000)⟩,
    ⟨areaIndex (5,7,8),true,(387313/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(376797/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(15689/50000)⟩,
    ⟨areaIndex (1,7,9),true,(373967/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(350923/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(7279/50000)⟩,
    ⟨areaIndex (6,7,8),true,(164923/1000000)⟩] ++ state117
theorem checked118 : replayFast facts clauses state117 steps118 = some state118 := by decide +kernel

def steps119 : List Step := [.support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [3,
    969] ⟨areaIndex (2,3,4),true,(9631/62500)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [3,
    967] ⟨areaIndex (2,3,5),true,(161973/1000000)⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[997,
    954,
    34,
    116,
    134,
    0,
    985],⟨areaIndex (2,3,9),true,(115547/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[1003,
    967,
    3,
    32,
    962],⟨areaIndex (1,3,8),true,(30239/200000)⟩⟩,
    .regular ⟨.polynomial 15,[2,
    968,
    988,
    32,
    986],⟨areaIndex (3,5,7),true,(28867/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[1000,
    957,
    37,
    119,
    26,
    0,
    969],⟨areaIndex (3,7,9),true,(10967/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[975,
    963,
    54,
    974,
    2,
    1005],⟨areaIndex (1,8,9),false,(546693/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[976,
    964,
    55,
    975,
    2,
    91,
    8],⟨areaIndex (5,7,9),true,(157783/1000000)⟩⟩]
def state119 : List Endpoint := [⟨areaIndex (5,7,9),true,(157783/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(546693/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(10967/100000)⟩,
    ⟨areaIndex (3,5,7),true,(28867/200000)⟩,
    ⟨areaIndex (1,3,8),true,(30239/200000)⟩,
    ⟨areaIndex (2,3,9),true,(115547/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(161973/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(9631/62500)⟩] ++ state118
theorem checked119 : replayFast facts clauses state118 steps119 = some state119 := by decide +kernel

def steps120 : List Step := [.regular ⟨.polynomial 41,[960,
    0,
    17],⟨areaIndex (5,7,8),true,(193657/500000)⟩⟩,
    .regular ⟨.polynomial 11,[1009,
    1001,
    206,
    1002,
    2],⟨areaIndex (1,4,6),true,(151077/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[3,
    57,
    1002,
    1003,
    1046,
    117,
    125],⟨areaIndex (0,5,6),true,(32369/200000)⟩⟩,
    .regular ⟨.polynomial 22,[0,
    1042,
    55],⟨areaIndex (0,3,5),true,(409791/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[2,
    137,
    991],⟨areaIndex (1,2,4),true,(372467/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[3,
    1020,
    90],⟨areaIndex (1,3,4),true,(10003/25000)⟩⟩,
    .regular ⟨.polynomial 32,[4,
    87,
    85],⟨areaIndex (1,4,7),true,(430703/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[1017,
    973,
    0,
    977,
    39],⟨areaIndex (4,5,7),true,(97727/1000000)⟩⟩]
def state120 : List Endpoint := [⟨areaIndex (4,5,7),true,(97727/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(430703/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(10003/25000)⟩,
    ⟨areaIndex (1,2,4),true,(372467/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(409791/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(32369/200000)⟩,
    ⟨areaIndex (1,4,6),true,(151077/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(193657/500000)⟩] ++ state119
theorem checked120 : replayFast facts clauses state119 steps120 = some state120 := by decide +kernel

def steps121 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[1030,
    992,
    99,
    141,
    1,
    67,
    0],⟨areaIndex (4,6,7),true,(1803/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[986,
    974,
    65,
    985,
    5,
    1044,
    124],⟨areaIndex (0,5,9),true,(202351/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[1035,
    0,
    970],⟨areaIndex (0,5,8),true,(388351/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[9,
    92,
    2],⟨areaIndex (1,4,7),true,(26919/62500)⟩⟩,
    .regular ⟨.polynomial 42,[82,
    982,
    2,
    988,
    35],⟨areaIndex (0,4,9),true,(77851/500000)⟩⟩,
    .regular ⟨.polynomial 45,[1038,
    0,
    978],⟨areaIndex (0,4,8),true,(170851/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[15,
    69,
    1014,
    1015,
    1059,
    0,
    1],⟨areaIndex (0,4,6),true,(72987/500000)⟩⟩]
def state121 : List Endpoint := [⟨areaIndex (0,4,6),true,(72987/500000)⟩,
    ⟨areaIndex (0,4,8),true,(170851/500000)⟩,
    ⟨areaIndex (0,4,9),true,(77851/500000)⟩,
    ⟨areaIndex (1,4,7),true,(26919/62500)⟩,
    ⟨areaIndex (0,5,8),true,(388351/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(202351/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(1803/12500)⟩] ++ state120
theorem checked121 : replayFast facts clauses state120 steps121 = some state121 := by decide +kernel

def bounds : List Endpoint := state121

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage45Coordinates.final_holds S ht hg
  have hs := Context16.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed86 S ht hg hbox hs,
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
      clause43_holds S hs,
      clause44_holds S hs,
      clause45_holds S hs,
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
  have h74 := replayFast_sound hs S.domain.area_vars hc h73 checked73
  have h75 := replayFast_sound hs S.domain.area_vars hc h74 checked74
  have h76 := replayFast_sound hs S.domain.area_vars hc h75 checked75
  have h77 := replayFast_sound hs S.domain.area_vars hc h76 checked76
  have h78 := replayFast_sound hs S.domain.area_vars hc h77 checked77
  have h79 := replayFast_sound hs S.domain.area_vars hc h78 checked78
  have h80 := replayFast_sound hs S.domain.area_vars hc h79 checked79
  have h81 := replayFast_sound hs S.domain.area_vars hc h80 checked80
  have h82 := replayFast_sound hs S.domain.area_vars hc h81 checked81
  have h83 := replayFast_sound hs S.domain.area_vars hc h82 checked82
  have h84 := replayFast_sound hs S.domain.area_vars hc h83 checked83
  have h85 := replayFast_sound hs S.domain.area_vars hc h84 checked84
  have h86 := replayFast_sound hs S.domain.area_vars hc h85 checked85
  have h87 := replayFast_sound hs S.domain.area_vars hc h86 checked86
  have h88 := replayFast_sound hs S.domain.area_vars hc h87 checked87
  have h89 := replayFast_sound hs S.domain.area_vars hc h88 checked88
  have h90 := replayFast_sound hs S.domain.area_vars hc h89 checked89
  have h91 := replayFast_sound hs S.domain.area_vars hc h90 checked90
  have h92 := replayFast_sound hs S.domain.area_vars hc h91 checked91
  have h93 := replayFast_sound hs S.domain.area_vars hc h92 checked92
  have h94 := replayFast_sound hs S.domain.area_vars hc h93 checked93
  have h95 := replayFast_sound hs S.domain.area_vars hc h94 checked94
  have h96 := replayFast_sound hs S.domain.area_vars hc h95 checked95
  have h97 := replayFast_sound hs S.domain.area_vars hc h96 checked96
  have h98 := replayFast_sound hs S.domain.area_vars hc h97 checked97
  have h99 := replayFast_sound hs S.domain.area_vars hc h98 checked98
  have h100 := replayFast_sound hs S.domain.area_vars hc h99 checked99
  have h101 := replayFast_sound hs S.domain.area_vars hc h100 checked100
  have h102 := replayFast_sound hs S.domain.area_vars hc h101 checked101
  have h103 := replayFast_sound hs S.domain.area_vars hc h102 checked102
  have h104 := replayFast_sound hs S.domain.area_vars hc h103 checked103
  have h105 := replayFast_sound hs S.domain.area_vars hc h104 checked104
  have h106 := replayFast_sound hs S.domain.area_vars hc h105 checked105
  have h107 := replayFast_sound hs S.domain.area_vars hc h106 checked106
  have h108 := replayFast_sound hs S.domain.area_vars hc h107 checked107
  have h109 := replayFast_sound hs S.domain.area_vars hc h108 checked108
  have h110 := replayFast_sound hs S.domain.area_vars hc h109 checked109
  have h111 := replayFast_sound hs S.domain.area_vars hc h110 checked110
  have h112 := replayFast_sound hs S.domain.area_vars hc h111 checked111
  have h113 := replayFast_sound hs S.domain.area_vars hc h112 checked112
  have h114 := replayFast_sound hs S.domain.area_vars hc h113 checked113
  have h115 := replayFast_sound hs S.domain.area_vars hc h114 checked114
  have h116 := replayFast_sound hs S.domain.area_vars hc h115 checked115
  have h117 := replayFast_sound hs S.domain.area_vars hc h116 checked116
  have h118 := replayFast_sound hs S.domain.area_vars hc h117 checked117
  have h119 := replayFast_sound hs S.domain.area_vars hc h118 checked118
  have h120 := replayFast_sound hs S.domain.area_vars hc h119 checked119
  have h121 := replayFast_sound hs S.domain.area_vars hc h120 checked120
  have h122 := replayFast_sound hs S.domain.area_vars hc h121 checked121
  exact h122

theorem bound1501 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,2,3),true,(3479/31250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1531 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,5,9),true,(256689/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1579 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,5,6),true,(161529/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1598 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,7,9),true,(99289/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1614 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,6,9),true,(76107/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1622 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,3,9),true,(162049/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1628 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,2,9),true,(9989/31250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1631 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,3,9),true,(162049/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1657 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,6,8),true,(157041/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1666 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,3,8),true,(343041/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1670 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,3,5),true,(16379/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1672 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,8,9),true,(301237/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1675 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,4,8),true,(152261/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1676 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,5,8),true,(319901/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1677 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (4,6,8),true,(158873/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1679 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,6,8),true,(360451/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1713 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,4,7),true,(137369/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1718 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,7,8),true,(350923/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1720 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,7,9),true,(373967/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1721 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,4,8),true,(15689/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1722 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,5,8),true,(376797/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1725 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,7,8),true,(87059/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1726 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,3,4),true,(9631/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1727 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,3,5),true,(161973/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1728 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,3,9),true,(115547/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1729 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,3,8),true,(30239/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1731 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,7,9),true,(10967/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1732 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,8,9),false,(546693/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1733 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,7,9),true,(157783/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1734 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,7,8),true,(193657/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1738 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,5,6),true,(32369/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1741 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,3,5),true,(409791/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1743 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,2,4),true,(372467/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1744 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,3,4),true,(10003/25000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1748 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (4,6,7),true,(1803/12500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1751 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,5,8),true,(388351/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1752 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,4,7),true,(26919/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1755 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,4,8),true,(170851/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1756 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,4,6),true,(72987/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage45Areas
