module

public import Heilbronn.Ten.OneCorner.Pentagon.FanBounds
import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.InitialGeometry

/-! The fixed initial orientation list for all forty-two leaves. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.Pentagon

open Cover SignTrace
open Nine.CornerFamilies (mesh_ccw)
open SidePairOppositeCentral (anchorSigns lower_extra_signs)

/-- The printed initial signs in the order O, H, C, D, F, Y, Z, X, P, Q. -/
structure EdgeWord where
  hfp : Bool
  cdp : Bool
  dfp : Bool
  hfq : Bool
  cdq : Bool
  dfq : Bool

def placementSigns (word : EdgeWord) : List SFact := [
  Bracket.fact (0, 1, 2) false, Bracket.fact (0, 1, 3) false, Bracket.fact (0, 1, 4) false,
  Bracket.fact (0, 2, 3) true, Bracket.fact (0, 2, 4) true, Bracket.fact (0, 3, 4) true,
  Bracket.fact (1, 2, 3) true, Bracket.fact (1, 2, 4) true, Bracket.fact (1, 3, 4) true,
  Bracket.fact (2, 3, 4) true, Bracket.fact (0, 1, 5) false, Bracket.fact (0, 1, 6) false,
  Bracket.fact (0, 1, 7) false, Bracket.fact (0, 2, 5) true, Bracket.fact (0, 2, 6) true,
  Bracket.fact (0, 2, 7) true, Bracket.fact (0, 5, 6) true, Bracket.fact (0, 5, 7) false,
  Bracket.fact (0, 6, 7) false, Bracket.fact (1, 2, 5) false, Bracket.fact (1, 2, 6) false,
  Bracket.fact (1, 2, 7) false, Bracket.fact (1, 5, 6) false, Bracket.fact (1, 5, 7) false,
  Bracket.fact (1, 6, 7) true, Bracket.fact (2, 5, 6) true, Bracket.fact (2, 5, 7) true,
  Bracket.fact (2, 6, 7) true, Bracket.fact (5, 6, 7) true, Bracket.fact (1, 3, 5) false,
  Bracket.fact (1, 4, 5) false, Bracket.fact (2, 3, 5) true, Bracket.fact (2, 4, 5) true,
  Bracket.fact (3, 4, 5) true, Bracket.fact (1, 3, 6) false, Bracket.fact (1, 4, 6) false,
  Bracket.fact (2, 3, 6) true, Bracket.fact (2, 4, 6) true, Bracket.fact (3, 4, 6) true,
  Bracket.fact (1, 3, 7) false, Bracket.fact (1, 4, 7) false, Bracket.fact (2, 3, 7) true,
  Bracket.fact (2, 4, 7) true, Bracket.fact (3, 4, 7) true, Bracket.fact (0, 1, 8) false,
  Bracket.fact (0, 2, 8) true, Bracket.fact (1, 2, 8) true, Bracket.fact (1, 4, 8) word.hfp,
  Bracket.fact (2, 3, 8) word.cdp, Bracket.fact (3, 4, 8) word.dfp, Bracket.fact (0, 1, 9) false,
  Bracket.fact (0, 2, 9) true, Bracket.fact (1, 2, 9) true, Bracket.fact (1, 4, 9) word.hfq,
  Bracket.fact (2, 3, 9) word.cdq, Bracket.fact (3, 4, 9) word.dfq, Bracket.fact (0, 3, 6) true,
  Bracket.fact (0, 4, 7) false, Bracket.fact (0, 4, 5) false, Bracket.fact (1, 8, 9) false,
  Bracket.fact (6, 7, 8) true, Bracket.fact (6, 7, 9) true, Bracket.fact (1, 5, 8) true,
  Bracket.fact (2, 5, 8) false, Bracket.fact (1, 5, 9) true, Bracket.fact (2, 5, 9) false,
  Bracket.fact (1, 6, 8) true, Bracket.fact (2, 6, 8) false, Bracket.fact (1, 6, 9) true,
  Bracket.fact (2, 6, 9) false, Bracket.fact (1, 7, 8) true, Bracket.fact (2, 7, 8) false,
  Bracket.fact (1, 7, 9) true, Bracket.fact (2, 7, 9) false
]

abbrev baseSigns := placementSigns ⟨false,true,true,false,true,true⟩

section
variable {h c d f : ℝ} {X Y Z P Q : Point}

local notation "g" => coordinates h c d f X Y Z P Q
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

theorem LowerCore.corner_legs (W : LowerCore h c d f X Y Z P Q) (i : Fin 5) :
    sarea O H (![X,Y,Z,P,Q] i) < 0 ∧ 0 < sarea O C (![X,Y,Z,P,Q] i) := by
  have ⟨h₁,h₂⟩ := W.coordinate_clearance i
  simp [sarea]
  constructor <;> linarith only [h₁,h₂]

theorem LowerCore.placement_signs (W : LowerCore h c d f X Y Z P Q) (huv : Y.2 ≤ Y.1)
    {word : EdgeWord} (hHFP : OrientHolds word.hfp (sarea H F P))
    (hCDP : OrientHolds word.cdp (sarea C D P)) (hDFP : OrientHolds word.dfp (sarea D F P))
    (hHFQ : OrientHolds word.hfq (sarea H F Q))
    (hCDQ : OrientHolds word.cdq (sarea C D Q)) (hDFQ : OrientHolds word.dfq (sarea D F Q)) :
    AllHold (SFact.Holds (physicalPoint g)) (placementSigns word) := by
  have hb := (W.box_affine huv).1
  have ab := anchorSigns W.anchors
  have m := W.lowerMesh
  have y := lower_extra_signs W.anchors m.y_in
  have z := lower_extra_signs W.anchors m.z_in
  have x := lower_extra_signs W.anchors m.x_in
  have hh := W.anchors.1.trans_le W.anchors.2.1
  have hc := W.anchors.2.2.2.1.trans_le W.anchors.2.2.2.2.1
  have hp : 0 < sarea H O C := by simpa [sarea] using mul_pos hh hc
  obtain ⟨_,_,_,hHZY,hOXZ,hCYX,hZXY,hHZX,hOXY,hCYZ,hHXY,hOYZ,hCZX⟩ := mesh_ccw hp W.lower_mesh
  have hYZX : 0 < sarea Y Z X := by rwa [← sarea_cycle Y Z X]
  have hOYX : sarea O Y X < 0 := by rw [sarea_swap₂₃ O X Y, neg_lt_zero]; exact hOXY
  have hOZX : sarea O Z X < 0 := by rw [sarea_swap₂₃ O X Z, neg_lt_zero]; exact hOXZ
  have hHYZ : sarea H Y Z < 0 := by rw [sarea_swap₂₃ H Z Y, neg_lt_zero]; exact hHZY
  have hHYX : sarea H Y X < 0 := by rw [sarea_swap₂₃ H X Y, neg_lt_zero]; exact hHXY
  have hSqP : P ∈ unitSquare := W.square 8
  have hSqQ : Q ∈ unitSquare := W.square 9
  have ⟨odZ,ofX,ofY⟩ := W.fixed_ray_signs hb huv
  simp only [AllHold, placementSigns, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true]
  exact ⟨
    Bracket.fact_intro (0, 1, 2) false (ab.ohc),
    Bracket.fact_intro (0, 1, 3) false (ab.ohd),
    Bracket.fact_intro (0, 1, 4) false (ab.ohf),
    Bracket.fact_intro (0, 2, 3) true (ab.ocd),
    Bracket.fact_intro (0, 2, 4) true (ab.ocf),
    Bracket.fact_intro (0, 3, 4) true (ab.odf),
    Bracket.fact_intro (1, 2, 3) true (ab.hcd),
    Bracket.fact_intro (1, 2, 4) true (ab.hcf),
    Bracket.fact_intro (1, 3, 4) true (ab.hdf),
    Bracket.fact_intro (2, 3, 4) true (ab.cdf),
    Bracket.fact_intro (0, 1, 5) false ((W.corner_legs 1).1),
    Bracket.fact_intro (0, 1, 6) false ((W.corner_legs 2).1),
    Bracket.fact_intro (0, 1, 7) false ((W.corner_legs 0).1),
    Bracket.fact_intro (0, 2, 5) true ((W.corner_legs 1).2),
    Bracket.fact_intro (0, 2, 6) true ((W.corner_legs 2).2),
    Bracket.fact_intro (0, 2, 7) true ((W.corner_legs 0).2),
    Bracket.fact_intro (0, 5, 6) true (hOYZ),
    Bracket.fact_intro (0, 5, 7) false (hOYX),
    Bracket.fact_intro (0, 6, 7) false (hOZX),
    Bracket.fact_intro (1, 2, 5) false (y.1),
    Bracket.fact_intro (1, 2, 6) false (z.1),
    Bracket.fact_intro (1, 2, 7) false (x.1),
    Bracket.fact_intro (1, 5, 6) false (hHYZ),
    Bracket.fact_intro (1, 5, 7) false (hHYX),
    Bracket.fact_intro (1, 6, 7) true (hHZX),
    Bracket.fact_intro (2, 5, 6) true (hCYZ),
    Bracket.fact_intro (2, 5, 7) true (hCYX),
    Bracket.fact_intro (2, 6, 7) true (hCZX),
    Bracket.fact_intro (5, 6, 7) true (hYZX),
    Bracket.fact_intro (1, 3, 5) false (y.2.2.2.2.1),
    Bracket.fact_intro (1, 4, 5) false (y.2.1),
    Bracket.fact_intro (2, 3, 5) true (y.2.2.1),
    Bracket.fact_intro (2, 4, 5) true (y.2.2.2.2.2),
    Bracket.fact_intro (3, 4, 5) true (y.2.2.2.1),
    Bracket.fact_intro (1, 3, 6) false (z.2.2.2.2.1),
    Bracket.fact_intro (1, 4, 6) false (z.2.1),
    Bracket.fact_intro (2, 3, 6) true (z.2.2.1),
    Bracket.fact_intro (2, 4, 6) true (z.2.2.2.2.2),
    Bracket.fact_intro (3, 4, 6) true (z.2.2.2.1),
    Bracket.fact_intro (1, 3, 7) false (x.2.2.2.2.1),
    Bracket.fact_intro (1, 4, 7) false (x.2.1),
    Bracket.fact_intro (2, 3, 7) true (x.2.2.1),
    Bracket.fact_intro (2, 4, 7) true (x.2.2.2.2.2),
    Bracket.fact_intro (3, 4, 7) true (x.2.2.2.1),
    Bracket.fact_intro (0, 1, 8) false ((W.corner_legs 3).1),
    Bracket.fact_intro (0, 2, 8) true ((W.corner_legs 3).2),
    Bracket.fact_intro (1, 2, 8) true (W.upperP),
    Bracket.fact_intro (1, 4, 8) word.hfp (hHFP),
    Bracket.fact_intro (2, 3, 8) word.cdp hCDP,
    Bracket.fact_intro (3, 4, 8) word.dfp (hDFP),
    Bracket.fact_intro (0, 1, 9) false ((W.corner_legs 4).1),
    Bracket.fact_intro (0, 2, 9) true ((W.corner_legs 4).2),
    Bracket.fact_intro (1, 2, 9) true (W.upperQ),
    Bracket.fact_intro (1, 4, 9) word.hfq (hHFQ),
    Bracket.fact_intro (2, 3, 9) word.cdq hCDQ,
    Bracket.fact_intro (3, 4, 9) word.dfq (hDFQ),
    Bracket.fact_intro (0, 3, 6) true (odZ),
    Bracket.fact_intro (0, 4, 7) false (ofX),
    Bracket.fact_intro (0, 4, 5) false (ofY),
    Bracket.fact_intro (1, 8, 9) false (W.upper_order),
    Bracket.fact_intro (6, 7, 8) true ((W.lower_upper_zx hb hSqP W.upperP).1),
    Bracket.fact_intro (6, 7, 9) true ((W.lower_upper_zx hb hSqQ W.upperQ).1),
    Bracket.fact_intro (1, 5, 8) true ((lower_upper_signs W.anchors m.y_in hSqP W.upperP).1),
    Bracket.fact_intro (2, 5, 8) false ((lower_upper_signs W.anchors m.y_in hSqP W.upperP).2),
    Bracket.fact_intro (1, 5, 9) true ((lower_upper_signs W.anchors m.y_in hSqQ W.upperQ).1),
    Bracket.fact_intro (2, 5, 9) false ((lower_upper_signs W.anchors m.y_in hSqQ W.upperQ).2),
    Bracket.fact_intro (1, 6, 8) true ((lower_upper_signs W.anchors m.z_in hSqP W.upperP).1),
    Bracket.fact_intro (2, 6, 8) false ((lower_upper_signs W.anchors m.z_in hSqP W.upperP).2),
    Bracket.fact_intro (1, 6, 9) true ((lower_upper_signs W.anchors m.z_in hSqQ W.upperQ).1),
    Bracket.fact_intro (2, 6, 9) false ((lower_upper_signs W.anchors m.z_in hSqQ W.upperQ).2),
    Bracket.fact_intro (1, 7, 8) true ((lower_upper_signs W.anchors m.x_in hSqP W.upperP).1),
    Bracket.fact_intro (2, 7, 8) false ((lower_upper_signs W.anchors m.x_in hSqP W.upperP).2),
    Bracket.fact_intro (1, 7, 9) true ((lower_upper_signs W.anchors m.x_in hSqQ W.upperQ).1),
    Bracket.fact_intro (2, 7, 9) false ((lower_upper_signs W.anchors m.x_in hSqQ W.upperQ).2)⟩
theorem Core.base_signs (W : Core h c d f X Y Z P Q) (huv : Y.2 ≤ Y.1) :
    AllHold (SFact.Holds (physicalPoint g)) baseSigns :=
  W.lowerCore.placement_signs huv (word := ⟨false,true,true,false,true,true⟩)
    (by change sarea H F P < 0; rw [sarea_swap₁₂,neg_lt_zero]; exact W.upper_left.2.2.2)
    W.upper_left.2.1 W.upper_left.2.2.1
    (by change sarea H F Q < 0; rw [sarea_swap₁₂,neg_lt_zero]; exact W.upper_right.2.2.2)
    W.upper_right.2.1 W.upper_right.2.2.1


theorem Core.corner_legs (W : Core h c d f X Y Z P Q) (i : Fin 5) :
    sarea O H (![X,Y,Z,P,Q] i) < 0 ∧ 0 < sarea O C (![X,Y,Z,P,Q] i) :=
  W.lowerCore.corner_legs i


end

end Heilbronn.Ten.OneCorner.Pentagon
