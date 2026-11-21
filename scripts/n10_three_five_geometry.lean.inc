module

public import Heilbronn.Ten.EightBoundary.Tables.ThreeFive
public import Heilbronn.Ten.EightBoundary.Tables.Geometry
public import Heilbronn.Ten.EightBoundary.TriangleCaps
public import Heilbronn.Ten.EightBoundary.ThreeFivePlacement
public import Heilbronn.Common.SignTable

/-!
# Geometry of the ten three-five rows

The base signs of Section 1 of `n10/hand/N8_THREE_FIVE.md` and the
row signs give all directed clearances, occupancies and diagonal
separations in the ten polynomial contradictions.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.EightBoundary.Tables.ThreeFive

open Cover (SFact)
open Cert Cert.Expr

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def Holds (Q : Fin 10 → Point) (fact : SFact) : Prop :=
  fact.Holds fun i => Q (Fin.ofNat 10 i)

abbrev SignsHold (Q : Fin 10 → Point) (facts : List SFact) : Prop :=
  Cover.AllHold (Holds Q) facts

/-- The base sign catalogue of Section 1, in increasing triangle order. -/
def baseSigns : List SFact := $BASESIGNLIST

private def splitTriples : Fin 8 → ℕ × ℕ × ℕ := ![$SPLITS]

private def branches : Fin 10 → List (Fin 8 × Bool) := ![
  $BRANCHES]

private def rowSigns (row : Fin 10) : List SFact :=
  (branches row).map fun (i, s) => (splitTriples i, s)

private theorem branch_cover :
    ∀ w : Fin 8 → Bool, ∃ row : Fin 10, ∀ f ∈ branches row, w f.1 = f.2 := by
  intro w
$COVER

section Rows

variable {a b c d e f g h : ℝ} {O P : Point}
local notation "Q" => eightConfig a b c d e f g h O P
local notation "z" => unitCoordinates (literalCoordinates a b c d e f g h O P)

variable (hA : EightAnchors a b c d e f g h)
  (hmin : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O P))
  (hO : O ∈ unitSquare) (hP : P ∈ unitSquare)

include hA hmin hO hP

$ROWS

/-- The ten rows exclude the three-five placement with the base determinant
signs. The signs at the eight branch triangles are split exhaustively. -/
theorem threeFive_false (hBasic : SignsHold Q baseSigns) : False := by
  have B := boundaryBounds_of_min hA hmin
  have h36 := op_horizontal_displacement B hmin
    (by rw [sarea_cycle (0, a) O P]; exact hBasic ((0, 8, 9), false) (by decide))
    (by rw [sarea_cycle (0, h) O P]; exact hBasic ((7, 8, 9), true) (by decide))
  have hL36 : 0 ≤ (affineFactor .threeFive 36).eval z := by
    norm_num [affineFactor, displacementX, literalCoordinates]
    linarith only [h36]
  have h37₁ := sarea_ge_of_le_min_of_pos (by norm_num) hmin 0 4 8
    (hBasic ((0, 4, 8), true) (by decide))
  have h37₂ := sarea_ge_of_le_min_of_pos (by norm_num) hmin 4 7 8
    (hBasic ((4, 7, 8), true) (by decide))
  have h37₃ := sarea_le_of_le_min_of_neg (by norm_num) hmin 0 7 8
    (hBasic ((0, 7, 8), false) (by decide))
  have hsplit := sarea_add_sarea_add_sarea (Q 0) (Q 4) (Q 7) O
  have h37S : sarea (Q 0) (Q 4) (Q 7) = h - a := by
    change sarea (0, a) (1, e) (0, h) = _
    unfold sarea
    ring
  have h37T : sarea (Q 7) (Q 0) O = -sarea (Q 0) (Q 7) O := sarea_swap₁₂ _ _ _
  have hL37 : 0 ≤ (affineFactor .threeFive 37).eval z := by
    norm_num [affineFactor, span, threshold, literalCoordinates]
    change 2 * (93 / 2000) ≤ sarea (Q 0) (Q 4) O at h37₁
    change 2 * (93 / 2000) ≤ sarea (Q 4) (Q 7) O at h37₂
    change sarea (Q 0) (Q 7) O ≤ -(2 * (93 / 2000)) at h37₃
    linarith only [h37₁, h37₂, h37₃, hsplit, h37S, h37T]
  classical
  let D (i : Fin 8) : ℝ :=
    let t := splitTriples i
    sarea (Q (Fin.ofNat 10 t.1)) (Q (Fin.ofNat 10 t.2.1)) (Q (Fin.ofNat 10 t.2.2))
  let w (i : Fin 8) := decide (0 < D i)
  have hD (i : Fin 8) : D i ≠ 0 := by
    have hp : 0 < minTriangleArea Q := lt_of_lt_of_le (by norm_num) hmin
    dsimp [D]
    exact sarea_ne_zero_of_min_pos hp _ _ _
      (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  obtain ⟨row, hrow⟩ := branch_cover w
  have hbranch : SignsHold Q (rowSigns row) := by
    intro sign hsign
    obtain ⟨⟨i, sg⟩, hi, rfl⟩ := List.mem_map.mp hsign
    have hw := hrow (i, sg) hi
    change decide (0 < D i) = sg at hw
    cases sg
    · have hn := of_decide_eq_false hw
      exact lt_of_le_of_ne (le_of_not_gt hn) (hD i)
    · exact of_decide_eq_true hw
  fin_cases row
$APPLY

end Rows

/-- All signed factors in the three-five case come from the convex octagon,
its interior points, the two line arcs, and the proved placements. -/
theorem threeFive_excluded {a b c d e f g h : ℝ} {O P : Point}
    (hA : EightAnchors a b c d e f g h) (hO : InOpenSquare O) (hP : InOpenSquare P)
    (hmin : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O P))
    (hline : lineWord (octagon a b c d e f g h) O P = LineClass.threeFive.word) : False := by
  apply threeFive_false hA hmin hO.mem hP.mem
  have placement := threeFivePlacement hA hO hP hmin hline
  have convex := octagon_convex hA
  have Oin := eightConfig_first_inPolygon hA hO hmin
  have Pin := eightConfig_second_inPolygon hA hP hmin
  have hnz := nonzero_line_at_contacts ((by norm_num : (0 : ℝ) < 93 / 2000).trans_le hmin)
  have positiveOP (i : Fin 8) (hi : LineClass.threeFive.word i = true) :
      0 < sarea (octagon a b c d e f g h i) O P := by
    rw [← sarea_cycle]
    exact lineWord_true.1 ((congrFun hline i).trans hi)
  have negativeOP (i : Fin 8) (hi : LineClass.threeFive.word i = false) :
      sarea (octagon a b c d e f g h i) O P < 0 := by
    rw [← sarea_cycle]
    exact (lineWord_false (hnz i)).1 ((congrFun hline i).trans hi)
  intro fact hf
  simp only [baseSigns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with $PATTERN
$BASEPROOFS

end Heilbronn.Ten.EightBoundary.Tables.ThreeFive
