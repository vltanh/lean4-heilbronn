module

public import Heilbronn.Ten.EightBoundary.SideLinePlacement
public import Heilbronn.Ten.EightBoundary.Tables.Geometry

/-!
# Shared arithmetic domains for the same-side 4/4 line class

The last affine factors use the two opposite contact clearances along
`OP`. The square rotations and reflections in the case trees are expressed
by the induced cyclic permutations.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.EightBoundary.Tables

open Heilbronn.Nine.RadialCatalogue
open Cert Cert.Expr

section SideFour

variable {a b c d e f g h : ℝ} {O P : Point}
local notation "V" => octagon a b c d e f g h
local notation "Q" => eightConfig a b c d e f g h O P
local notation "X" => literalCoordinates a b c d e f g h O P
local notation "z" => unitCoordinates X

theorem sideFour_pos {i : Fin 8} (hline : lineWord V O P = LineClass.sideFour.word)
    (hi : 4 ≤ i.val) : 0 < sarea O P (V i) := by
  apply lineWord_true.1
  rw [hline]
  exact (by decide : ∀ i : Fin 8, 4 ≤ i.val → LineClass.sideFour.word i = true) _ hi

theorem sideFour_neg {i : Fin 8} (hmin : 93 / 2000 ≤ minTriangleArea Q)
    (hline : lineWord V O P = LineClass.sideFour.word) (hi : i.val < 4) :
    sarea O P (V i) < 0 := by
  have hpos := (show (0 : ℝ) < 93 / 2000 by norm_num).trans_le hmin
  apply (lineWord_false (nonzero_line_at_contacts hpos i)).1
  rw [hline]
  exact (by decide : ∀ i : Fin 8, i.val < 4 → LineClass.sideFour.word i = false) _ hi

theorem sameSide_affineFactor_nonneg (B : BoundaryBounds a b c d e f g h)
    (hmin : 93 / 2000 ≤ minTriangleArea Q) (hO : O ∈ unitSquare) (hP : P ∈ unitSquare)
    (hline : lineWord V O P = LineClass.sideFour.word) (i : ℕ) (hi : i < 40) :
    0 ≤ (affineFactor .sameSide i).eval z := by
  by_cases hlo : i < 36
  · exact base_affineFactor_nonneg B hmin hO hP .sameSide i hlo
  have sa := sarea_le_of_le_min_of_neg (by norm_num) hmin 8 9 0
    (sideFour_neg hmin hline (i := 0) (by decide))
  have sd := sarea_le_of_le_min_of_neg (by norm_num) hmin 8 9 3
    (sideFour_neg hmin hline (i := 3) (by decide))
  have se := sarea_ge_of_le_min_of_pos (by norm_num) hmin 8 9 4
    (sideFour_pos hline (i := 4) (by decide))
  have sh := sarea_ge_of_le_min_of_pos (by norm_num) hmin 8 9 7
    (sideFour_pos hline (i := 7) (by decide))
  change sarea O P (0, a) ≤ -(2 * (93 / 2000)) at sa
  change sarea O P (1, d) ≤ -(2 * (93 / 2000)) at sd
  change 2 * (93 / 2000) ≤ sarea O P (1, e) at se
  change 2 * (93 / 2000) ≤ sarea O P (0, h) at sh
  have hU := op_horizontal_displacement B hmin
    (sideFour_neg hmin hline (i := 0) (by decide)) (sideFour_pos hline (i := 7) (by decide))
  have hU₀ : 0 ≤ P.1 - O.1 := by linarith only [hU]
  have hbox := literalCoordinates_mem B hmin hO hP
  have h37 : P.1 - O.1 ≤ 189 / 251 := by
    have ho := (hbox 8).1
    have hp := (hbox 10).2
    norm_num [literalCoordinates, low, high, ell] at ho hp
    linarith only [ho, hp]
  have hEA : e - a ≤ 189 / 251 := by
    linarith only [(B.offsets a (by simp [cornerOffsets])).1,
      (B.offsets (1 - e) (by simp [cornerOffsets])).1]
  have hHD : h - d ≤ 189 / 251 := by
    linarith only [(B.offsets d (by simp [cornerOffsets])).1,
      (B.offsets (1 - h) (by simp [cornerOffsets])).1]
  have eEA : sarea O P (1, e) - sarea O P (0, a) =
      (e - a) * (P.1 - O.1) - (P.2 - O.2) := by unfold sarea; ring
  have eHD : sarea O P (0, h) - sarea O P (1, d) =
      (h - d) * (P.1 - O.1) + (P.2 - O.2) := by unfold sarea; ring
  have h38 := mul_le_mul_of_nonneg_right hEA hU₀
  have h39 := mul_le_mul_of_nonneg_right hHD hU₀
  interval_cases i <;> norm_num [affineFactor, ell, threshold, displacementX, displacementY,
    literalCoordinates] <;> linarith only [hU, h37, h38, h39, sa, sd, se, sh, eEA, eHD]

end SideFour

end Heilbronn.Ten.EightBoundary.Tables

namespace Heilbronn.Ten.EightBoundary

open Heilbronn.Nine.RadialCatalogue

/-- A symmetry preserving the 4/4 representative transports its hypotheses
and changes the cyclic labels by the induced permutation. -/
theorem sideFour_reorient (refl rev : Bool) (r : Fin 4)
    (hword : lineWordAct refl rev r LineClass.sideFour.word = LineClass.sideFour.word)
    {a b c d e f g h : ℝ} {O P : Point} (hA : EightAnchors a b c d e f g h)
    (hO : InOpenSquare O) (hP : InOpenSquare P)
    (hmin : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O P))
    (hline : lineWord (octagon a b c d e f g h) O P = LineClass.sideFour.word) :
    ∃ (a' b' c' d' e' f' g' h' : ℝ),
      let φ := symOf refl r
      let O' := φ.apply (if rev then P else O)
      let P' := φ.apply (if rev then O else P)
      EightAnchors a' b' c' d' e' f' g' h' ∧
        InOpenSquare O' ∧ InOpenSquare P' ∧
        93 / 2000 ≤ minTriangleArea (eightConfig a' b' c' d' e' f' g' h' O' P') ∧
        lineWord (octagon a' b' c' d' e' f' g' h') O' P' = LineClass.sideFour.word ∧
        ∀ i, octagon a' b' c' d' e' f' g' h' i =
          φ.apply (octagon a b c d e f g h (labelPerm refl r i)) := by
  obtain ⟨a', b', c', d', e', f', g', h', σ, hA', hoct, heq⟩ :=
    eightConfig_symmetry refl rev r (O := O) (Q := P) hA
  let φ := symOf refl r
  let O' := φ.apply (if rev then P else O)
  let P' := φ.apply (if rev then O else P)
  have hO' : InOpenSquare O' := by dsimp only [O']; split <;> first | exact hP.apply φ | exact hO.apply φ
  have hP' : InOpenSquare P' := by dsimp only [P']; split <;> first | exact hO.apply φ | exact hP.apply φ
  have hm' : 93 / 2000 ≤ minTriangleArea (eightConfig a' b' c' d' e' f' g' h' O' P') := by
    change 93 / 2000 ≤ minTriangleArea
      (eightConfig a' b' c' d' e' f' g' h' (φ.apply (if rev then P else O)) (φ.apply (if rev then O else P)))
    rwa [heq, SquareSymmetry.minTriangleArea_comp, minTriangleArea_comp_perm]
  have hnz := nonzero_line_at_contacts ((by norm_num : (0 : ℝ) < 93 / 2000).trans_le hmin)
  have ht := lineWord_transform hnz refl rev r hoct
  rw [hline, hword] at ht
  exact ⟨a', b', c', d', e', f', g', h', hA', hO', hP', hm', ht, hoct⟩

end Heilbronn.Ten.EightBoundary
