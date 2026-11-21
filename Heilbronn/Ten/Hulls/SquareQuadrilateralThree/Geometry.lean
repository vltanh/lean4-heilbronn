module

public import Heilbronn.Ten.Hulls.QuadrilateralThree.Spread

/-! The mesh and subquadrilateral spread factors of the square capacity proof. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SquareQuadrilateralThree

open QuadrilateralThree
open Heilbronn.Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)
open Heilbronn.Nine.CornerFamilies (MeshLabelled mesh_ccw mesh_ineq
  mesh_connector_identities mesh_plucker_identities)

/-- The three connectors and each ear's complement in the seven-face mesh. -/
theorem mesh_costs {P : Fin 7 → Point} (h : Clearance P .square)
    (a b c x y z : Fin 7) (hinj : Function.Injective ![a, b, c, x, y, z])
    (hp : 0 < sarea (P a) (P b) (P c))
    (hm : MeshLabelled (P a) (P b) (P c) (P x) (P y) (P z)) :
    let s := Threshold.square.real
    let A := P a
    let B := P b
    let C := P c
    let X := P x
    let Y := P y
    let Z := P z
    (4427 / 500 - 4) * s ≤ sarea A Z Y + sarea B X Z + sarea C Y X ∧
    (4427 / 500 - 1) * s ≤ sarea A B C - sarea A B Z ∧
    (4427 / 500 - 1) * s ≤ sarea A B C - sarea B C X ∧
    (4427 / 500 - 1) * s ≤ sarea A B C - sarea C A Y := by
  dsimp only
  let s := Threshold.square.real
  let A := P a
  let B := P b
  let C := P c
  let X := P x
  let Y := P y
  let Z := P z
  let Q : Fin 6 → Point := ![A, B, C, X, Y, Z]
  have hsub : Threshold.square.half ≤ minTriangleArea Q :=
    min_sub h _ ![a, b, c, x, y, z] (by decide) hinj (by intro i; fin_cases i <;> rfl)
  have positive (i j k : Fin 6) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
      (hs : 0 < sarea (Q i) (Q j) (Q k)) :
      s ≤ sarea (Q i) (Q j) (Q k) := by
    have ht := two_le_abs (area_of_le_min hsub i j k hij hjk hik)
    rw [Threshold.half_eq, abs_of_pos hs] at ht
    linarith only [ht]
  obtain ⟨heA, heB, heC, ha, hb, hc, hk, huA, huB, huC, hvA, hvB, hvC⟩ := mesh_ccw hp hm
  have hx : s ≤ sarea A B Z := positive 0 1 5 (by decide) (by decide) (by decide) heA
  have hy : s ≤ sarea B C X := positive 1 2 3 (by decide) (by decide) (by decide) heB
  have hz : s ≤ sarea C A Y := positive 2 0 4 (by decide) (by decide) (by decide) heC
  have hl : s ≤ sarea Z X Y := positive 5 3 4 (by decide) (by decide) (by decide) hk
  obtain ⟨h18a, h18b, h18c⟩ := mesh_connector_identities A B C X Y Z
  obtain ⟨h19a, h19b, h19c⟩ := mesh_plucker_identities A B C X Y Z
  have hconnect := mesh_ineq Threshold.square.real_pos hx hy hz
    (positive 0 5 4 (by decide) (by decide) (by decide) ha)
    (positive 1 3 5 (by decide) (by decide) (by decide) hb)
    (positive 2 4 3 (by decide) (by decide) (by decide) hc) hl
    (positive 0 5 3 (by decide) (by decide) (by decide) huA)
    (positive 1 3 4 (by decide) (by decide) (by decide) huB)
    (positive 2 4 5 (by decide) (by decide) (by decide) huC)
    (positive 0 3 4 (by decide) (by decide) (by decide) hvA)
    (positive 1 4 5 (by decide) (by decide) (by decide) hvB)
    (positive 2 5 3 (by decide) (by decide) (by decide) hvC)
    h18a h18b h18c h19a h19b h19c
  have hsqrt : (559 / 250 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hcost : (4427 / 500 - 4 : ℝ) ≤ 3 * ((1 + Real.sqrt 5) / 2) := by
    linarith only [hsqrt]
  have hconn : (4427 / 500 - 4) * s ≤ sarea A Z Y + sarea B X Z + sarea C Y X := (mul_le_mul_of_nonneg_right hcost Threshold.square.real_pos.le).trans hconnect
  have hsum : sarea A B C = sarea A B Z + sarea B C X + sarea C A Y + sarea A Z Y +
      sarea B X Z + sarea C Y X + sarea Z X Y := by
    unfold sarea
    ring
  change (4427 / 500 - 4) * s ≤ sarea A Z Y + sarea B X Z + sarea C Y X ∧
    (4427 / 500 - 1) * s ≤ sarea A B C - sarea A B Z ∧
    (4427 / 500 - 1) * s ≤ sarea A B C - sarea B C X ∧
    (4427 / 500 - 1) * s ≤ sarea A B C - sarea C A Y
  exact ⟨hconn, by linarith only [hconn, hsum, hy, hz, hl],
    by linarith only [hconn, hsum, hx, hz, hl], by linarith only [hconn, hsum, hx, hy, hl]⟩

/-- The signed spread factor across the diagonal AP of the quadrilateral ABPD. -/
theorem abpd_spread {z : ℕ → ℝ} (h : Placement .adjacent z .square) :
    let V := config .adjacent z
    ConvexQuad (V 1) (V 4) (V 3) (V 0) →
    InQuad (V 5) (V 1) (V 4) (V 3) (V 0) →
    InQuad (V 6) (V 1) (V 4) (V 3) (V 0) →
    sarea (V 1) (V 3) (V 5) * sarea (V 1) (V 3) (V 6) < 0 →
    sarea (V 4) (V 0) (V 5) * sarea (V 4) (V 0) (V 6) < 0 →
    6 * Threshold.square.real ≤ sarea (V 0) (V 1) (V 4) + sarea (V 0) (V 4) (V 3) +
      (sarea (V 4) (V 5) (V 6) - sarea (V 0) (V 5) (V 6)) := by
  dsimp only
  intro hquad hQ hR hBD hPA
  let V := config .adjacent z
  let W := 2 * quadArea (V 1) (V 4) (V 3) (V 0)
  have hw : W = sarea (V 0) (V 1) (V 4) + sarea (V 0) (V 4) (V 3) := by
    dsimp [W, quadArea, sarea]
    ring
  have hW : W ≤ 1 := by
    have hbig : 2 * quadArea (V 0) (V 1) (V 2) (V 3) = 1 := hull_area
    have hd : 2 * quadArea (V 0) (V 1) (V 2) (V 3) -
        (sarea (V 0) (V 1) (V 4) + sarea (V 0) (V 4) (V 3)) =
        sarea (V 1) (V 2) (V 4) + sarea (V 2) (V 3) (V 4) := by
      unfold quadArea sarea
      ring
    linarith only [hw, hbig, hd, h.P_in.2.1, h.P_in.2.2.1]
  have hratio : 1 / 11 ≤ Threshold.square.real / W := by
    apply (le_div_iff₀ (mul_pos (by norm_num) hquad.quadArea_pos)).2
    exact (mul_le_mul_of_nonneg_left hW (by norm_num)).trans
      (by simpa using Threshold.square.inv_eleven_lt.le)
  have hsub : Threshold.square.half ≤ minTriangleArea ![V 1, V 4, V 3, V 0, V 5, V 6] :=
    min_sub h.clearance _ ![1, 4, 3, 0, 5, 6] (by decide) (by decide)
      (by intro i; fin_cases i <;> rfl)
  rw [Threshold.half_eq] at hsub
  have hs := (QuadrilateralSpread.abs_diagonal_spread Threshold.square.real_pos hquad hQ hR
    hPA hBD hsub).2 hratio
  have hgap := le_abs_self (sarea (V 0) (V 5) (V 6) - sarea (V 4) (V 5) (V 6))
  change 6 * Threshold.square.real + |sarea (V 0) (V 5) (V 6) - sarea (V 4) (V 5) (V 6)| ≤ W at hs
  rw [hw] at hs
  linarith only [hs, hgap]

end Heilbronn.Ten.SquareQuadrilateralThree
