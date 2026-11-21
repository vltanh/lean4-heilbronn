module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.Setting
public import Heilbronn.Ten.Hulls.QuadrilateralThree.Geometry
public import Heilbronn.Nine.SixBoundary.Hull
public import Heilbronn.Nine.SixBoundary.SixBCommon
public import Heilbronn.Nine.EightBoundary.RadialCatalogue

/-! The heptagon formed by adding the right point to the six contacts. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide

open Nine.SixBoundaryHull (anchor_triples)
open Nine.RadialCatalogue (InPolygon)

def hullLabel : Fin 7 → Fin 10 := ![0,1,2,9,3,4,5]

def hull (a h b c e f : ℝ) (X : Fin 4 → Point) : Fin 7 → Point :=
  cloud a h b c e f X ∘ hullLabel

def virtualHull (a h b c e f : ℝ) : Fin 7 → Point :=
  ![(0,a),(b,0),(c,0),(1,0),(1,e),(f,1),(0,h)]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "U" => virtualHull a h b c e f
local notation "V" => hull a h b c e f X
local notation "W" => cloud a h b c e f X

private theorem hull_label_injective : Function.Injective hullLabel := by decide

private theorem hull_eq_virtual (i : Fin 7) (hi : i ≠ 3) : V i = U i := by
  fin_cases i <;> first | rfl | contradiction

set_option maxHeartbeats 0 in
private theorem virtual_turn (A : NAnchors a h b c e f) (i j k : Fin 7)
    (hij : i ≤ j) (hjk : j ≤ k) : 0 ≤ sarea (U i) (U j) (U k) := by
  rcases hij.eq_or_lt with rfl | hij
  · simp only [sarea_self₁₂,le_refl]
  rcases hjk.eq_or_lt with rfl | hjk
  · simp only [sarea_self₂₃,le_refl]
  obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19⟩ := anchor_triples A
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩ := A
  have ha1 := hah.trans hh
  have hb1 := hbc.trans hc
  have he := ha.trans_le hae
  have hf := hb.trans_le hbf
  have hf1 := hfc.trans_lt hc
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk,Fin.reduceLT,Fin.isValue] at hij ⊢ <;>
    fin_cases k <;> simp only [Fin.reduceFinMk,Fin.reduceLT,Fin.isValue] at hjk ⊢
  all_goals
    first
    | exact t0.le
    | exact t1.le
    | exact t2.le
    | exact t3.le
    | exact t4.le
    | exact t5.le
    | exact t6.le
    | exact t7.le
    | exact t8.le
    | exact t9.le
    | exact t10.le
    | exact t11.le
    | exact t12.le
    | exact t13.le
    | exact t14.le
    | exact t15.le
    | exact t16.le
    | exact t17.le
    | exact t18.le
    | exact t19.le
    | simp [virtualHull,sarea] <;>
      nlinarith only [ha,hh,hah,ha1,hb,hbc,hc,hb1,he,hf,hf1,
        mul_nonneg ha.le (sub_nonneg.mpr hb1.le),mul_nonneg ha.le (sub_nonneg.mpr hc.le),
        mul_nonneg ha.le hf.le,mul_nonneg (ha.trans hah).le hf.le,
        mul_nonneg he.le (sub_nonneg.mpr hf1.le),
        mul_nonneg (sub_nonneg.mpr hb1.le) (ha.trans hah).le,
        mul_nonneg (sub_nonneg.mpr hc.le) (ha.trans hah).le,
        mul_nonneg (sub_nonneg.mpr hb1.le) he.le,mul_nonneg (sub_nonneg.mpr hc.le) he.le]

theorem Setting.hull_convex (S : Setting a h b c e f X) : IsConvexPolygon V := by
  intro i j k hij hjk
  have h0 := S.area_ne (hullLabel i) (hullLabel j) (hullLabel k)
    (hull_label_injective.ne hij.ne) (hull_label_injective.ne hjk.ne)
    (hull_label_injective.ne (hij.trans hjk).ne)
  change sarea (V i) (V j) (V k) ≠ 0 at h0
  apply lt_of_le_of_ne _ h0.symm
  have hweak := virtual_turn S.anchors
  have hS : InTriangle (V 3) (U 4) (U 2) (U 3) := S.right
  by_cases hk : k = 3
  · subst k
    have hj : j ≤ (2 : Fin 7) := by omega
    rw [hull_eq_virtual i (hij.trans hjk).ne,hull_eq_virtual j hjk.ne]
    exact QuadrilateralThree.chord_nonneg hS (hweak i j 4 hij.le (by omega))
      (hweak i j 2 hij.le hj) (hweak i j 3 hij.le hjk.le)
  by_cases hi : i = 3
  · subst i
    have he : (4 : Fin 7) ≤ j := by omega
    rw [hull_eq_virtual j (Ne.symm hij.ne),hull_eq_virtual k (Ne.symm (hij.trans hjk).ne),
      ← sarea_cycle (V 3) (U j) (U k)]
    have left (t : Fin 7) (ht : t ≤ j) : 0 ≤ sarea (U j) (U k) (U t) := by
      rw [sarea_cycle (U t) (U j) (U k)]
      exact hweak t j k ht hjk.le
    exact QuadrilateralThree.chord_nonneg hS (left 4 he) (left 2 (by omega)) (left 3 hij.le)
  by_cases hj : j = 3
  · subst j
    have hi2 : i ≤ (2 : Fin 7) := by omega
    have hk4 : (4 : Fin 7) ≤ k := by omega
    rw [hull_eq_virtual i hi,hull_eq_virtual k hk,sarea_cycle (U k) (U i) (V 3)]
    have mid (t : Fin 7) (ht₁ : i ≤ t) (ht₂ : t ≤ k) : 0 ≤ sarea (U k) (U i) (U t) := by
      rw [sarea_cycle (U t) (U k) (U i),sarea_cycle (U i) (U t) (U k)]
      exact hweak i t k ht₁ ht₂
    exact QuadrilateralThree.chord_nonneg hS (mid 4 (by omega) hk4)
      (mid 2 hi2 (by omega)) (mid 3 hij.le hjk.le)
  rw [hull_eq_virtual i hi,hull_eq_virtual j hj,hull_eq_virtual k hk]
  exact hweak i j k hij.le hjk.le

theorem Setting.upper_split (S : Setting a h b c e f X) {i : Fin 4} (hi : i = 1 ∨ i = 2) :
    InTriangle (X i) (c,0) (1,e) (0,h) ∨ InTriangle (X i) (1,e) (f,1) (0,h) := by
  have hU : InCell a h b c e f (X i) .upper := by rcases hi with rfl | rfl; exacts [S.upperQ,S.upperR]
  have nz : sarea (0,h) (1,e) (X i) ≠ 0 := by
    rcases hi with rfl | rfl
    · exact S.area_ne 5 3 7 (by decide) (by decide) (by decide)
    · exact S.area_ne 5 3 8 (by decide) (by decide) (by decide)
  obtain ⟨hc,he,hf,hh⟩ := hU
  rcases nz.lt_or_gt with hn | hp
  · exact Or.inl ⟨he,by rw [sarea_swap₁₂]; exact neg_pos.mpr hn,hc⟩
  · exact Or.inr ⟨hf,hh,hp⟩

theorem Setting.upper_in_hull (S : Setting a h b c e f X) {i : Fin 4} (hi : i = 1 ∨ i = 2) :
    InPolygon V (X i) := by
  intro j
  rw [finRotate_apply]
  rcases S.upper_split hi with hc | hf
  · exact Nine.SixRadial.inPolygon_of_inTriangle S.hull_convex
      (by decide : (2 : Fin 7) < 4) (by decide : (4 : Fin 7) < 6) hc j
  · exact Nine.SixRadial.inPolygon_of_inTriangle S.hull_convex
      (by decide : (4 : Fin 7) < 5) (by decide : (5 : Fin 7) < 6) hf j

theorem Setting.lower_split (S : Setting a h b c e f X) :
    InTriangle (X 0) (0,a) (b,0) (c,0) ∨ InTriangle (X 0) (0,a) (c,0) (0,h) := by
  obtain ⟨hh,ha,hb,hc⟩ := S.lower
  have hn : sarea (0,a) (c,0) (X 0) ≠ 0 := S.area_ne 0 2 6 (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hn | hp
  · exact Or.inl ⟨ha,hb,by rwa [sarea_swap₁₂,neg_pos]⟩
  · exact Or.inr ⟨hp,hc,hh⟩

theorem Setting.lower_in_hull (S : Setting a h b c e f X) : InPolygon V (X 0) := by
  intro j
  rw [finRotate_apply]
  rcases S.lower_split with ha | hc
  · exact Nine.SixRadial.inPolygon_of_inTriangle S.hull_convex
      (by decide : (0 : Fin 7) < 1) (by decide : (1 : Fin 7) < 2) ha j
  · exact Nine.SixRadial.inPolygon_of_inTriangle S.hull_convex
      (by decide : (0 : Fin 7) < 2) (by decide : (2 : Fin 7) < 6) hc j

theorem Setting.lower_above_CE (S : Setting a h b c e f X) : 0 < sarea (c,0) (1,e) (X 0) := by
  have hA : 0 ≤ sarea (c,0) (1,e) (0,a) := by
    rw [sarea_cycle]
    exact (S.hull_convex 0 2 4 (by decide) (by decide)).le
  have hB : 0 ≤ sarea (c,0) (1,e) (b,0) := by
    rw [sarea_cycle]
    exact (S.hull_convex 1 2 4 (by decide) (by decide)).le
  have hC : 0 ≤ sarea (c,0) (1,e) (c,0) := by rw [sarea_self₁₃]
  have hH : 0 ≤ sarea (c,0) (1,e) (0,h) := (S.hull_convex 2 4 6 (by decide) (by decide)).le
  apply lt_of_le_of_ne _ (S.area_ne 2 3 6 (by decide) (by decide) (by decide)).symm
  rcases S.lower_split with ha | hc
  · exact QuadrilateralThree.chord_nonneg ha hA hB hC
  · exact QuadrilateralThree.chord_nonneg hc hA hC hH

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide
