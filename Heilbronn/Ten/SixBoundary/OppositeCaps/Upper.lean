module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.Coordinates
public import Heilbronn.Ten.SixBoundary.OppositeCaps.EarAreas
public import Heilbronn.Ten.SixBoundary.Relabel
public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Boxes

/-! Ordered upper placements for the ten opposite-side line cases. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps

open Normalization EightBoundary
open Nine.SixBoundary (transpose)
open Nine.SixBoundaryTwoSideUpper (octagonXY)
open TwoLowerSide (physical)

structure UpperPlacement (a h b c e f : ℝ) (X : Fin 4 → Point) : Prop extends Placement a h b c e f X where
  interior : ∀ i, InOpenSquare (X i)
  upperP : InCell a h b c e f (X 0) .upper
  upperQ : InCell a h b c e f (X 1) .upper
  contact_order : e ≤ f
  line_order : 0 < sarea (0,a) (X 0) (X 1)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)

/-- Transposition exchanges the two occupied exterior caps and preserves all areas. -/
theorem Placement.transposed (p : Placement a h b c e f X) :
    Placement b c a h f e (transpose ∘ (X ∘ Equiv.swap 2 3)) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  let Y := transpose ∘ (X ∘ σ)
  have hY (i : Fin 4) : Y i ∈ unitSquare :=
    ⟨(p.square (σ i)).2.2.1,(p.square (σ i)).2.2.2,(p.square (σ i)).1,(p.square (σ i)).2.1⟩
  have hm : 93/2000 ≤ minTriangleArea (sixConfig b c a h f e Y) := by
    simp only [Y,minTriangleArea_transpose]
    exact relabel_clearance p.clearance σ σ.injective
  have hR : sarea (h,0) (1,f) (Y 2) < 0 := by
    change sarea (h,0) (1,f) (transpose (X 3)) < 0
    have hx := p.leftS
    unfold transpose sarea at *
    linarith only [hx]
  have hS : sarea (e,1) (0,c) (Y 3) < 0 := by
    change sarea (e,1) (0,c) (transpose (X 2)) < 0
    have hx := p.rightR
    unfold transpose sarea at *
    linarith only [hx]
  exact ⟨anchors_transpose p.anchors,hY,hm,hR,hS⟩

private theorem order_line (p : Placement a h b c e f X) (hs : ∀ i, InOpenSquare (X i))
    (hP : InCell a h b c e f (X 0) .upper) (hQ : InCell a h b c e f (X 1) .upper) (he : e ≤ f) :
    ∃ Y : Fin 4 → Point, UpperPlacement a h b c e f Y := by
  have hn := p.line_ne 0
  change sarea (X 0) (X 1) (0,a) ≠ 0 at hn
  rw [sarea_cycle (0,a)] at hn
  rcases lt_or_gt_of_ne hn with hp | hp
  · let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    have hh : 0 < sarea (0,a) (X 1) (X 0) := by rw [sarea_swap₂₃]; exact neg_pos.mpr hp
    exact ⟨X ∘ σ,⟨p.anchors,fun i => p.square (σ i),relabel_clearance p.clearance σ σ.injective,
      p.rightR,p.leftS⟩,fun i => hs (σ i),hQ,hP,he,hh⟩
  · exact ⟨X,p,hs,hP,hQ,he,hp⟩

/-- Transpose for the weak contact order, then order the two upper points by APQ. -/
theorem exists_upper_ordered (p : Placement a h b c e f X) (hs : ∀ i, InOpenSquare (X i))
    (hP : InCell a h b c e f (X 0) .upper) (hQ : InCell a h b c e f (X 1) .upper) :
    ∃ (a' h' b' c' e' f' : ℝ) (Y : Fin 4 → Point), UpperPlacement a' h' b' c' e' f' Y := by
  rcases le_total e f with he | he
  · obtain ⟨Y,hY⟩ := order_line p hs hP hQ he
    exact ⟨a,h,b,c,e,f,Y,hY⟩
  · let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    let Y := transpose ∘ (X ∘ σ)
    have hY (i : Fin 4) : InOpenSquare (Y i) :=
      ⟨(hs (σ i)).2.2.1,(hs (σ i)).2.2.2,(hs (σ i)).1,(hs (σ i)).2.1⟩
    obtain ⟨Z,hZ⟩ := order_line p.transposed hY (inCell_transpose hP) (inCell_transpose hQ) he
    exact ⟨b,c,a,h,f,e,Z,hZ⟩

def upperBoxLower : Fin 14 → ℚ :=
  ![31/251,31/251,23343/55000,23343/55000,23343/55000,23343/55000,
    31/251,31/251,31/251,31/251,23343/44000,31/251,31/251,23343/44000]

def upperBoxUpper : Fin 14 → ℚ :=
  ![31657/55000,31657/55000,220/251,220/251,220/251,220/251,
    220/251,220/251,220/251,220/251,1,31657/55000,31657/55000,1]

/-- The first box in every two-upper opposite-side case. -/
theorem Placement.initial_box (p : Placement a h b c e f X)
    (h0 : Nine.RadialCatalogue.InPolygon V (X 0))
    (h1 : Nine.RadialCatalogue.InPolygon V (X 1)) (i : Fin 14) :
    (upperBoxLower i : ℝ) ≤ physical a h b c e f X i ∧
      physical a h b c e f X i ≤ (upperBoxUpper i : ℝ) := by
  let R := X 2
  let S := X 3
  have B := p.projected_bounds
  have ha := B.offsets a (by simp [cornerOffsets])
  have hb := B.offsets b (by simp [cornerOffsets])
  have hc := B.offsets (1-c) (by simp [cornerOffsets])
  have hd := B.offsets R.2 (by simp [cornerOffsets,R])
  have he := B.offsets (1-e) (by simp [cornerOffsets])
  have hf := B.offsets (1-f) (by simp [cornerOffsets])
  have hg := B.offsets S.1 (by simp [cornerOffsets,S])
  have hh := B.offsets (1-h) (by simp [cornerOffsets])
  have hp := p.interior_box 0 h0
  have hq := p.interior_box 1 h1
  change (31/251:ℝ) < (X 0).1 ∧ (X 0).1 < 1-31/251 ∧
    (31/251:ℝ) < (X 0).2 ∧ (X 0).2 < 1-31/251 at hp
  change (31/251:ℝ) < (X 1).1 ∧ (X 1).1 < 1-31/251 ∧
    (31/251:ℝ) < (X 1).2 ∧ (X 1).2 < 1-31/251 at hq
  obtain ⟨hp₀,hp₁,hp₂,hp₃⟩ := hp
  obtain ⟨hq₀,hq₁,hq₂,hq₃⟩ := hq
  obtain ⟨hr,hk⟩ := p.radial_floors
  fin_cases i <;> norm_num [upperBoxLower,upperBoxUpper,physical]
  · exact ⟨ha.1.le,ha.2⟩
  · exact ⟨hb.1.le,hb.2⟩
  · constructor <;> linarith only [hc.1,hc.2]
  · constructor <;> linarith only [he.1,he.2]
  · constructor <;> linarith only [hf.1,hf.2]
  · constructor <;> linarith only [hh.1,hh.2]
  · exact ⟨hp₀.le,by linarith only [hp₁]⟩
  · exact ⟨hp₂.le,by linarith only [hp₃]⟩
  · exact ⟨hq₀.le,by linarith only [hq₁]⟩
  · exact ⟨hq₂.le,by linarith only [hq₃]⟩
  · exact ⟨hr,(p.square 2).2.1⟩
  · exact ⟨hd.1.le,hd.2⟩
  · exact ⟨hg.1.le,hg.2⟩
  · exact ⟨hk,(p.square 3).2.2.2⟩

theorem UpperPlacement.initial_box (p : UpperPlacement a h b c e f X) (i : Fin 14) :
    (upperBoxLower i : ℝ) ≤ physical a h b c e f X i ∧
      physical a h b c e f X i ≤ (upperBoxUpper i : ℝ) :=
  p.toPlacement.initial_box (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ) i

theorem UpperPlacement.line_cases (p : UpperPlacement a h b c e f X) :
    ∃ i j : Fin 8, Crossings V (X 0) (X 1) i j ∧ edgePair i j ∈ upperPairs := by
  exact p.toPlacement.upper_line_cases p.upperP p.upperQ (p.interior 2).2.1 (p.interior 3).2.2.2

private theorem direction_finite :
    ∀ i j : Fin 8, edgePair i j ∈ upperPairs →
      ((j-i).val < (0-i).val ∨ 0=i) → (i,j) ∈ upperPairs := by
  decide +kernel

/-- The condition APQ positive fixes the order of the two crossed edges. -/
theorem UpperPlacement.ordered_line_cases (p : UpperPlacement a h b c e f X) :
    ∃ i j : Fin 8, Crossings V (X 0) (X 1) i j ∧ (i,j) ∈ upperPairs := by
  obtain ⟨i,j,hc,hm⟩ := p.line_cases
  have hpos : 0 < sarea (X 0) (X 1) (V 0) := by
    change 0 < sarea (X 0) (X 1) (0,a)
    rw [sarea_cycle]
    exact p.line_order
  have hw := (hc.signs 0).symm.trans (lineWord_true.mpr hpos)
  exact ⟨i,j,hc,direction_finite i j hm (of_decide_eq_true hw)⟩

end Heilbronn.Ten.SixBoundary.OppositeCaps
