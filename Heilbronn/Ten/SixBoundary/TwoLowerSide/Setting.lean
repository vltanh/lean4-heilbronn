module

public import Heilbronn.Ten.SixBoundary.LowerCoordinateBounds
public import Heilbronn.Ten.SixBoundary.UpperCapacity

/-! The six-contact placement with two lower points, one upper point, and
one point on the exterior side of either cap chord. The free points are
allowed on the closed outer square edges. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.TwoLowerSide

open Normalization
open Nine.SixBoundary (transpose)

inductive Side
  | right | left
  deriving DecidableEq

/-- The cap is specified by the sign of its chord, so its square sides
are included while the actual chord is excluded. -/
def Side.outside (u : Side) (h c e f : ℝ) (S : Point) : Prop :=
  match u with
  | .right => sarea (c, 0) (1, e) S < 0
  | .left => sarea (f, 1) (0, h) S < 0

def Side.transpose : Side → Side
  | .right => .left
  | .left => .right

/-- The original square points, before the lower support-cell normalization. -/
structure Placement (a h b c e f : ℝ) (X : Fin 4 → Point) (u : Side) : Prop where
  anchors : NAnchors a h b c e f
  square : ∀ i, X i ∈ unitSquare
  clearance : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X)
  lowerP : InCell a h b c e f (X 0) .lower
  lowerQ : InCell a h b c e f (X 1) .lower
  upperR : InCell a h b c e f (X 2) .upper
  sideS : u.outside h c e f (X 3)

/-- The hypotheses shared by the lower-pair reductions. Exterior and
interior upper points are both allowed above the diagonal. -/
structure LowerData (a h b c e f : ℝ) (X : Fin 4 → Point) : Prop where
  anchors : NAnchors a h b c e f
  square : ∀ i, X i ∈ unitSquare
  clearance : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X)
  lowerP : InCell a h b c e f (X 0) .lower
  lowerQ : InCell a h b c e f (X 1) .lower
  aboveR : 0 < sarea (0,h) (c,0) (X 2)
  aboveS : 0 < sarea (0,h) (c,0) (X 3)

/-- The lower pair may be central or have the first point in the first ear. -/
def NormalLower (a h b c : ℝ) (X : Fin 4 → Point) : Prop :=
  InLowerSupportCell a h b c (X 1) .II ∧
    (InLowerSupportCell a h b c (X 0) .I ∨ InLowerSupportCell a h b c (X 0) .II)

section
variable {a h b c e f : ℝ} {X : Fin 4 → Point} {u : Side}

theorem Placement.transpose (p : Placement a h b c e f X u) :
    Placement b c a h f e (transpose ∘ X) u.transpose := by
  refine ⟨anchors_transpose p.anchors, ?_, ?_, inCell_transpose p.lowerP,
    inCell_transpose p.lowerQ, inCell_transpose p.upperR, ?_⟩
  · intro i
    obtain ⟨h₁, h₂, h₃, h₄⟩ := p.square i
    exact ⟨h₃, h₄, h₁, h₂⟩
  · rw [minTriangleArea_transpose]
    exact p.clearance
  · have hs := p.sideS
    cases u <;> simp only [Side.transpose, Side.outside, Function.comp_apply,
      Nine.SixBoundary.transpose, sarea] at hs ⊢ <;> nlinarith only [hs]

/-- Relabel the two lower points while keeping the upper point and the cap point fixed. -/
theorem Placement.swap (p : Placement a h b c e f X u) :
    Placement a h b c e f (X ∘ Equiv.swap 0 1) u := by
  let V : Fin 4 → Point := X ∘ Equiv.swap 0 1
  have hV0 : V 0 = X 1 := rfl
  have hV1 : V 1 = X 0 := rfl
  have hV2 : V 2 = X 2 := rfl
  have hV3 : V 3 = X 3 := rfl
  change Placement a h b c e f V u
  refine ⟨p.anchors, fun i => p.square _, ?_, ?_, ?_, ?_, ?_⟩
  · have hcfg : sixConfig a h b c e f V =
        sixConfig a h b c e f X ∘ Equiv.swap (6 : Fin 10) 7 := by
      funext i
      fin_cases i <;> rfl
    rw [hcfg, minTriangleArea_comp_perm]
    exact p.clearance
  · rw [hV0]
    exact p.lowerQ
  · rw [hV1]
    exact p.lowerP
  · rw [hV2]
    exact p.upperR
  · rw [hV3]
    exact p.sideS

/-- All three possible support-cell patterns reduce to the two normal ones.
Transposition exchanges the two possible cap locations. -/
theorem Placement.lower_cases (p : Placement a h b c e f X u) :
    ∃ (a' h' b' c' e' f' : ℝ) (X' : Fin 4 → Point) (u' : Side),
      Placement a' h' b' c' e' f' X' u' ∧ NormalLower a' h' b' c' X' := by
  obtain ⟨i, j, hi, hj, he⟩ :=
    lower_pair_support_cells_closed p.anchors p.square p.clearance (by decide) p.lowerP p.lowerQ
  rcases he with rfl | rfl
  · cases j with
    | I => exact ⟨a, h, b, c, e, f, _, u, p.swap, hi, Or.inl hj⟩
    | II => exact ⟨a, h, b, c, e, f, X, u, p, hj, Or.inr hi⟩
    | III =>
      exact ⟨b, c, a, h, f, e, _, u.transpose, p.transpose.swap,
        inLowerSupportCell_transpose hi, Or.inl (inLowerSupportCell_transpose hj)⟩
  · cases i with
    | I => exact ⟨a, h, b, c, e, f, X, u, p, hj, Or.inl hi⟩
    | II => exact ⟨a, h, b, c, e, f, X, u, p, hj, Or.inr hi⟩
    | III =>
      exact ⟨b, c, a, h, f, e, _, u.transpose, p.transpose,
        inLowerSupportCell_transpose hj, Or.inl (inLowerSupportCell_transpose hi)⟩

/-- Relabel the two lower points while keeping both upper points fixed. -/
theorem LowerData.swap (p : LowerData a h b c e f X) :
    LowerData a h b c e f (X ∘ Equiv.swap 0 1) := by
  let V : Fin 4 → Point := X ∘ Equiv.swap 0 1
  have hV0 : V 0 = X 1 := rfl
  have hV1 : V 1 = X 0 := rfl
  have hV2 : V 2 = X 2 := rfl
  have hV3 : V 3 = X 3 := rfl
  change LowerData a h b c e f V
  refine ⟨p.anchors, fun i => p.square _, ?_, ?_, ?_, ?_, ?_⟩
  · have hcfg : sixConfig a h b c e f V =
        sixConfig a h b c e f X ∘ Equiv.swap (6 : Fin 10) 7 := by
      funext i
      fin_cases i <;> rfl
    rw [hcfg, minTriangleArea_comp_perm]
    exact p.clearance
  · rw [hV0]
    exact p.lowerQ
  · rw [hV1]
    exact p.lowerP
  · rw [hV2]
    exact p.aboveR
  · rw [hV3]
    exact p.aboveS

/-- Actual determinants are nonzero at competitive clearance. -/
theorem LowerData.area_abs (p : LowerData a h b c e f X) (i j k : Fin 10)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    93 / 1000 ≤ |sarea (sixConfig a h b c e f X i) (sixConfig a h b c e f X j)
      (sixConfig a h b c e f X k)| := by
  have hp := two_le_abs (area_of_le_min p.clearance i j k hij hjk hik)
  linarith only [hp]

theorem LowerData.area_ne (p : LowerData a h b c e f X) (i j k : Fin 10)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    sarea (sixConfig a h b c e f X i) (sixConfig a h b c e f X j)
      (sixConfig a h b c e f X k) ≠ 0 := by
  intro he
  have h := p.area_abs i j k hij hjk hik
  rw [he, abs_zero] at h
  norm_num at h

/-- Although a cap occupant can be on the outer boundary, a point of
the lower quadrilateral lies in the open square. -/
theorem LowerData.lower_open (p : LowerData a h b c e f X) (i : Fin 4)
    (hi : InCell a h b c e f (X i) .lower) : InOpenSquare (X i) := by
  obtain ⟨ha, hah, hh, hb, hbc, hc, _, _, _, _⟩ := p.anchors
  obtain ⟨hx, hy⟩ := free_coordinates_ge_closed p.anchors p.clearance i (p.square i)
  have hx0 : 0 < (X i).1 := (by norm_num : (0 : ℝ) < 930 / 8963).trans_le hx
  have hy0 : 0 < (X i).2 := (by norm_num : (0 : ℝ) < 930 / 8963).trans_le hy
  have hp : 0 < sarea (c, 0) (0, h) (X i) := hi.2.2.2
  unfold sarea at hp
  refine ⟨hx0, ?_, hy0, ?_⟩
  · by_contra! hn
    nlinarith only [hp, mul_nonneg (ha.trans hah).le (sub_nonneg.mpr hn),
      mul_pos (ha.trans hah) (sub_pos.mpr hc), mul_pos (hb.trans hbc) hy0]
  · by_contra! hn
    nlinarith only [hp, mul_nonneg (hb.trans hbc).le (sub_nonneg.mpr hn),
      mul_pos (hb.trans hbc) (sub_pos.mpr hh), mul_pos (ha.trans hah) hx0]


/-- Actual determinants are nonzero at competitive clearance. -/
theorem Placement.area_abs (p : Placement a h b c e f X u) (i j k : Fin 10)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    93 / 1000 ≤ |sarea (sixConfig a h b c e f X i) (sixConfig a h b c e f X j)
      (sixConfig a h b c e f X k)| := by
  have hp := two_le_abs (area_of_le_min p.clearance i j k hij hjk hik)
  linarith only [hp]

theorem Placement.area_ne (p : Placement a h b c e f X u) (i j k : Fin 10)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    sarea (sixConfig a h b c e f X i) (sixConfig a h b c e f X j)
      (sixConfig a h b c e f X k) ≠ 0 := by
  intro he
  have h := p.area_abs i j k hij hjk hik
  rw [he, abs_zero] at h
  norm_num at h

/-- Although a cap occupant can be on the outer boundary, a point of
the lower quadrilateral lies in the open square. -/
theorem Placement.lower_open (p : Placement a h b c e f X u) (i : Fin 4)
    (hi : InCell a h b c e f (X i) .lower) : InOpenSquare (X i) := by
  obtain ⟨ha, hah, hh, hb, hbc, hc, _, _, _, _⟩ := p.anchors
  obtain ⟨hx, hy⟩ := free_coordinates_ge_closed p.anchors p.clearance i (p.square i)
  have hx0 : 0 < (X i).1 := (by norm_num : (0 : ℝ) < 930 / 8963).trans_le hx
  have hy0 : 0 < (X i).2 := (by norm_num : (0 : ℝ) < 930 / 8963).trans_le hy
  have hp : 0 < sarea (c, 0) (0, h) (X i) := hi.2.2.2
  unfold sarea at hp
  refine ⟨hx0, ?_, hy0, ?_⟩
  · by_contra! hn
    nlinarith only [hp, mul_nonneg (ha.trans hah).le (sub_nonneg.mpr hn),
      mul_pos (ha.trans hah) (sub_pos.mpr hc), mul_pos (hb.trans hbc) hy0]
  · by_contra! hn
    nlinarith only [hp, mul_nonneg (hb.trans hbc).le (sub_nonneg.mpr hn),
      mul_pos (hb.trans hbc) (sub_pos.mpr hh), mul_pos (ha.trans hah) hx0]

end

end Heilbronn.Ten.SixBoundary.TwoLowerSide
