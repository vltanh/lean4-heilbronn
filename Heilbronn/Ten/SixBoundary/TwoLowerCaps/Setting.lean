module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.LowerLines
public import Heilbronn.Ten.SixBoundary.SidePairCases.CapBounds
public import Heilbronn.Ten.SixBoundary.Relabel

/-! The exterior cap placements for two lower points. All square
faces are allowed at exterior points, and the cap chord is strict. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.TwoLowerCaps

open Normalization TwoLowerSide
open Nine.SixBoundary (transpose)

inductive Cap
  | right | top | left
  deriving DecidableEq

def Cap.Outside (u : Cap) (h c e f : ℝ) (Y : Point) : Prop :=
  match u with
  | .right => sarea (c,0) (1,e) Y < 0
  | .top => sarea (1,e) (f,1) Y < 0
  | .left => sarea (f,1) (0,h) Y < 0

def Cap.transpose : Cap → Cap
  | .right => .left
  | .top => .top
  | .left => .right

inductive Model
  | rightTop | leftTop | rightLeft | topTop
  deriving DecidableEq

def Model.first : Model → Cap
  | .rightTop | .rightLeft => .right
  | .leftTop => .left
  | .topTop => .top

def Model.second : Model → Cap
  | .rightTop | .leftTop | .topTop => .top
  | .rightLeft => .left

def Model.transpose : Model → Model
  | .rightTop => .leftTop
  | .leftTop => .rightTop
  | .rightLeft => .rightLeft
  | .topTop => .topTop

/-- A mixed exterior configuration keeps its cap assignments under lower
relabeling. When the side caps are transposed their upper labels exchange. -/
structure Placement (a h b c e f : ℝ) (X : Fin 4 → Point) (m : Model) : Prop where
  lower : LowerData a h b c e f X
  capR : m.first.Outside h c e f (X 2)
  capS : m.second.Outside h c e f (X 3)

variable {a h b c e f : ℝ} {X : Fin 4 → Point} {m : Model}

theorem Cap.Outside.above {u : Cap} {Y : Point}
    (hA : NAnchors a h b c e f) (hY : Y ∈ unitSquare) (hu : u.Outside h c e f Y) :
    0 < sarea (0,h) (c,0) Y := by
  cases u
  · exact (SidePairCases.right_signs hA hY hu).2.2.2.2.2.2
  · exact (SidePairCases.top_signs hA hY hu).2.2.2.2.2.2
  · exact (SidePairCases.left_signs hA hY hu).2.2.2.2.2.2

theorem Cap.Outside.transpose {u : Cap} {Y : Point} (hu : u.Outside h c e f Y) :
    u.transpose.Outside c h f e (Nine.SixBoundary.transpose Y) := by
  cases u <;> simp only [Cap.transpose,Cap.Outside,Nine.SixBoundary.transpose,sarea] at hu ⊢ <;>
    linarith only [hu]

theorem placement (hA : NAnchors a h b c e f) (hS : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (hP : InCell a h b c e f (X 0) .lower) (hQ : InCell a h b c e f (X 1) .lower)
    (hR : m.first.Outside h c e f (X 2)) (hU : m.second.Outside h c e f (X 3)) :
    Placement a h b c e f X m :=
  ⟨⟨hA,hS,hm,hP,hQ,hR.above hA (hS 2),hU.above hA (hS 3)⟩,hR,hU⟩

theorem Placement.swap (p : Placement a h b c e f X m) :
    Placement a h b c e f (X ∘ Equiv.swap 0 1) m :=
  ⟨p.lower.swap,p.capR,p.capS⟩

def Model.upperRelabel (m : Model) : Equiv.Perm (Fin 4) :=
  match m with
  | .rightTop | .leftTop | .topTop => Equiv.refl _
  | .rightLeft => Equiv.swap 2 3

@[simp] theorem Model.upperRelabel_zero (m : Model) : m.upperRelabel 0 = 0 := by
  cases m <;> rfl

@[simp] theorem Model.upperRelabel_one (m : Model) : m.upperRelabel 1 = 1 := by
  cases m <;> rfl

theorem Placement.transpose (p : Placement a h b c e f X m) :
    Placement b c a h f e (Nine.SixBoundary.transpose ∘ X ∘ m.upperRelabel) m.transpose := by
  have hm : 93 / 2000 ≤ minTriangleArea (sixConfig b c a h f e (Nine.SixBoundary.transpose ∘ X)) := by
    simpa only [minTriangleArea_transpose] using p.lower.clearance
  refine placement (anchors_transpose p.lower.anchors) (fun i => ?_)
    (SixBoundary.relabel_clearance hm m.upperRelabel m.upperRelabel.injective) ?_ ?_ ?_ ?_
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := p.lower.square (m.upperRelabel i)
    exact ⟨h₃,h₄,h₁,h₂⟩
  · simpa only [Function.comp_apply, Model.upperRelabel_zero,Cell.transpose] using inCell_transpose p.lower.lowerP
  · simpa only [Function.comp_apply, Model.upperRelabel_one,Cell.transpose] using inCell_transpose p.lower.lowerQ
  · cases m
    · exact p.capR.transpose
    · exact p.capR.transpose
    · exact p.capS.transpose
    · exact p.capR.transpose
  · cases m
    · exact p.capS.transpose
    · exact p.capS.transpose
    · exact p.capR.transpose
    · exact p.capS.transpose

theorem Placement.swapUpper (p : Placement a h b c e f X .topTop) :
    Placement a h b c e f (X ∘ Equiv.swap 2 3) .topTop :=
  placement p.lower.anchors (fun i => p.lower.square (Equiv.swap 2 3 i))
    (relabel_clearance p.lower.clearance (Equiv.swap 2 3) (Equiv.swap 2 3).injective)
    p.lower.lowerP p.lower.lowerQ p.capS p.capR

theorem Placement.lower_cases (p : Placement a h b c e f X m) :
    ∃ (a' h' b' c' e' f' : ℝ) (Y : Fin 4 → Point) (m' : Model),
      Placement a' h' b' c' e' f' Y m' ∧ NormalLower a' h' b' c' Y := by
  obtain ⟨i,j,hi,hj,he⟩ := lower_pair_support_cells_closed p.lower.anchors p.lower.square
    p.lower.clearance (by decide) p.lower.lowerP p.lower.lowerQ
  have tr {i : SupportCell} (j : Fin 4)
      (hj : InLowerSupportCell a h b c (X j) i) (hi : m.upperRelabel j = j) :
      InLowerSupportCell b c a h ((Nine.SixBoundary.transpose ∘ X ∘ m.upperRelabel) j) i.transpose := by
    simpa only [Function.comp_apply,hi] using inLowerSupportCell_transpose hj
  rcases he with rfl | rfl
  · cases j with
    | I => exact ⟨a,h,b,c,e,f,_,m,p.swap,hi,Or.inl hj⟩
    | II => exact ⟨a,h,b,c,e,f,X,m,p,hj,Or.inr hi⟩
    | III => exact ⟨b,c,a,h,f,e,_,m.transpose,p.transpose.swap,
        tr 0 hi m.upperRelabel_zero,Or.inl (tr 1 hj m.upperRelabel_one)⟩
  · cases i with
    | I => exact ⟨a,h,b,c,e,f,X,m,p,hj,Or.inl hi⟩
    | II => exact ⟨a,h,b,c,e,f,X,m,p,hj,Or.inr hi⟩
    | III => exact ⟨b,c,a,h,f,e,_,m.transpose,p.transpose,
        tr 1 hj m.upperRelabel_one,Or.inl (tr 0 hi m.upperRelabel_zero)⟩

/-- In the central placement choose the orientation of the lower line:
H is negative and A and B are positive. -/
theorem Placement.central_line_cases (p : Placement a h b c e f X m)
    (hP : InLowerSupportCell a h b c (X 0) .II) (hQ : InLowerSupportCell a h b c (X 1) .II) :
    ∃ (a' h' b' c' e' f' : ℝ) (Y : Fin 4 → Point) (m' : Model),
      Placement a' h' b' c' e' f' Y m' ∧
      InLowerSupportCell a' h' b' c' (Y 0) .II ∧ InLowerSupportCell a' h' b' c' (Y 1) .II ∧
      sarea (0,h') (Y 0) (Y 1) < 0 ∧ 0 < sarea (0,a') (Y 0) (Y 1) ∧
      0 < sarea (b',0) (Y 0) (Y 1) := by
  suffices normal (Z : Fin 4 → Point) (q : Placement a h b c e f Z m)
      (hY : InLowerSupportCell a h b c (Z 0) .II) (hZ : InLowerSupportCell a h b c (Z 1) .II)
      (hn : sarea (0,h) (Z 0) (Z 1) < 0) :
      ∃ (a' h' b' c' e' f' : ℝ) (Y : Fin 4 → Point) (m' : Model),
        Placement a' h' b' c' e' f' Y m' ∧
        InLowerSupportCell a' h' b' c' (Y 0) .II ∧ InLowerSupportCell a' h' b' c' (Y 1) .II ∧
        sarea (0,h') (Y 0) (Y 1) < 0 ∧ 0 < sarea (0,a') (Y 0) (Y 1) ∧
        0 < sarea (b',0) (Y 0) (Y 1)
  · rcases lt_or_gt_of_ne (p.lower.area_ne 1 6 7 (by decide) (by decide) (by decide)) with hn | hp
    · exact normal X p hP hQ hn
    · apply normal _ p.swap hQ hP
      change sarea (0,h) (X 1) (X 0) < 0
      rw [sarea_swap₂₃]
      exact neg_lt_zero.mpr hp
  · rcases lt_or_gt_of_ne (q.lower.area_ne 3 6 7 (by decide) (by decide) (by decide)) with hc | hc
    · obtain ⟨ha,hb⟩ := q.lower.central_same_line hY hn hc
      exact ⟨a,h,b,c,e,f,Z,m,q,hY,hZ,hn,ha,hb⟩
    · rcases lt_or_gt_of_ne (q.lower.area_ne 0 6 7 (by decide) (by decide) (by decide)) with ha | ha <;>
        rcases lt_or_gt_of_ne (q.lower.area_ne 2 6 7 (by decide) (by decide) (by decide)) with hb | hb
      · refine ⟨b,c,a,h,f,e,_,m.transpose,q.transpose,?_,?_,?_,?_,?_⟩
        · simpa only [Function.comp_apply,Model.upperRelabel_zero,SupportCell.transpose] using inLowerSupportCell_transpose hY
        · simpa only [Function.comp_apply,Model.upperRelabel_one,SupportCell.transpose] using inLowerSupportCell_transpose hZ
        · change 0 < sarea (c,0) (Z 0) (Z 1) at hc
          simp only [Function.comp_apply,Model.upperRelabel_zero,Model.upperRelabel_one]
          unfold sarea Nine.SixBoundary.transpose at *
          linarith only [hc]
        · change sarea (b,0) (Z 0) (Z 1) < 0 at hb
          simp only [Function.comp_apply,Model.upperRelabel_zero,Model.upperRelabel_one]
          unfold sarea Nine.SixBoundary.transpose at *
          linarith only [hb]
        · change sarea (0,a) (Z 0) (Z 1) < 0 at ha
          simp only [Function.comp_apply,Model.upperRelabel_zero,Model.upperRelabel_one]
          unfold sarea Nine.SixBoundary.transpose at *
          linarith only [ha]
      · exact (q.lower.central_bad_orientation hY hZ ha hb).elim
      · exfalso
        apply q.lower.swap.central_bad_orientation hZ hY
        · change sarea (0,a) (Z 1) (Z 0) < 0
          rw [sarea_swap₂₃]
          exact neg_lt_zero.mpr ha
        · change 0 < sarea (b,0) (Z 1) (Z 0)
          rw [sarea_swap₂₃]
          exact neg_pos.mpr hb
      · exact ⟨a,h,b,c,e,f,Z,m,q,hY,hZ,hn,ha,hb⟩

end Heilbronn.Ten.SixBoundary.TwoLowerCaps
