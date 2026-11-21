module

public import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.Initialize
import Heilbronn.Ten.OneCorner.TopPair.Geometry

/-! The right-pair, opposite-cap rows with occupants in the inner cells. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner

open SidePairOppositeCentral
open Nine.SixBoundary (transpose)

private def rowCoordinates (h c d f : ℝ) (Y Z P Q R : Point) : ℕ → ℝ
  | 0 => h
  | 1 => c
  | 2 => d
  | 3 => f
  | 4 => Y.1
  | 5 => Y.2
  | 6 => Z.1
  | 7 => Z.2
  | 8 => P.1
  | 9 => P.2
  | 10 => Q.1
  | 11 => Q.2
  | 12 => R.1
  | 13 => R.2
  | _ => 0

section
variable {h c d f : ℝ} {X : Fin 5 → Point}
local notation "cfg" => config h c d f X
local notation "s" => (93 / 1000 : ℝ)

private theorem row_placement {lowerPoint : Bool} {y z p q r : Fin 5}
    (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hm : 93 / 2000 ≤ minTriangleArea cfg)
    (nyz : y ≠ z) (npq : p ≠ q)
    (hy : InCell h c d f (X y) (if lowerPoint then .lower else .central))
    (hz : InCell h c d f (X z) .central)
    (hp : InCell h c d f (X p) .right) (hq : InCell h c d f (X q) .right)
    (hr : InCell h c d f (X r) .left)
    (hQ₁ : InTriangle (X q) (1,d) (c,0) (X p))
    (hQ₂ : InTriangle (X q) (1,d) (0,0) (X p))
    (hd : (4 + 2 * Real.sqrt 3) * s ≤ d)
    (hOuter : 3*s ≤ sarea (1,d) (c,0) (X p))
    (hCost : s * (1+2*c) ≤ d*c*(1-c)) :
    Placement lowerPoint (rowCoordinates h c d f (X y) (X z) (X p) (X q) (X r)) := by
  let x := rowCoordinates h c d f (X y) (X z) (X p) (X q) (X r)
  have sep := @TopPair.different_cells h c d f X hA hX hm
  have nyp := sep (by cases lowerPoint <;> decide) hy hp
  have nyq := sep (by cases lowerPoint <;> decide) hy hq
  have nyr := sep (by cases lowerPoint <;> decide) hy hr
  have nzp := sep (by decide) hz hp
  have nzq := sep (by decide) hz hq
  have nzr := sep (by decide) hz hr
  have npr := sep (by decide) hp hr
  have nqr := sep (by decide) hq hr
  have nY : Function.Injective (![y,z,p,q,r] : Fin 5 → Fin 5) := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all
  have eY : cloud x 5 = X y := by apply Prod.ext <;> rfl
  have eZ : cloud x 6 = X z := by apply Prod.ext <;> rfl
  have eP : cloud x 7 = X p := by apply Prod.ext <;> rfl
  have eQ : cloud x 8 = X q := by apply Prod.ext <;> rfl
  have eR : cloud x 9 = X r := by apply Prod.ext <;> rfl
  let σ : Fin 10 → Fin 10 :=
    Fin.append (Fin.castAdd 5 ∘ (![0,4,1,2,3] : Fin 5 → Fin 5)) (freeIndex ∘ ![y,z,p,q,r])
  have hσ : ∀ i, cloud x i = cfg (σ i) := by
    intro i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change cloud x 5 = cfg (freeIndex y)
      rwa [config_freeIndex]
    · change cloud x 6 = cfg (freeIndex z)
      rwa [config_freeIndex]
    · change cloud x 7 = cfg (freeIndex p)
      rwa [config_freeIndex]
    · change cloud x 8 = cfg (freeIndex q)
      rwa [config_freeIndex]
    · change cloud x 9 = cfg (freeIndex r)
      rwa [config_freeIndex]
  have hin : ∀ i, cloud x i ∈ unitSquare := fun i => hσ i ▸ config_mem hA hX (σ i)
  have hmin : 93 / 2000 ≤ minTriangleArea (cloud x) :=
    min_selected (by decide) hm ![0,4,1,2,3] ![y,z,p,q,r] (by decide) nY _ hσ
  have hroot : (433 / 250 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hLower : 347 / 500 < d := by linarith only [hroot, hd]
  have hUpper : d ≤ 907 / 1000 := by
    have hh := (exterior_anchor_bounds hA hm).2.2.1
    linarith only [hh]
  obtain ⟨hLeftEdge, hLeft, -⟩ := left_cap_support hA hX hm r hr
  have hInner := (right_cap_support hA hX hm q hq).1
  refine ⟨?_, hA, hin, hmin, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hLower, hUpper,
    hCost, hInner, hLeft, hLeftEdge⟩
  · intro i hi
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
    all_goals first | omega | rfl
  · change InCell h c d f (cloud x 5) _
    rwa [eY]
  · change InCell h c d f (cloud x 6) _
    rwa [eZ]
  · change InCell h c d f (cloud x 7) _
    rwa [eP]
  · change InCell h c d f (cloud x 8) _
    rwa [eQ]
  · change InCell h c d f (cloud x 9) _
    rwa [eR]
  · change InTriangle (cloud x 8) (1,d) (c,0) (cloud x 7)
    rwa [eP, eQ]
  · change InTriangle (cloud x 8) (1,d) (0,0) (cloud x 7)
    rwa [eP, eQ]
  · change 3*s ≤ sarea (1,d) (c,0) (cloud x 7)
    rwa [eP]

theorem not_right_pair_left_central {lowerPoint : Bool} {y z i j r : Fin 5}
    (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hm : 93 / 2000 ≤ minTriangleArea cfg)
    (nyz : y ≠ z) (nij : i ≠ j)
    (hy : InCell h c d f (X y) (if lowerPoint then .lower else .central))
    (hz : InCell h c d f (X z) .central)
    (hi : InCell h c d f (X i) .right) (hj : InCell h c d f (X j) .right)
    (hr : InCell h c d f (X r) .left) : False := by
  obtain ⟨p,q,hperm,hQ₁,hQ₂,hd,hOuter,-,hCost⟩ := right_pair hA hX hm nij hi hj
  have data : p ≠ q ∧ InCell h c d f (X p) .right ∧ InCell h c d f (X q) .right := by
    rcases hperm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨nij,hi,hj⟩
    · exact ⟨nij.symm,hj,hi⟩
  obtain ⟨npq,hp,hq⟩ := data
  cases lowerPoint
  · have hpos := (by norm_num : (0 : ℝ) < 93 / 2000).trans_le hm
    have hne : sarea (0,0) (X y) (X z) ≠ 0 := by
      have he := sarea_ne_zero_of_min_pos hpos 0 (freeIndex y) (freeIndex z)
        (anchor_ne_free 0 (by decide) y) ((Fin.natAdd_injective 5 5).ne nyz)
        (anchor_ne_free 0 (by decide) z)
      rw [config_freeIndex, config_freeIndex] at he
      exact he
    rcases lt_or_gt_of_ne hne with h | h
    · have p₀ := row_placement (lowerPoint := false) hA hX hm nyz.symm npq hz hy hp hq hr hQ₁ hQ₂ hd hOuter hCost
      apply ordered_central_excluded p₀
      change 0 < sarea (0,0) (X z) (X y)
      rw [sarea_swap₂₃]
      exact neg_pos.mpr h
    · have p₀ := row_placement (lowerPoint := false) hA hX hm nyz npq hy hz hp hq hr hQ₁ hQ₂ hd hOuter hCost
      exact ordered_central_excluded p₀ h
  · exact lower_central_excluded
      (row_placement (lowerPoint := true) hA hX hm nyz npq hy hz hp hq hr hQ₁ hQ₂ hd hOuter hCost)

/-- A right cap pair and an opposite point exclude both inner occupancy patterns. -/
theorem right_pair_opposite_central_excluded
    (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hm : 93 / 2000 ≤ minTriangleArea cfg)
    (hRight : 2 ≤ cellCount h c d f X .right)
    (hLeft : 1 ≤ cellCount h c d f X .left)
    (hInner : 2 ≤ cellCount h c d f X .central ∨
      (1 ≤ cellCount h c d f X .lower ∧ 1 ≤ cellCount h c d f X .central)) : False := by
  obtain ⟨i,hi,j,hj,nij⟩ := Finset.one_lt_card.mp hRight
  obtain ⟨r,hr⟩ := Finset.card_pos.mp hLeft
  rcases hInner with hc | ⟨hl,hc⟩
  · obtain ⟨y,hy,z,hz,nyz⟩ := Finset.one_lt_card.mp hc
    exact not_right_pair_left_central (lowerPoint := false) hA hX hm nyz nij
      (mem_cellLabels.mp hy) (mem_cellLabels.mp hz) (mem_cellLabels.mp hi)
      (mem_cellLabels.mp hj) (mem_cellLabels.mp hr)
  · obtain ⟨y,hy⟩ := Finset.card_pos.mp hl
    obtain ⟨z,hz⟩ := Finset.card_pos.mp hc
    have hY := mem_cellLabels.mp hy
    have hZ := mem_cellLabels.mp hz
    have nyz := TopPair.different_cells hA hX hm (by decide : Cell.lower ≠ .central) hY hZ
    exact not_right_pair_left_central (lowerPoint := true) hA hX hm nyz nij hY hZ
      (mem_cellLabels.mp hi) (mem_cellLabels.mp hj) (mem_cellLabels.mp hr)

/-- Transposition covers the same occupancies with the pair in the left cap. -/
theorem side_pair_opposite_central_excluded
    (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hm : 93 / 2000 ≤ minTriangleArea cfg)
    (hSide : (2 ≤ cellCount h c d f X .right ∧ 1 ≤ cellCount h c d f X .left) ∨
      (2 ≤ cellCount h c d f X .left ∧ 1 ≤ cellCount h c d f X .right))
    (hInner : 2 ≤ cellCount h c d f X .central ∨
      (1 ≤ cellCount h c d f X .lower ∧ 1 ≤ cellCount h c d f X .central)) : False := by
  rcases hSide with ⟨hr,hl⟩ | ⟨hl,hr⟩
  · exact right_pair_opposite_central_excluded hA hX hm hr hl hInner
  · apply right_pair_opposite_central_excluded (X := transpose ∘ X) (anchors_transpose hA)
      (fun i => unitSquare_transpose (hX i)) (by rwa [minTriangleArea_transpose])
    · exact (cellCount_transpose h c d f X .left).symm ▸ hl
    · exact (cellCount_transpose h c d f X .right).symm ▸ hr
    · exact (cellCount_transpose h c d f X .central).symm ▸
        (cellCount_transpose h c d f X .lower).symm ▸ hInner

end

end Heilbronn.Ten.OneCorner
