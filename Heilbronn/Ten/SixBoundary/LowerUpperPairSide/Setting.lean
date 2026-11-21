module

public import Heilbronn.Ten.SixBoundary.Catalogue
public import Heilbronn.Ten.SixBoundary.Relabel
public import Heilbronn.Ten.SixBoundary.SidePairCases.CapBounds

/-! Actual labels and placements for one lower, two upper and one right point. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide

open Nine.QuadrilateralHull (InQuad)

structure Setting (a h b c e f : ℝ) (X : Fin 4 → Point) : Prop where
  anchors : NAnchors a h b c e f
  free_open : ∀ i, InOpenSquare (X i)
  clearance : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X)
  lower : InCell a h b c e f (X 0) .lower
  upperQ : InCell a h b c e f (X 1) .upper
  upperR : InCell a h b c e f (X 2) .upper
  right : InCell a h b c e f (X 3) .right
  upper_order : 0 < sarea (0,a) (X 1) (X 2)

def cloud (a h b c e f : ℝ) (X : Fin 4 → Point) : Fin 10 → Point :=
  ![(0,a),(b,0),(c,0),(1,e),(f,1),(0,h),X 0,X 1,X 2,X 3]

section
variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => (cloud a h b c e f X)
local notation "s" => (93/1000 : ℝ)

theorem Setting.cloud_clearance (S : Setting a h b c e f X) : 93/2000 ≤ minTriangleArea V :=
  min_sub S.clearance V ![0,2,3,4,5,1,6,7,8,9] (by decide) (by decide)
    (fun i => by fin_cases i <;> rfl)

theorem Setting.area_abs (S : Setting a h b c e f X) (i j k : Fin 10)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : s ≤ |sarea (V i) (V j) (V k)| := by
  have h := two_le_abs (area_of_le_min S.cloud_clearance i j k hij hjk hik)
  linarith only [h]

theorem Setting.area_ne (S : Setting a h b c e f X) (i j k : Fin 10)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : sarea (V i) (V j) (V k) ≠ 0 := by
  have h := S.area_abs i j k hij hjk hik
  intro he
  rw [he,abs_zero] at h
  norm_num at h

theorem Setting.area_ge (S : Setting a h b c e f X) (i j k : Fin 10)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (ho : 0 ≤ sarea (V i) (V j) (V k)) :
    s ≤ sarea (V i) (V j) (V k) := by
  simpa only [abs_of_nonneg ho] using S.area_abs i j k hij hjk hik

private theorem cell_disjoint (ha : NAnchors a h b c e f) (hs : ∀ i, InOpenSquare (X i))
    (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X)) {i j : Fin 4} {k l : Cell}
    (hl : k ≠ l) (hk : InCell a h b c e f (X i) k) (hr : InCell a h b c e f (X j) l) : i ≠ j := by
  rintro rfl
  obtain ⟨u,hu,huniq⟩ := free_placement ha hm i (hs i)
  exact hl ((huniq k hk).trans (huniq l hr).symm)

theorem exists_setting (ha : NAnchors a h b c e f) (hs : ∀ i, InOpenSquare (X i))
    (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (hl : 0 < cellCount a h b c e f X .lower) (hu : 2 ≤ cellCount a h b c e f X .upper)
    (hr : 0 < cellCount a h b c e f X .right) : ∃ Y, Setting a h b c e f Y := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hl
  obtain ⟨q,hq,r,hr',hqr⟩ := Finset.one_lt_card.mp hu
  obtain ⟨t,ht⟩ := Finset.card_pos.mp hr
  have hp := mem_cellIndices.mp hp
  have hq := mem_cellIndices.mp hq
  have hr' := mem_cellIndices.mp hr'
  have ht := mem_cellIndices.mp ht
  have hpq := cell_disjoint ha hs hm (by decide : Cell.lower ≠ .upper) hp hq
  have hpr := cell_disjoint ha hs hm (by decide : Cell.lower ≠ .upper) hp hr'
  have hpt := cell_disjoint ha hs hm (by decide : Cell.lower ≠ .right) hp ht
  have hqt := cell_disjoint ha hs hm (by decide : Cell.upper ≠ .right) hq ht
  have hrt := cell_disjoint ha hs hm (by decide : Cell.upper ≠ .right) hr' ht
  let Y : Fin 4 → Fin 4 := ![p,q,r,t]
  have hY : Function.Injective Y := by
    rw [← List.nodup_ofFn]
    simp [Y,List.ofFn_succ,hpq,hpr,hpt,hqr,hqt,hrt]
  have hc := relabel_clearance hm Y hY
  have hd := (by norm_num : (0:ℝ) < 93/2000).trans_le hc
  have hn := sarea_ne_zero_of_min_pos hd 0 7 8 (by decide) (by decide) (by decide)
  change sarea (0,a) (X q) (X r) ≠ 0 at hn
  rcases lt_or_gt_of_ne hn with hor | hor
  · let Y' : Fin 4 → Fin 4 := Y ∘ Equiv.swap 1 2
    have hc' := relabel_clearance hm Y' (hY.comp (Equiv.swap 1 2).injective)
    have hro : 0 < sarea (0,a) (X r) (X q) := by rw [sarea_swap₂₃]; exact neg_pos.mpr hor
    exact ⟨X ∘ Y',⟨ha,fun i => hs (Y' i),hc',hp,hr',hq,ht,hro⟩⟩
  · exact ⟨X ∘ Y,⟨ha,fun i => hs (Y i),hc,hp,hq,hr',ht,hor⟩⟩

end
end Heilbronn.Ten.SixBoundary.LowerUpperPairSide
