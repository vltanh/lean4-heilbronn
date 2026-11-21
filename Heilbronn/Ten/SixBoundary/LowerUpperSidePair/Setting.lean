module

public import Heilbronn.Ten.SixBoundary.SidePair.Barycentric
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ActualPoints

/-! The ordered right-cap pair together with one lower and one upper point. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperSidePair

open LowerUpperPairSide (cloud pointAt pointAt_fin)
open OneCorner.LowerCentralSidePair (Domain)

structure Setting (a h b c e f : ℝ) (X : Fin 4 → Point) : Prop where
  anchors : NAnchors a h b c e f
  free_open : ∀ i, InOpenSquare (X i)
  clearance : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X)
  lower : InCell a h b c e f (X 0) .lower
  upper : InCell a h b c e f (X 1) .upper
  outerR : sarea (c,0) (1,e) (X 2) < 0
  innerS : InTriangle (X 3) (1,e) (c,0) (X 2)
  innerSupport : InTriangle (X 3) (1,e) (b,0) (X 2)
  outer_area : 3*(93/1000) ≤ sarea (1,e) (c,0) (X 2)
  side_support : 347/500 ≤ e*(1-b)
  side_constraint : (93/1000)*(1+2*c-3*b) ≤ e*(c-b)*(1-c)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X

private theorem cell_disjoint (ha : NAnchors a h b c e f) (hs : ∀ i, InOpenSquare (X i))
    (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X)) {i j : Fin 4} {u v : Cell}
    (huv : u ≠ v) (hi : InCell a h b c e f (X i) u) (hj : InCell a h b c e f (X j) v) : i ≠ j := by
  rintro rfl
  obtain ⟨_,_,huniq⟩ := free_placement ha hm i (hs i)
  exact huv ((huniq u hi).trans (huniq v hj).symm)

theorem exists_setting (ha : NAnchors a h b c e f) (hs : ∀ i, InOpenSquare (X i))
    (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (hl : 0 < cellCount a h b c e f X .lower) (hu : 0 < cellCount a h b c e f X .upper)
    (hr : 2 ≤ cellCount a h b c e f X .right) : ∃ Y, Setting a h b c e f Y := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hl
  obtain ⟨q,hq⟩ := Finset.card_pos.mp hu
  obtain ⟨r,hr,s,hs',hrs⟩ := Finset.one_lt_card.mp hr
  have hp := mem_cellIndices.mp hp
  have hq := mem_cellIndices.mp hq
  have hr := mem_cellIndices.mp hr
  have hs' := mem_cellIndices.mp hs'
  obtain ⟨i,j,hij,hInner,hSupport,hArea,hSide,hConstraint⟩ :=
    right_pair ha hm hrs (hs r) (hs s) hr hs'
  have hpi : i ≠ p := by
    rcases hij with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact (cell_disjoint ha hs hm (by decide : Cell.lower ≠ .right) hp hr).symm
    · exact (cell_disjoint ha hs hm (by decide : Cell.lower ≠ .right) hp hs').symm
  have hpj : j ≠ p := by
    rcases hij with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact (cell_disjoint ha hs hm (by decide : Cell.lower ≠ .right) hp hs').symm
    · exact (cell_disjoint ha hs hm (by decide : Cell.lower ≠ .right) hp hr).symm
  have hqi : i ≠ q := by
    rcases hij with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact (cell_disjoint ha hs hm (by decide : Cell.upper ≠ .right) hq hr).symm
    · exact (cell_disjoint ha hs hm (by decide : Cell.upper ≠ .right) hq hs').symm
  have hqj : j ≠ q := by
    rcases hij with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact (cell_disjoint ha hs hm (by decide : Cell.upper ≠ .right) hq hs').symm
    · exact (cell_disjoint ha hs hm (by decide : Cell.upper ≠ .right) hq hr).symm
  have hpq := cell_disjoint ha hs hm (by decide : Cell.lower ≠ .upper) hp hq
  have hd : i ≠ j := by rcases hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩; exacts [hrs,hrs.symm]
  have hOutside : sarea (c,0) (1,e) (X i) < 0 := by
    rcases hij with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · rw [sarea_swap₁₂]
      exact neg_lt_zero.mpr hr.1
    · rw [sarea_swap₁₂]
      exact neg_lt_zero.mpr hs'.1
  let ix : Fin 4 → Fin 4 := ![p,q,i,j]
  have hi : Function.Injective ix := by
    rw [← List.nodup_ofFn]
    simp [ix,List.ofFn_succ,hpq,hpi.symm,hpj.symm,hqi.symm,hqj.symm,hd]
  have hroot : (433/250 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hcost : 347/500 ≤ e*(1-b) := by linarith only [hSide,hroot]
  exact ⟨X ∘ ix,ha,fun t => hs (ix t),relabel_clearance hm ix hi,hp,hq,hOutside,
    hInner,hSupport,hArea,hcost,hConstraint⟩

theorem Setting.rightS (S : Setting a h b c e f X) : sarea (c,0) (1,e) (X 3) < 0 := by
  rw [sarea_swap₁₂]
  exact neg_lt_zero.mpr S.innerS.1

theorem Setting.cloud_clearance (S : Setting a h b c e f X) :
    93/2000 ≤ minTriangleArea (cloud a h b c e f X) :=
  min_sub S.clearance _ (![0,2,3,4,5,1,6,7,8,9] : Fin 10 → Fin 10) (by decide) (by decide)
    (fun i => by fin_cases i <;> rfl)

theorem Setting.domain (S : Setting a h b c e f X) : Domain W := by
  have hcloud : (fun i : Fin 10 => W i.val) = cloud a h b c e f X := funext pointAt_fin
  refine ⟨hcloud ▸ S.cloud_clearance, ?_⟩
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  intro i
  rw [pointAt_fin]
  fin_cases i
  · exact ⟨le_rfl,zero_le_one,ha.le,(hah.trans hh).le⟩
  · exact ⟨hb.le,(hbc.trans hc).le,le_rfl,zero_le_one⟩
  · exact ⟨(hb.trans hbc).le,hc.le,le_rfl,zero_le_one⟩
  · exact ⟨zero_le_one,le_rfl,(ha.trans_le hae).le,(heh.trans_lt hh).le⟩
  · exact ⟨(hb.trans_le hbf).le,(hfc.trans_lt hc).le,zero_le_one,le_rfl⟩
  · exact ⟨le_rfl,zero_le_one,(ha.trans hah).le,hh.le⟩
  · exact (S.free_open 0).mem
  · exact (S.free_open 1).mem
  · exact (S.free_open 2).mem
  · exact (S.free_open 3).mem

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
