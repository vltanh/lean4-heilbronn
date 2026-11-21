module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.SupportCells
public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.AnchorGeometry

/-!
# The actual area budgets and contact bounds
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Nine.TypeII

local notation "σ" => ((93 : ℝ) / 1000)

def Cell.bhgCost : Cell → ℝ
  | .lower => 3 | _ => 1

def Cell.hgcCost : Cell → ℝ
  | .upper => 3 | _ => 1

def Cell.bhcCost : Cell → ℝ
  | .upper => 1 | _ => 3

def Cell.bgcCost : Cell → ℝ
  | .lower => 1 | _ => 3

def Cell.heightFactor (c : Cell) : ℝ := 1 - c.hgcCost * σ / c.omegaFloor

def Cell.bkBound (c : Cell) : ℝ :=
  c.heightFactor * (if c = .middle then (264 / 1000)^2 else (167 / 1000)^2)

def Cell.contactRoughCap (c : Cell) : ℝ := 1 - c.hgcCost * σ

structure ContactAreas (F : Frame) (cell : Cell) : Prop where
  bhg : cell.bhgCost * σ ≤ sarea F.B F.H F.G
  hgc : cell.hgcCost * σ ≤ sarea F.H F.G F.C
  bhc : cell.bhcCost * σ ≤ sarea F.B F.H F.C
  bgc : cell.bgcCost * σ ≤ sarea F.B F.G F.C

variable {F : Frame} {S : RightSupport F} {N : Normal S} {cell : Cell}

theorem contact_areas (H : CellPlacement N cell) : ContactAreas F cell := by
  obtain ⟨bhg,hgc,bhc,bgc⟩ := contact_area_identities N
  have a : 0 < sarea F.B F.H F.G := bhg ▸ mul_pos (mul_pos N.h0 N.f0) S.area_pos
  have b : 0 < sarea F.H F.G F.C := hgc ▸ mul_pos (mul_pos (sub_pos.mpr N.h1) (sub_pos.mpr N.f1)) S.area_pos
  have c : 0 < sarea F.B F.H F.C := bhc ▸ mul_pos N.h0 S.area_pos
  have d : 0 < sarea F.B F.G F.C := bgc ▸ mul_pos (sub_pos.mpr N.f1) S.area_pos
  have a' := F.signed 2 7 8 a
  have b' := F.signed 7 8 3 b
  have c' := F.signed 2 7 3 c
  have d' := F.signed 2 8 3 d
  change σ ≤ sarea F.B F.H F.G at a'
  change σ ≤ sarea F.H F.G F.C at b'
  change σ ≤ sarea F.B F.H F.C at c'
  change σ ≤ sarea F.B F.G F.C at d'
  cases cell
  · have h := H.physical
    exact ⟨F.fan_cost 2 7 8 9 h.1, by simpa [Cell.hgcCost] using b',
      F.fan_cost 2 7 3 9 h.2, by simpa [Cell.bgcCost] using d'⟩
  · have h := H.physical
    exact ⟨by simpa [Cell.bhgCost] using a', by simpa [Cell.hgcCost] using b',
      F.fan_cost 2 7 3 9 h.1,F.fan_cost 2 8 3 9 h.2⟩
  · have h := H.physical
    exact ⟨by simpa [Cell.bhgCost] using a',F.fan_cost 7 8 3 9 h.1,
      by simpa [Cell.bhcCost] using c',F.fan_cost 2 8 3 9 h.2⟩

theorem support_xy (N : Normal S) : F.H.1 < F.G.1 ∧ F.H.2 < F.G.2 := by
  have rr : F.b < S.apex.1 := by
    have h := S.area_pos
    change 0 < sarea F.C F.B S.apex at h
    rw [F.right_area] at h
    linarith only [h, mul_nonneg (sub_nonneg.mpr F.bottom_lt.le) S.apex_square.2.2.1]
  have vv : S.apex.2 < 1 := by
    have h := S.area_pos
    change 0 < sarea F.C F.B S.apex at h
    rw [F.right_area] at h
    by_contra! hv
    have v := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr F.bottom_lt.le)
    linarith only [h,v,S.apex_square.2.1]
  have a := mul_lt_mul_of_pos_right N.h1 (sub_pos.mpr rr)
  have b := mul_nonneg N.f0.le (sub_nonneg.mpr S.apex_square.2.1)
  have c := mul_le_mul_of_nonneg_right N.h1.le S.apex_square.2.2.1
  have d := mul_pos N.f0 (sub_pos.mpr vv)
  exact ⟨by linarith only [a,b,N.h_coords.1,N.g_coords.1],
    by linarith only [c,d,N.h_coords.2,N.g_coords.2]⟩

theorem support_hgc_formula (F : Frame) :
    sarea F.H F.G F.C = (F.G.1-F.H.1)*(1-F.H.2) - (F.G.2-F.H.2)*(1-F.H.1) := by
  unfold Frame.C ptC sarea
  ring

theorem support_bhg_formula (F : Frame) :
    sarea F.B F.H F.G = (F.H.1 - F.b) * (F.G.2 - F.H.2) - F.H.2 * (F.G.1 - F.H.1) := by
  unfold Frame.B ptB sarea
  ring

theorem contact_gaps (H : CellPlacement N cell) :
    cell.hgcCost * σ ≤ F.G.1 - F.H.1 ∧
    cell.bhgCost * σ ≤ (F.H.1 - F.b) * (F.G.2 - F.H.2) ∧
    F.b + cell.bhcCost * σ ≤ F.H.1 ∧
    cell.bgcCost * σ ≤ (1 - F.b) * (1 - F.G.2) := by
  have w := contact_areas H
  have a := w.hgc
  have b := w.bhg
  have p := w.bhc
  have q := w.bgc
  rw [support_hgc_formula] at a
  rw [support_bhg_formula] at b
  rw [sarea_cycle F.C F.B F.H, F.right_area] at p
  rw [sarea_cycle F.C F.B F.G, F.right_area] at q
  have h0 : 0 ≤ F.H.2 := (F.right_mem 0).2.2.1
  have H1 : F.H.1 ≤ 1 := (F.right_mem 0).2.1
  have G1 : F.G.1 ≤ 1 := (F.right_mem 1).2.1
  have x := support_xy N
  exact ⟨by linarith only [a, mul_nonneg (sub_nonneg.mpr x.1.le) h0,
      mul_nonneg (sub_nonneg.mpr x.2.le) (sub_nonneg.mpr H1)],
    by linarith only [b, mul_nonneg h0 (sub_nonneg.mpr x.1.le)],
    by linarith only [p, mul_nonneg (sub_nonneg.mpr F.bottom_lt.le) h0],
    by linarith only [q,G1]⟩

theorem contact_rough_cap (H : CellPlacement N cell) : F.H.1 ≤ cell.contactRoughCap := by
  have h := (contact_gaps H).1
  have g : F.G.1 ≤ 1 := (F.right_mem 1).2.1
  unfold Cell.contactRoughCap
  linarith only [h,g]

theorem support_b_cap (H : CellPlacement N cell) : F.b < 1 - cell.omegaFloor := by
  have a : S.area ≤ 1 - F.b := S.cap
  linarith only [H.area_large,a]

theorem contact_height_bound (H : CellPlacement N cell) :
    (1 - F.b) * F.H.2 ≤ cell.heightFactor * (1 - F.b - cell.omegaFloor) := by
  let w := 1 - F.b
  let o := cell.omegaFloor
  let c := cell.hgcCost * σ
  let area := S.area
  have w0 : 0 < w := sub_pos.mpr F.bottom_lt
  have a0 : 0 < area := S.area_pos
  have o0 : 0 < o := by cases cell <;> norm_num [o, Cell.omegaFloor]
  have c0 : 0 ≤ c := by cases cell <;> norm_num [c, Cell.hgcCost]
  have ao : o ≤ area := H.area_large.le
  have wa : area ≤ w := S.cap
  have ha := (contact_areas H).hgc
  rw [(contact_area_identities N).2.1] at ha
  change c ≤ (1 - N.h) * (1 - N.f) * area at ha
  have rho := S.apex_square.2.2.1
  have φ : N.h ≤ 1 - c / area := by
    have f := mul_le_mul_of_nonneg_right (show 1 - N.f ≤ 1 by linarith only [N.f0])
      (mul_nonneg (sub_nonneg.mpr N.h1.le) a0.le)
    rw [le_sub_comm, div_le_iff₀ a0]
    linarith only [f,ha]
  have ψ : S.apex.2 ≤ 1 - area / w := by
    rw [le_sub_comm, div_le_iff₀ w0]
    have fo := F.right_area S.apex
    change area = _ at fo
    unfold w
    linarith only [fo,S.apex_square.2.1]
  have k := mul_le_mul φ ψ rho (by linarith only [φ,N.h0])
  rw [← N.h_coords.2] at k
  have close : (1 - c / area) * (1 - area / w) ≤ (1 - c / o) * (1 - o / w) := by
    have wt : w ≤ 1 - σ := by unfold w; linarith only [F.bottom_floor]
    have mid := mul_le_mul_of_nonneg_left wt c0
    have mid0 : (c * (1-σ)) ≤ o ^ 2 := by cases cell <;> norm_num [c,o,Cell.hgcCost,Cell.omegaFloor]
    have mid1 := mul_le_mul_of_nonneg_left ao o0.le
    have q : 0 ≤ 1 / w - c / (o * area) := by
      rw [sub_nonneg, div_le_div_iff₀ (mul_pos o0 a0) w0]
      linarith only [mid,mid0,mid1]
    have e : (1 - c / o) * (1 - o / w) - (1 - c / area) * (1 - area / w) =
        (area-o) * (1/w - c/(o*area)) := by
      field_simp [w0.ne',a0.ne',o0.ne']
      ring
    exact sub_nonneg.mp (e.symm ▸ mul_nonneg (sub_nonneg.mpr ao) q)
  have h := mul_le_mul_of_nonneg_left (k.trans close) w0.le
  have eq : w * ((1 - c/o) * (1-o/w)) = (1 - c/o) * (w-o) := by
    field_simp [w0.ne']
  rw [eq] at h
  exact h

theorem contact_product_bound (H : CellPlacement N cell) : F.b * F.H.2 ≤ cell.bkBound := by
  let w := 1 - F.b
  let o := cell.omegaFloor
  let v := 1 - o / w
  let a := cell.heightFactor
  let root : ℝ := if cell = .middle then 736/1000 else 833/1000
  have w0 : 0 < w := sub_pos.mpr F.bottom_lt
  have o0 : 0 < o := by cases cell <;> norm_num [o,Cell.omegaFloor]
  have a0 : 0 ≤ a := by cases cell <;> norm_num [a,Cell.heightFactor,Cell.hgcCost,Cell.omegaFloor]
  have v0 : 0 ≤ v := by
    unfold v
    rw [sub_nonneg,div_le_iff₀ w0,one_mul]
    have h : S.area ≤ w := S.cap
    exact H.area_large.le.trans h
  have v1 : v ≤ 1 := by unfold v; linarith only [div_nonneg o0.le w0.le]
  have h := contact_height_bound H
  change w * F.H.2 ≤ a * (w-o) at h
  have e : w * (a*v) = a*(w-o) := by unfold v; field_simp [w0.ne']
  have h' := le_of_mul_le_mul_left (e ▸ h) w0
  have h₁ := mul_le_mul_of_nonneg_left h' F.bottom_pos.le
  have am := sqrt_add_sqrt_le_one F.bottom_pos.le F.bottom_lt.le v0 v1
  have p : (1-F.b)*(1-v) = o := by
    change w * (1-v) = o
    unfold v
    field_simp [w0.ne']
    ring
  rw [p] at am
  have hr : root < Real.sqrt o := by
    have r0 : 0 ≤ root := by cases cell <;> norm_num [root]
    rw [Real.lt_sqrt r0]
    cases cell <;> norm_num [o,Cell.omegaFloor,root]
  have cap : Real.sqrt (F.b*v) < 1-root := by linarith only [am,hr]
  have sq := pow_lt_pow_left₀ cap (Real.sqrt_nonneg _) (by decide : (2 : ℕ) ≠ 0)
  rw [Real.sq_sqrt (mul_nonneg F.bottom_pos.le v0)] at sq
  have fd := mul_le_mul_of_nonneg_left sq.le a0
  have final : F.b * F.H.2 ≤ a * (1-root)^2 := by linarith only [h₁,fd]
  cases cell <;> norm_num [a,root,Cell.bkBound,Cell.heightFactor,Cell.hgcCost,Cell.omegaFloor] at final ⊢
  all_goals exact final

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
