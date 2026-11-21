module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Cuts

/-! The two support-cell orientations and the lower-pair line. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.TwoLowerSide

open Normalization
open Nine.SixBoundary (transpose)
open Nine.OppositeCorners (CellI CellII halfSquare halfSquareConfig
  inTriangle_HFQ_bounds)
open Cover

/-- Scale the lower support triangle to the anchored half-square.
Its two endpoints become (0,0), (1,1), with orientation reversed. -/
def supportMap (h c : ℝ) (P : Point) : Point := affineMap (1/c) 0 0 (-1/h) 0 1 P

theorem supportMap_eq (h c : ℝ) (P : Point) : supportMap h c P = (P.1/c, 1-P.2/h) := by
  apply Prod.ext <;> simp [supportMap,affineMap] <;> ring

theorem supportMap_sarea {h c : ℝ} (hh : 0 < h) (hc : 0 < c) (A B C : Point) :
    sarea (supportMap h c A) (supportMap h c B) (supportMap h c C) =
      -(1/(h*c))*sarea A B C := by
  unfold supportMap
  rw [sarea_affineMap]
  field_simp
  ring

theorem supportMap_positive {h c : ℝ} (hh : 0 < h) (hc : 0 < c) {A B C : Point}
    (hn : sarea A B C < 0) :
    0 < sarea (supportMap h c A) (supportMap h c B) (supportMap h c C) := by
  rw [supportMap_sarea hh hc]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos (div_pos one_pos (mul_pos hh hc))) hn

theorem supportMap_negative {h c : ℝ} (hh : 0 < h) (hc : 0 < c) {A B C : Point}
    (hp : 0 < sarea A B C) :
    sarea (supportMap h c A) (supportMap h c B) (supportMap h c C) < 0 := by
  rw [supportMap_sarea hh hc]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos one_pos (mul_pos hh hc))) hp

@[simp] theorem supportMap_left {h c : ℝ} (hh : 0 < h) :
    supportMap h c (0,h) = (0,0) := by simp [supportMap_eq,hh.ne']

@[simp] theorem supportMap_right {h c : ℝ} (hc : 0 < c) :
    supportMap h c (c,0) = (1,1) := by simp [supportMap_eq,hc.ne']

theorem supportMap_top (a h c : ℝ) :
    supportMap h c (0,a) = (0,1-a/h) := by simp [supportMap_eq]

theorem supportMap_bottom (b h c : ℝ) :
    supportMap h c (b,0) = (b/c,1) := by simp [supportMap_eq]

section
variable {a h b c e f : ℝ} {X : Fin 4 → Point} {u : Side}

local notation "M" => supportMap h c
local notation "η" => (1-a/h)
local notation "ξ" => (b/c)

theorem LowerData.support_parameters (p : LowerData a h b c e f X) :
    0 < η ∧ η < 1 ∧ 0 < ξ ∧ ξ < 1 := by
  obtain ⟨ha,hah,_,hb,hbc,_,_,_,_,_⟩ := p.anchors
  have hh := ha.trans hah
  have hc := hb.trans hbc
  exact ⟨sub_pos.mpr ((div_lt_one hh).mpr hah), sub_lt_self _ (div_pos ha hh),
    div_pos hb hc, (div_lt_one hc).mpr hbc⟩

theorem LowerData.support_mem (p : LowerData a h b c e f X) (i : Fin 4)
    (hi : InCell a h b c e f (X i) .lower) : M (X i) ∈ halfSquare := by
  obtain ⟨ha,hah,_,hb,hbc,_,_,_,_,_⟩ := p.anchors
  have ht : Nine.SixBoundary.InT0 h c (X i) := ⟨(p.square i).1,(p.square i).2.2.1,hi.2.2.2.le⟩
  have hm := image_mem_lowerTriangle (ha.trans hah) (hb.trans hbc) ht
  have he : affineMap 0 (-1/h) (1/c) 0 1 0 (X i) = Nine.SixBoundary.transpose (M (X i)) := by
    rw [supportMap_eq]
    apply Prod.ext <;> simp [affineMap,Nine.SixBoundary.transpose] <;> ring
  rwa [he] at hm

theorem LowerData.support_clearance (p : LowerData a h b c e f X)
    (i j : Fin 4) (hij : i ≠ j) :
    (93 / 1000 : ℝ)/2 ≤ minTriangleArea (halfSquareConfig η ξ (M (X i)) (M (X j))) := by
  obtain ⟨ha,hah,hh,hb,hbc,hc,_,_,_,_⟩ := p.anchors
  have hh0 := ha.trans hah
  have hc0 := hb.trans hbc
  have hp := mul_pos hh0 hc0
  have hprod : h*c ≤ 1 := by simpa using mul_le_mul hh.le hc.le hc0.le zero_le_one
  have hS : (93/2000 : ℝ) ≤ minTriangleArea ![(0,h),(c,0),(0,a),(b,0),X i,X j] :=
    min_selected (m := 4) (n := 2) (by decide) p.clearance ![1,3,0,2] ![i,j]
      (by decide) (by decide) (by rw [← List.nodup_ofFn]; simp [List.ofFn_succ,hij]) _ (by
        rw [Fin.forall_fin_add]
        constructor
        · intro l
          rw [Fin.append_left]
          fin_cases l <;> rfl
        · intro l
          rw [Fin.append_right,Function.comp_apply,sixConfig_freeIndex]
          fin_cases l <;> rfl)
  have hcomp : M ∘ ![(0,h),(c,0),(0,a),(b,0),X i,X j] =
      halfSquareConfig η ξ (M (X i)) (M (X j)) := by
    funext k
    fin_cases k
    exacts [supportMap_left hh0,supportMap_right hc0,supportMap_top _ _ _,
      supportMap_bottom _ _ _,rfl,rfl]
  rw [← hcomp]
  unfold supportMap
  rw [minTriangleArea_affineMap,show (1/c:ℝ)*(-1/h)-0*0 = -(1/(h*c)) by field_simp; ring,
    abs_neg,abs_of_pos (div_pos one_pos hp)]
  have hscale : 1 ≤ (1/(h*c):ℝ) := (le_div_iff₀ hp).mpr (by simpa using hprod)
  linarith only [hS, le_mul_of_one_le_left (minTriangleArea_nonneg ![(0,h),(c,0),(0,a),(b,0),X i,X j]) hscale]

theorem LowerData.support_central (p : LowerData a h b c e f X) (i : Fin 4)
    (hi : InCell a h b c e f (X i) .lower) (hcell : InLowerSupportCell a h b c (X i) .II) :
    CellII η ξ (M (X i)) := by
  obtain ⟨ha,hah,_,hb,hbc,_,_,_,_,_⟩ := p.anchors
  have hh := ha.trans hah
  have hc := hb.trans hbc
  refine ⟨?_,?_,?_⟩
  · change sarea (0,0) (ξ,1) (M (X i)) < 0
    rw [← supportMap_left (c := c) hh, ← supportMap_bottom b h c]
    exact supportMap_negative hh hc hcell.1.1
  · change 0 < sarea (1,1) (0,η) (M (X i))
    rw [← supportMap_right (h := h) hc, ← supportMap_top a h c]
    exact supportMap_positive hh hc (by rw [sarea_swap₁₂]; exact neg_lt_zero.mpr hcell.2.2.1)
  · change sarea (0,η) (ξ,1) (M (X i)) < 0
    rw [← supportMap_top a h c, ← supportMap_bottom b h c]
    exact supportMap_negative hh hc hi.2.1

/-- The mixed lower line has H on the positive side and B on the negative side. -/
theorem LowerData.mixed_line_ends (p : LowerData a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I) (hQ : InLowerSupportCell a h b c (X 1) .II) :
    0 < sarea (0,h) (X 0) (X 1) ∧ sarea (b,0) (X 0) (X 1) < 0 := by
  obtain ⟨_,_,hh,hb,_,_,_,_,_,_⟩ := p.anchors
  have hp : 0 < sarea (b,0) (0,h) (X 0) := hP.1.2.2
  have hq : 0 < sarea (0,h) (b,0) (X 1) := hQ.1.1
  have eh : b*sarea (0,h) (X 0) (X 1) =
      (X 0).1*sarea (0,h) (b,0) (X 1)+(X 1).1*sarea (b,0) (0,h) (X 0) := by
    unfold sarea
    ring
  have eb : h*(-sarea (b,0) (X 0) (X 1)) =
      (X 0).2*sarea (0,h) (b,0) (X 1)+(X 1).2*sarea (b,0) (0,h) (X 0) := by
    unfold sarea
    ring
  have hd' : 0 < h := p.anchors.1.trans p.anchors.2.1
  have hs := eh.symm ▸ add_pos (mul_pos (p.free_pos 0).1 hq) (mul_pos (p.free_pos 1).1 hp)
  have hs' := eb.symm ▸ add_pos (mul_pos (p.free_pos 0).2 hq) (mul_pos (p.free_pos 1).2 hp)
  exact ⟨pos_of_mul_pos_right hs hb.le,neg_pos.mp (pos_of_mul_pos_right hs' hd'.le)⟩

/-- With H negative and C positive, the lower central pair cannot have A
negative and B positive. Under the support map that is the nested fan. -/
theorem LowerData.central_bad_orientation (p : LowerData a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II) (hQ : InLowerSupportCell a h b c (X 1) .II)
    (ha' : sarea (0,a) (X 0) (X 1) < 0) (hb' : 0 < sarea (b,0) (X 0) (X 1)) : False := by
  obtain ⟨ha,hah,_,hb,hbc,_,_,_,_,_⟩ := p.anchors
  have hh := ha.trans hah
  have hc := hb.trans hbc
  have hn : InTriangle (M (X 1)) (0,η) (M (X 0)) (ξ,1) := by
    rw [← supportMap_top a h c, ← supportMap_bottom b h c]
    refine ⟨supportMap_positive hh hc ha', ?_, ?_⟩
    · apply supportMap_positive hh hc
      rw [sarea_swap₁₂]
      exact neg_lt_zero.mpr hb'
    · apply supportMap_positive hh hc
      rw [sarea_swap₁₂]
      exact neg_lt_zero.mpr p.lowerQ.2.1
  obtain ⟨hη,hη1,hξ,hξ1⟩ := p.support_parameters
  exact EndpointCentral.central_nested_false hη hη1 hξ hξ1
    (by norm_num : (1:ℝ)/11 < 93/1000) (p.support_mem 1 p.lowerQ) (p.support_mem 0 p.lowerP)
    (p.support_clearance 1 0 (by decide)) (p.support_central 1 p.lowerQ hQ)
    (p.support_central 0 p.lowerP hP) hn

/-- The scalar contradiction for the nested mixed orientation. -/
theorem mixed_nested_scalar {H β : ℝ} (hH : 0 < H) (hβ : 0 < β)
    (hK : (149/20)*(93/1000) ≤ H) (hspan : 93/1000 ≤ (1-H)*β)
    (hfan : (93/1000)*(2*H+2*β-H*β) ≤ H*β*(1-β)) : False := by
  let s : ℝ := 93/1000
  have hβlow : 3/10 ≤ β := by
    have hc := mul_le_mul_of_nonneg_right (show 1-H ≤ 31/100 by linarith only [hK]) hβ.le
    linarith only [hspan,hc]
  change s*(2*H+2*β-H*β) ≤ H*β*(1-β) at hfan
  let coeff := β*(1-β)+s*β-2*s
  have hcoeff : 2*s*β ≤ H*coeff := by
    dsimp [coeff]
    nlinarith only [hfan]
  have hcoeff0 : 0 ≤ coeff :=
    (pos_of_mul_pos_right ((by dsimp [s]; positivity : 0 < 2*s*β).trans_le hcoeff) hH.le).le
  have hm := mul_le_mul_of_nonneg_right hspan hcoeff0
  have hm' := mul_le_mul_of_nonneg_right hcoeff hβ.le
  have hpoly : β^3-β^2+(3*s+s^2)*β-2*s^2 ≤ 0 := by
    dsimp [coeff,s] at hm hm' ⊢
    nlinarith only [hm,hm']
  let z := β-9/20
  have hz : 0 ≤ z+3/20 := by dsimp [z]; linarith only [hβlow]
  have hlow : 0 < β^3-β^2+(3*s+s^2)*β-2*s^2 := by
    have hpos : 0 < (1/5:ℝ)*z^2-(4851/1000000)*z+15381/20000000 := by
      nlinarith only [sq_nonneg (z-4851/400000)]
    have hrest := mul_nonneg hz (sq_nonneg z)
    dsimp [s,z] at hpos hrest ⊢
    nlinarith only [hpos,hrest]
  exact (not_lt_of_ge hpoly) hlow

/-- The mixed support pair cannot put A on the positive side of PQ. -/
theorem LowerData.mixed_left_negative (p : LowerData a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I) (hQ : InLowerSupportCell a h b c (X 1) .II) :
    sarea (0,a) (X 0) (X 1) < 0 := by
  have hn : sarea (0,a) (X 0) (X 1) ≠ 0 := p.area_ne 0 6 7 (by decide) (by decide) (by decide)
  refine (lt_or_gt_of_ne hn).resolve_right ?_
  intro ha'
  obtain ⟨ha,hah,hh,hb,hbc,hc,_,_,_,_⟩ := p.anchors
  obtain ⟨hη,hη1,hξ,hξ1⟩ := p.support_parameters
  have hh0 := ha.trans hah
  have hc0 := hb.trans hbc
  have hvol := mul_pos hh0 hc0
  have hvol1 : h*c ≤ 1 := by simpa using mul_le_mul hh.le hc.le hc0.le zero_le_one
  obtain ⟨_, hb'⟩ := p.mixed_line_ends hP hQ
  have hin : InTriangle (M (X 0)) (0,η) (M (X 1)) (ξ,1) := by
    rw [← supportMap_top a h c, ← supportMap_bottom b h c]
    refine ⟨?_,?_,?_⟩
    · apply supportMap_positive hh0 hc0
      rw [sarea_swap₂₃]
      exact neg_lt_zero.mpr ha'
    · apply supportMap_positive hh0 hc0
      rwa [sarea_cycle (X 0) (X 1) (b,0), sarea_cycle (b,0) (X 0) (X 1)]
    · apply supportMap_positive hh0 hc0
      rw [sarea_swap₁₂]
      exact neg_lt_zero.mpr p.lowerP.2.1
  obtain ⟨hcost, hfan⟩ := mixed_support_costs p.clearance (by decide) hP hQ
  obtain ⟨hspan, _⟩ := lower_ear_bounds p.anchors p.clearance
  have mk {m T : ℝ} (hm : 0 ≤ m) (hT : m ≤ T) : m ≤ T/(h*c) :=
    (le_div_iff₀ hvol).mpr ((by simpa using mul_le_mul_of_nonneg_left hvol1 hm : m*(h*c) ≤ m).trans hT)
  have heta : (149/20)*(93/1000) ≤ η := by
    have hm := mk (by norm_num) hcost
    convert hm using 1
    field_simp
  have hmix : 3*(93/1000) ≤ η*ξ := by
    have hm := mk (by norm_num) hfan
    convert hm using 1
    field_simp
  have hab : (93/1000 : ℝ) ≤ (1-η)*(1-ξ) := by
    have hm := mk (by norm_num) hspan
    convert hm using 1
    field_simp
    ring
  have hbig : 1-ξ ≤ η := by
    by_contra! hs
    nlinarith only [hmix, sq_nonneg (η-1/2),
      mul_nonneg (sub_nonneg.mpr hs.le) hη.le]
  have hf := (inTriangle_HFQ_bounds η ξ (93/1000) hη hη1 hξ hξ1 (by norm_num)
    (M (X 0)) (M (X 1)) (p.support_mem 0 p.lowerP) (p.support_mem 1 p.lowerQ)
    (p.support_clearance 0 1 (by decide)) (p.support_central 1 p.lowerQ hQ) hin hbig).2
  exact mixed_nested_scalar hη (sub_pos.mpr hξ1) heta hab (by nlinarith only [hf])

/-- If both endpoints of the lower diagonal lie on the negative side,
the support contacts lie on the positive side. -/
theorem LowerData.central_same_line (p : LowerData a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hh : sarea (0,h) (X 0) (X 1) < 0) (hc : sarea (c,0) (X 0) (X 1) < 0) :
    0 < sarea (0,a) (X 0) (X 1) ∧ 0 < sarea (b,0) (X 0) (X 1) := by
  have ha := p.area_ne 0 6 7 (by decide) (by decide) (by decide)
  have hb := p.area_ne 2 6 7 (by decide) (by decide) (by decide)
  exact ⟨(lt_or_gt_of_ne ha).resolve_left (fun hn => not_uniform hP.2 false hh hn hc),
    (lt_or_gt_of_ne hb).resolve_left (fun hn => not_uniform hP.1 false hh hn hc)⟩



theorem Placement.mixed_line_ends (p : Placement a h b c e f X u)
    (hP : InLowerSupportCell a h b c (X 0) .I) (hQ : InLowerSupportCell a h b c (X 1) .II) :
    0 < sarea (0,h) (X 0) (X 1) ∧ sarea (b,0) (X 0) (X 1) < 0 :=
  p.lowerData.mixed_line_ends hP hQ

theorem Placement.mixed_left_negative (p : Placement a h b c e f X u)
    (hP : InLowerSupportCell a h b c (X 0) .I) (hQ : InLowerSupportCell a h b c (X 1) .II) :
    sarea (0,a) (X 0) (X 1) < 0 :=
  p.lowerData.mixed_left_negative hP hQ

theorem Placement.central_same_line (p : Placement a h b c e f X u)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hh : sarea (0,h) (X 0) (X 1) < 0) (hc : sarea (c,0) (X 0) (X 1) < 0) :
    0 < sarea (0,a) (X 0) (X 1) ∧ 0 < sarea (b,0) (X 0) (X 1) :=
  p.lowerData.central_same_line hP hh hc

theorem Placement.central_bad_orientation (p : Placement a h b c e f X u)
    (hP : InLowerSupportCell a h b c (X 0) .II) (hQ : InLowerSupportCell a h b c (X 1) .II)
    (ha' : sarea (0,a) (X 0) (X 1) < 0) (hb' : 0 < sarea (b,0) (X 0) (X 1)) : False :=
  p.lowerData.central_bad_orientation hP hQ ha' hb'

/-- The central line can be oriented with H negative and the two lower
contacts positive. The transpose preserves both cap alternatives. -/
theorem Placement.central_line_cases (p : Placement a h b c e f X u)
    (hP : InLowerSupportCell a h b c (X 0) .II) (hQ : InLowerSupportCell a h b c (X 1) .II) :
    ∃ (a' h' b' c' e' f' : ℝ) (X' : Fin 4 → Point) (u' : Side),
      Placement a' h' b' c' e' f' X' u' ∧
        InLowerSupportCell a' h' b' c' (X' 0) .II ∧ InLowerSupportCell a' h' b' c' (X' 1) .II ∧
        sarea (0,h') (X' 0) (X' 1) < 0 ∧ 0 < sarea (0,a') (X' 0) (X' 1) ∧
        0 < sarea (b',0) (X' 0) (X' 1) := by
  suffices normal (Y : Fin 4 → Point) (q : Placement a h b c e f Y u)
      (hY : InLowerSupportCell a h b c (Y 0) .II) (hZ : InLowerSupportCell a h b c (Y 1) .II)
      (hn : sarea (0,h) (Y 0) (Y 1) < 0) :
      ∃ (a' h' b' c' e' f' : ℝ) (X' : Fin 4 → Point) (u' : Side),
        Placement a' h' b' c' e' f' X' u' ∧
          InLowerSupportCell a' h' b' c' (X' 0) .II ∧ InLowerSupportCell a' h' b' c' (X' 1) .II ∧
          sarea (0,h') (X' 0) (X' 1) < 0 ∧ 0 < sarea (0,a') (X' 0) (X' 1) ∧
          0 < sarea (b',0) (X' 0) (X' 1)
  · rcases lt_or_gt_of_ne (p.area_ne 1 6 7 (by decide) (by decide) (by decide)) with hn | hp
    · exact normal X p hP hQ hn
    · apply normal _ p.swap hQ hP
      change sarea (0,h) (X 1) (X 0) < 0
      rw [sarea_swap₂₃]
      exact neg_lt_zero.mpr hp
  · rcases lt_or_gt_of_ne (q.area_ne 3 6 7 (by decide) (by decide) (by decide)) with hc | hc
    · obtain ⟨ha,hb⟩ := q.central_same_line hY hn hc
      exact ⟨a,h,b,c,e,f,Y,u,q,hY,hZ,hn,ha,hb⟩
    · rcases lt_or_gt_of_ne (q.area_ne 0 6 7 (by decide) (by decide) (by decide)) with ha | ha <;>
        rcases lt_or_gt_of_ne (q.area_ne 2 6 7 (by decide) (by decide) (by decide)) with hb | hb
      · have nh : sarea (0,c) (Nine.SixBoundary.transpose (Y 0)) (Nine.SixBoundary.transpose (Y 1)) < 0 := by
          change 0 < sarea (c,0) (Y 0) (Y 1) at hc
          unfold sarea Nine.SixBoundary.transpose at *
          nlinarith only [hc]
        have na : 0 < sarea (0,b) (Nine.SixBoundary.transpose (Y 0)) (Nine.SixBoundary.transpose (Y 1)) := by
          change sarea (b,0) (Y 0) (Y 1) < 0 at hb
          unfold sarea Nine.SixBoundary.transpose at *
          nlinarith only [hb]
        have nb : 0 < sarea (a,0) (Nine.SixBoundary.transpose (Y 0)) (Nine.SixBoundary.transpose (Y 1)) := by
          change sarea (0,a) (Y 0) (Y 1) < 0 at ha
          unfold sarea Nine.SixBoundary.transpose at *
          nlinarith only [ha]
        exact ⟨b,c,a,h,f,e,_,u.transpose,q.transpose,inLowerSupportCell_transpose hY,
          inLowerSupportCell_transpose hZ,nh,na,nb⟩
      · exact (q.central_bad_orientation hY hZ ha hb).elim
      · exfalso
        apply q.swap.central_bad_orientation hZ hY
        · change sarea (0,a) (Y 1) (Y 0) < 0
          rw [sarea_swap₂₃]
          exact neg_lt_zero.mpr ha
        · change 0 < sarea (b,0) (Y 1) (Y 0)
          rw [sarea_swap₂₃]
          exact neg_pos.mpr hb
      · exact ⟨a,h,b,c,e,f,Y,u,q,hY,hZ,hn,ha,hb⟩

end

end Heilbronn.Ten.SixBoundary.TwoLowerSide
