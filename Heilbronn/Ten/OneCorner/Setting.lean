module

public import Heilbronn.Ten.Setup.Families
public import Heilbronn.Ten.Hulls.QuadrilateralThree
public import Heilbronn.Ten.Hulls.TriangleOccupancy
public import Heilbronn.Nine.Corners.OneCorner

/-! The five placement cells for the one-corner family, including square-side points. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner

open Heilbronn.Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

/-- The anchors `O,C,D,F,H` followed by the five free labels. -/
def config (h c d f : ℝ) (X : Fin 5 → Point) : Fin 10 → Point :=
  Fin.append ![(0,0), (c,0), (1,d), (f,1), (0,h)] X

abbrev freeIndex (i : Fin 5) : Fin 10 := Fin.natAdd 5 i

@[simp] theorem config_freeIndex (h c d f : ℝ) (X : Fin 5 → Point) (i : Fin 5) :
    config h c d f X (freeIndex i) = X i := Fin.append_right _ _ _

/-- The lower anchor triangle, the central anchor quadrilateral and the three exterior caps. -/
inductive Cell
  | lower | central | right | top | left
  deriving DecidableEq

instance : Fintype Cell :=
  ⟨{.lower, .central, .right, .top, .left}, by intro x; cases x <;> decide⟩

/-- Each cap excludes its actual chord but allows its two outer edges of the square. -/
def InCell (h c d f : ℝ) (Z : Point) : Cell → Prop
  | .lower => InTriangle Z (0,0) (c,0) (0,h)
  | .central => InQuad Z (0,h) (c,0) (1,d) (f,1)
  | .right => sarea (c,0) (1,d) Z < 0
  | .top => sarea (1,d) (f,1) Z < 0
  | .left => sarea (f,1) (0,h) Z < 0

open Classical in
def cellLabels (h c d f : ℝ) (X : Fin 5 → Point) (k : Cell) : Finset (Fin 5) :=
  Finset.univ.filter (fun i => InCell h c d f (X i) k)

abbrev cellCount (h c d f : ℝ) (X : Fin 5 → Point) (k : Cell) := (cellLabels h c d f X k).card

theorem mem_cellLabels {h c d f : ℝ} {X : Fin 5 → Point} {k : Cell} {i : Fin 5} :
    i ∈ cellLabels h c d f X k ↔ InCell h c d f (X i) k := by
  classical
  simp [cellLabels]

/-- The canonical one-corner labels, with free points in the closed square. -/
theorem exists_config {P : Fin 10 → Point} (hP : IsC1 P) :
    ∃ h c d f X, C1Anchors h c d f ∧ (∀ i, X i ∈ unitSquare) ∧ P = config h c d f X := by
  obtain ⟨h,c,d,f,V,W,X,Y,Z,hA,hV,hW,hX,hY,hZ,-,-,-,rfl⟩ := hP
  exact ⟨h,c,d,f,![V,W,X,Y,Z],hA, (fun i => by fin_cases i; exacts [hV,hW,hX,hY,hZ]),
    funext (fun i => by fin_cases i <;> rfl)⟩

theorem config_mem {h c d f : ℝ} {X : Fin 5 → Point} (hA : C1Anchors h c d f)
    (hX : ∀ i, X i ∈ unitSquare) (i : Fin 10) : config h c d f X i ∈ unitSquare := by
  obtain ⟨hd, hdh, hh, hf, hfc, hc⟩ := hA
  have hh₀ := hd.trans_le hdh
  have hc₀ := hf.trans_le hfc
  refine Fin.addCases (m := 5) (n := 5) (fun i => ?_) (fun i => ?_) i
  · fin_cases i
    · exact ⟨le_rfl, zero_le_one, le_rfl, zero_le_one⟩
    · exact ⟨hc₀.le, hc.le, le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl, hd.le, hdh.trans hh.le⟩
    · exact ⟨hf.le, hfc.trans hc.le, zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one, hh₀.le, hh.le⟩
  · simpa only [config, Fin.append_right] using hX i

section
variable {h c d f : ℝ} {X : Fin 5 → Point}
local notation "P" => config h c d f X
local notation "s" => (93 / 1000 : ℝ)

theorem doubled_clearance (hm : 93 / 2000 ≤ minTriangleArea P) (i j k : Fin 10)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : s ≤ |sarea (P i) (P j) (P k)| := by
  have h := two_le_abs (area_of_le_min hm i j k hij hjk hik)
  linarith only [h]

theorem chord_ne (hm : 93 / 2000 ≤ minTriangleArea P) (i j : Fin 5) (hij : i ≠ j) (k : Fin 5) :
    sarea (P (Fin.castLE (by decide) i)) (P (Fin.castLE (by decide) j)) (X k) ≠ 0 := by
  have distinct (i : Fin 5) : Fin.castLE (by decide) i ≠ freeIndex k := by
    intro e
    have he := congrArg Fin.val e
    change i.val = 5 + k.val at he
    omega
  have hp := ((by norm_num : (0 : ℝ) < 93 / 2000).trans_le hm)
  simpa only [config_freeIndex] using sarea_ne_zero_of_min_pos hp _ _ (freeIndex k)
    ((Fin.castLE_injective _).ne hij) (distinct j) (distinct i)

/-- The two actual corner legs bound the coordinates of every free point. -/
theorem coord_clearance (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hm : 93 / 2000 ≤ minTriangleArea P) (i : Fin 5) :
    s ≤ h*(X i).1 ∧ s ≤ c*(X i).2 := by
  obtain ⟨hd, hdh, hh, hf, hfc, hc⟩ := hA
  have distinct (j : Fin 10) (hj : j.val < 5) : j ≠ freeIndex i := by
    intro e
    rw [e] at hj
    change 5 + i.val < 5 at hj
    omega
  have hx := doubled_clearance hm 4 0 (freeIndex i) (by decide) (distinct 0 (by decide)) (distinct 4 (by decide))
  have hy := doubled_clearance hm 0 1 (freeIndex i) (by decide) (distinct 1 (by decide)) (distinct 0 (by decide))
  rw [config_freeIndex] at hx hy
  change s ≤ |sarea (0,h) (0,0) (X i)| at hx
  change s ≤ |sarea (0,0) (c,0) (X i)| at hy
  rw [show sarea (0,h) (0,0) (X i) = h*(X i).1 by simp [sarea],
    abs_of_nonneg (mul_nonneg (hd.trans_le hdh).le (hX i).1)] at hx
  rw [show sarea (0,0) (c,0) (X i) = c*(X i).2 by simp [sarea],
    abs_of_nonneg (mul_nonneg (hf.trans_le hfc).le (hX i).2.2.1)] at hy
  exact ⟨hx,hy⟩

private theorem right_above {Z : Point} (hA : C1Anchors h c d f) (hZ : Z ∈ unitSquare)
    (hr : sarea (c,0) (1,d) Z < 0) : 0 < sarea (0,h) (c,0) Z := by
  obtain ⟨hd, hdh, hh, hf, hfc, hc⟩ := hA
  have h0 : 0 ≤ (1-c)*Z.2 := mul_nonneg (sub_nonneg.mpr hc.le) hZ.2.2.1
  have hx : 0 < d*(Z.1-c) := by unfold sarea at hr; nlinarith only [hr,h0]
  have hxc := pos_of_mul_pos_right hx hd.le
  unfold sarea
  nlinarith only [mul_pos (hd.trans_le hdh) hxc, mul_nonneg (hf.trans_le hfc).le hZ.2.2.1]

private theorem left_above {Z : Point} (hA : C1Anchors h c d f) (hZ : Z ∈ unitSquare)
    (hr : sarea (f,1) (0,h) Z < 0) : 0 < sarea (0,h) (c,0) Z := by
  obtain ⟨hd, hdh, hh, hf, hfc, hc⟩ := hA
  have h0 : 0 ≤ (1-h)*Z.1 := mul_nonneg (sub_nonneg.mpr hh.le) hZ.1
  have hx : 0 < f*(Z.2-h) := by unfold sarea at hr; nlinarith only [hr,h0]
  have hy := pos_of_mul_pos_right hx hf.le
  unfold sarea
  nlinarith only [mul_pos (hf.trans_le hfc) hy, mul_nonneg (hd.trans_le hdh).le hZ.1]

private theorem top_above {Z : Point} (hA : C1Anchors h c d f) (hZ : Z ∈ unitSquare)
    (hr : sarea (1,d) (f,1) Z < 0) : 0 < sarea (0,h) (c,0) Z := by
  obtain ⟨hd, hdh, hh, hf, hfc, hc⟩ := hA
  have hcap : Z ∈ convexHull ℝ ({(f,1),(1,d),(1,1)} : Set Point) := by
    apply mem_convexHull_of_sarea
    · unfold sarea
      nlinarith only [mul_pos (sub_pos.mpr (hfc.trans_lt hc)) (sub_pos.mpr (hdh.trans_lt hh))]
    · unfold sarea
      nlinarith only [mul_nonneg (sub_nonneg.mpr (hdh.trans hh.le)) (sub_nonneg.mpr hZ.2.1)]
    · unfold sarea
      nlinarith only [mul_nonneg (sub_nonneg.mpr (hfc.trans hc.le)) (sub_nonneg.mpr hZ.2.2.2)]
    · rw [sarea_swap₁₂]
      linarith only [hr]
  have hc0 : 0 < c := hf.trans_le hfc
  have hh0 : 0 < h := hd.trans_le hdh
  have hF : 0 < sarea (0,h) (c,0) (f,1) := by
    unfold sarea
    nlinarith only [mul_pos hc0 (sub_pos.mpr hh), mul_pos hh0 hf]
  have hD : 0 < sarea (0,h) (c,0) (1,d) := by
    unfold sarea
    nlinarith only [mul_pos hc0 hd, mul_pos hh0 (sub_pos.mpr hc)]
  have hU : 0 < sarea (0,h) (c,0) (1,1) := by
    unfold sarea
    nlinarith only [mul_pos hc0 (sub_pos.mpr hh), hh0]
  obtain ⟨α,β,γ,hα,hβ,hγ,hs,rfl⟩ := exists_bary_of_mem_convexHull hcap
  have he : sarea (0,h) (c,0) (α*f+β+γ, α+β*d+γ) =
      α*sarea (0,h) (c,0) (f,1) + β*sarea (0,h) (c,0) (1,d) + γ*sarea (0,h) (c,0) (1,1) := by
    unfold sarea
    linear_combination (c*h)*hs
  simp only [mul_one]
  rw [he]
  let m := min (sarea (0,h) (c,0) (f,1)) (min (sarea (0,h) (c,0) (1,d)) (sarea (0,h) (c,0) (1,1)))
  have hm : 0 < m := lt_min hF (lt_min hD hU)
  have hmF : m ≤ sarea (0,h) (c,0) (f,1) := min_le_left _ _
  have hmD : m ≤ sarea (0,h) (c,0) (1,d) := (min_le_right _ _).trans (min_le_left _ _)
  have hmU : m ≤ sarea (0,h) (c,0) (1,1) := (min_le_right _ _).trans (min_le_right _ _)
  have ht : α*m + β*m + γ*m = m := by linear_combination m*hs
  linarith only [hm, ht, mul_le_mul_of_nonneg_left hmF hα, mul_le_mul_of_nonneg_left hmD hβ,
    mul_le_mul_of_nonneg_left hmU hγ]

/-- Every free point has exactly one placement. The absence of free points on actual
chords follows from the positive minimum. -/
theorem placement (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hm : 93 / 2000 ≤ minTriangleArea P) (i : Fin 5) : ∃! k, InCell h c d f (X i) k := by
  let Z := X i
  have nHC : sarea (0,h) (c,0) Z ≠ 0 := chord_ne hm 4 1 (by decide) i
  have nCD : sarea (c,0) (1,d) Z ≠ 0 := chord_ne hm 1 2 (by decide) i
  have nDF : sarea (1,d) (f,1) Z ≠ 0 := chord_ne hm 2 3 (by decide) i
  have nFH : sarea (f,1) (0,h) Z ≠ 0 := chord_ne hm 3 4 (by decide) i
  obtain ⟨hx,hy⟩ := coord_clearance hA hX hm i
  have hData := hA
  obtain ⟨hd, hdh, hh, hf, hfc, hc⟩ := hData
  have hx' : 0 < Z.1 := pos_of_mul_pos_right (by linarith only [hx]) (hd.trans_le hdh).le
  have hy' : 0 < Z.2 := pos_of_mul_pos_right (by linarith only [hy]) (hf.trans_le hfc).le
  have hsep : ∀ j k, InCell h c d f Z j → InCell h c d f Z k → j = k := by
    have hcap := Heilbronn.Nine.OneCorner.caps_disjoint hA (hX i)
    intro j k
    cases j <;> cases k <;> intro hj hk <;> try rfl
    all_goals
      exfalso
      first
      | have hl : 0 < sarea (c,0) (0,h) Z := hj.2.1
        have hr : 0 < sarea (0,h) (c,0) Z := hk.1
        rw [sarea_swap₁₂ (0,h) (c,0)] at hl
        linarith only [hl,hr]
      | have hl : 0 < sarea (c,0) (0,h) Z := hk.2.1
        have hr : 0 < sarea (0,h) (c,0) Z := hj.1
        rw [sarea_swap₁₂ (0,h) (c,0)] at hl
        linarith only [hl,hr]
      | exact (not_lt_of_ge (right_above hA (hX i) hk).le) (by
          have hl : 0 < sarea (c,0) (0,h) Z := hj.2.1
          rwa [sarea_swap₁₂ (0,h) (c,0), neg_pos] at hl)
      | exact (not_lt_of_ge (top_above hA (hX i) hk).le) (by
          have hl : 0 < sarea (c,0) (0,h) Z := hj.2.1
          rwa [sarea_swap₁₂ (0,h) (c,0), neg_pos] at hl)
      | exact (not_lt_of_ge (left_above hA (hX i) hk).le) (by
          have hl : 0 < sarea (c,0) (0,h) Z := hj.2.1
          rwa [sarea_swap₁₂ (0,h) (c,0), neg_pos] at hl)
      | exact (not_lt_of_ge (right_above hA (hX i) hj).le) (by
          have hl : 0 < sarea (c,0) (0,h) Z := hk.2.1
          rwa [sarea_swap₁₂ (0,h) (c,0), neg_pos] at hl)
      | exact (not_lt_of_ge (top_above hA (hX i) hj).le) (by
          have hl : 0 < sarea (c,0) (0,h) Z := hk.2.1
          rwa [sarea_swap₁₂ (0,h) (c,0), neg_pos] at hl)
      | exact (not_lt_of_ge (left_above hA (hX i) hj).le) (by
          have hl : 0 < sarea (c,0) (0,h) Z := hk.2.1
          rwa [sarea_swap₁₂ (0,h) (c,0), neg_pos] at hl)
      | exact (not_lt_of_ge hj.2.1.le) hk
      | exact (not_lt_of_ge hj.2.2.1.le) hk
      | exact (not_lt_of_ge hj.2.2.2.le) hk
      | exact (not_lt_of_ge hk.2.1.le) hj
      | exact (not_lt_of_ge hk.2.2.1.le) hj
      | exact (not_lt_of_ge hk.2.2.2.le) hj
      | exact hcap.1 ⟨hj,hk⟩
      | exact hcap.1 ⟨hk,hj⟩
      | exact hcap.2.1 ⟨hj,hk⟩
      | exact hcap.2.1 ⟨hk,hj⟩
      | exact hcap.2.2 ⟨hj,hk⟩
      | exact hcap.2.2 ⟨hk,hj⟩
  suffices he : ∃ k, InCell h c d f (X i) k by
    obtain ⟨k,hk⟩ := he
    exact ⟨k,hk,fun j hj => hsep j k hj hk⟩
  rcases lt_or_gt_of_ne nHC with hHC | hHC
  · refine ⟨.lower, ?_⟩
    show InTriangle Z (0,0) (c,0) (0,h)
    refine ⟨?_, ?_, ?_⟩
    · simp [sarea]; exact mul_pos (hf.trans_le hfc) hy'
    · rw [sarea_swap₁₂, neg_pos]; exact hHC
    · simp [sarea]; nlinarith only [mul_pos (hd.trans_le hdh) hx']
  rcases lt_or_gt_of_ne nCD with hc' | hc'
  · exact ⟨.right,hc'⟩
  rcases lt_or_gt_of_ne nDF with hd' | hd'
  · exact ⟨.top,hd'⟩
  rcases lt_or_gt_of_ne nFH with hf' | hf'
  · exact ⟨.left,hf'⟩
  exact ⟨.central,hHC,hc',hd',hf'⟩

end
end Heilbronn.Ten.OneCorner
