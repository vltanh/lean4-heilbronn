module

public import Heilbronn.Ten.OneCorner.ThreeLowerTwoTop.Separation
public import Heilbronn.Ten.OneCorner.Pentagon.InitialSigns
public import Heilbronn.Ten.OneCorner.Pentagon.Normalize
public import Heilbronn.Ten.OneCorner.Pentagon.RayExclusions
import Heilbronn.Nine.C1.OneLower.CompB
import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.InitialGeometry

/-! The reflected lower mesh and the starting signs for the two top-cap points. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.ThreeLowerTwoTop

open Pentagon Cover SignTrace
open Nine.CornerFamilies (MeshLabelled)
open Nine.SixBoundary (transpose)
open SidePairOppositeCentral (lower_extra_signs)

local notation "s" => (93 / 1000 : ℝ)

structure TopCore (h c d f : ℝ) (X Y Z P Q : Point) : Prop where
  lower : LowerCore h c d f X Y Z P Q
  capP : TopEdges h c d f P
  capQ : TopEdges h c d f Q

section
variable {h c d f : ℝ} {X Y Z P Q : Point}

local notation "W" => config h c d f ![X,Y,Z,P,Q]
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

theorem topCore_of_mesh (ha : C1Anchors h c d f)
    (hm : 93 / 2000 ≤ minTriangleArea W) (hmesh : MeshLabelled H O C X Y Z)
    (hp : InCell h c d f P .top) (hq : InCell h c d f Q .top)
    (hP : P ∈ unitSquare) (hQ : Q ∈ unitSquare) (ho : sarea H P Q < 0) :
    TopCore h c d f X Y Z P Q := by
  have hp' := top_edges ha hP hp
  have hq' := top_edges ha hQ hq
  have hL := lower_mesh_of_labelled ha hmesh
  let zeros : Fin 5 → Point := fun _ => O
  have hs₀ := config_mem (X := zeros) ha fun _ => ⟨le_rfl,zero_le_one,le_rfl,zero_le_one⟩
  have lower_sq {T : Point} (hi : InTriangle T O C H) : T ∈ unitSquare :=
    Nine.C1OneLowerB.inSquare_of_inTriangle hi (hs₀ 0) (hs₀ 1) (hs₀ 4)
  have hs : ∀ i, W i ∈ unitSquare := config_mem ha (by
    intro i
    fin_cases i
    · exact lower_sq hL.x_in
    · exact lower_sq hL.y_in
    · exact lower_sq hL.z_in
    · exact hP
    · exact hQ)
  exact ⟨⟨ha,hm,hmesh,hs,hp'.hc,hq'.hc,ho⟩,hp',hq'⟩

theorem TopCore.transpose_ordered (S : TopCore h c d f X Y Z P Q) :
    TopCore c h f d (transpose Z) (transpose Y) (transpose X) (transpose P) (transpose Q) ∨
      TopCore c h f d (transpose Z) (transpose Y) (transpose X) (transpose Q) (transpose P) := by
  let T : Fin 5 → Point := transpose ∘ ![X,Y,Z,P,Q]
  have hT : 93 / 2000 ≤ minTriangleArea (config c h f d T) := by
    dsimp only [T]
    rw [minTriangleArea_transpose]
    exact S.lower.clearance
  have hM : 93 / 2000 ≤ minTriangleArea
      (config c h f d ![transpose Z,transpose Y,transpose X,transpose P,transpose Q]) :=
    min_sub hT _ ![0,1,2,3,4,7,6,5,8,9] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
  have hM' : 93 / 2000 ≤ minTriangleArea
      (config c h f d ![transpose Z,transpose Y,transpose X,transpose Q,transpose P]) :=
    min_sub hT _ ![0,1,2,3,4,7,6,5,9,8] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
  have ha := anchors_transpose S.lower.anchors
  have hmesh := reverse_mesh_transpose S.lower.lower_mesh
  have hp := inCell_transpose (h := h) (c := c) (k := .top) (S.capP.df : InCell h c d f P .top)
  have hq := inCell_transpose (h := h) (c := c) (k := .top) (S.capQ.df : InCell h c d f Q .top)
  have hP := unitSquare_transpose (S.lower.square 8 : P ∈ unitSquare)
  have hQ := unitSquare_transpose (S.lower.square 9 : Q ∈ unitSquare)
  have hn : sarea (0,c) (transpose P) (transpose Q) ≠ 0 :=
    sarea_ne_zero_of_min_pos ((by norm_num : (0 : ℝ) < 93/2000).trans_le hM)
      4 8 9 (by decide) (by decide) (by decide)
  rcases lt_or_gt_of_ne hn with hn | hn
  · exact Or.inl (topCore_of_mesh ha hM hmesh hp hq hP hQ hn)
  · apply Or.inr
    apply topCore_of_mesh ha hM' hmesh hq hp hQ hP
    rwa [sarea_swap₂₃,neg_lt_zero]

/-- The two signed tests through the middle lower point use the cap and sector bounds. -/
theorem top_through_y (hA : C1Anchors h c d f)
    (hy : InTriangle Y O C H) {R : Point} (hR : R ∈ unitSquare)
    (e : TopEdges h c d f R) : 0 < sarea F Y R ∧ sarea D Y R < 0 := by
  have hSq := lower_extra_signs hA hy
  have hx : Y.1 < 1 := by
    have hy₀ : 0 < c*Y.2 := by simpa [sarea] using hy.1
    have hline : 0 < c*h-h*Y.1-c*Y.2 := by
      have hh := hy.2.1
      simp only [sarea] at hh
      nlinarith only [hh]
    have hh := hA.1.trans_le hA.2.1
    have e₁ : 0 < h*(c-Y.1) := by linarith only [hy₀,hline]
    exact (sub_pos.mp (pos_of_mul_pos_right e₁ hh.le)).trans hA.2.2.2.2.2
  have hy' : Y.2 < 1 := by
    have hz₀ : 0 < h*Y.1 := by simpa [sarea] using hy.2.2
    have hline : 0 < c*h-h*Y.1-c*Y.2 := by
      have hh := hy.2.1
      simp only [sarea] at hh
      nlinarith only [hh]
    have hc := hA.2.2.2.1.trans_le hA.2.2.2.2.1
    have e₂ : 0 < c*(h-Y.2) := by linarith only [hz₀,hline]
    exact (sub_pos.mp (pos_of_mul_pos_right e₂ hc.le)).trans hA.2.2.1
  have eF : (1-d)*sarea F Y R = -(1-Y.2)*sarea D F R + (1-R.2)*sarea D F Y := by
    simp only [sarea]
    ring
  have eD : (1-f)*sarea D Y R = (1-Y.1)*sarea D F R - (1-R.1)*sarea D F Y := by
    simp only [sarea]
    ring
  constructor
  · apply pos_of_mul_pos_right _ (sub_nonneg.mpr (hA.2.1.trans hA.2.2.1.le))
    rw [eF]
    exact add_pos_of_pos_of_nonneg
      (by have := mul_pos (sub_pos.mpr hy') (neg_pos.mpr e.df); linarith only [this])
      (mul_nonneg (sub_nonneg.mpr hR.2.2.2) hSq.2.2.2.1.le)
  · apply neg_of_mul_neg_right _ (sub_nonneg.mpr (hA.2.2.2.2.1.trans hA.2.2.2.2.2.le))
    rw [eD]
    exact sub_neg_of_lt ((mul_neg_of_pos_of_neg (sub_pos.mpr hx) e.df).trans_le
      (mul_nonneg (sub_nonneg.mpr hR.2.1) hSq.2.2.2.1.le))

/-- The exterior placement changes the two DF signs and adds six tests per cap point. -/
def topBaseSigns : List SFact := placementSigns ⟨false,true,false,false,true,false⟩ ++ [
    orient 0 3 8 true, orient 0 4 8 false, orient 1 3 8 true, orient 2 4 8 false,
    orient 4 5 8 true, orient 3 5 8 false,
    orient 0 3 9 true, orient 0 4 9 false, orient 1 3 9 true, orient 2 4 9 false,
    orient 4 5 9 true, orient 3 5 9 false]

theorem TopCore.base_signs (S : TopCore h c d f X Y Z P Q) (huv : Y.2 ≤ Y.1) :
    AllHold (SFact.Holds (physicalPoint (coordinates h c d f X Y Z P Q))) topBaseSigns := by
  apply (S.lower.placement_signs huv (word := ⟨false,true,false,false,true,false⟩)
    (by change sarea H F P < 0; rw [sarea_swap₁₂,neg_lt_zero]; exact S.capP.fh) S.capP.cd S.capP.df
    (by change sarea H F Q < 0; rw [sarea_swap₁₂,neg_lt_zero]; exact S.capQ.fh) S.capQ.cd S.capQ.df).append
  have hp := top_through_y S.lower.anchors S.lower.lowerMesh.y_in (S.lower.square 8) S.capP
  have hq := top_through_y S.lower.anchors S.lower.lowerMesh.y_in (S.lower.square 9) S.capQ
  simp only [AllHold,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨Bracket.fact_intro (0,3,8) true S.capP.od,Bracket.fact_intro (0,4,8) false S.capP.of_line,
    Bracket.fact_intro (1,3,8) true S.capP.hd,Bracket.fact_intro (2,4,8) false S.capP.cf,
    Bracket.fact_intro (4,5,8) true hp.1,Bracket.fact_intro (3,5,8) false hp.2,
    Bracket.fact_intro (0,3,9) true S.capQ.od,Bracket.fact_intro (0,4,9) false S.capQ.of_line,
    Bracket.fact_intro (1,3,9) true S.capQ.hd,Bracket.fact_intro (2,4,9) false S.capQ.cf,
    Bracket.fact_intro (4,5,9) true hq.1,Bracket.fact_intro (3,5,9) false hq.2⟩

theorem TopCore.separates (S : TopCore h c d f X Y Z P Q) : sarea D P Q * sarea F P Q < 0 := by
  obtain ⟨hd,hdh,hh,hf,hfc,hc⟩ := S.lower.anchors
  have hhf : s ≤ h*f := by
    have hs : s ≤ sarea F H O :=
      S.lower.signed 3 4 0 (by decide) (by decide) (by decide)
        (show 0 < sarea F H O by simp [sarea]; nlinarith only [mul_pos hf (hd.trans_le hdh)])
    simp only [sarea] at hs
    nlinarith only [hs]
  have hcd : s ≤ c*d := by
    have hs : s ≤ sarea O C D :=
      S.lower.signed 0 1 2 (by decide) (by decide) (by decide)
        (show 0 < sarea O C D by simpa [sarea] using mul_pos (hf.trans_le hfc) hd)
    simpa [sarea] using hs
  have ha : AnchorBox h c d f :=
    ⟨hd,hf,hdh,hfc,hh.le,hc.le,S.lower.lower_factors.2.2.2.2.2.le,hhf,hcd⟩
  have hA : 0 < sideA c d f := add_pos_of_pos_of_nonneg (sub_pos.mpr hc)
    (mul_nonneg hd.le (sub_nonneg.mpr hfc))
  have hU : 0 < sideU h d f := add_pos_of_pos_of_nonneg (sub_pos.mpr hh)
    (mul_nonneg hf.le (sub_nonneg.mpr hdh))
  have make (r : Fin 2) : CapClearance h c d f (W (upperIndex r)) := by
    have go {i j : Fin 10} (hij : i ≠ j) (hi : i.val < 8) (hj : j.val < 8)
        (hs : sarea (W i) (W j) (W (upperIndex r)) < 0) :
        s ≤ -sarea (W i) (W j) (W (upperIndex r)) := by
      have h := doubled_clearance S.lower.clearance i j (upperIndex r) hij
        (by intro e; rw [e] at hj; change 8+r.val < 8 at hj; omega)
        (by intro e; rw [e] at hi; change 8+r.val < 8 at hi; omega)
      rwa [abs_of_neg hs] at h
    fin_cases r
    · exact ⟨go (i := 4) (j := 3) (by decide) (by decide) (by decide)
          (by change sarea H F P < 0; rw [sarea_swap₁₂,neg_lt_zero]; exact S.capP.fh),
        S.lower.signed 1 2 8 (by decide) (by decide) (by decide) S.capP.cd,
        go (i := 2) (j := 3) (by decide) (by decide) (by decide) S.capP.df⟩
    · exact ⟨go (i := 4) (j := 3) (by decide) (by decide) (by decide)
          (by change sarea H F Q < 0; rw [sarea_swap₁₂,neg_lt_zero]; exact S.capQ.fh),
        S.lower.signed 1 2 9 (by decide) (by decide) (by decide) S.capQ.cd,
        go (i := 2) (j := 3) (by decide) (by decide) (by decide) S.capQ.df⟩
  exact cap_pair_separates ha hA hU (make 0) (make 1)
    (doubled_clearance S.lower.clearance 2 8 9 (by decide) (by decide) (by decide))
    (doubled_clearance S.lower.clearance 3 8 9 (by decide) (by decide) (by decide))

end

theorem exists_top_core {h c d f : ℝ} {X : Fin 5 → Point} (ha : C1Anchors h c d f)
    (hs : ∀ i, X i ∈ unitSquare) (hm : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    (hl : cellCount h c d f X .lower = 3) (ht : cellCount h c d f X .top = 2) :
    ∃ h c d f : ℝ, ∃ U Y Z P Q : Point, TopCore h c d f U Y Z P Q ∧ Y.2 ≤ Y.1 := by
  obtain ⟨U,Y,Z,P,Q,hmin,hmesh,hp,hq,hP,hQ,ho⟩ := exists_mesh_pair (by decide) ha hs hm hl ht
  have S := topCore_of_mesh ha hmin hmesh hp hq hP hQ ho
  rcases le_total Y.2 Y.1 with huv | huv
  · exact ⟨h,c,d,f,U,Y,Z,P,Q,S,huv⟩
  · rcases S.transpose_ordered with ht | ht
    · exact ⟨c,h,f,d,transpose Z,transpose Y,transpose U,transpose P,transpose Q,ht,huv⟩
    · exact ⟨c,h,f,d,transpose Z,transpose Y,transpose U,transpose Q,transpose P,ht,huv⟩

end Heilbronn.Ten.OneCorner.ThreeLowerTwoTop
