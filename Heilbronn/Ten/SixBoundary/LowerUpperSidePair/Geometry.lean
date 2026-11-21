module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Box
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations

/-! Determinant signs and cap estimates for the finite BIRR catalogue. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperSidePair

open IntervalCertificate
open OneCorner.LowerCentralSidePair (Domain)
open TwoLowerSide (vertices)
open UpperSidePairTop (coords)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => sixConfig a h b c e f X

def initialBox : Box := fixedBox

theorem Setting.initialBox_holds (p : Setting a h b c e f X) : initialBox.Holds (coords a h b c e f X) := by
  have h : coords a h b c e f X = LowerUpperPairSide.physical a h b c e f X := by
    funext i
    by_cases hi : i < 14
    · interval_cases i <;> rfl
    · obtain ⟨j,rfl⟩ : ∃ j, i = j+14 := ⟨i-14,by omega⟩
      simp [coords,hi,LowerUpperPairSide.physical]
  rw [h]
  exact p.fixed_box

theorem Setting.actual_square (p : Setting a h b c e f X) (i : Fin 10) : V i ∈ unitSquare := by
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩ := p.anchors
  fin_cases i
  · exact ⟨le_rfl,zero_le_one,ha.le,(hah.trans hh).le⟩
  · exact ⟨le_rfl,zero_le_one,(ha.trans hah).le,hh.le⟩
  · exact ⟨hb.le,(hbc.trans hc).le,le_rfl,zero_le_one⟩
  · exact ⟨(hb.trans hbc).le,hc.le,le_rfl,zero_le_one⟩
  · exact ⟨zero_le_one,le_rfl,ha.le.trans hae,heh.trans hh.le⟩
  · exact ⟨hb.le.trans hbf,hfc.trans hc.le,zero_le_one,le_rfl⟩
  · exact p.square 0
  · exact p.square 1
  · exact p.square 2
  · exact p.square 3

theorem Setting.originalDomain (p : Setting a h b c e f X) : Domain (vertices a h b c e f X) := by
  have he : (fun i : Fin 10 => vertices a h b c e f X i.val) = V := by
    funext i
    simp only [vertices,Nat.mod_eq_of_lt i.isLt,Fin.eta]
  constructor
  · rw [he]
    exact p.clearance
  · intro i
    change ((fun k : Fin 10 => vertices a h b c e f X k.val) i) ∈ unitSquare
    rw [he]
    exact p.actual_square i

/-- A clustered triple inside a triangle in the square violates the clearance. -/
theorem Setting.cluster_false (p : Setting a h b c e f X)
    (i j k q r t : Fin 10) (hinj : Function.Injective ![i,j,k,q,r,t])
    (hQ : InTriangle (V q) (V i) (V j) (V k))
    (hR : InTriangle (V r) (V i) (V j) (V k))
    (hT : InTriangle (V t) (V i) (V j) (V k))
    (hr : InTriangle (V r) (V i) (V j) (V q))
    (ht : InTriangle (V t) (V i) (V j) (V q)) : False := by
  have hn : ¬ Nine.CornerFamilies.Distributed (V i) (V j) (V k) (V q) (V r) (V t) :=
    fun hd => hd.2.2.2.1.1 ⟨Or.inl hr, Or.inl ht⟩
  have hu := ClusteredTriangle.minTriangleArea_lt_of_clustered
    (Or.inl hQ) (Or.inl hR) (Or.inl hT) hn
  have hl : (93/2000 : ℝ) ≤ minTriangleArea ![V i,V j,V k,V q,V r,V t] :=
    min_sub p.clearance _ ![i,j,k,q,r,t] (by decide) hinj (fun m => by fin_cases m <;> rfl)
  have hs := Nine.CornerFamilies.triangleArea_le_half_of_mem_unitSquare _ _ _
    (p.actual_square i) (p.actual_square j) (p.actual_square k)
  linarith only [hu,hl,hs]

theorem Setting.area_ne (p : Setting a h b c e f X) (i j k : Fin 10)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : sarea (V i) (V j) (V k) ≠ 0 := by
  intro hn
  have ha := p.actual_area i j k hij hjk hik
  rw [hn,abs_zero] at ha
  norm_num at ha

theorem Setting.bottom_signs_above (p : Setting a h b c e f X) (i : Fin 4) (hp : 0 < sarea (0,h) (c,0) (X i)) :
    0 < sarea (0,a) (b,0) (X i) ∧ 0 < sarea (0,a) (c,0) (X i) ∧
    sarea (0,a) (0,h) (X i) < 0 ∧ 0 < sarea (b,0) (c,0) (X i) ∧
    sarea (b,0) (0,h) (X i) < 0 ∧ sarea (c,0) (0,h) (X i) < 0 := by
  obtain ⟨ha,hah,hh,hb,hbc,hc,_,_,_,_⟩ := p.anchors
  obtain ⟨hx,hy⟩ := free_span_clearance_closed p.anchors p.clearance i (p.square i)
  have hAB := anchor_free_area_ge p.clearance 0 2 (by decide) (by decide) (by decide) i
  have hx₀ : 0 < (X i).1 := (by norm_num : (0:ℝ)<476439/4193000).trans_le (p.abscissa_floor i)
  have hy₀ : 0 < (X i).2 := (by norm_num : (0:ℝ)<930/5123).trans_le (p.ordinate_floor i)
  have hh₀ := ha.trans hah
  have hc₀ := hb.trans hbc
  refine ⟨SevenBoundary.lowerCorner_pos ha (hah.trans hh) hb (hbc.trans hc)
    (p.square i).1 (p.square i).2.2.1 (by linarith only [hh]) (by linarith only [hc]) hx hy hAB,
    ?_,?_,?_,?_,?_⟩
  all_goals unfold sarea at hp ⊢
  · rcases le_total (X i).1 c with hx' | hx'
    · nlinarith only [hp,mul_nonneg (sub_pos.mpr hah).le (sub_nonneg.mpr hx')]
    · nlinarith only [mul_pos hc₀ hy₀,mul_nonneg ha.le (sub_nonneg.mpr hx')]
  · nlinarith only [mul_pos (sub_pos.mpr hah) hx₀]
  · nlinarith only [hy]
  · rcases le_total (X i).2 h with hy' | hy'
    · nlinarith only [hp,mul_nonneg (sub_pos.mpr hbc).le (sub_nonneg.mpr hy')]
    · nlinarith only [mul_pos hh₀ hx₀,mul_nonneg hb.le (sub_nonneg.mpr hy')]
  · linarith only [hp]

theorem Setting.lower_bottom_signs (p : Setting a h b c e f X) :
    0 < sarea (0,a) (b,0) (X 0) ∧ 0 < sarea (0,a) (c,0) (X 0) ∧
    sarea (0,a) (0,h) (X 0) < 0 ∧ 0 < sarea (b,0) (c,0) (X 0) ∧
    sarea (b,0) (0,h) (X 0) < 0 ∧ 0 < sarea (c,0) (0,h) (X 0) := by
  refine ⟨p.lower.2.1,p.lower_central.1,?_,p.lower.2.2.1,?_,p.lower.2.2.2⟩
  · rw [sarea_swap₁₂]
    exact neg_lt_zero.mpr p.lower.1
  · rw [sarea_swap₁₂]
    exact neg_lt_zero.mpr p.lower_central.2

theorem Setting.lower_outer_signs (p : Setting a h b c e f X) :
    0 < sarea (c,0) (1,e) (X 0) ∧ 0 < sarea (1,e) (f,1) (X 0) ∧
    0 < sarea (1,e) (0,h) (X 0) ∧ 0 < sarea (f,1) (0,h) (X 0) := by
  obtain ⟨_,_,_,_,hACE,_,_,hAEF,hAEH,hAFH,_,_,_,_,_,_,hCEF,hCEH,hCFH,hEFH⟩ :=
    Nine.SixBoundaryHull.anchor_triples p.anchors
  have hp := p.lower_in_HAC
  have h₁ : 0 ≤ sarea (c,0) (1,e) (X 0) :=
    QuadrilateralThree.chord_nonneg hp hCEH.le (by rw [sarea_cycle]; exact hACE.le) (by rw [sarea_self₁₃])
  have h₂ : 0 ≤ sarea (1,e) (f,1) (X 0) := QuadrilateralThree.chord_nonneg hp hEFH.le
    (by rw [sarea_cycle]; exact hAEF.le) (by rw [sarea_cycle]; exact hCEF.le)
  have h₃ : 0 ≤ sarea (1,e) (0,h) (X 0) := QuadrilateralThree.chord_nonneg hp
    (by rw [sarea_self₂₃]) (by rw [sarea_cycle]; exact hAEH.le) (by rw [sarea_cycle]; exact hCEH.le)
  have h₄ : 0 ≤ sarea (f,1) (0,h) (X 0) := QuadrilateralThree.chord_nonneg hp
    (by rw [sarea_self₂₃]) (by rw [sarea_cycle]; exact hAFH.le) (by rw [sarea_cycle]; exact hCFH.le)
  have nz (i j : ℕ) (hi : i < 10) (hj : j < 10) (hij : i ≠ j) (h₁ : i ≠ 6) (h₂ : j ≠ 6) :=
    p.domain.nonzero (a := i) (b := j) (c := 6) hi hj (by decide) hij h₂ h₁
  exact ⟨lt_of_le_of_ne h₁ (nz 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)).symm,
    lt_of_le_of_ne h₂ (nz 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)).symm,
    lt_of_le_of_ne h₃ (nz 3 5 (by decide) (by decide) (by decide) (by decide) (by decide)).symm,
    lt_of_le_of_ne h₄ (nz 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)).symm⟩

/-- The two right edge tests of the outer point dominate its side-cap area. -/
theorem Setting.right_comparison (p : Setting a h b c e f X) :
    0 ≤ sarea (1,e) (f,1) (X 2) + sarea (c,0) (1,e) (X 2) ∧
      0 ≤ sarea (1,e) (0,h) (X 2) + sarea (c,0) (1,e) (X 2) := by
  obtain ⟨ha,hah,_,hb,hbc,_,_,_,_,hfc⟩ := p.anchors
  have hw := (SidePairCases.right_signs p.anchors (p.square 2) p.outerR).2.1.le
  have hr := (p.square 2).2.1
  constructor <;> unfold sarea
  · nlinarith only [hr,mul_nonneg (sub_nonneg.mpr hfc) (sub_nonneg.mpr hw)]
  · nlinarith only [mul_nonneg (ha.trans hah).le (sub_nonneg.mpr hr),
      mul_nonneg (hb.trans hbc).le (sub_nonneg.mpr hw)]

/-- The barycentric reservations bound both signs of every actual cap-vertex test. -/
theorem Setting.barycentric_line (p : Setting a h b c e f X) (A B : Point) :
    let C₀ := sarea A B (c,0)
    let E₀ := sarea A B (1,e)
    let R₀ := sarea A B (X 2)
    min (3*C₀) (5*C₀) + min (3*E₀) (5*E₀) + min (3*R₀) (5*R₀) ≤ 11*sarea A B (X 3) ∧
      11*sarea A B (X 3) ≤ max (3*C₀) (5*C₀) + max (3*E₀) (5*E₀) + max (3*R₀) (5*R₀) := by
  obtain ⟨hCR,hRE,hEC⟩ := p.fan_clearance
  obtain ⟨x,y,z,hx,hy,hz,hs,_,hline⟩ :=
    SidePair.barycentric_reservations p.innerS hCR hRE hEC p.outer_ceiling.le
  have hh (r w : ℝ) (hl : 3 ≤ 11*w) (hu : 11*w ≤ 5) :
      min (3*r) (5*r) ≤ 11*w*r ∧ 11*w*r ≤ max (3*r) (5*r) := by
    rcases le_total 0 r with hr | hr
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hl hr),
        (mul_le_mul_of_nonneg_right hu hr).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hu hr),
        (mul_le_mul_of_nonpos_right hl hr).trans (le_max_left _ _)⟩
  have h₁ := hh (sarea A B (1,e)) x (by linarith only [hx]) (by linarith only [hy,hz,hs])
  have h₂ := hh (sarea A B (c,0)) y (by linarith only [hy]) (by linarith only [hx,hz,hs])
  have h₃ := hh (sarea A B (X 2)) z (by linarith only [hz]) (by linarith only [hx,hy,hs])
  have h₄ := congrArg (fun r : ℝ => 11*r) (hline A B)
  dsimp only at h₄ ⊢
  constructor <;> linarith only [h₁.1,h₂.1,h₃.1,h₁.2,h₂.2,h₃.2,h₄]


end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
