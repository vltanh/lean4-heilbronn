module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.Upper
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.Construction

/-! The directed lower-to-upper crossing and its common coordinate bounds. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps

open EightBoundary Normalization
open Nine.SixBoundary (transpose)
open Nine.SixBoundaryTwoSideUpper (octagonXY)
open Nine.RadialCatalogue (InPolygon)
open TwoLowerSide (physical)

/-- The two interior points occupy different quadrilaterals. -/
structure MixedPlacement (a h b c e f : ℝ) (X : Fin 4 → Point) : Prop
    extends Placement a h b c e f X where
  interior : ∀ i, InOpenSquare (X i)
  lowerP : InCell a h b c e f (X 0) .lower
  upperQ : InCell a h b c e f (X 1) .upper
  contact_order : e ≤ f
  competitive : Astar ≤ minTriangleArea (sixConfig a h b c e f X)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "P" => X 0
local notation "Q" => X 1
local notation "s" => (93/1000 : ℝ)

/-- Transposition imposes the weak contact order while retaining the lower point first. -/
theorem exists_mixed_ordered (p : Placement a h b c e f X) (hs : ∀ i, InOpenSquare (X i))
    (hl : InCell a h b c e f P .lower) (hu : InCell a h b c e f Q .upper)
    (hm : Astar ≤ minTriangleArea (sixConfig a h b c e f X)) :
    ∃ (a' h' b' c' e' f' : ℝ) (Y : Fin 4 → Point), MixedPlacement a' h' b' c' e' f' Y := by
  rcases le_total e f with hef | hef
  · exact ⟨a,h,b,c,e,f,X,p,hs,hl,hu,hef,hm⟩
  · let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    let Y := transpose ∘ (X ∘ σ)
    have hY (i : Fin 4) : InOpenSquare (Y i) :=
      ⟨(hs (σ i)).2.2.1,(hs (σ i)).2.2.2,(hs (σ i)).1,(hs (σ i)).2.1⟩
    have hM : Astar ≤ minTriangleArea (sixConfig b c a h f e Y) := by
      simp only [Y,minTriangleArea_transpose]
      exact relabel_clearance hm σ σ.injective
    exact ⟨b,c,a,h,f,e,Y,p.transposed,hY,inCell_transpose hl,inCell_transpose hu,hef,hM⟩

theorem MixedPlacement.lower_in_radial_octagon (p : MixedPlacement a h b c e f X) :
    InPolygon V P :=
  p.lower_in_octagon 0 p.lowerP

theorem MixedPlacement.upper_in_radial_octagon (p : MixedPlacement a h b c e f X) :
    InPolygon V Q :=
  p.toPlacement.upper_in_radial_octagon 1 p.upperQ

theorem MixedPlacement.initial_box (p : MixedPlacement a h b c e f X) (i : Fin 14) :
    (upperBoxLower i : ℝ) ≤ physical a h b c e f X i ∧
      physical a h b c e f X i ≤ (upperBoxUpper i : ℝ) :=
  p.toPlacement.initial_box p.lower_in_radial_octagon p.upper_in_radial_octagon i

/-- The first edge in each pair belongs to the lower part of the octagon. -/
def directedMixedPairs : Finset (Fin 8 × Fin 8) :=
  {(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(7,2),(7,3),(7,4)}

private theorem mixed_direction_finite :
    ∀ i j : Fin 8, edgePair i j ∈ mixedPairs →
      ¬ (2 ≤ i ∧ 2 ≤ i+1) → (i,j) ∈ directedMixedPairs := by
  decide +kernel

private theorem Placement.diagonal_side_nonneg (p : Placement a h b c e f X) (i : Fin 8)
    (hi : 2 ≤ i) : 0 ≤ sarea (V 7) (V 2) (V i) := by
  by_cases h₂ : i = 2
  · rw [h₂,sarea_self₂₃]
  by_cases h₇ : i = 7
  · rw [h₇,sarea_self₁₃]
  have ht : (3 : Fin 8) < i-7 := by fin_cases i <;> first | contradiction | decide
  have hi' : 7 + (i-7) = i := by abel
  simpa only [show (7:Fin 8)+3=2 from rfl,hi'] using
    (p.cyclic_area_pos 7 (by decide : (0:Fin 8)<3) ht).le

/-- The crossing relation points from the lower edge towards the upper edge. -/
theorem MixedPlacement.ordered_line_cases (p : MixedPlacement a h b c e f X) :
    ∃ i j : Fin 8, Crossings V P Q i j ∧ (i,j) ∈ directedMixedPairs := by
  obtain ⟨i,j,hc,hm⟩ := p.mixed_line_cases p.lowerP p.upperQ
    (p.interior 2).2.1 (p.interior 3).2.2.2
  refine ⟨i,j,hc,mixed_direction_finite i j hm ?_⟩
  rintro ⟨h₁,h₂⟩
  have hq : 0 < sarea (V 7) (V 2) Q := p.upperQ.1
  have hp := hc.entry_side p.lower_in_radial_octagon
    (p.diagonal_side_nonneg i h₁) (p.diagonal_side_nonneg (i+1) h₂) hq
  have hl : 0 < sarea (V 2) (V 7) P := p.lowerP.2.2.2
  rw [sarea_swap₁₂] at hl
  linarith only [hp,hl]

/-- The two diagonal endpoints and the three remaining lower points use
a five-point endpoint bound in the virtual lower triangle. -/
theorem MixedPlacement.lower_support_cost (p : MixedPlacement a h b c e f X) :
    (1457/250)*s ≤ h*c := by
  obtain ⟨ha,hah,_,hb,hbc,_,_,_,_,_⟩ := p.anchors
  have hh := ha.trans hah
  have hc := hb.trans hbc
  have ht : 0 < sarea (c,0) (0,h) (0,0) := by
    unfold sarea
    nlinarith only [mul_pos hh hc]
  have hA : (0,a) ∈ convexHull ℝ ({(c,0),(0,h),(0,0)} : Set Point) :=
    mem_convexHull_of_sarea ht (by simp [sarea])
      (by simp [sarea]; positivity) (by unfold sarea; nlinarith only [mul_pos hc (sub_pos.mpr hah)])
  have hB : (b,0) ∈ convexHull ℝ ({(c,0),(0,h),(0,0)} : Set Point) :=
    mem_convexHull_of_sarea ht (by simp [sarea]; positivity)
      (by simp [sarea]) (by unfold sarea; nlinarith only [mul_pos hh (sub_pos.mpr hbc)])
  have hP : P ∈ convexHull ℝ ({(c,0),(0,h),(0,0)} : Set Point) :=
    mem_convexHull_of_sarea ht (by unfold sarea; nlinarith only [mul_nonneg hh.le (p.square 0).1])
      (by unfold sarea; nlinarith only [mul_nonneg hc.le (p.square 0).2.2.1]) p.lowerP.2.2.2.le
  have hm : 93/2000 ≤ minTriangleArea ![(c,0),(0,h),(0,a),(b,0),P] :=
    min_sub p.clearance _ ![3,1,0,2,6] (by decide) (by decide) (fun i => by fin_cases i <;> rfl)
  have he := Nine.TypeII.endpointTriangleTheorem _ _ _ _ _ _ hA hB hP
  rw [triangleArea_eq,abs_of_pos ht] at he
  unfold sarea at he
  have hs' : s ≤ Nine.TypeII.kEnd*(h*c) := by nlinarith only [hm,he]
  have hsqr := Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))
  have hinv : (3+2*Real.sqrt 2)*Nine.TypeII.kEnd = 1 := by
    unfold Nine.TypeII.kEnd
    nlinarith only [hsqr]
  have H := mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ 3+2*Real.sqrt 2)
  rw [← mul_assoc,hinv,one_mul] at H
  have hr : (707/500:ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith only [H,hr]

private theorem upper_bound_of_lower_clearance {h c x y M : ℝ}
    (hh : 0 < h) (hhM : h ≤ M) (hc : h ≤ c) (hcM : c ≤ M) (hy : 0 ≤ y)
    (hs : s ≤ h*c-(h*x+c*y)) : x+y ≤ M-s/M := by
  have hprod : s ≤ h*(c-(x+y)) := by
    nlinarith only [hs,mul_nonneg (sub_nonneg.mpr hc) hy]
  have hz := pos_of_mul_pos_right ((by norm_num : (0:ℝ)<s).trans_le hprod) hh.le
  have hm := hh.trans_le hhM
  have hbig : s ≤ M*(M-(x+y)) := by
    exact hprod.trans ((mul_le_mul_of_nonneg_right hhM hz.le).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hcM (x+y)) hm.le))
  linarith only [(div_le_iff₀ hm).2 (by rwa [mul_comm] : s ≤ (M-(x+y))*M)]

/-- Current upper bounds on the diagonal endpoints give both coordinate-sum cuts. -/
theorem MixedPlacement.sum_separation (p : MixedPlacement a h b c e f X)
    {M : ℝ} (hhM : h ≤ M) (hcM : c ≤ M) :
    P.1+P.2 ≤ M-s/M ∧ ((1457/250+1)*s)/M ≤ Q.1+Q.2 := by
  have hh := p.anchors.1.trans p.anchors.2.1
  have hc := p.anchors.2.2.2.1.trans p.anchors.2.2.2.2.1
  have hM := hh.trans_le hhM
  have hp := anchor_free_area_ge p.clearance 3 1 (by decide) (by decide) (by decide) 0
  have hq := anchor_free_area_ge p.clearance 1 3 (by decide) (by decide) (by decide) 1
  change s ≤ |sarea (c,0) (0,h) P| at hp
  change s ≤ |sarea (0,h) (c,0) Q| at hq
  rw [abs_of_pos p.lowerP.2.2.2] at hp
  rw [abs_of_pos p.upperQ.1] at hq
  unfold sarea at hp hq
  constructor
  · rcases le_total h c with hhc | hch
    · exact upper_bound_of_lower_clearance hh hhM hhc hcM (p.square 0).2.2.1 (by nlinarith only [hp])
    · simpa only [add_comm P.2 P.1] using upper_bound_of_lower_clearance hc hcM hch hhM
        (p.square 0).1 (show s ≤ c*h-(c*P.2+h*P.1) by nlinarith only [hp])
  · apply (div_le_iff₀ hM).2
    nlinarith only [p.lower_support_cost,hq,mul_nonneg (sub_nonneg.mpr hhM) (p.square 1).1,
      mul_nonneg (sub_nonneg.mpr hcM) (p.square 1).2.2.1]

private theorem mem_convexHull_of_quad {A B C D Y : Point}
    (hABC : 0 < sarea A B C) (hACD : 0 < sarea A C D)
    (hY : Nine.QuadrilateralHull.InQuad Y A B C D) :
    Y ∈ convexHull ℝ ({A,B,C,D} : Set Point) := by
  by_cases h : 0 ≤ sarea A C Y
  · apply convexHull_mono _ (mem_convexHull_of_sarea hACD hY.2.2.1.le hY.2.2.2.le h)
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff,Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  · have h' : 0 ≤ sarea C A Y := by
      rw [sarea_swap₁₂]
      exact neg_nonneg.mpr (lt_of_not_ge h).le
    apply convexHull_mono _ (mem_convexHull_of_sarea hABC hY.2.1.le h' hY.1.le)
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff,Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto

theorem MixedPlacement.lower_hull (p : MixedPlacement a h b c e f X) :
    P ∈ convexHull ℝ ({V 7,V 0,V 1,V 2} : Set Point) :=
  mem_convexHull_of_quad (p.cyclic_area_pos 7 (j := 1) (k := 2) (by decide) (by decide))
    (p.cyclic_area_pos 7 (j := 2) (k := 3) (by decide) (by decide)) p.lowerP

theorem MixedPlacement.upper_hull (p : MixedPlacement a h b c e f X) :
    Q ∈ convexHull ℝ ({V 7,V 2,V 4,V 5} : Set Point) :=
  mem_convexHull_of_quad (p.cyclic_area_pos 7 (j := 3) (k := 5) (by decide) (by decide))
    (p.cyclic_area_pos 7 (j := 5) (k := 6) (by decide) (by decide)) p.upperQ

end Heilbronn.Ten.SixBoundary.OppositeCaps
