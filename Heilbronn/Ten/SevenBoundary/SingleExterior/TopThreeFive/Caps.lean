module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.Metric
public import Heilbronn.Ten.EightBoundary.TriangleCaps

/-! The two unprojected long triangle caps used by the top three-vertex arc. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive

open SameUpperCap (capHull)
open Nine.RadialCatalogue (InPolygon)
open EightBoundary (EightAnchors boundaryThreshold sarea_AEF_lt_of_six_ears)

local notation "s" => (93/1000 : ℝ)

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "V" => (capHull a h b c d e f G)

theorem aef_bef_area (S : Setting a h b c d e f G O P) :
    sarea (V 0) (V 4) (V 5) < 69/100 ∧ sarea (V 1) (V 4) (V 5) < 69/100 := by
  obtain ⟨⟨ha,hah,hh,hb,hbc,hc,hd,hde,he,hbf,hfc⟩,_,_⟩ := S.anchors
  obtain ⟨_,hg,_,_,_⟩ := upper_support_height S
  have ho : EightAnchors a b c d e f G.1 h :=
    ⟨ha,hah,hh,hb,hbc,hc,hd,hde,he,S.G_open.1,hg,hfc.trans_lt hc⟩
  have hA := S.hull_area 0 1 7 (by decide) (by decide)
  have hB := S.hull_area 0 1 2 (by decide) (by decide)
  have hC := S.hull_area 1 2 3 (by decide) (by decide)
  have hD := S.hull_area 2 3 4 (by decide) (by decide)
  have hG := S.hull_area 5 6 7 (by decide) (by decide)
  have hH := S.hull_area 0 6 7 (by decide) (by decide)
  simp [capHull,sarea] at hA hB hC hD hG hH
  have hp : s ≤ (1-h)*(f-G.1) := by
    nlinarith only [hG,mul_nonneg (hb.le.trans hbf) (sub_nonneg.mpr S.G_open.2.2.2.le)]
  refine ⟨sarea_AEF_lt_of_six_ears ho hA (by change s ≤ _; linarith only [hB])
    (by change s ≤ _; linarith only [hC]) (by change s ≤ _; linarith only [hD]) hp hH,?_⟩
  have hr : EightAnchors b a h G.1 f e d c :=
    ⟨hb,hbc,hc,ha,hah,hh,S.G_open.1,hg,hfc.trans_lt hc,hd,hde,he⟩
  have hcap := sarea_AEF_lt_of_six_ears hr (by change s ≤ _; linarith only [hB]) hA
    hH hp (by change s ≤ _; linarith only [hD]) (by change s ≤ _; linarith only [hC])
  simp [capHull,sarea] at hcap ⊢
  linarith only [hcap]

theorem not_two_in_triangle_of_area_le (S : Setting a h b c d e f G O P)
    {i j k : Fin 8} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (harea : sarea (V i) (V j) (V k) ≤ 69/100)
    (hO : InTriangle O (V i) (V j) (V k)) (hP : InTriangle P (V i) (V j) (V k)) : False := by
  let sel : Fin 5 → Fin 10 := ![hullIndex i,hullIndex j,hullIndex k,8,9]
  have distinct (i : Fin 8) : hullIndex i ≠ 8 ∧ hullIndex i ≠ 9 := by
    have hx := hullIndex_lt i
    constructor <;> intro he <;> rw [he] at hx <;> norm_num at hx
  have hm : 93/2000 ≤ minTriangleArea ![V i,V j,V k,O,P] := by
    apply min_sub (threshold_lt_Astar.le.trans S.clearance) _ sel (by decide)
    · rw [← List.nodup_ofFn]
      simp [sel,List.ofFn_succ,hullIndex_injective.ne hij,hullIndex_injective.ne hjk,hullIndex_injective.ne hik,
        (distinct i).1,(distinct i).2,(distinct j).1,(distinct j).2,(distinct k).1,(distinct k).2]
    · intro t
      fin_cases t
      exacts [hullIndex_spec i,hullIndex_spec j,hullIndex_spec k,rfl,rfl]
  have hl := two_ccw (by norm_num : (0 : ℝ) < 93/2000) hO hP hm
  have hr : (69/40 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith only [hl,harea,hr]

theorem not_two_in_triangle_of_area (S : Setting a h b c d e f G O P)
    {i j k : Fin 8} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (harea : sarea (V i) (V j) (V k) < 69/100)
    (hO : InTriangle O (V i) (V j) (V k)) (hP : InTriangle P (V i) (V j) (V k)) : False :=
  not_two_in_triangle_of_area_le S hij hjk hik harea.le hO hP

theorem in_two_cap_of_chord (S : Setting a h b c d e f G O P) (i : Fin 8) {T : Point}
    (hT : InPolygon V T) (hc : 0 ≤ sarea (V (i+2)) (V (i-1)) T) :
    T ∈ twoCap V i := by
  let good (x y z : Fin 8) := (x < y ∧ y < z) ∨ (y < z ∧ z < x) ∨ (z < x ∧ x < y)
  have H : ∀ i : Fin 8, good (i-1) i (i+1) ∧ good i (i+1) (i+2) ∧
      good (i+1) (i+2) (i-1) ∧ good (i+2) (i-1) i := by decide +kernel
  have Q : Nine.QuadrilateralHull.ConvexQuad (V (i-1)) (V i) (V (i+1)) (V (i+2)) :=
    ⟨Metric.cyclic_pos S (H i).1,Metric.cyclic_pos S (H i).2.1,
      Metric.cyclic_pos S (H i).2.2.1,Metric.cyclic_pos S (H i).2.2.2⟩
  unfold twoCap
  apply mem_of_closed_quad Q
  refine ⟨?_,?_,?_,hc⟩
  · simpa only [finRotate_apply,sub_add_cancel] using (hT (i-1)).le
  · simpa only [finRotate_apply] using (hT i).le
  · rw [show i+2 = i+1+1 by abel]
    simpa only [finRotate_apply] using (hT (i+1)).le

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive
