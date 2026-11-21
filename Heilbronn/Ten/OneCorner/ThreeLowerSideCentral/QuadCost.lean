module

public import Heilbronn.Ten.OneCorner.ThreeLowerSide.Factors
public import Heilbronn.Ten.OneCorner.Pentagon.GeometricLeaves
public import Heilbronn.Ten.OneCorner.Pentagon.EarReplay

/-! A quadrilateral containing four actual points has a doubled area of at least 1.102. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.ThreeLowerSideCentral

open ThreeLowerSide Pentagon Cover SignTrace Cert Expr
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

section
variable {h c d f : ℝ} {X Y Z P Q : Point}
local notation "z" => coordinates h c d f X Y Z P Q
local notation "V" => physicalPoint z

private theorem nodup_labelsOK {l : List ℕ} (hl : ∀ j ∈ l, j < 10) (hn : l.Nodup) :
    labelsOK l = true := by
  simpa only [labelsOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using And.intro hl hn

private theorem triangle_list_le_three (S : LowerCore h c d f X Y Z P Q)
    {a b c : ℕ} {l : List ℕ} (hsize : l.length ≤ 4)
    (hl : ∀ j ∈ a::b::c::l, j < 10) (hn : (a::b::c::l).Nodup)
    (hi : ∀ j ∈ l, InTriangle (V j) (V a) (V b) (V c)) : l.length ≤ 3 := by
  by_contra! hm
  have hlen : l.length = 4 := by omega
  rcases l with _ | ⟨i,_ | ⟨j,_ | ⟨k,_ | ⟨u,_ | ⟨v,vs⟩⟩⟩⟩⟩
  all_goals try simp at hlen
  exact S.four_false a b c i j k u (nodup_labelsOK hl hn) hi

theorem quad_four_cost (S : LowerCore h c d f X Y Z P Q) {a b c d : ℕ} {ps : List ℕ}
    (hsize : ps.length = 4) (hl : ∀ j ∈ a::b::c::d::ps, j < 10) (hn : (a::b::c::d::ps).Nodup)
    (hq : ConvexQuad (V a) (V b) (V c) (V d))
    (hi : ∀ j ∈ ps, InQuad (V j) (V a) (V b) (V c) (V d)) :
    (1102/1000 : ℝ) ≤ 2*quadArea (V a) (V b) (V c) (V d) := by
  classical
  let top (j : ℕ) : Bool := decide (0 < sarea (V a) (V c) (V j))
  let A := ps.filter fun j => !top j
  let B := ps.filter top
  have diag_nonzero (i : ℕ) (hi : i ∈ ps) : sarea (V a) (V c) (V i) ≠ 0 := by
    obtain ⟨hA,hn⟩ := List.nodup_cons.mp hn
    obtain ⟨_,hn⟩ := List.nodup_cons.mp hn
    obtain ⟨hC,_⟩ := List.nodup_cons.mp hn
    exact S.nonzero (i := a) (j := c) (k := i) (hl _ (by simp)) (hl _ (by simp)) (hl _ (by simp [hi]))
      (by intro h; apply hA; simp [h]) (by intro h; apply hC; simp [h,hi])
      (by intro h; apply hA; simp [h,hi])
  have hinA (j : ℕ) (hj : j ∈ A) : InTriangle (V j) (V a) (V b) (V c) := by
    obtain ⟨hmem,hsg⟩ := List.mem_filter.mp hj
    have hneg : sarea (V a) (V c) (V j) < 0 := by
      simp [top] at hsg
      exact lt_of_le_of_ne hsg (diag_nonzero _ hmem)
    exact ⟨(hi j hmem).1,(hi j hmem).2.1,by rw [sarea_swap₁₂,neg_pos]; exact hneg⟩
  have hinB (j : ℕ) (hj : j ∈ B) : InTriangle (V j) (V a) (V c) (V d) := by
    obtain ⟨hmem,hsg⟩ := List.mem_filter.mp hj
    exact ⟨decide_eq_true_eq.mp hsg,(hi j hmem).2.2.1,(hi j hmem).2.2.2⟩
  have hsa : (a::b::c::A).Sublist (a::b::c::d::ps) :=
    .cons_cons a (.cons_cons b (.cons_cons c (.cons d List.filter_sublist)))
  have hsb : (a::c::d::B).Sublist (a::b::c::d::ps) :=
    .cons_cons a (.cons b (.cons_cons c (.cons_cons d List.filter_sublist)))
  have hla : ∀ j ∈ a::b::c::A, j < 10 := fun j hj => hl j (hsa.subset hj)
  have hlb : ∀ j ∈ a::c::d::B, j < 10 := fun j hj => hl j (hsb.subset hj)
  have hna := hsa.nodup hn
  have hnb := hsb.nodup hn
  have La : A.length ≤ 3 := triangle_list_le_three S (List.filter_sublist.length_le.trans hsize.le) hla hna hinA
  have Lb : B.length ≤ 3 := triangle_list_le_three S (List.filter_sublist.length_le.trans hsize.le) hlb hnb hinB
  have hCa := S.triangle_cost La hla hna (fun j hj => Or.inl (hinA j hj))
  have hCb := S.triangle_cost Lb hlb hnb (fun j hj => Or.inl (hinB j hj))
  have hpos : 0 < sarea (V a) (V c) (V d) := by rw [← sarea_cycle]; exact hq.2.2.1
  rw [abs_of_pos hq.1] at hCa
  rw [abs_of_pos hpos] at hCb
  have hL : A.length+B.length = 4 := by
    have he := List.length_eq_length_filter_add (l := ps) top
    change ps.length = B.length+A.length at he
    omega
  unfold quadArea
  interval_cases ea : A.length <;> interval_cases eb : B.length <;>
    norm_num [ea,eb,triangleCost,σ] at hCa hCb hL <;> linarith only [hCa,hCb]

def quadFourOK (tb : List SFact) (q : QuadLabels) (sg : Bool) (ps : List ℕ) : Bool :=
  let (a,b,c,d) := q
  let u := if sg then b else d
  let v := if sg then d else b
  labelsOK (a::u::c::v::ps) && decide (ps.length = 4) &&
    quadConvex tb (a,u,c,v) && ps.all (quadInside tb (a,u,c,v))

theorem quad_four_checked (S : LowerCore h c d f X Y Z P Q) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {q : QuadLabels} {sg : Bool} {ps : List ℕ}
    (hf : quadFourOK tb q sg ps = true) :
    0 ≤ (Factor.expr (.quad q sg ps)).eval (unitCoordinates z) := by
  rcases q with ⟨a,b,c,d⟩
  simp only [quadFourOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hf
  obtain ⟨⟨⟨hLab,hk⟩,hq⟩,hIn⟩ := hf
  obtain ⟨hb,hn⟩ := labelsOK_sound hLab
  have hc := quad_four_cost S hk hb hn (quadConvex_sound ht hq)
    (fun j hj => quadInside_sound ht (hIn j hj))
  cases sg <;> simp [Factor.expr,quadExpr,signedExpr,Bracket.eval,quadArea,hk,quadCost] at hc ⊢
  · rw [sarea_swap₂₃ (V a) (V c) (V d),sarea_swap₂₃ (V a) (V b) (V c)] at hc
    linarith only [hc]
  · linarith only [hc]

end

end Heilbronn.Ten.OneCorner.ThreeLowerSideCentral
