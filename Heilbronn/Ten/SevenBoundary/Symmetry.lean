module

public import Heilbronn.Ten.SevenBoundary.Setting

/-! Left-right reflection in the canonical seven-contact setting. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary

open Nine.SevenBoundary (InHeptagon)

/-- Reflection in the vertical midline. -/
def reflect (T : Point) : Point := (1-T.1,T.2)

theorem reflect_open {T : Point} (hT : InOpenSquare T) : InOpenSquare (reflect T) := by
  obtain ⟨hx,hx',hy,hy'⟩ := hT
  exact ⟨sub_pos.mpr hx',by change 1-T.1 < 1; linarith only [hx],hy,hy'⟩

theorem reflect_orientation (A B C : Point) :
    sarea (reflect B) (reflect A) (reflect C) = sarea A B C := by
  simp only [reflect,sarea]
  ring

theorem reflect_heptagon {a h b c d e f : ℝ} {T : Point} (hT : InHeptagon a h b c d e f T) :
    InHeptagon d e (1-c) (1-b) a h (1-f) (reflect T) := by
  obtain ⟨hAB,hBC,hCD,hDE,hEF,hFH,hHA⟩ := hT
  unfold InHeptagon reflect sarea
  unfold sarea at hAB hBC hCD hDE hEF hFH hHA
  exact ⟨by linarith only [hCD],by linarith only [hBC],by linarith only [hAB],by linarith only [hHA],
    by linarith only [hFH],by linarith only [hEF],by linarith only [hDE]⟩

theorem reflect_upper_cap {e f : ℝ} {T : Point} (hT : InTriangle T (f,1) (1,e) (1,1)) :
    InTriangle (reflect T) (0,e) (1-f,1) (0,1) := by
  obtain ⟨h₁,h₂,h₃⟩ := hT
  unfold InTriangle reflect sarea
  unfold sarea at h₁ h₂ h₃
  exact ⟨by linarith only [h₁],by linarith only [h₃],by linarith only [h₂]⟩

theorem reflect_anchors {a h b c d e f : ℝ} (hA : SevenAnchors a h b c d e f) :
    SevenAnchors d e (1-c) (1-b) a h (1-f) := by
  obtain ⟨⟨ha,hah,hh,hb,hbc,hc,hd,hde,he,hbf,hfc⟩,hae,hdh⟩ := hA
  exact ⟨⟨hd,hde,he,by linarith only [hc],by linarith only [hbc],by linarith only [hb],
    ha,hah,hh,by linarith only [hfc],by linarith only [hbf]⟩,hdh,hae⟩

theorem minTriangleArea_reflect (a h b c d e f : ℝ) (X Y Z : Point) :
    minTriangleArea (sevenConfig d e (1-c) (1-b) a h (1-f) (reflect X) (reflect Y) (reflect Z)) =
      minTriangleArea (sevenConfig a h b c d e f X Y Z) := by
  let g : SquareSymmetry := ⟨false,true,false⟩
  let order : Fin 10 → Fin 10 := ![4,5,3,2,0,1,6,7,8,9]
  have hinj : Function.Injective order := by decide
  let perm : Equiv.Perm (Fin 10) := Equiv.ofBijective order hinj.bijective_of_finite
  have e : sevenConfig d e (1-c) (1-b) a h (1-f) (reflect X) (reflect Y) (reflect Z) =
      g.apply ∘ (sevenConfig a h b c d e f X Y Z ∘ perm) := by
    funext i
    fin_cases i <;> simp [g,perm,order,reflect,sevenConfig,SquareSymmetry.apply]
  rw [e, SquareSymmetry.minTriangleArea_comp, minTriangleArea_comp_perm]

end Heilbronn.Ten.SevenBoundary
