module

public import Heilbronn.Ten.OneCorner.TopTriple.Chambers

/-! Reduction of the one-lower, one-central, three-top count to the four printed trees. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Nine.SixBoundary (transpose)

/-- A closed nine-point branch may use the selected central point and the three top points. -/
def ExcludesWord (ch : Chamber) : Prop :=
  ∀ {h c d f : ℝ} {Y Z P Q R : Point}, Frame h c d f Y Z P Q R →
    WordHolds ch.bits f P Q R → (ch = .mmpm → c ≤ h) → False

/-- The last word retains the tenth point in the lower triangle. -/
def ExcludesLowerWord : Prop :=
  ∀ {h c d f : ℝ} {Y Z P Q R : Point}, Frame h c d f Y Z P Q R →
    WordHolds Chamber.pmmp.bits f P Q R → InCell h c d f Y .lower → c ≤ h → False

theorem minTriangleArea_lt_of_words (mmmm : ExcludesWord .mmmm) (mmpm : ExcludesWord .mmpm)
    (ppmp : ExcludesWord .ppmp) (pmmp : ExcludesLowerWord)
    {h c d f : ℝ} {X : Fin 5 → Point} (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hl : 0 < cellCount h c d f X .lower) (hc : 0 < cellCount h c d f X .central)
    (ht : 3 ≤ cellCount h c d f X .top) : minTriangleArea (config h c d f X) < 93/2000 := by
  by_contra! hm
  obtain ⟨Y,Z,P,Q,R,S,hy⟩ := exists_frame ha hs hm (by decide) (by decide) hl hc ht
  obtain ⟨ch,hw⟩ := S.chambers
  cases ch
  · exact mmmm S hw (by intro e; cases e)
  · obtain ⟨S',hw'⟩ := S.transpose_mmmp hw
    exact mmmm S' hw' (by intro e; cases e)
  · rcases le_total c h with horder | horder
    · exact mmpm S hw (fun _ => horder)
    · obtain ⟨S',hw'⟩ := S.transpose_mmpm hw
      exact mmpm S' hw' (fun _ => horder)
  · obtain ⟨S',hw'⟩ := S.transpose_mppm hw
    exact ppmp S' hw' (by intro e; cases e)
  · exact ppmp S hw (by intro e; cases e)
  · rcases le_total c h with horder | horder
    · exact pmmp S hw hy horder
    · obtain ⟨S',hw'⟩ := S.transpose_pmmp hw
      exact pmmp S' hw' (inCell_transpose hy) horder

end Heilbronn.Ten.OneCorner.TopTriple
