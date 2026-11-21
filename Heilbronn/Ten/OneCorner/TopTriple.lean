module

public import Heilbronn.Ten.OneCorner.TopTriple.MmmmTree
public import Heilbronn.Ten.OneCorner.TopTriple.MmpmTree
public import Heilbronn.Ten.OneCorner.TopTriple.PpmpTree
public import Heilbronn.Ten.OneCorner.TopTriple.BitttTree
public import Heilbronn.Ten.Construction.Parameters

/-! The one-corner placement with one lower, one central and three top points. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

theorem minTriangleArea_lt {h c d f : ℝ} {X : Fin 5 → Point}
    (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hl : 0 < cellCount h c d f X .lower) (hc : 0 < cellCount h c d f X .central)
    (ht : 3 ≤ cellCount h c d f X .top) :
    minTriangleArea (config h c d f X) < Astar := by
  have h := minTriangleArea_lt_of_words mmmm_excludes mmpm_excludes ppmp_excludes bittt_excludes ha hs hl hc ht
  exact h.trans (by linarith only [fine_threshold_lt_two_Astar])

end Heilbronn.Ten.OneCorner.TopTriple
