module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.SupportTables.I_E1
public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.SupportTables.I_E2
public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.SupportTables.I_E3
public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.SupportTables.II_E0
public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.SupportTables.II_E1
public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.SupportTables.II_E2
public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.SupportTables.II_E3
public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.SupportTables.III_E1
public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.SupportTables.III_E2
public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.SupportTables.III_E3

/-! The full nontriangular-right exclusion in the Type II count `(1,3,3)`. -/

@[expose] public section

namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Cover

private theorem root_check_sound {F : Frame} {S : RightSupport F} {N : Normal S} {cell : Cell}
    (H : CellPlacement N cell) (ec : ECCut) (he : ec.holds F) {tb : List SFact}
    (ht : AllHold (SFact.Holds F.cloud) tb) (root : Option SupportTree)
    (hc : root.map (fun t => t.check cell ec tb) = some true) : False := by
  cases root with
  | none => simp at hc
  | some t => exact t.sound H ec he ht (by simpa using hc)

theorem support_exclusion {F : Frame} {S : RightSupport F} (N : Normal S)
    (cell : Cell) (H : CellPlacement N cell) : False := by
  obtain ⟨⟨ec,dh,dg,rh,rg,ezero,ordered,signsOrdered,lower,upper⟩,he,hf⟩ :=
    support_roots_complete H
  cases cell <;> cases ec
  · cases ezero rfl
  · exact root_check_sound H .one he hf _
      (SupportTables.I_E1.checked dh dg rh rg ordered signsOrdered lower upper)
  · exact root_check_sound H .two he hf _
      (SupportTables.I_E2.checked dh dg rh rg ordered signsOrdered lower upper)
  · exact root_check_sound H .three he hf _
      (SupportTables.I_E3.checked dh dg rh rg ordered signsOrdered lower upper)
  · exact root_check_sound H .zero he hf _
      (SupportTables.II_E0.checked dh dg rh rg ordered signsOrdered lower upper)
  · exact root_check_sound H .one he hf _
      (SupportTables.II_E1.checked dh dg rh rg ordered signsOrdered lower upper)
  · exact root_check_sound H .two he hf _
      (SupportTables.II_E2.checked dh dg rh rg ordered signsOrdered lower upper)
  · exact root_check_sound H .three he hf _
      (SupportTables.II_E3.checked dh dg rh rg ordered signsOrdered lower upper)
  · cases ezero rfl
  · exact root_check_sound H .one he hf _
      (SupportTables.III_E1.checked dh dg rh rg ordered signsOrdered lower upper)
  · exact root_check_sound H .two he hf _
      (SupportTables.III_E2.checked dh dg rh rg ordered signsOrdered lower upper)
  · exact root_check_sound H .three he hf _
      (SupportTables.III_E3.checked dh dg rh rg ordered signsOrdered lower upper)

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
