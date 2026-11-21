module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Ledger
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected.Tree
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected.Tables
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower.Tree
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower.Tables

/-! All seven other three-vertex line arcs, in both height orders. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive

open Cover
open SameUpperCap (capHull)
open EightBoundary (lineWord)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def projectedLedger : Ledger 71 2 :=
  ⟨Projected.signTree,Projected.rowStart,Projected.pathFacts,Projected.chart,Projected.trace,Projected.factors⟩

def lowerLedger : Ledger 93 2 :=
  ⟨Lower.signTree,Lower.rowStart,Lower.pathFacts,Lower.chart,Lower.trace,Lower.factors⟩

theorem projected_tree_checked (start : Fin 8) (hs : start ≠ 5) :
    checkTree (projectedLedger.spec start) [] (projectedLedger.tree start) = true := by
  fin_cases start <;> first | contradiction | decide +kernel

theorem lower_tree_checked (start : Fin 8) (hs : start ≠ 5) :
    checkTree (lowerLedger.spec start) [] (lowerLedger.tree start) = true := by
  fin_cases start <;> first | contradiction | decide +kernel

theorem projected_rows_checked (row : Fin 71) :
    projectedLedger.rowCheck true row = true := by
  fin_cases row <;> decide +kernel

theorem lower_rows_checked (row : Fin 93) :
    lowerLedger.rowCheck false row = true := by
  fin_cases row <;> decide +kernel

theorem projected_direct_checked : ∀ row, projectedLedger.directCheck row = true := by decide +kernel
theorem lower_direct_checked : ∀ row, lowerLedger.directCheck row = true := by decide +kernel

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "V" => (capHull a h b c d e f G)

theorem excluded_oriented (S : Setting a h b c d e f G O P) (start : Fin 8) (hs : start ≠ 5)
    (hw : ∀ i, lineWord V O P i = arcWord start 2 i) : False := by
  rcases le_total e h with hh | hh
  · exact projectedLedger.sound true S hh start hw (projected_tree_checked start hs)
      projected_rows_checked projected_direct_checked Projected.false_of_factors
  · exact lowerLedger.sound false S hh start hw (lower_tree_checked start hs)
      lower_rows_checked lower_direct_checked Lower.false_of_factors

theorem excluded (S : Setting a h b c d e f G O P) (start : Fin 8) (hs : start ≠ 5) (reverse : Bool)
    (hw : ∀ i, xor reverse (lineWord V O P i) = arcWord start 2 i) : False := by
  cases reverse
  · exact excluded_oriented S start hs (fun i => by simpa using hw i)
  · apply excluded_oriented (TopThreeFive.swap_interior S) start hs
    intro i
    rw [swap_word S.nonzero_line]
    simpa using hw i

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive
