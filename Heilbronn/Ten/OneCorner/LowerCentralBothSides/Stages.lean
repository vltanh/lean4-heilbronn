module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.PhysicalFactors
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.OneCorner.LowerCentralThreeCaps.Intervals

/-! Each stage uses earlier coordinate and area endpoints only under their signed premises. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralBothSides

open Cover SignTrace IntervalCertificate
open TwoLowerSideTop (coordinates physicalPoint)
open LowerCentralSidePair (Endpoint areaVars recordAt)
open LowerCentralThreeCaps (containsBox containsBox_sound)
open CentralPairThreeCaps (CoordinateBound RecordsHold record_sound)

def scopeIncluded (earlier later : List SFact) : Bool := earlier.all (fun g => later.contains g)

theorem scope_sound {V : ℕ → Point} {earlier later : List SFact} (hc : scopeIncluded earlier later = true)
    (h : AllHold (SFact.Holds V) later) : AllHold (SFact.Holds V) earlier := by
  intro g hg
  exact h g (List.contains_iff_mem.mp (List.all_eq_true.mp hc g hg))

def meetBox (a b : Box) : Box :=
  (List.range 14).map (fun i => (max (a.lower i) (b.lower i),min (a.upper i) (b.upper i)))

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "x" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint x
local notation "A" => areaVars V

theorem joinBox_sound {a b : Box} (ha : a.Holds x) (hb : b.Holds x) : (meetBox a b).Holds x := by
  intro i
  by_cases hi : i < 14
  · simp only [Box.lower,Box.upper,List.getD_eq_getElem?_getD,meetBox,List.getElem?_map]
    have hr : (List.range 14)[i]? = some i := by simp [hi]
    simp only [hr,Option.map_some,Option.getD_some,Rat.cast_max,Rat.cast_min]
    exact ⟨max_le (ha i).1 (hb i).1, le_min (ha i).2 (hb i).2⟩
  · have h : (meetBox a b).length ≤ i := by simpa [meetBox] using Nat.le_of_not_gt hi
    have hx : x i = 0 := by
      rcases i with _|_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        first | omega | rfl
    simp only [Box.lower,Box.upper,List.getD_eq_getElem?_getD,List.getElem?_eq_none h,
      Option.getD_none,Rat.cast_zero,hx,le_refl,and_self]

def seedRecords (ss : List (Seed × ℚ)) : Array Endpoint :=
  (ss.map fun (s,v) => s.endpoint v).toArray

theorem records_empty : RecordsHold A #[] := by
  intro i hi
  simp at hi

theorem Core.area_record (S : Core h c d f Y Z P Q R) {rs : Array Endpoint}
    (hr : RecordsHold A rs) (i : ℕ) : (recordAt rs i).Holds A :=
  record_sound (S.domain.area_vars 0).1 hr i

theorem Core.stage_signs (S : Core h c d f Y Z P Q R) {path tb : List SFact}
    (hp : AllHold (SFact.Holds V) path) {b : Box} (hb : b.Holds x) {ss : List SignStep}
    (hc : replaySigns b (initial ++ path) ss = some tb) : AllHold (SFact.Holds V) tb :=
  S.replay_signs hb (S.initial_signs.append hp) hc

theorem Core.stage_seeds (S : Core h c d f Y Z P Q R) {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {b : Box} (hb : b.Holds x) {rs : Array Endpoint} (hr : RecordsHold A rs)
    {seeds : List (Seed × ℚ)} (hc : seeds.all (fun (s,v) => s.check b tb rs v) = true) :
    RecordsHold A (seedRecords seeds) :=
  S.seeds_sound hb ht hr hc

end
end Heilbronn.Ten.OneCorner.LowerCentralBothSides

@[expose] public section

namespace Heilbronn.Ten.OneCorner.LowerCentralBothSides

open LowerCentralSidePair (Endpoint)

def recordsThrough (seeds : List (Seed × ℚ)) (steps : List AreaStep) (n : ℕ) : Array Endpoint :=
  seedRecords seeds ++ ((steps.take n).map AreaStep.out).toArray

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
