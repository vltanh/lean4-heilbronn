module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.AffineCuts
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.SupportRates

/-! Immutable actual-area endpoints, including witnesses from earlier stages. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralBothSides

open Cover SignTrace IntervalCertificate
open TwoLowerSideTop (coordinates physicalPoint)
open Pentagon (triangleCost areaTriangleOK insideEither_sound)
open LowerCentralSidePair
open TwoLowerCentralTwoTop (cornerCapOK)
open CentralPairThreeCaps (RecordsHold record_sound)

inductive Seed
  | cost (t : Bracket) (sg : Bool) (inside : List ℕ)
  | cap (t : Bracket) (sg : Bool) (src : CapSource)
  | floor (t : Bracket) (sg : Bool)
  | ancestor (ep : Endpoint) (ref : ℕ)

def Seed.triangle : Seed → Bracket
  | .cost t _ _ | .cap t _ _ | .floor t _ => t
  | .ancestor .. => (0,0,0)

def Seed.endpoint (b : Seed) (value : ℚ) : Endpoint :=
  match b with
  | .ancestor e _ => e
  | .cap t .. => ⟨areaIndex t,false,value⟩
  | _ => ⟨areaIndex b.triangle,true,value⟩

def Seed.check (seed : Seed) (b : Box) (tb : List SFact) (ancestors : Array Endpoint)
    (value : ℚ) : Bool :=
  match seed with
  | .cost t sg inside =>
    valid t && areaTriangleOK tb t sg inside && decide (value ≤ triangleCost inside.length)
  | .cap t sg src => valid t && (t.read tb == some sg) && src.check b t sg value
  | .floor t sg => valid t && (t.read tb == some sg) && cornerCapOK b t (!sg) (-value)
  | .ancestor e ref => decide (ancestors[ref]? = some e) && decide (value = e.value)

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "x" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint x
local notation "A" => areaVars V

theorem Core.seed_sound (S : Core h c d f Y Z P Q R) {b : Box} (hb : b.Holds x)
    {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {ancestors : Array Endpoint} (ha : RecordsHold A ancestors)
    {seed : Seed} {r : ℚ} (hc : seed.check b tb ancestors r = true) :
    (seed.endpoint r).Holds A := by
  cases seed with
  | cost t sg inside =>
    simp only [Seed.check,Bool.and_eq_true,decide_eq_true_eq] at hc
    simp only [Seed.endpoint,Seed.triangle,Endpoint.Holds,ite_true]
    rw [areaVars_index t hc.1.1]
    have hh : (r : ℝ) ≤ (triangleCost inside.length : ℝ) := by exact_mod_cast hc.2
    have ht' := S.domain.triangle_checked ht hc.1.2
    have hs := Pentagon.hasSign_sound ht (show Pentagon.hasSign tb t sg = true from
      by simp only [areaTriangleOK,Bool.and_eq_true] at hc; exact hc.1.2.1.2)
    exact hh.trans (by simpa only [sgArea_eq_abs hs] using ht')
  | cap t sg src =>
    simp only [Seed.check,Bool.and_eq_true,beq_iff_eq] at hc
    simp only [Seed.endpoint,Endpoint.Holds,Bool.false_eq_true,ite_false]
    rw [← signed_areaVars_index t sg ht hc.1.1 hc.1.2]
    exact S.area_cap hb hc.2
  | floor t sg =>
    simp only [Seed.check,Bool.and_eq_true,beq_iff_eq] at hc
    simp only [Seed.endpoint,Seed.triangle,Endpoint.Holds,ite_true]
    have hh := signed_areaVars_index t sg ht hc.1.1 hc.1.2
    have h := S.corner_cap hb hc.2
    rw [← hh]
    cases sg <;> norm_num [sgArea,Rat.cast_neg] at h ⊢ <;> linarith only [h]
  | ancestor ep ref =>
    simp only [Seed.check,Bool.and_eq_true,decide_eq_true_eq,Seed.endpoint] at *
    have hf : ref < ancestors.size := by
      by_contra! he
      simp [Array.getElem?_eq_none he] at hc
    have he : ancestors[ref] = ep := by simpa [Array.getElem?_eq_getElem hf] using hc.1
    exact he ▸ ha ref hf

theorem Core.seeds_sound (S : Core h c d f Y Z P Q R) {b : Box} (hb : b.Holds x)
    {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {ancestors : Array Endpoint} (ha : RecordsHold A ancestors)
    {seeds : List (Seed × ℚ)} (he : seeds.all (fun (s,v) => s.check b tb ancestors v) = true) :
    RecordsHold A (seeds.map fun (s,v) => s.endpoint v).toArray := by
  intro i hi
  have hi' : i < seeds.length := by simpa using hi
  rcases hs : seeds[i]'hi' with ⟨s,v⟩
  have hv : (s,v) ∈ seeds := hs ▸ List.getElem_mem hi'
  simp only [List.getElem_toArray,List.getElem_map,hs]
  exact S.seed_sound hb ht ha (List.all_eq_true.mp he (s,v) hv)

theorem Core.scalar_step (S : Core h c d f Y Z P Q R) {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {r : ScalarRule} {facts : List Endpoint} {out : Endpoint}
    (hf : ∀ b ∈ facts, b.Holds A) (hc : r.check tb facts out = true) : out.Holds A := by
  cases r with
  | relation r =>
    simp only [ScalarRule.check,Bool.or_eq_true] at hc
    have proof (sg : Bool) (hh : (r.index tb sg).any (fun p => canCut p facts out) = true) :
        out.Holds A := by
      rcases hPoly : r.index tb sg with _ | p
      · simp [hPoly] at hh
      · exact canCut_sound S.domain.area_vars hf (S.index_nonnegative ht hPoly)
          (by simpa [hPoly] using hh)
    exact hc.elim (proof true) (proof false)
  | bary b => exact b.sound ht S.domain.area_vars hf hc
  | support r b => exact S.support_step ht hf hc


private theorem selected_for_terminal {values : ℕ → ℝ} {records : Array Endpoint} {refs : List ℕ}
    (h0 : 0 ≤ values 0) (hs : RecordsHold values records) :
    ∀ e ∈ select records refs, e.Holds values := by
  intro e he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  exact record_sound h0 hs i

theorem Core.scalar_end (S : Core h c d f Y Z P Q R) {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {records : Array Endpoint} {e : ScalarEnd}
    (hr : ∀ i (hi : i < records.size), records[i].Holds A)
    (hc : e.check tb records = true) : False := by
  have base := S.domain.area_vars
  have hb (refs) := scalarBox_sound base (selected_for_terminal (refs := refs) (base 0).1 hr)
  cases e with
  | interval i j =>
    simp only [ScalarEnd.check,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,beq_iff_eq] at hc
    have h₁ := selected_for_terminal (refs := [i]) (base 0).1 hr (recordAt records i) (by simp [select])
    have h₂ := selected_for_terminal (refs := [j]) (base 0).1 hr (recordAt records j) (by simp [select])
    simp only [Endpoint.Holds,hc.1.1.2,hc.1.2,Bool.false_eq_true,ite_false,ite_true] at h₁ h₂
    rw [hc.1.1.1] at h₁
    exact (not_lt_of_ge (h₁.trans h₂)) (by exact_mod_cast hc.2)
  | baryZero u refs =>
    simp only [ScalarEnd.check,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hc
    rcases he : u.upperAt tb (scalarBox (select records refs)) with _ | q
    · simp [he] at hc
    have hq : q < 0 := by simpa [he] using hc.2
    have h := u.upperAt_sound ht (hb refs) he
    obtain hrel | hrel := hc.1
    · simp only [BaryTest.target,Bracket.eval,hrel,sarea_self₁₃] at h
      cases u.sign <;> simp [sgArea] at h <;> exact (not_lt_of_ge h) (by exact_mod_cast hq)
    · simp only [BaryTest.target,Bracket.eval,hrel,sarea_self₂₃] at h
      cases u.sign <;> simp [sgArea] at h <;> exact (not_lt_of_ge h) (by exact_mod_cast hq)
  | fanBudget t r refs =>
    obtain ⟨a,b,c⟩ := t
    simp only [ScalarEnd.check,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨hT,hU⟩,hV⟩,hW⟩,hin⟩,hnum⟩ := hc
    have h₁ := (hb refs (areaIndex (a,b,c))).2
    have h₂ := (hb refs (areaIndex (b,c,r))).1
    have h₃ := (hb refs (areaIndex (c,a,r))).1
    have h₄ := (hb refs (areaIndex (a,b,r))).1
    rw [areaVars_index _ hT] at h₁
    rw [areaVars_index _ hU] at h₂
    rw [areaVars_index _ hV] at h₃
    rw [areaVars_index _ hW] at h₄
    have ht' := fan_budget h₁ (insideEither_sound ht hin) h₂ h₃ h₄
    exact (not_lt_of_ge ht') (by exact_mod_cast hnum)


end

inductive AreaRule
  | ordinary (r : ScalarRule) (refs : List ℕ)
  | affine (a : AffineCut)
  | support (r : SupportProof) (refs : List ℕ)

structure AreaStep where
  rule : AreaRule
  out : Endpoint

def AreaStep.check (step : AreaStep) (tb : List SFact) (rs : Array Endpoint) : Bool :=
  match step.rule with
  | .ordinary r refs => refs.all (fun i => decide (i < rs.size)) &&
      r.check tb (select rs refs) step.out
  | .affine a => a.check tb rs step.out
  | .support r refs => r.check tb && r.step.endpoint (scalarBox (select rs refs)) step.out

def runArea (tb : List SFact) (rs : Array Endpoint) : List AreaStep → Option (Array Endpoint)
  | [] => some rs
  | s::ss => if s.check tb rs then runArea tb (rs.push s.out) ss else none

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)
local notation "A" => areaVars V

theorem Core.area_step (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {rs : Array Endpoint} (hr : RecordsHold A rs)
    {step : AreaStep} (hc : step.check tb rs = true) : step.out.Holds A := by
  rcases step with ⟨r,w⟩
  cases r with
  | ordinary r refs =>
    simp only [AreaStep.check,Bool.and_eq_true] at hc
    exact S.scalar_step ht (selected_for_terminal (S.domain.area_vars 0).1 hr) hc.2
  | affine a => exact S.affine_cut ht hr hc
  | support r refs =>
    simp only [AreaStep.check,Bool.and_eq_true] at hc
    have hh := selected_for_terminal (refs := refs) (S.domain.area_vars 0).1 hr
    exact SupportStep.endpoint_sound (scalarBox_sound S.domain.area_vars hh)
      (fun i => (S.domain.area_vars i).1) (S.support_proof ht hc.1) hc.2

theorem records_push {x : ℕ → ℝ} {rs : Array Endpoint} {e : Endpoint}
    (hr : RecordsHold x rs) (he : e.Holds x) : RecordsHold x (rs.push e) := by
  intro i hi
  by_cases h : i < rs.size
  · simpa [Array.getElem_push,h] using hr i h
  · simpa [Array.getElem_push,h] using he

theorem Core.run_area (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {rs final : Array Endpoint} (hr : RecordsHold A rs)
    {ss : List AreaStep} (hc : runArea tb rs ss = some final) : RecordsHold A final := by
  induction ss generalizing rs with
  | nil => exact (Option.some.inj hc) ▸ hr
  | cons s ss ih =>
    by_cases hs : s.check tb rs = true
    · exact ih (records_push hr (S.area_step ht hr hs)) (by simpa [runArea,hs] using hc)
    · simp [runArea,hs] at hc

end
end Heilbronn.Ten.OneCorner.LowerCentralBothSides
