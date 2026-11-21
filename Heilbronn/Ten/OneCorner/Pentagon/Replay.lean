module

public import Heilbronn.Ten.OneCorner.Pentagon.CaseData

/-! Sound accumulation of the sign deductions along each literal leaf. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.Pentagon

open Cover SignTrace

/-- Renaming the six points of a printed lower mesh. -/
def MeshLabels.rename : MeshLabels → ℕ → ℕ
  | (a,_,_,_,_,_), 0 => a
  | (_,b,_,_,_,_), 1 => b
  | (_,_,c,_,_,_), 2 => c
  | (_,_,_,y,_,_), 3 => y
  | (_,_,_,_,z,_), 4 => z
  | (_,_,_,_,_,x), _ => x

def meshFacts (l : MeshLabels) (sg : Bool) : List SFact :=
  meshPattern.map fun (t,e) => orient (l.rename t.1) (l.rename t.2.1) (l.rename t.2.2) (e == sg)

def Derivation.facts : Derivation → List SFact
  | .implication t sg _ => [t.fact sg]
  | .mesh l sg => meshFacts l sg
  | .via r => [r.fact]

def Derivation.checkVia (tb : List SFact) : Derivation → Bool
  | .via r => r.check tb
  | _ => true

/-- The local geometric context of each printed step. -/
def contexts (tb : List SFact) : List Derivation → List (List SFact × Derivation)
  | [] => []
  | d :: rest => (tb,d) :: contexts (d.facts ++ tb) rest

def finalSigns (tb : List SFact) : List Derivation → List SFact
  | [] => tb
  | d :: rest => finalSigns (d.facts ++ tb) rest

def geometricPremise (w : ℕ → Point) (tb : List SFact) : Derivation → Prop
  | .implication t sg _ => AllHold (SFact.Holds w) tb → SFact.Holds w (t.fact sg)
  | .mesh l sg => AllHold (SFact.Holds w) tb → AllHold (SFact.Holds w) (meshFacts l sg)
  | .via _ => True

private theorem derivation_sound {w : ℕ → Point} {tb : List SFact} {d : Derivation}
    (h : AllHold (SFact.Holds w) tb) (hvia : d.checkVia tb = true) (hg : geometricPremise w tb d) :
    AllHold (SFact.Holds w) d.facts := by
  cases d with
  | implication t sg _ =>
    intro f hf
    have e : f = t.fact sg := List.mem_singleton.mp hf
    rw [e]
    exact hg h
  | mesh l sg => exact hg h
  | via r =>
    intro f hf
    have e : f = r.fact := List.mem_singleton.mp hf
    rw [e]
    exact Interpolation.sound h hvia

/-- All interpolations are checked by the same kernel-verified rule. The
non-interpolation steps use their corresponding geometric proofs. -/
theorem replay_sound {w : ℕ → Point} {tb : List SFact} {steps : List Derivation}
    (h : AllHold (SFact.Holds w) tb)
    (hvia : (contexts tb steps).all (fun u => u.2.checkVia u.1) = true)
    (hg : ∀ u ∈ contexts tb steps, geometricPremise w u.1 u.2) :
    AllHold (SFact.Holds w) (finalSigns tb steps) := by
  induction steps generalizing tb with
  | nil => exact h
  | cons d rest ih =>
    have hv : d.checkVia tb = true ∧
        (contexts (d.facts ++ tb) rest).all (fun u => u.2.checkVia u.1) = true := by
      simpa only [contexts,List.all_cons,Bool.and_eq_true] using hvia
    have hd := derivation_sound h hv.1 (hg (tb,d) (List.mem_cons_self ..))
    apply ih (hd.append h) hv.2
    intro u hu
    exact hg u (List.mem_cons_of_mem _ hu)

end Heilbronn.Ten.OneCorner.Pentagon
