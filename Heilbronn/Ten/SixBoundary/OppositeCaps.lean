module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABRE
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RESH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EFHA

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABRE
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CRHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EFHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SharpProjection

/-!
# The finite domains with both side caps occupied

The actual octagon and its projected boundary bounds determine the
crossing pairs. The ten upper-placement charts and nine mixed-placement
charts provide the coordinate box and all prescribed initial signs.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps

open EightBoundary Cover
open Nine.SixBoundaryTwoSideUpper (octagonXY)
open TwoLowerSide (vertices)

inductive UpperCrossing
  | AB_RE
  | AB_EF
  | AB_FS
  | BC_EF
  | BC_FS
  | CR_FS
  | CR_SH
  | RE_SH
  | RE_HA
  | EF_HA
  deriving DecidableEq

def UpperCrossing.pair : UpperCrossing → Fin 8 × Fin 8
  | .AB_RE => (0,3)
  | .AB_EF => (0,4)
  | .AB_FS => (0,5)
  | .BC_EF => (1,4)
  | .BC_FS => (1,5)
  | .CR_FS => (2,5)
  | .CR_SH => (2,6)
  | .RE_SH => (3,6)
  | .RE_HA => (3,7)
  | .EF_HA => (4,7)

def UpperCrossing.base : UpperCrossing → List SFact
  | .AB_RE => UpperSigns.AB_RE.base
  | .AB_EF => UpperSigns.AB_EF.base
  | .AB_FS => UpperSigns.AB_FS.base
  | .BC_EF => UpperSigns.BC_EF.base
  | .BC_FS => UpperSigns.BC_FS.base
  | .CR_FS => UpperSigns.CR_FS.base
  | .CR_SH => UpperSigns.CR_SH.base
  | .RE_SH => UpperSigns.RE_SH.base
  | .RE_HA => UpperSigns.RE_HA.base
  | .EF_HA => UpperSigns.EF_HA.base

instance : Fintype UpperCrossing :=
  ⟨{.AB_RE, .AB_EF, .AB_FS, .BC_EF, .BC_FS, .CR_FS, .CR_SH, .RE_SH, .RE_HA, .EF_HA}, by intro r; cases r <;> decide⟩

private theorem exists_upper_crossing : ∀ i j : Fin 8, (i,j) ∈ upperPairs →
    ∃ r : UpperCrossing, r.pair = (i,j) := by decide +kernel

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X

theorem UpperCrossing.base_hold (r : UpperCrossing) (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) r.pair.1 r.pair.2) : AllHold (SFact.Holds W) r.base := by
  cases r
  · exact UpperSigns.AB_RE.base_holds p hc
  · exact UpperSigns.AB_EF.base_holds p hc
  · exact UpperSigns.AB_FS.base_holds p hc
  · exact UpperSigns.BC_EF.base_holds p hc
  · exact UpperSigns.BC_FS.base_holds p hc
  · exact UpperSigns.CR_FS.base_holds p hc
  · exact UpperSigns.CR_SH.base_holds p hc
  · exact UpperSigns.RE_SH.base_holds p hc
  · exact UpperSigns.RE_HA.base_holds p hc
  · exact UpperSigns.EF_HA.base_holds p hc

theorem UpperPlacement.exists_crossing (p : UpperPlacement a h b c e f X) :
    ∃ r : UpperCrossing, Crossings V (X 0) (X 1) r.pair.1 r.pair.2 ∧ AllHold (SFact.Holds W) r.base := by
  obtain ⟨i,j,hc,hmem⟩ := p.ordered_line_cases
  obtain ⟨r,hr⟩ := exists_upper_crossing i j hmem
  have h' : Crossings V (X 0) (X 1) r.pair.1 r.pair.2 := by
    rwa [hr]
  exact ⟨r,h',r.base_hold p h'⟩

inductive MixedCrossing
  | AB_RE
  | AB_EF
  | AB_FS
  | BC_EF
  | BC_FS
  | BC_SH
  | HA_CR
  | HA_RE
  | HA_EF
  deriving DecidableEq

def MixedCrossing.pair : MixedCrossing → Fin 8 × Fin 8
  | .AB_RE => (0,3)
  | .AB_EF => (0,4)
  | .AB_FS => (0,5)
  | .BC_EF => (1,4)
  | .BC_FS => (1,5)
  | .BC_SH => (1,6)
  | .HA_CR => (7,2)
  | .HA_RE => (7,3)
  | .HA_EF => (7,4)

def MixedCrossing.base : MixedCrossing → List SFact
  | .AB_RE => MixedSigns.AB_RE.base
  | .AB_EF => MixedSigns.AB_EF.base
  | .AB_FS => MixedSigns.AB_FS.base
  | .BC_EF => MixedSigns.BC_EF.base
  | .BC_FS => MixedSigns.BC_FS.base
  | .BC_SH => MixedSigns.BC_SH.base
  | .HA_CR => MixedSigns.CR_HA.base
  | .HA_RE => MixedSigns.RE_HA.base
  | .HA_EF => MixedSigns.EF_HA.base

instance : Fintype MixedCrossing :=
  ⟨{.AB_RE, .AB_EF, .AB_FS, .BC_EF, .BC_FS, .BC_SH, .HA_CR, .HA_RE, .HA_EF},
    by intro r; cases r <;> decide⟩

private theorem exists_mixed_crossing : ∀ i j : Fin 8, (i,j) ∈ directedMixedPairs →
    ∃ r : MixedCrossing, r.pair = (i,j) := by decide +kernel

theorem MixedCrossing.base_hold (r : MixedCrossing) (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) r.pair.1 r.pair.2) : AllHold (SFact.Holds W) r.base := by
  cases r
  · exact MixedSigns.AB_RE.base_holds p hc
  · exact MixedSigns.AB_EF.base_holds p hc
  · exact MixedSigns.AB_FS.base_holds p hc
  · exact MixedSigns.BC_EF.base_holds p hc
  · exact MixedSigns.BC_FS.base_holds p hc
  · exact MixedSigns.BC_SH.base_holds p hc
  · exact MixedSigns.CR_HA.base_holds p hc
  · exact MixedSigns.RE_HA.base_holds p hc
  · exact MixedSigns.EF_HA.base_holds p hc

theorem MixedPlacement.exists_crossing (p : MixedPlacement a h b c e f X) :
    ∃ r : MixedCrossing, Crossings V (X 0) (X 1) r.pair.1 r.pair.2 ∧ AllHold (SFact.Holds W) r.base := by
  obtain ⟨i,j,hc,hmem⟩ := p.ordered_line_cases
  obtain ⟨r,hr⟩ := exists_mixed_crossing i j hmem
  have h' : Crossings V (X 0) (X 1) r.pair.1 r.pair.2 := by
    rwa [hr]
  exact ⟨r,h',r.base_hold p h'⟩

end Heilbronn.Ten.SixBoundary.OppositeCaps
