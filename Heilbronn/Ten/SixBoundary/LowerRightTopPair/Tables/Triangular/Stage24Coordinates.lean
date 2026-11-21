module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context8
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage23Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage23Areas

/-! The coordinate refinements of stage 24 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage24Coordinates

open Cover IntervalCertificate SignTrace
open LowerUpperPairSide (physical pointAt cloud)
open OneCorner.Pentagon (triangleCost quadCost σ)
open OneCorner.LowerCentralSidePair (Endpoint signed_areaVars_index)

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option linter.unusedVariables false

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def initial : Box := [((134211/1000000),(477829/1000000)),
    ((13427/125000),(349/1000)),
    ((135501/250000),(800353/1000000)),
    ((416767/1000000),(600033/1000000)),
    ((301413/1000000),(260463/500000)),
    ((338603/500000),(1)),
    ((141583/1000000),(70033/200000)),
    ((267163/1000000),(273853/500000)),
    ((199859/250000),(1)),
    ((134211/1000000),(15879/40000)),
    ((780487/1000000),(1)),
    ((408367/500000),(1)),
    ((620323/1000000),(419919/500000)),
    ((85451/125000),(1387/1600))]

theorem initial_eq : intersectBoxes (coarseBox false true false true) Stage23Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((-1),[0,1]),
    ((1),[0,2]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor0.eval phys := by
  norm_num [factor0,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor1 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor2 : Polynomial := [((1),[7]),
    ((-1),[0]),
    ((-1),[3,6]),
    ((1),[0,6]),
    ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((1),[6,13]),
    ((-1),[0,6]),
    ((-1),[7,12]),
    ((1),[0,12]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((1),[4,7]),
    ((-1),[1,7]),
    ((-1),[6]),
    ((1),[1]),
    ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor6 : Polynomial := [((1),[1,7]),
    ((1),[5,6]),
    ((-1),[1,5]),
    ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor7 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor7.eval phys := by
  norm_num [factor7,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor8 : Polynomial := [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1093/1000),[]),
    ((-1),[3,12])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor9 : Polynomial := [((-1),[10,13]),
    ((1),[10]),
    ((1),[4,13]),
    ((1),[11,12]),
    ((-1),[4,11]),
    ((-1),[12]),
    ((-93/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor9.eval phys := by
  norm_num [factor9,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor10 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor10.eval phys := by
  norm_num [factor10,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor11 : Polynomial := [((1),[3]),
    ((-1),[1,3]),
    ((-93/250),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_cost]

def factor12 : Polynomial := [((1),[4,5]),
    ((-1),[1,5]),
    ((1),[1]),
    ((-39769/125000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context8.given := by
    have hn : Context8.given.all (Context8.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage23Areas.bound854 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor13 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-320213/250000),[]),
    ((-1),[3,10])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context8.given := by
    have hn : Context8.given.all (Context8.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage23Areas.bound1117 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor14 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-23713/250000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context8.given := by
    have hn : Context8.given.all (Context8.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage23Areas.bound1047 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factors : List Polynomial := [factor0,
    factor1,
    factor2,
    factor3,
    factor4,
    factor5,
    factor6,
    factor7,
    factor8,
    factor9,
    factor10,
    factor11,
    factor12,
    factor13,
    factor14]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
  simp only [factors,List.forall_mem_cons]
  exact ⟨factor0_nonneg S ht hbox hs,
    factor1_nonneg S ht hbox hs,
    factor2_nonneg S ht hbox hs,
    factor3_nonneg S ht hbox hs,
    factor4_nonneg S ht hbox hs,
    factor5_nonneg S ht hbox hs,
    factor6_nonneg S ht hbox hs,
    factor7_nonneg S ht hbox hs,
    factor8_nonneg S ht hbox hs,
    factor9_nonneg S ht hbox hs,
    factor10_nonneg S ht hbox hs,
    factor11_nonneg S ht hbox hs,
    factor12_nonneg S ht hbox hs,
    factor13_nonneg S ht hbox hs,
    factor14_nonneg S ht hbox hs,
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨2,0,false,(9503/20000)⟩,
    ⟨2,7,true,(16701/62500)⟩,
    ⟨3,7,false,(546353/1000000)⟩,
    ⟨5,6,false,(349933/1000000)⟩,
    ⟨6,6,true,(4429/31250)⟩,
    ⟨12,4,true,(37931/125000)⟩,
    ⟨13,3,false,(596797/1000000)⟩,
    ⟨13,4,false,(518457/1000000)⟩]

def state0 : Box := [((134211/1000000),(9503/20000)),
    ((13427/125000),(349/1000)),
    ((135501/250000),(800353/1000000)),
    ((416767/1000000),(596797/1000000)),
    ((37931/125000),(518457/1000000)),
    ((338603/500000),(1)),
    ((4429/31250),(349933/1000000)),
    ((16701/62500),(546353/1000000)),
    ((199859/250000),(1)),
    ((134211/1000000),(15879/40000)),
    ((780487/1000000),(1)),
    ((408367/500000),(1)),
    ((620323/1000000),(419919/500000)),
    ((85451/125000),(1387/1600))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨13,10,true,(784991/1000000)⟩,
    ⟨13,11,true,(81997/100000)⟩,
    ⟨14,12,false,(837369/1000000)⟩,
    ⟨2,0,false,(59131/125000)⟩,
    ⟨2,7,true,(267257/1000000)⟩,
    ⟨3,7,false,(54529/100000)⟩,
    ⟨5,6,false,(87101/250000)⟩,
    ⟨6,6,true,(141843/1000000)⟩]

def state1 : Box := [((134211/1000000),(59131/125000)),
    ((13427/125000),(349/1000)),
    ((135501/250000),(800353/1000000)),
    ((416767/1000000),(596797/1000000)),
    ((37931/125000),(518457/1000000)),
    ((338603/500000),(1)),
    ((141843/1000000),(87101/250000)),
    ((267257/1000000),(54529/100000)),
    ((199859/250000),(1)),
    ((134211/1000000),(15879/40000)),
    ((784991/1000000),(1)),
    ((81997/100000),(1)),
    ((620323/1000000),(837369/1000000)),
    ((85451/125000),(1387/1600))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨7,2,false,(798957/1000000)⟩,
    ⟨7,8,true,(12513/15625)⟩,
    ⟨7,9,false,(393739/1000000)⟩,
    ⟨8,12,true,(310947/500000)⟩,
    ⟨8,13,true,(137291/200000)⟩,
    ⟨9,13,false,(433243/500000)⟩,
    ⟨10,5,true,(678389/1000000)⟩,
    ⟨12,4,true,(303527/1000000)⟩]

def state2 : Box := [((134211/1000000),(59131/125000)),
    ((13427/125000),(349/1000)),
    ((135501/250000),(798957/1000000)),
    ((416767/1000000),(596797/1000000)),
    ((303527/1000000),(518457/1000000)),
    ((678389/1000000),(1)),
    ((141843/1000000),(87101/250000)),
    ((267257/1000000),(54529/100000)),
    ((12513/15625),(1)),
    ((134211/1000000),(393739/1000000)),
    ((784991/1000000),(1)),
    ((81997/100000),(1)),
    ((310947/500000),(837369/1000000)),
    ((137291/200000),(433243/500000))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨13,3,false,(37297/62500)⟩,
    ⟨13,10,true,(78507/100000)⟩,
    ⟨13,11,true,(164003/200000)⟩,
    ⟨0,0,true,(67241/500000)⟩,
    ⟨1,1,true,(2149/20000)⟩,
    ⟨2,0,false,(117821/250000)⟩,
    ⟨2,7,true,(133761/500000)⟩,
    ⟨3,7,false,(271573/500000)⟩]

def state3 : Box := [((67241/500000),(117821/250000)),
    ((2149/20000),(349/1000)),
    ((135501/250000),(798957/1000000)),
    ((416767/1000000),(37297/62500)),
    ((303527/1000000),(518457/1000000)),
    ((678389/1000000),(1)),
    ((141843/1000000),(87101/250000)),
    ((133761/500000),(271573/500000)),
    ((12513/15625),(1)),
    ((134211/1000000),(393739/1000000)),
    ((78507/100000),(1)),
    ((164003/200000),(1)),
    ((310947/500000),(837369/1000000)),
    ((137291/200000),(433243/500000))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨4,9,true,(16811/125000)⟩,
    ⟨5,6,false,(8701/25000)⟩,
    ⟨6,6,true,(17761/125000)⟩,
    ⟨7,2,false,(798817/1000000)⟩,
    ⟨7,8,true,(100133/125000)⟩,
    ⟨7,9,false,(196847/500000)⟩,
    ⟨8,12,true,(622419/1000000)⟩,
    ⟨8,13,true,(137297/200000)⟩]

def state4 : Box := [((67241/500000),(117821/250000)),
    ((2149/20000),(349/1000)),
    ((135501/250000),(798817/1000000)),
    ((416767/1000000),(37297/62500)),
    ((303527/1000000),(518457/1000000)),
    ((678389/1000000),(1)),
    ((17761/125000),(8701/25000)),
    ((133761/500000),(271573/500000)),
    ((100133/125000),(1)),
    ((16811/125000),(196847/500000)),
    ((78507/100000),(1)),
    ((164003/200000),(1)),
    ((622419/1000000),(837369/1000000)),
    ((137297/200000),(433243/500000))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨9,13,false,(866471/1000000)⟩,
    ⟨10,5,true,(169627/250000)⟩,
    ⟨11,3,true,(416783/1000000)⟩,
    ⟨12,4,true,(60707/200000)⟩,
    ⟨13,3,false,(596747/1000000)⟩,
    ⟨13,4,false,(129611/250000)⟩,
    ⟨13,10,true,(785091/1000000)⟩,
    ⟨13,11,true,(205009/250000)⟩]

def state5 : Box := [((67241/500000),(117821/250000)),
    ((2149/20000),(349/1000)),
    ((135501/250000),(798817/1000000)),
    ((416783/1000000),(596747/1000000)),
    ((60707/200000),(129611/250000)),
    ((169627/250000),(1)),
    ((17761/125000),(8701/25000)),
    ((133761/500000),(271573/500000)),
    ((100133/125000),(1)),
    ((16811/125000),(196847/500000)),
    ((785091/1000000),(1)),
    ((205009/250000),(1)),
    ((622419/1000000),(837369/1000000)),
    ((137297/200000),(866471/1000000))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨14,12,false,(167473/200000)⟩,
    ⟨0,0,true,(33629/250000)⟩,
    ⟨1,1,true,(53727/500000)⟩,
    ⟨2,0,false,(467957/1000000)⟩,
    ⟨2,7,true,(133811/500000)⟩,
    ⟨3,7,false,(541379/1000000)⟩,
    ⟨4,9,true,(33629/250000)⟩,
    ⟨5,6,false,(173867/500000)⟩]

def state6 : Box := [((33629/250000),(467957/1000000)),
    ((53727/500000),(349/1000)),
    ((135501/250000),(798817/1000000)),
    ((416783/1000000),(596747/1000000)),
    ((60707/200000),(129611/250000)),
    ((169627/250000),(1)),
    ((17761/125000),(173867/500000)),
    ((133811/500000),(541379/1000000)),
    ((100133/125000),(1)),
    ((33629/250000),(196847/500000)),
    ((785091/1000000),(1)),
    ((205009/250000),(1)),
    ((622419/1000000),(167473/200000)),
    ((137297/200000),(866471/1000000))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨6,6,true,(3557/25000)⟩,
    ⟨7,2,false,(399401/500000)⟩,
    ⟨7,8,true,(12517/15625)⟩,
    ⟨7,9,false,(393689/1000000)⟩,
    ⟨8,12,true,(155613/250000)⟩,
    ⟨8,13,true,(85813/125000)⟩,
    ⟨9,13,false,(866469/1000000)⟩,
    ⟨10,5,true,(678521/1000000)⟩]

def state7 : Box := [((33629/250000),(467957/1000000)),
    ((53727/500000),(349/1000)),
    ((135501/250000),(399401/500000)),
    ((416783/1000000),(596747/1000000)),
    ((60707/200000),(129611/250000)),
    ((678521/1000000),(1)),
    ((3557/25000),(173867/500000)),
    ((133811/500000),(541379/1000000)),
    ((12517/15625),(1)),
    ((33629/250000),(393689/1000000)),
    ((785091/1000000),(1)),
    ((205009/250000),(1)),
    ((155613/250000),(167473/200000)),
    ((85813/125000),(866469/1000000))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨11,3,true,(83357/200000)⟩,
    ⟨12,4,true,(18971/62500)⟩,
    ⟨13,3,false,(298373/500000)⟩,
    ⟨13,4,false,(259221/500000)⟩,
    ⟨13,10,true,(392547/500000)⟩,
    ⟨13,11,true,(820039/1000000)⟩,
    ⟨14,12,false,(209341/250000)⟩,
    ⟨0,0,true,(134519/1000000)⟩]

def state8 : Box := [((134519/1000000),(467957/1000000)),
    ((53727/500000),(349/1000)),
    ((135501/250000),(399401/500000)),
    ((83357/200000),(298373/500000)),
    ((18971/62500),(259221/500000)),
    ((678521/1000000),(1)),
    ((3557/25000),(173867/500000)),
    ((133811/500000),(541379/1000000)),
    ((12517/15625),(1)),
    ((33629/250000),(393689/1000000)),
    ((392547/500000),(1)),
    ((820039/1000000),(1)),
    ((155613/250000),(209341/250000)),
    ((85813/125000),(866469/1000000))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨2,0,false,(465223/1000000)⟩,
    ⟨2,7,true,(267679/1000000)⟩,
    ⟨3,7,false,(539971/1000000)⟩,
    ⟨4,9,true,(134519/1000000)⟩,
    ⟨5,6,false,(173747/500000)⟩,
    ⟨6,6,true,(142431/1000000)⟩,
    ⟨7,2,false,(798801/1000000)⟩,
    ⟨7,8,true,(801091/1000000)⟩]

def state9 : Box := [((134519/1000000),(465223/1000000)),
    ((53727/500000),(349/1000)),
    ((135501/250000),(798801/1000000)),
    ((83357/200000),(298373/500000)),
    ((18971/62500),(259221/500000)),
    ((678521/1000000),(1)),
    ((142431/1000000),(173747/500000)),
    ((267679/1000000),(539971/1000000)),
    ((801091/1000000),(1)),
    ((134519/1000000),(393689/1000000)),
    ((392547/500000),(1)),
    ((820039/1000000),(1)),
    ((155613/250000),(209341/250000)),
    ((85813/125000),(866469/1000000))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨7,9,false,(49211/125000)⟩,
    ⟨8,12,true,(622457/1000000)⟩,
    ⟨8,13,true,(686507/1000000)⟩,
    ⟨0,0,true,(3363/25000)⟩,
    ⟨2,0,false,(463047/1000000)⟩,
    ⟨2,7,true,(267723/1000000)⟩,
    ⟨3,7,false,(107771/200000)⟩,
    ⟨4,9,true,(3363/25000)⟩]

def state10 : Box := [((3363/25000),(463047/1000000)),
    ((53727/500000),(349/1000)),
    ((135501/250000),(798801/1000000)),
    ((83357/200000),(298373/500000)),
    ((18971/62500),(259221/500000)),
    ((678521/1000000),(1)),
    ((142431/1000000),(173747/500000)),
    ((267723/1000000),(107771/200000)),
    ((801091/1000000),(1)),
    ((3363/25000),(49211/125000)),
    ((392547/500000),(1)),
    ((820039/1000000),(1)),
    ((622457/1000000),(209341/250000)),
    ((686507/1000000),(866469/1000000))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨5,6,false,(69461/200000)⟩,
    ⟨6,6,true,(142551/1000000)⟩,
    ⟨7,2,false,(1997/2500)⟩,
    ⟨10,5,true,(339261/500000)⟩]

def state11 : Box := [((3363/25000),(463047/1000000)),
    ((53727/500000),(349/1000)),
    ((135501/250000),(1997/2500)),
    ((83357/200000),(298373/500000)),
    ((18971/62500),(259221/500000)),
    ((339261/500000),(1)),
    ((142551/1000000),(69461/200000)),
    ((267723/1000000),(107771/200000)),
    ((801091/1000000),(1)),
    ((3363/25000),(49211/125000)),
    ((392547/500000),(1)),
    ((820039/1000000),(1)),
    ((622457/1000000),(209341/250000)),
    ((686507/1000000),(866469/1000000))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def final : Box := state11

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context8.given) : Box.Holds initial phys := by
  have hs := Context8.facts_hold S ht hgiven
  have hstart := S.coarse_box false true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context8.given := by
    have hc : Context8.given.all (Context8.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage23Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context8.given) : Box.Holds final phys := by
  have hs := Context8.facts_hold S ht hgiven
  have h0 := initial_holds S ht hgiven
  have hf := factors_nonneg S ht h0 hs

  have h1 := refineBox_sound h0 hf refine0
  have h2 := refineBox_sound h1 hf refine1
  have h3 := refineBox_sound h2 hf refine2
  have h4 := refineBox_sound h3 hf refine3
  have h5 := refineBox_sound h4 hf refine4
  have h6 := refineBox_sound h5 hf refine5
  have h7 := refineBox_sound h6 hf refine6
  have h8 := refineBox_sound h7 hf refine7
  have h9 := refineBox_sound h8 hf refine8
  have h10 := refineBox_sound h9 hf refine9
  have h11 := refineBox_sound h10 hf refine10
  have h12 := refineBox_sound h11 hf refine11
  exact h12

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage24Coordinates
