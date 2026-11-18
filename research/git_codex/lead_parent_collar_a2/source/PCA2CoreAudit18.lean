import PCA2CoreClose18
import Lean

noncomputable section
set_option autoImplicit false
open Set Topology
open Poincare4D Poincare4D.ParentCollarLead Poincare4D.ParentCollarLead.PCA2
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius)

example (negative j : Bool) (lam : ℝ → ℝ) (η : ℝ) (q : ℂ × ℂ) :
    normalRadius + q.1.im ≤ (jPolarR2 negative j lam η q).1.im :=
  cone_normal_ambient_lower negative j lam η q

example {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (j : Bool) (r : ℂ × ℂ)
    (hr : ParentCond T r) (ha : ExplicitFiniteGeneratorTubes.radius sign k < ‖r.2‖)
    (hpos : 0 < jSide j*(r.1.re-jTau j))
    (hsmall : jSide j*(r.1.re-jTau j) < T.coordinates.η) :
    ∃ S : Set (ℂ × ℂ), r ∈ S ∧ IsOpen (pieceMap T.coordinates N '' S) ∧
      ∀ x ∈ S, ParentCond T x ∧ ExplicitFiniteGeneratorTubes.radius sign k < ‖x.2‖ ∧
        (0 < jSide j*(x.1.re-jTau j) ∧ jSide j*(x.1.re-jTau j) < T.coordinates.η) :=
  annular_cone_open_image T N j r hr ha hpos hsmall

example {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (q : ℂ × ℂ)
    (hq : ParentCond T q) (hc : CoreCond sign k q) (ht : q.1.re ∈ Ioo (0 : ℝ) (1/2)) :
    pieceMap T.coordinates N q ∈ closure (pieceMap T.coordinates N ''
      {p | ParentCond T p ∧ p.1.re = q.1.re ∧ p.1.im < 0 ∧
        ‖p.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k}) :=
  core_mem_closure_negative_column T N q hq hc ht

example (hγ : OutsideGammaInjective) {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (hL : ConeLocalRemainingCase T N) :
    CoreConeInteriorCase T N :=
  coreConeInteriorCase_of_noncore_suppliers hγ T N hL

example (hJ : junctionSmallTarget) (hγ : OutsideGammaInjective)
    (hL : ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀),
      ConeLocalRemainingCase (chosenTube hJ sign k ε₀ hε₀) N) :
    CoreConeInteriorProduced hJ :=
  coreConeInteriorProduced_of_noncore_suppliers hJ hγ hL

example (hJ : junctionSmallTarget) (hγ : OutsideGammaInjective)
    (hL : ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀),
      ConeLocalRemainingCase (chosenTube hJ sign k ε₀ hε₀) N) :
    FundamentalInjectivityProduced hJ :=
  fundamentalInjectivityProduced_of_noncore_suppliers hJ hγ hL

#print axioms cone_normal_ambient_lower
#print axioms annular_cone_open_image
#print axioms core_mem_closure_negative_column
#print axioms coreConeInteriorCase_of_noncore_suppliers
#print axioms coreConeInteriorProduced_of_noncore_suppliers
#print axioms fundamentalInjectivityProduced_of_noncore_suppliers

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`PCA2AnnularOpen18, `PCA2CoreApproach18, `PCA2CoreClose18]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for m in modules do
    let some idx := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "Empty module {m}"
    for name in names do
      let some ci := env.find? name | throwError "Missing declaration {name}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env name).isSome then
        throwError "Disallowed declaration {name}"
      let axioms ← collectAxioms name
      unless axioms.all allowed.contains do
        throwError "Disallowed axioms for {name}: {axioms}"
      count := count + 1
  logInfo m!"PCA2_CORE_AUDIT_18_PASS declarations={count}"
