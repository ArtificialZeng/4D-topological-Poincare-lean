import H2FSidedPresentationR3
import H2FB3SuppliesR3
import H2FOrderedBirthsR3
import H2FNativeFootR3
import Lean

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F.SidedCarrier
open B2S H2R5 Section10Skeleton ProperCobordism NativeComparisonTransport
open CompactTriadInterface (Handle Foot zeroDisk)

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The same two separated births as in R3, now inside a rounded carrier
with a genuinely nonempty marked side. The native state is NON-VACUOUS. -/
theorem sided_ordered_state_R3 : ∃ S : MorseState sidedRounded.boundaryData, OrderedB3StateR3 S := by
  obtain ⟨x,y,hne,hx,hy,ix,iy,wx,wy⟩ := sidedReferencePair
  obtain ⟨S,p,r,s,q,hcrit,hp,hr,hs,hq,hpr,hrs,hsq,_,_,_,_⟩ :=
    ordered_two_births_R3 sidedSeed sidedSeed_critical_empty x y hne (hx.trans hy.symm) ix iy wx wy
      (a := 1/4) (b := 3/4) (by norm_num)
      (by rw [hx]; constructor <;> norm_num) (by norm_num)
  exact ⟨S,p,r,s,q,hcrit,hp,hr,hs,hq,hpr,hrs,hsq⟩

theorem sided_ordered_native_R3 : SidedOrderedNativeSupplyR3 sidedCore.imageTriad :=
  ⟨sidedRounded,sided_ordered_state_R3⟩

/-- The localized native chart cells for this same genuinely sided state
have an exact centre, a single lower foot level, and an interior image. -/
theorem sided_native_local_cell_R3 {S : MorseState sidedRounded.boundaryData} (x : Crit S) :
    let c := S.chart x.val x.property.1 x.property.2
    ∃ d > 0, d < (1 : ℝ) ∧ ∃ J : C(Handle c.k,W fullCap),
      IsClosedEmbedding J ∧ range J ⊆ interior sidedCore.imageTriad.carrier ∧
      J (zeroDisk c.k,zeroDisk (5-c.k)) = x.val ∧
      (∀ q : Foot c.k, S.f (J q.val) = S.f x - d^2/2) ∧
      (∀ q, S.f (J q) ∈ Icc (S.f x - d^2/2) (S.f x + d^2/2)) :=
  native_local_foot_level_R3 x
    (isOpen_interior.mem_nhds (S.critical_interior _ x.property.1 x.property.2).1) zero_lt_one

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let expected := #[(`Poincare4D.H2F.SidedCarrier.sided_ordered_state_R3, `H2FSidedOrderedR3),
    (`Poincare4D.H2F.SidedCarrier.sided_ordered_native_R3, `H2FSidedOrderedR3),
    (`Poincare4D.H2F.SidedCarrier.sided_native_local_cell_R3, `H2FSidedOrderedR3),
    (`Poincare4D.H2F.ordered_two_births_R3, `H2FOrderedBirthsR3),
    (`Poincare4D.H2F.native_local_foot_level_R3, `H2FNativeFootR3)]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for (n,m) in expected do
    let some ci := env.find? n | throwError "Missing benchmark declaration {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden benchmark declaration {n}"
    if m != `H2FSidedOrderedR3 then
      let some i := env.getModuleIdxFor? n | throwError "Missing import for {n}"
      unless env.header.moduleNames[i.toNat]! == m do throwError "Wrong module for {n}"
    let dep ← collectAxioms n
    unless dep.all allowed.contains do throwError "Unexpected benchmark axioms {dep}"
  logInfo "H2F SIDED ORDERED NATIVE AUDIT PASS"

end Poincare4D.H2F.SidedCarrier
