import H345LeavesR3
import H3XReflectMiddle
import Lean

/-! The R3 master has no COMPARE fields. Universal IDENT alone still kills
the positive B branch of its literal H3 package. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H3X

open OriginalCountableMorseDecomposition Section10Skeleton
open H1 H1.Handle.H1F H2F H2R5 H2R5PortBridge H3 H345

run_cmd do
  let env ← Lean.getEnv
  let check (decl : Lean.Name) (expected : Array Lean.Name) := do
    let fields := Lean.getStructureFields env decl
    unless fields == expected do
      throwError "R3 field audit failed for {decl}: {fields}"
  check ``H345.R3.ExportDraft #[`flow, `cellular, `samples, `sign]
  check ``H345.R3.ExportChecks #[`middle, `support, `orbits, `identified]
  check ``H345CertificateR3 #[`joint, `checked, `h3, `casson, `h4, `h5]

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {seed : OriginalRealization U} {labels : Diagram106Labels} {O : AnchoredOutput seed}
  (C : H2Read O labels) (J : H345.R3.ExportDraft C.blueprint)
  (h : H345.R3.ExportChecks J)

include h in
theorem no_K_column_R3 {T : RawMiddle C.blueprint.core} (a : H3aCertificateR3 T)
    (ha : G0middleR3 J.flow.flow T a) (i : ℕ) :
    IsEmpty (ConnectedComponents (T.K.plus i) ⊕ ConnectedComponents (T.K.minus (i+1))) := by
  refine ⟨fun α => ?_⟩
  obtain ⟨v, hv⟩ := (H345.R3.h3b_of_export C J h _ a ha i).2 (fun _ => 1)
  have hval := congrFun hv (.inr α)
  have hi := h.identified T a ha i v (.inr α)
  have he := h.identified (reflectedMiddle T) (reflectedCertificate a)
    (reflected_g0 a ha) i v (.inr α)
  change (reflectedCoefficients (T.unverifiedCoefficients i)).intersectionMap v (.inr α) =
    J.cellular.boundary i v (aIndexEquivR3 a i (.inr α)) at he
  rw [reflected_map_augmented, ← hi] at he
  change (T.unverifiedCoefficients i).intersectionMap v (.inr α) = 1 at hval
  omega

include h in
theorem no_active_H3_export_R3 :
    IsEmpty {p : PackageR3 C.blueprint J.flow // ∃ i, 0 < (p.T.Bconstructed (i+1)).count} := by
  refine ⟨fun ⟨p, i, hi⟩ => ?_⟩
  let j : Fin (p.T.Bconstructed (i+1)).count := ⟨0, hi⟩
  let k := ((p.a.bsys (i+1)).cover.pair j).k
  exact (no_K_column_R3 C J h p.a p.prov.1 i).false
    (.inr ((p.a.ksrc (i+1)).minusIndex.symm k))

theorem master_R3_no_active_H3 (p : H345CertificateR3 C) :
    ¬ ∃ i, 0 < (p.h3.T.Bconstructed (i+1)).count :=
  fun ha => (no_active_H3_export_R3 C p.joint p.checked).false ⟨p.h3, ha⟩

#print axioms no_active_H3_export_R3
#print axioms master_R3_no_active_H3
end Poincare4D.H3X
