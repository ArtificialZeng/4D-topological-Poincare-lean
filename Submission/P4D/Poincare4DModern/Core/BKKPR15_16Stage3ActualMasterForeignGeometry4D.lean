import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ActualMasterLocal4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3SphereStripPatchTransport4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The actual master output prevents every new mixed sheet/Whitney
triple at a moved sphere source. Its local signed external pair is
transported to the actual pasted sphere and to the exact foreign
Whitney germ, yielding the required actual manifold transversality. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι} {S : Stage2BalancedDETData P δ}
  {D : Stage3MixedWhitneyArcs S} {k : D.κ}
  {τ : Type} {β : τ → Euc 2 → M} {L C₀ : Set M}
  (R : Stage3ActualMasterLocalOutput D k β L C₀)

namespace Stage3ActualMasterLocalOutput

/-- A hit on a foreign pending Whitney disc by the moved sphere cannot
also meet any second moved sphere point, any stationary original
sphere, or any distinct tagged foreign Whitney point. -/
theorem foreign_hit_no_triples {p : Euc 2} (hp : p∈stage3MoveRect R.t R.s)
    {i : τ} {y : Euc 2} (hy : y∈parabLens2D) (he : stage3MovedCore R.moved p=β i y) :
    (∀ q∈stage3MoveRect R.t R.s, q≠p →
      stage3MovedCore R.moved p≠stage3MovedCore R.moved q) ∧
    (∀ j (u : SphereS2), ¬(j=(D.pair k).sphere ∧ u∈D.sphereStripParam k '' stage3MoveRect R.t R.s) →
      stage3MovedCore R.moved p≠(S.G₁ j).core u) ∧
    (∀ j z, z∈parabLens2D → (i,y)≠(j,z) → stage3MovedCore R.moved p≠β j z) := by
  obtain ⟨l,hl,hyD,hEy⟩ := R.foreignCover p hp i y hy he
  refine ⟨?_,?_,?_⟩
  · intro q hq hne h
    exact R.noSelfExt p hp q hq hne.symm h (Fin.natAdd R.nOrig l) y hyD hEy
  · intro j u hstat h
    obtain ⟨j₀,z,hz,_,_,hEz⟩ := R.origCover p hp j u hstat h
    have hne : Fin.natAdd R.nOrig l ≠ Fin.castAdd R.nForeign j₀ := by
      intro h
      have hv := congrArg Fin.val h
      change R.nOrig+l.val=j₀.val at hv
      omega
    exact R.noExtExt p hp (Fin.natAdd R.nOrig l) (Fin.castAdd R.nForeign j₀)
      y hyD z hz (Or.inl hne) hEy hEz
  · intro j z hz hne h
    obtain ⟨l',hl',hzD,hEz⟩ := R.foreignCover p hp j z hz h
    have hh : Fin.natAdd R.nOrig l ≠ Fin.natAdd R.nOrig l' ∨ y≠z := by
      by_contra h'
      push Not at h'
      have hval := congrArg Fin.val h'.1
      change R.nOrig+l.val=R.nOrig+l'.val at hval
      have hll : l=l' := Fin.ext (by omega)
      subst l'
      exact hne (Prod.ext (hl.symm.trans hl') h'.2)
    exact R.noExtExt p hp (Fin.natAdd R.nOrig l) (Fin.natAdd R.nOrig l')
      y hyD z hzD hh hEy hEz

/-- Transport a genuine local foreign-Whitney crossing to the actual
pasted sphere. The local algebraic pair has nonzero sign; the moving
sphere coordinate has one nonzero orientation factor and the foreign
chart is exactly the given foreign Whitney germ. -/
theorem foreign_hit_transverse_after_paste
    (G' : CInfFramedSphere M K)
    (hPaste : ∀ p∈stage3MoveRect R.t R.s,
      stage3MovedCore R.moved p = G'.core (D.sphereStripParam k p))
    {p : Euc 2} (hp : p∈stage3MoveRect R.t R.s)
    {i : τ} {y : Euc 2} (hy : y∈parabLens2D)
    (he : stage3MovedCore R.moved p=β i y) :
    IsManifoldTransverseAt 4 (β i) (sphereLocalCoreMap4D G' (D.sphereStripParam k p))
      y (sphereLocalCoord4D (D.sphereStripParam k p)) := by
  obtain ⟨j,hj,hyD,hEy⟩ := R.foreignCover p hp i y hy he
  let l := Fin.natAdd R.nOrig j
  have hmodel := R.externalBalance l
  have hsgn := hmodel.2.1 (p,y) ⟨hp,hyD,hEy⟩
  have hne : manifoldTransverseSign4D P.orient (stage3MovedCore R.moved) (R.extSurf l) p y ≠ 0 := by
    change (manifoldTransverseSign4D P.orient (stage3MovedCore R.moved) (R.extSurf l) p y = 1 ∨
      manifoldTransverseSign4D P.orient (stage3MovedCore R.moved) (R.extSurf l) p y = -1) at hsgn
    rcases hsgn with h|h <;> rw [h] <;> norm_num
  have hext : R.extSurf l =ᶠ[𝓝 y] β i := by
    simpa only [l,hj] using R.foreignGerm j y hyD
  rw [p1a_transverseSign_congr_nhds P.orient
    (α := stage3MovedCore R.moved) (x := p) EventuallyEq.rfl hext] at hne
  obtain ⟨ε,hε,hsign⟩ := p1a_sphere_patch_constant_sign P.orient G' (D.sphereNorth k)
    (D.sphereStripBase k) (D.sphereStripBase_regular k).1 (D.sphereStripBase_regular k).2
    (A := {p : Euc 2 | |p 0| < R.t ∧ |p 1| < R.s})
    ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 2)).continuous.abs continuous_const))
    (stage3MovedCore R.moved) (fun q hq => hPaste q ⟨hq.1.le,hq.2.le⟩)
  have hpInt := R.extInterior l p hp y hyD hEy
  have hs := hsign p ⟨hpInt.1,hpInt.2.1⟩ (β i) y he
  change manifoldTransverseSign4D P.orient (stage3MovedCore R.moved) (β i) p y =
    ε * manifoldTransverseSign4D P.orient
      (sphereLocalCoreMap4D G' (D.sphereStripParam k p)) (β i)
      (sphereLocalCoord4D (D.sphereStripParam k p)) y at hs
  have hnew : manifoldTransverseSign4D P.orient
      (sphereLocalCoreMap4D G' (D.sphereStripParam k p)) (β i)
      (sphereLocalCoord4D (D.sphereStripParam k p)) y ≠ 0 := by
    intro h
    exact hne (by rw [hs,h,mul_zero])
  have hHit : sphereLocalCoreMap4D G' (D.sphereStripParam k p)
      (sphereLocalCoord4D (D.sphereStripParam k p))=β i y := by
    rw [sphereLocalCoreMap4D]
    rw [sphereLocalParam4D_sphereLocalCoord4D]
    exact (G'.extMap_eq (D.sphereStripParam k p) ⟨0,Metric.mem_closedBall_self zero_le_one⟩).trans
      ((hPaste p hp).symm.trans he)
  have hswap := manifoldTransverseSign4D_swap P.orient hHit
  apply (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hHit.symm).mp
  rwa [hswap]

end Stage3ActualMasterLocalOutput
end

#print axioms Stage3ActualMasterLocalOutput.foreign_hit_no_triples
#print axioms Stage3ActualMasterLocalOutput.foreign_hit_transverse_after_paste
end Poincare4DModern.Core
