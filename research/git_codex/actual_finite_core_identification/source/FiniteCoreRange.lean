import WholeFiniteCutCore
import Poincare4D.FiniteKinkCore
import FiniteCoreTarget
import FiniteCoreLocal
import FiniteCorePieces

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFiniteCoreIdentification
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility ActualPlumbingCutPresentation
open OriginalRawGenericWhitneyFilling ActualLocalSignedQuotient
open ActualRealizedPlumbingCut ActualPlumbingCollisionClassification DifferentialGeometry.Topology
open ActualWholeFiniteCutComparison

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}




variable {G : CompatiblePlumbingData d S P} {a r : ℝ} {ha : CutRadius G a}
  {n : ℕ} {κ : P.representatives ≃ Fin n} {sign : Fin n → Bool} {χ : ℂ ≃ₜ ℂ}

/-- Every standard hole coordinate still lies in the ORIGINAL outer source disk. -/
def standardHolePoint (l : FiniteKinkPorts.Label n) (w : FiniteKinkCore.SmallDisk) :
    FiniteKinkCore.SourceDisk n :=
  ⟨FiniteKinkPorts.center l+w.val,by
    apply mem_closedBall_zero_iff.mpr
    have h := norm_add_le (FiniteKinkPorts.center l) w.val
    have hc := FiniteKinkPorts.norm_center_le l
    have hw := mem_closedBall_zero_iff.mp w.property
    norm_num [GlobalSelfPlumbing.portRadius,FiniteKinkPorts.outerRadius] at hw ⊢
    linarith⟩

theorem standardHolePoint_mem (l : FiniteKinkPorts.Label n) (w : FiniteKinkCore.SmallDisk) :
    standardHolePoint l w ∈ FiniteKinkCore.holePiece l := by
  change dist (FiniteKinkPorts.center l+w.val) (FiniteKinkPorts.center l)≤_
  simpa [dist_eq_norm] using mem_closedBall_zero_iff.mp w.property

theorem standardHolePoint_coordinate (l : FiniteKinkPorts.Label n)
    (w : FiniteKinkCore.SmallDisk) :
    FiniteKinkCore.holeCoordinate l ⟨standardHolePoint l w,standardHolePoint_mem l w⟩=w := by
  apply Subtype.ext
  change FiniteKinkPorts.center l+w.val-FiniteKinkPorts.center l=w.val
  abel

/-- A faithful setwise consequence of the two actual core formulas. This does
NOT claim that the given h is the parameterization inside the holes. -/
theorem range_of_piece_formulas (hcut : CutRadius G a)
    (h : S ≃ₜ FiniteKinkCore.SourceDisk n)
    (B : OutsideBase G a ≃ₜ FiniteKinkPorts.Base n)
    (hBmap : ∀ z, (B z).val=(h z.val).val)
    (hA : χ '' closedBall (0:ℂ) a=closedBall 0 GlobalSelfPlumbing.portRadius)
    (f : FiniteKinkCore.SourceDisk n → X)
    (hout : ∀z : FiniteKinkCore.outerPiece n,f z.val=d (h.symm z.val).val)
    (hhole : ∀ (i : P.representatives) (side : Bool)
      (z : FiniteKinkCore.holePiece (κ i,side)),
      f z.val=d (center (i,side)+χ.symm (FiniteKinkCore.holeCoordinate (κ i,side) z).val)) :
    range f=d '' S := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z,rfl⟩
    rcases FiniteKinkCore.source_cases z with hz|⟨⟨j,side⟩,hz⟩
    · exact ⟨(h.symm z).val,(h.symm z).property,(hout ⟨z,hz⟩).symm⟩
    · let i := κ.symm j
      have he : κ i=j := κ.apply_symm_apply j
      have hz' : z∈FiniteKinkCore.holePiece (κ i,side) := by simpa only [he] using hz
      let w := FiniteKinkCore.holeCoordinate (κ i,side) ⟨z,hz'⟩
      have hu : χ.symm w.val∈closedBall (0:ℂ) a := by
        apply (mapped_mem_iff χ _ _ hA _).mp
        simpa only [χ.apply_symm_apply] using w.property
      refine ⟨center (i,side)+χ.symm w.val,?_,(hhole i side ⟨z,hz'⟩).symm⟩
      exact interior_subset (source_interior_radius G hcut (i,side)
        (by simpa [dist_eq_norm] using mem_closedBall_zero_iff.mp hu))
  · rintro _ ⟨z,hz,rfl⟩
    let x : S := ⟨z,hz⟩
    by_cases hx : x∈OutsideBase G a
    · let b := B ⟨x,hx⟩
      have hv : (h x).val=b.val := (hBmap ⟨x,hx⟩).symm
      have ho : h x∈FiniteKinkCore.outerPiece n := by
        change (h x).val∈FiniteKinkPorts.outsideBase n
        rw [hv]
        exact b.property
      refine ⟨h x,?_⟩
      rw [hout ⟨h x,ho⟩,h.symm_apply_apply]
    · have hh : ∃ l : Label P,dist z (center l)<a := by
        change ¬∀ l : Label P,a≤dist x.val (center l) at hx
        push Not at hx
        exact hx
      obtain ⟨⟨i,side⟩,hl⟩ := hh
      let u := z-center (i,side)
      have hu : u∈closedBall (0:ℂ) a :=
        mem_closedBall_zero_iff.mpr (by simpa only [u,dist_eq_norm] using hl.le)
      let w : FiniteKinkCore.SmallDisk := ⟨χ u,(mapped_mem_iff χ _ _ hA u).mpr hu⟩
      let y := standardHolePoint (κ i,side) w
      have he := hhole i side ⟨y,standardHolePoint_mem _ w⟩
      rw [standardHolePoint_coordinate] at he
      refine ⟨y,he.trans ?_⟩
      congr 1
      change center (i,side)+χ.symm (χ (z-center (i,side)))=z
      rw [χ.symm_apply_apply]
      abel

end Poincare4D.ActualFiniteCoreIdentification
