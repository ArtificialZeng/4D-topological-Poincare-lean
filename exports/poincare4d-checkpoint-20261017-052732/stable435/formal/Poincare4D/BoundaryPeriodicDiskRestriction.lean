import Poincare4D.BoundaryPeriodicCore
import Poincare4D.CompactCoreTube

/-! Converting a proved uniform inverse neighborhood of the actual periodic
family into an actual complex closed-disk restriction. The local inverse
condition is explicit here; it is not claimed as proved by this consumer. -/

noncomputable section

namespace Poincare4D.BoundaryPeriodicDiskRestriction

open Set Metric Topology ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open BoundaryPeriodicFamily

def planeCoordinates (q : Transverse) : Plane :=
  Complex.equivRealProdCLM.symm ((q.1 : ℝ), q.2)

theorem isOpenEmbedding_planeCoordinates : IsOpenEmbedding planeCoordinates :=
  Complex.equivRealProdCLM.symm.toHomeomorph.isOpenEmbedding.comp
    (isOpen_Ioo.isOpenEmbedding_subtypeVal.prodMap (Homeomorph.refl ℝ).isOpenEmbedding)

theorem planeCoordinates_zero : planeCoordinates zeroTransverse = 0 := by
  simp [planeCoordinates, zeroTransverse]

def planeCoordinatesOn {V : Set Transverse} (q : V) : Plane := planeCoordinates q

theorem isOpenEmbedding_planeCoordinatesOn {V : Set Transverse} (hV : IsOpen V) :
    IsOpenEmbedding (planeCoordinatesOn (V := V)) :=
  isOpenEmbedding_planeCoordinates.comp hV.isOpenEmbedding_subtypeVal

/-- This consumer constructs the whole closed disk map and an open embedded
restriction to its interior. Its premise remains the actual map's local
inverse condition at every point of the central circle. -/
theorem exists_closedDisk_restriction (negative : Bool)
    (hloc : ∀ z : loopCircle,
      (z, zeroTransverse) ∈ CompactCoreTube.inverseLocus (periodicFamily negative)) :
    ∃ δ : ℝ, ∃ hδ : 0 < δ,
      ∃ G : C(loopCircle × closedBall (0 : Plane) δ, BoundarySpace negative),
      IsClosedEmbedding G ∧
      (∀ z, G (z, ⟨0, by simp [hδ.le]⟩) = coreCircle negative z) ∧
      IsOpenEmbedding (fun p : loopCircle × ball (0 : Plane) δ =>
        G (p.1, ⟨p.2, ball_subset_closedBall p.2.2⟩)) := by
  obtain ⟨V, hV, hzero, hF⟩ := CompactCoreTube.exists_uniform_openEmbedding
    (periodicFamily negative) zeroTransverse (BoundaryPeriodicCore.injective_coreCircle negative) hloc
  let c : V → Plane := planeCoordinatesOn
  have hc : IsOpenEmbedding c := isOpenEmbedding_planeCoordinatesOn hV
  have h0 : (0 : Plane) ∈ range c :=
    ⟨⟨zeroTransverse, hzero⟩, planeCoordinates_zero⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hc.isOpen_range 0 h0
  let δ := ε/2
  have hδ : 0 < δ := half_pos hε
  have hd : closedBall (0 : Plane) δ ⊆ range c := by
    intro z hz
    exact hball ((mem_closedBall.mp hz).trans_lt (half_lt_self hε))
  let e : V ≃ₜ range c := hc.toIsEmbedding.toHomeomorph
  let d : closedBall (0 : Plane) δ → V := fun z => e.symm ⟨z, hd z.2⟩
  have hdcont : Continuous d := e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hcd (z : closedBall (0 : Plane) δ) : c (d z) = (z : Plane) := by
    exact congrArg Subtype.val (e.apply_symm_apply ⟨z, hd z.2⟩)
  let G : C(loopCircle × closedBall (0 : Plane) δ, BoundarySpace negative) :=
    (periodicFamily negative).comp
      ⟨fun p => (p.1, (d p.2 : Transverse)),
        continuous_fst.prodMk (continuous_subtype_val.comp (hdcont.comp continuous_snd))⟩
  have hGinj : Function.Injective G := by
    intro p q hpq
    have heq := hF.injective (a₁ := ⟨(p.1, (d p.2 : Transverse)), mem_univ _, (d p.2).2⟩)
      (a₂ := ⟨(q.1, (d q.2 : Transverse)), mem_univ _, (d q.2).2⟩) hpq
    have hp : (p.1, (d p.2 : Transverse)) = (q.1, (d q.2 : Transverse)) := congrArg Subtype.val heq
    refine Prod.ext ?_ ?_
    · exact congrArg (fun x : loopCircle × Transverse => x.1) hp
    · apply Subtype.ext
      exact (hcd p.2).symm.trans ((congrArg planeCoordinates (congrArg Prod.snd hp)).trans (hcd q.2))
  refine ⟨δ, hδ, G, G.continuous.isClosedEmbedding hGinj, ?_, ?_⟩
  · intro z
    have hz : (d ⟨0, by simp [hδ.le]⟩ : Transverse) = zeroTransverse :=
      isOpenEmbedding_planeCoordinates.injective ((hcd _).trans planeCoordinates_zero.symm)
    change periodicFamily negative (z, (d _ : Transverse)) = _
    rw [hz]
    rfl
  · let d' : ball (0 : Plane) δ → V := fun z => d ⟨z, ball_subset_closedBall z.2⟩
    have hd' : IsOpenEmbedding d' := by
      apply hc.of_comp d'
      convert isOpen_ball.isOpenEmbedding_subtypeVal using 1
      funext z
      exact hcd ⟨z, ball_subset_closedBall z.2⟩
    let j : loopCircle × V → (univ ×ˢ V : Set (loopCircle × Transverse)) :=
      fun p => ⟨(p.1, (p.2 : Transverse)), mem_univ _, p.2.2⟩
    have hj : IsOpenEmbedding j := by
      apply (isOpen_univ.prod hV).isOpenEmbedding_subtypeVal.of_comp j
      exact (Homeomorph.refl loopCircle).isOpenEmbedding.prodMap hV.isOpenEmbedding_subtypeVal
    exact hF.comp (hj.comp ((Homeomorph.refl loopCircle).isOpenEmbedding.prodMap hd'))

end Poincare4D.BoundaryPeriodicDiskRestriction
