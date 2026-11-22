import WhiteheadBoundaryPL
import DifferentialGeometry.Topology.PiecewiseLinear.CenteredDiskSimplexMap
import DifferentialGeometry.Topology.FundamentalGroup.Nullhomotopy

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualDesignDatum
open Set Metric Topology DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

local instance (priority := 2000) {N : ℕ} : DecidableEq (EuclideanSpace ℝ (Fin N)) :=
  Classical.decEq _

theorem outerBoundaryLoopClass_eq_one_iff (γ : freeLoop OuterPhases) :
    outerBoundaryLoopClass γ = 1 ↔ γ.Nullhomotopic := by
  let p := circleToPath (⟨γ, rfl⟩ : basedCircleLoop (γ 0))
  have hp : pathToCircle p = γ :=
    congrArg Subtype.val ((basedPathCircleHomeomorph (γ 0)).apply_symm_apply ⟨γ, rfl⟩)
  have he : γ.Nullhomotopic ↔ p.Homotopic (Path.refl (γ 0)) :=
    (Iff.of_eq (congrArg ContinuousMap.Nullhomotopic hp.symm)).trans
      (pathToCircle_nullhomotopic_iff p)
  rw [he]
  change (FundamentalGroup.fromPath ⟦p⟧ : FundamentalGroup _ _) = 1 ↔ _
  constructor
  · intro h
    exact Path.Homotopic.Quotient.eq.mp (congrArg CategoryTheory.End.asHom h)
  · intro h
    apply CategoryTheory.End.ext
    exact Path.Homotopic.Quotient.eq.mpr h

theorem map_outerBoundaryLoopClass_eq_one {X : Type} [TopologicalSpace X]
    (f : C(OuterPhases, X)) (γ : freeLoop OuterPhases) (h : (f.comp γ).Nullhomotopic) :
    FundamentalGroup.map f (γ 0) (outerBoundaryLoopClass γ) = 1 := by
  let p := circleToPath (⟨γ, rfl⟩ : basedCircleLoop (γ 0))
  have hp : pathToCircle p = γ :=
    congrArg Subtype.val ((basedPathCircleHomeomorph (γ 0)).apply_symm_apply ⟨γ, rfl⟩)
  apply CategoryTheory.End.ext
  apply Path.Homotopic.Quotient.eq.mpr
  apply (pathToCircle_nullhomotopic_iff (p.map f.continuous)).mp
  rwa [pathToCircle_natural, hp]

private theorem secondPhaseWind_ne_one_of_essential {q : OuterPhases}
    (a : FundamentalGroup OuterPhases q) (ha : a ≠ 1) (h₁ : firstPhaseWind q a = 1) :
    secondPhaseWind q a ≠ 1 := by
  intro h₂
  apply ha
  obtain ⟨p, hp⟩ := Quotient.mk_surjective a.toPath
  have he : FundamentalGroup.fromPath ⟦p⟧ = a := by rw [hp]
  have hf : FundamentalGroup.map ContinuousMap.fst q a = 1 :=
    angleWindingHom_injective q.1 (h₁.trans (map_one _).symm)
  have hs : FundamentalGroup.map ContinuousMap.snd q a = 1 :=
    angleWindingHom_injective q.2 (h₂.trans (map_one _).symm)
  rw [← he] at hf hs ⊢
  have hf' := congrArg FundamentalGroup.toPath hf
  have hs' := congrArg FundamentalGroup.toPath hs
  change ⟦p.map continuous_fst⟧ = ⟦Path.refl q.1⟧ at hf'
  change ⟦p.map continuous_snd⟧ = ⟦Path.refl q.2⟧ at hs'
  obtain ⟨H₁⟩ := Quotient.exact hf'
  obtain ⟨H₂⟩ := Quotient.exact hs'
  let H : p.Homotopy (Path.refl q) :=
    { toContinuousMap := H₁.toContinuousMap.prodMk H₂.toContinuousMap
      map_zero_left := fun t => Prod.ext (H₁.map_zero_left t) (H₂.map_zero_left t)
      map_one_left := fun t => Prod.ext (H₁.map_one_left t) (H₂.map_one_left t)
      prop' := fun s t h => Prod.ext (H₁.prop' s t h) (H₂.prop' s t h) }
  exact congrArg FundamentalGroup.fromPath (Quotient.sound (show p.Homotopic (.refl q) from ⟨H⟩))

open Classical in
def WhiteheadExteriorTriangulation.HasOuterPLDisk {b : Bool} (T : WhiteheadExteriorTriangulation b) : Prop :=
  ∃ (D : Set (EuclideanSpace ℝ (Fin T.N))) (r : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin T.N)),
    IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
    D ⊆ T.K.space ∧ D ∩ T.Bd.space = r '' stdSimplexBoundary 2 ∧
    ∃ hb : r '' stdSimplexBoundary 2 ⊆ T.Outer,
      ¬ (⟨Set.inclusion hb, continuous_inclusion hb⟩ :
        C(r '' stdSimplexBoundary 2, T.Outer)).Nullhomotopic

theorem actualOuterPLDisk_of_not_injective (h252 : BoundaryLoop252)
    (b : Bool) (T : WhiteheadExteriorTriangulation b)
    (hn : ¬ Function.Injective (FundamentalGroup.map (actualOuterBoundary b) innerPeripheralPhaseBase)) :
    T.HasOuterPLDisk := by
  classical
  rw [injective_iff_map_eq_one] at hn
  push Not at hn
  obtain ⟨g, hg, hgne⟩ := hn
  obtain ⟨loop, hloop, hloopext⟩ :=
    exists_non_nullhomotopic_freeLoop_of_nontrivial_fundamentalGroup_kernel
      (actualOuterBoundary b) innerPeripheralPhaseBase g hgne hg
  let m : C(OuterPhases, T.Outer) := ⟨T.outerMark, T.outerMark.continuous⟩
  let i : C(T.Outer, T.K.space) := ⟨Set.inclusion T.outer_subset, continuous_inclusion _⟩
  let es : C(prototypeExterior b, T.K.space) := ⟨T.homeo.symm, T.homeo.symm.continuous⟩
  let gLoop := m.comp loop
  have hg0 : (i.comp gLoop).Nullhomotopic := by
    have heq : i.comp gLoop = es.comp ((actualOuterBoundary b).comp loop) := by
      apply ContinuousMap.ext
      intro θ
      change i (m (loop θ)) = T.homeo.symm (actualOuterBoundary b (loop θ))
      exact T.homeo.injective ((T.outerMark_read _).trans (T.homeo.apply_symm_apply _).symm)
    rw [heq]
    exact hloopext.comp_right es
  have hgne' : ¬ gLoop.Nullhomotopic := by
    intro h
    apply hloop
    let ms : C(T.Outer, OuterPhases) := ⟨T.outerMark.symm, T.outerMark.symm.continuous⟩
    have heq : ms.comp gLoop = loop :=
      ContinuousMap.ext (fun θ => T.outerMark.symm_apply_apply (loop θ))
    rw [← heq]
    exact h.comp_right ms
  exact h252 T.K T.finite_faces T.manifold T.orientable T.markedComponent T.outer_subset gLoop hg0 hgne'

theorem actualOuterCompression_of_PL_disk {b : Bool} (T : WhiteheadExteriorTriangulation b)
    (h : T.HasOuterPLDisk) : ∃ d, IsActualOuterCompression b T d := by
  classical
  obtain ⟨D, r, hr, hD, hmeet, hboundary, hess⟩ := h
  let m : C(OuterPhases, T.Outer) := ⟨T.outerMark, T.outerMark.continuous⟩
  obtain ⟨σ, hσc, hσi, hσball, hσsphere, -⟩ :=
    exists_continuous_injective_image_closedBall_eq_stdSimplex
  let R := Complex.orthonormalBasisOneI.repr
  have hσz (z : closedDisk) : σ (R z) ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) := by
    rw [← hσball]
    refine ⟨R z, ?_, rfl⟩
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.mp z.property
  have hbs : stdSimplexBoundary 2 ⊆ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) := fun _ hy => hy.1
  let F : closedDisk → EuclideanSpace ℝ (Fin T.N) := fun z => r (σ (R z))
  have hFD (z : closedDisk) : F z ∈ D := hr.1.mapsTo (hσz z)
  have hFc : Continuous F := hr.2.1.continuousOn.comp_continuous
    (hσc.comp (R.continuous.comp continuous_subtype_val)) hσz
  have hFi : Function.Injective F := fun a b h =>
    Subtype.ext (R.injective (hσi (hr.1.injOn (hσz a) (hσz b) h)))
  have hFsurj : range F = D := by
    refine subset_antisymm (range_subset_iff.mpr hFD) ?_
    intro y hy
    obtain ⟨s, hs, rfl⟩ := hr.1.surjOn hy
    rw [← hσball] at hs
    obtain ⟨v, hv, rfl⟩ := hs
    have hx : R.symm v ∈ closedDisk := by
      rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
      exact mem_closedBall_zero_iff.mp hv
    refine ⟨⟨R.symm v, hx⟩, ?_⟩
    change r (σ (R (R.symm v))) = r (σ v)
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hFbd (z : closedDisk) : F z ∈ r '' stdSimplexBoundary 2 ↔ ‖(z : ℂ)‖ = 1 := by
    change r (σ (R z)) ∈ _ ↔ _
    rw [hr.1.injOn.mem_image_iff hbs (hσz z), ← hσsphere, hσi.mem_set_image,
      mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
  have hFmeet (z : closedDisk) : F z ∈ T.Bd.space ↔ ‖(z : ℂ)‖ = 1 := by
    rw [← hFbd z, ← hmeet]
    exact ⟨fun h => ⟨hFD z, h⟩, And.right⟩
  have hFb (θ : loopCircle) : F (diskBoundary θ) ∈ r '' stdSimplexBoundary 2 :=
    (hFbd _).mpr (Circle.norm_coe (AddCircle.toCircle θ))
  let k : closedDisk → T.K.space := fun z => ⟨F z, hD (hFD z)⟩
  let d : C(closedDisk, prototypeExterior b) := ⟨T.homeo ∘ k, T.homeo.continuous.comp (hFc.subtype_mk _)⟩
  have hdi : Function.Injective d := fun a b h => hFi (congrArg Subtype.val (T.homeo.injective h))
  have hdParent : IsEmbedding ((parentDiskInclusion b).comp d) :=
    (((parentDiskInclusion b).comp d).continuous.isClosedEmbedding
      (Subtype.val_injective.comp hdi)).isEmbedding
  have hdBd (z : closedDisk) : d z ∈ prototypeBoundaryFaces b ↔ ‖(z : ℂ)‖ = 1 :=
    (T.boundary (k z)).symm.trans (hFmeet z)
  have hdOuter (z : closedDisk) : d z ∈ prototypeOuterFace b ↔ ‖(z : ℂ)‖ = 1 :=
    ⟨fun h => (hdBd z).mp (Or.inl h),
      fun h => (T.outer_iff (k z)).mp (hboundary ((hFbd z).mpr h))⟩
  have hdChild (z : closedDisk) : (d z).val ∉ range (ActualSignedRamifiedDesignBridge.signedTubeParam₀ b) := by
    intro h
    have hz := (hdBd z).mp (Or.inr h)
    have hn := (hdOuter z).mpr hz
    exact prototypeOuterBand_disjoint_child b (d z).val
      (by rw [show ‖((d z).val.2 : ℂ)‖ = 2 from hn]; norm_num) h
  have hdPL : IsPLBall 2 (Subtype.val '' (T.homeo ⁻¹' range d)) := by
    have heq : Subtype.val '' (T.homeo ⁻¹' range d) = range F := by
      ext y
      constructor
      · rintro ⟨w, ⟨z, hz⟩, rfl⟩
        exact ⟨z, congrArg Subtype.val (T.homeo.injective hz)⟩
      · rintro ⟨z, rfl⟩
        exact ⟨k z, mem_range_self z, rfl⟩
    rw [heq, hFsurj]
    exact ⟨r, hr⟩
  let β : loopCircle → r '' stdSimplexBoundary 2 := fun θ => ⟨F (diskBoundary θ), hFb θ⟩
  have hβc : Continuous β := (hFc.comp diskBoundary.continuous).subtype_mk _
  have hβi : Function.Injective β := by
    intro θ η h
    have hh := hFi (congrArg Subtype.val h)
    apply AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero
    exact Subtype.ext (congrArg (Subtype.val : closedDisk → ℂ) hh)
  have hβs : Function.Surjective β := by
    intro y
    have hyD : (y : EuclideanSpace ℝ (Fin T.N)) ∈ D := by
      obtain ⟨s, hs, he⟩ := y.property
      rw [← he]
      exact hr.1.mapsTo (hbs hs)
    obtain ⟨z, hz⟩ := hFsurj.superset hyD
    have hzn : ‖(z : ℂ)‖ = 1 := (hFbd z).mp (hz.symm ▸ y.property)
    let w : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hzn⟩
    obtain ⟨θ, hθ⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective w
    rw [AddCircle.homeomorphCircle_apply] at hθ
    refine ⟨θ, Subtype.ext ?_⟩
    change F (diskBoundary θ) = _
    have hθz : diskBoundary θ = z := Subtype.ext (congrArg (Subtype.val : Circle → ℂ) hθ)
    rw [hθz, hz]
  let B : loopCircle ≃ₜ r '' stdSimplexBoundary 2 :=
    hβc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective β ⟨hβi, hβs⟩)
  let j : C(r '' stdSimplexBoundary 2, T.Outer) := ⟨Set.inclusion hboundary, continuous_inclusion _⟩
  let γ := (⟨T.outerMark.symm, T.outerMark.symm.continuous⟩ : C(T.Outer, OuterPhases)).comp
    (j.comp (B : C(loopCircle, r '' stdSimplexBoundary 2)))
  have hγi : Function.Injective γ := T.outerMark.symm.injective.comp
    ((inclusion_injective hboundary).comp B.injective)
  have htrace : (actualOuterBoundary b).comp γ = diskTrace d := by
    apply ContinuousMap.ext
    intro θ
    change actualOuterBoundary b (γ θ) = d (diskBoundary θ)
    rw [← T.outerMark_read (γ θ)]
    change T.homeo ⟨T.outerMark (T.outerMark.symm (j (B θ))), _⟩ = T.homeo (k (diskBoundary θ))
    simp only [Homeomorph.apply_symm_apply]
    rfl
  have hγess : ¬ γ.Nullhomotopic := by
    intro h
    apply hess
    have hback := (h.comp_right m).comp_left (B.symm : C(r '' stdSimplexBoundary 2, loopCircle))
    have heq : (m.comp γ).comp (B.symm : C(r '' stdSimplexBoundary 2, loopCircle)) = j := by
      apply ContinuousMap.ext
      intro y
      change T.outerMark (T.outerMark.symm (j (B (B.symm y)))) = j y
      rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    rwa [heq] at hback
  have hnull : ((actualOuterBoundary b).comp γ).Nullhomotopic := by
    rw [htrace]
    exact diskTrace_nullhomotopic d
  have hkill := map_outerBoundaryLoopClass_eq_one (actualOuterBoundary b) γ hnull
  have hlong : firstPhaseWind (γ 0) (outerBoundaryLoopClass γ) = 1 := by
    let f := actualOuterAngularProjection b
    let x := f (actualOuterBoundary b (γ 0))
    change angleWindingHom x
      (FundamentalGroup.map (f.comp (actualOuterBoundary b)) (γ 0) (outerBoundaryLoopClass γ)) = 1
    rw [fundamentalGroup_map_comp_apply, hkill]
    exact (congrArg (angleWindingHom x) ((FundamentalGroup.map f _).map_one)).trans
      ((angleWindingHom x).map_one)
  exact ⟨d, hdParent, hdBd, hdOuter, hdChild, hdPL, γ, hγi, htrace, hlong,
    secondPhaseWind_ne_one_of_essential _ (fun h => hγess ((outerBoundaryLoopClass_eq_one_iff γ).mp h)) hlong⟩

/-- The boundary Loop Theorem gives a compression on the child-complement
side of the original outer torus. -/
theorem actualOuterCompression_of_not_injective (h252 : BoundaryLoop252)
    (b : Bool) (T : WhiteheadExteriorTriangulation b)
    (hn : ¬ Function.Injective (FundamentalGroup.map (actualOuterBoundary b) innerPeripheralPhaseBase)) :
    ∃ d, IsActualOuterCompression b T d :=
  actualOuterCompression_of_PL_disk T (actualOuterPLDisk_of_not_injective h252 b T hn)

end Poincare4D.ActualDesignDatum
