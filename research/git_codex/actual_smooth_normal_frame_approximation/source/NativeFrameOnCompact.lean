import NativePullbackSmooth

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSmoothNormalFrameApproximation
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open ActualGlobalNormalFrame

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

omit [T2Space X] in
/-- The actual global quotient trivialization supplies continuous, surjective
linear coordinates for the genuine pullback tangent bundle. Approximation is
performed in those coordinates while the base point remains exactly d z. -/
theorem smooth_native_coordinate_approx
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (hS : IsClosed S)
    (B : ActualNormalBundle d S) (e : Trivialization ℂ (π ℂ (NormalFiber d S)))
    (he : e.baseSet=univ) (hlin : e.IsLinear ℝ)
    (a : S → ℂ) (ha : Continuous a) (ε : ℝ) (hε : 0<ε) :
    ∃ v : ∀ z : ℂ, TangentSpace JFour (d z),
      ContMDiff IPlane (JFour.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ∞
        (fun z => (⟨d z,v z⟩ : TangentBundle JFour X)) ∧
      ∀ z : S, dist ((e ⟨z,Submodule.Quotient.mk (v z)⟩).2) (a z)<ε := by
  letI : ∀ z, AddCommGroup (diskTangent d hd z) :=
    fun z => inferInstanceAs (AddCommGroup (TangentSpace JFour (d z)))
  letI := B.fiberBundle
  letI := B.vectorBundle
  letI := hlin
  have hbase : ∀ z : S, z ∈ e.baseSet := by intro z; rw [he]; trivial
  let L : ∀ z : S, diskTangent d hd z →ₗ[ℝ] ℂ := fun z =>
    (e.linearEquivAt ℝ z (hbase z)).toLinearMap.comp (mfderiv IPlane JFour d z).range.mkQ
  have hL : ∀ s : Cₛ^∞⟮IPlane; EuclideanSpace ℝ (Fin 4), diskTangent d hd⟯,
      Continuous (fun z : S => L z (s z)) := by
    intro s
    have hv := native_restricted_section_continuous d S (fun z => s z)
      (native_smooth_of_pullback_section d hd s).continuous
    have hq := B.quotient_continuous.comp hv
    have hc := (e.continuousOn.comp_continuous hq
      (fun z => e.mem_source.mpr (hbase z))).snd
    exact hc
  have hsurj : ∀ z : S, Surjective (L z) := by
    intro z
    exact (e.linearEquivAt ℝ z (hbase z)).surjective.comp
      (mfderiv IPlane JFour d z).range.mkQ_surjective
  obtain ⟨s,hs⟩ := exists_smooth_section_coordinate_approx (F := EuclideanSpace ℝ (Fin 4))
    (diskTangent d hd) S hS
    L hL hsurj a ha ε hε
  exact ⟨fun z => s z,native_smooth_of_pullback_section d hd s,hs⟩

/-- The original raw compact/contractible/rank/interior data produce genuine
globally smooth native tangent sections whose quotient classes are a basis ON S.
The continuous free frame/global linear coordinates are proved suppliers. -/
theorem smooth_native_frame_on_compact
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (hS : IsCompact S)
    [ContractibleSpace S]
    (himm : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z∈S, JFour.IsInteriorPoint (d z)) :
    ∃ v : Fin 2 → ∀ z : ℂ, TangentSpace JFour (d z),
      (∀ i, ContMDiff IPlane (JFour.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ∞
        (fun z => (⟨d z,v i z⟩ : TangentBundle JFour X))) ∧
      ∀ z∈S, ∃ b : Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z),
        ∀ i, b i=(Submodule.Quotient.mk (v i z) : DiskNormalQuotient d z) := by
  obtain ⟨B,e,he,hlin,b,hcoord,hcont,hcharts,v₀,hv₀,hq₀⟩ :=
    globalNativeNormalFrameTarget_holds X d hd S hS himm hint
  letI := B.fiberBundle
  letI := B.vectorBundle
  letI := hlin
  have hopen : IsOpen {f : Fin 2 → ℂ | LinearIndependent ℝ f} :=
    isOpen_setOfPred_linearIndependent
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hopen
    (fun i => Complex.basisOneI i) Complex.basisOneI.linearIndependent
  have happ : ∀ i : Fin 2, ∃ v : ∀ z : ℂ, TangentSpace JFour (d z),
      ContMDiff IPlane (JFour.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ∞
        (fun z => (⟨d z,v z⟩ : TangentBundle JFour X)) ∧
      ∀ z : S, dist ((e ⟨z,Submodule.Quotient.mk (v z)⟩).2) (Complex.basisOneI i)<ε := by
    intro i
    exact smooth_native_coordinate_approx d hd S hS.isClosed B e he hlin
      (fun _ => Complex.basisOneI i) continuous_const ε hε
  choose v hv happ using happ
  refine ⟨v,hv,?_⟩
  intro z hz
  let zz : S := ⟨z,hz⟩
  have hbase : zz ∈ e.baseSet := by rw [he]; trivial
  let E := e.linearEquivAt ℝ zz hbase
  let f : Fin 2 → ℂ := fun i => (e ⟨zz,Submodule.Quotient.mk (v i z)⟩).2
  have hli : LinearIndependent ℝ f := by
    apply hball
    exact (dist_pi_lt_iff hε).mpr (fun i => happ i zz)
  let bC : Module.Basis (Fin 2) ℝ ℂ :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  refine ⟨bC.map E.symm,?_⟩
  intro i
  apply E.injective
  change E (E.symm (bC i)) = E (Submodule.Quotient.mk (v i z))
  rw [E.apply_symm_apply]
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli (by simp)) i

end Poincare4D.ActualSmoothNormalFrameApproximation
