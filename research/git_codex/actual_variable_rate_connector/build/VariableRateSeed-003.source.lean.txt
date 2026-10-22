import VariableRateLocal

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.VariableRateSeed
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap MonotoneConnectorTargets ProtectedConnectorTargets VariableRateTargets VariableRateArc VariableRateLocal MonotoneConnectorLocal ActualGlobalSpatialFamilyField InteriorCorridorField
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

variable {O : Set (CappedCylinder (U:Set P))} {a b delta : ℝ}
  {gamma : ℝ→CappedCylinder (U:Set P)}

/-- Native convex constrained gluing preserves the FULL actual velocity,
with singleton constraints on the whole compact arc. No normalization is used. -/
theorem exists_actual_negative_extension (D₀ : OriginalMorseData U g f₀ f₁)
    (hO : IsOpen O) (hArc : PositiveArc g O a b delta gamma) :
    ∃ Z : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x,
      ContMDiff nativeModel nativeModel.tangent ∞
        (fun x=>(⟨x,Z x⟩ : TangentBundle nativeModel _)) ∧
      ∀t∈Icc a b,Z (gamma t)= -mfderiv 𝓘(ℝ,ℝ) nativeModel gamma t (1:ℝ) := by
  let W := CappedCylinder (U:Set P)
  let E := Euclidean4×EuclideanSpace ℝ (Fin 1)
  let K := gamma '' Icc a b
  let C : (x : W)→Set (TangentSpace nativeModel x) :=
    fun x=>{v | ∀t∈Icc a b,gamma t=x→v= -mfderiv 𝓘(ℝ,ℝ) nativeModel gamma t (1:ℝ)}
  letI : SigmaCompactSpace W := sigmaCompactSpace_of_compact_sublevels D₀.sublevels
  have hC : ∀x,Convex ℝ (C x) := by
    intro x v hv w hw r q hr hq hsum t ht he
    rw [hv t ht he,hw t ht he,←add_smul,hsum,one_smul]
  have hloc : ∀x : W,∃Q∈𝓝 x,∃Y : (y : W)→TangentSpace nativeModel y,
      ContMDiffOn nativeModel nativeModel.tangent ∞
        (fun y=>(⟨y,Y y⟩ : TangentBundle nativeModel _)) Q ∧ ∀y∈Q,Y y∈C y := by
    intro x
    by_cases hx : x∈K
    · obtain ⟨t,ht,he⟩ := hx
      obtain ⟨L⟩ := exists_local_velocity D₀ hO hArc t ht
      refine ⟨L.N,L.openN.mem_nhds (he ▸ L.contains),(fun y=>-L.V y),L.smooth.neg_section,?_⟩
      intro y hy s hs hsy
      subst y
      exact congrArg (fun v : TangentSpace nativeModel (gamma s)=>-v) (L.agrees s hs hy)
    · refine ⟨Kᶜ,(compact_trace hArc).isClosed.isOpen_compl.mem_nhds hx,
        (fun _=>0),Bundle.contMDiffOn_zeroSection ℝ (fun x : W=>TangentSpace nativeModel x),?_⟩
      intro y hy s hs he
      exact (hy ⟨s,hs,he⟩).elim
  obtain ⟨Z,hZ⟩ : ∃Z : Cₛ^∞⟮nativeModel; E, (fun x : W=>TangentSpace nativeModel x)⟯,
      ∀x : W,Z x∈C x :=
    exists_contMDiffSection_forall_mem_convex_of_local (M:=W) (n:=⊤) nativeModel
      (F_fiber:=E) (fun x : W=>TangentSpace nativeModel x) C hC hloc
  exact ⟨Z,Z.contMDiff,fun t ht=>hZ (gamma t) t ht rfl⟩

/-- Compact cut off of the actual negative extension. Unlike the former
unit field, its rate is an arbitrary strictly negative smooth function. -/
structure NegativeSeed (g : CappedCylinder (U:Set P)→ℝ)
    (O K : Set (CappedCylinder (U:Set P))) where
  V : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x
  smooth : ContMDiff nativeModel nativeModel.tangent ∞
    (fun x=>(⟨x,V x⟩ : TangentBundle nativeModel _))
  compact : IsCompact (tsupport V)
  support : tsupport V⊆O
  N : Set (CappedCylinder (U:Set P))
  openN : IsOpen N
  contains : K⊆N
  subset : N⊆O
  negative : ∀x∈N,LT.lt (α:=ℝ) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (V x)) 0

theorem exists_negative_seed (D₀ : OriginalMorseData U g f₀ f₁)
    (hO : IsOpen O) (hArc : PositiveArc g O a b delta gamma) :
    ∃ A : NegativeSeed g O (gamma '' Icc a b),
      ∀t∈Icc a b,A.V (gamma t)= -mfderiv 𝓘(ℝ,ℝ) nativeModel gamma t (1:ℝ) := by
  obtain ⟨Z,hZ,hvel⟩ := exists_actual_negative_extension D₀ hO hArc
  let R : CappedCylinder (U:Set P)→ℝ := fun x=>mfderiv nativeModel 𝓘(ℝ,ℝ) g x (Z x)
  have hR : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ R :=
    (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ,ℝ)).comp
      ((D₀.smooth.contMDiff_tangentMap (by simp)).comp hZ)
  let Q := O∩R ⁻¹' Iio (0:ℝ)
  have hQ : IsOpen Q := hO.inter (isOpen_Iio.preimage hR.continuous)
  have hKQ : gamma '' Icc a b⊆Q := by
    rintro x ⟨t,ht,rfl⟩
    refine ⟨hArc.inside t (central_in_open hArc ht),?_⟩
    change R (gamma t)<0
    dsimp [R]
    rw [hvel t ht,map_neg]
    exact neg_neg_of_pos (hArc.positive t (central_in_open hArc ht))
  obtain ⟨B,hB,hKB,hBQ⟩ := exists_compact_buffer _ Q (compact_trace hArc) hQ hKQ
  obtain ⟨phi,hphi,hbounds,hone,hcompact,hsupport⟩ :=
    NativeRelativeCriticalSwap.NativeLocalRateCutoff.exists_compact_cutoff nativeModel B Q hB hQ hBQ
  let V : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x := fun x=>phi x • Z x
  have hsup : tsupport V⊆tsupport phi := by
    apply closure_minimal ?_ (isClosed_tsupport phi)
    intro x hx
    apply subset_tsupport phi
    intro hz
    exact hx (by change phi x • Z x=0;rw [hz,zero_smul])
  refine ⟨{
    V := V
    smooth := hphi.smul_section (I:=nativeModel) (F:=Euclidean4×EuclideanSpace ℝ (Fin 1))
      (V:=fun x : CappedCylinder (U:Set P)=>TangentSpace nativeModel x) (s:=Z) hZ
    compact := hcompact.of_isClosed_subset (isClosed_tsupport V) hsup
    support := fun x hx=>(hsupport (hsup hx)).1
    N := interior B
    openN := isOpen_interior
    contains := hKB
    subset := fun x hx=>(hBQ (interior_subset hx)).1
    negative := ?_ },?_⟩
  · intro x hx
    change LT.lt (α:=ℝ) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (phi x • Z x)) 0
    rw [hone x (interior_subset hx),one_smul]
    exact (hBQ (interior_subset hx)).2
  · intro t ht
    change phi (gamma t) • Z (gamma t)= _
    rw [hone _ (interior_subset (hKB ⟨t,ht,rfl⟩)),one_smul,hvel t ht]

#print axioms exists_negative_seed
end Poincare4D.VariableRateSeed
