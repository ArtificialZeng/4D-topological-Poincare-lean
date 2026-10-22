import ProtectedConnectorTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ProtectedConnectorField
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap InteriorCorridorTargets MonotoneConnectorTargets ProtectedConnectorTargets
open MonotoneConnectorArc MonotoneConnectorNormalize InteriorCorridorField
open NativeRelativeCriticalSwap.NativeLocalRateCutoff
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Strict convex combinations of genuinely descending rates stay strict,
including both endpoints of the weight interval. -/
theorem blend_negative {p u v : ℝ} (hp : p∈Icc 0 1) (hu : u<0) (hv : v<0) :
    p*u+(1-p)*v<0 := by
  rcases lt_or_eq_of_le hp.2 with h | h
  · have h1 := mul_nonpos_of_nonneg_of_nonpos hp.1 hu.le
    have h2 := mul_neg_of_pos_of_neg (sub_pos.mpr h) hv
    linarith
  · simp only [h,one_mul,sub_self,zero_mul,add_zero]
    exact hu

/-- Actual compact cutoffs preserve BOTH full old germs, without modifying
their speeds away from the curve. -/
theorem actualProtectedConnectorFieldTarget_holds :
    actualProtectedConnectorFieldTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) := by
  intro D₀ O hO hInt hReg a b delta gamma hArc X0 X1 U0 U1 eta hG
  obtain ⟨A,hm⟩ := exists_prescribed_interior_field D₀ hO hInt hReg hArc
  have hsub0 : Icc a (a+eta)⊆Icc a b := by
    intro t ht
    exact ⟨ht.1,by linarith [ht.2,hG.short,hG.positive]⟩
  have hsub1 : Icc (b-eta) b⊆Icc a b := by
    intro t ht
    exact ⟨by linarith [ht.1,hG.short,hG.positive],ht.2⟩
  let K0 := gamma '' Icc a (a+eta)
  let K1 := gamma '' Icc (b-eta) b
  have hK0 : IsCompact K0 := isCompact_Icc.image_of_continuousOn
    (fun t ht=>(arc_smoothAt hArc (hsub0 ht)).continuousAt.continuousWithinAt)
  have hK1 : IsCompact K1 := isCompact_Icc.image_of_continuousOn
    (fun t ht=>(arc_smoothAt hArc (hsub1 ht)).continuousAt.continuousWithinAt)
  have hK0Q : K0⊆U0∩A.N := by
    rintro x ⟨t,ht,rfl⟩
    exact ⟨hG.contains0 ⟨t,ht,rfl⟩,A.contains ⟨t,hsub0 ht,rfl⟩⟩
  have hK1Q : K1⊆U1∩A.N := by
    rintro x ⟨t,ht,rfl⟩
    exact ⟨hG.contains1 ⟨t,ht,rfl⟩,A.contains ⟨t,hsub1 ht,rfl⟩⟩
  obtain ⟨B0,hB0,hKB0,hB0Q⟩ := exists_compact_buffer K0 (U0∩A.N) hK0
    (hG.open0.inter A.openN) hK0Q
  obtain ⟨B1,hB1,hKB1,hB1Q⟩ := exists_compact_buffer K1 (U1∩A.N) hK1
    (hG.open1.inter A.openN) hK1Q
  obtain ⟨p0,hp0,hp0bounds,hp0one,hp0c,hp0Q⟩ := exists_compact_cutoff nativeModel B0
    (U0∩A.N) hB0 (hG.open0.inter A.openN) hB0Q
  obtain ⟨p1,hp1,hp1bounds,hp1one,hp1c,hp1Q⟩ := exists_compact_cutoff nativeModel B1
    (U1∩A.N) hB1 (hG.open1.inter A.openN) hB1Q
  have hz1 : ∀ x∈U0,p1 x=0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    exact Set.disjoint_left.mp hG.disjoint hx (hp1Q ht).1
  have hz0 : ∀ x∈U1,p0 x=0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    exact Set.disjoint_left.mp hG.disjoint (hp0Q ht).1 hx
  have hactive0 : ∀ x,p0 x≠0→x∈U0 := fun x hx=>(hp0Q (subset_tsupport p0 hx)).1
  have hactive1 : ∀ x,p1 x≠0→x∈U1 := fun x hx=>(hp1Q (subset_tsupport p1 hx)).1
  let Y0 : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x := fun x=>-A.V x
  let Y : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x :=
    fun x=>p0 x • X0 x+p1 x • X1 x+(1-p0 x-p1 x) • Y0 x
  have hs : ContMDiff nativeModel nativeModel.tangent ∞
      (fun x=>(⟨x,Y x⟩ : TangentBundle nativeModel _)) := by
    exact ((hp0.smul_section (I:=nativeModel) (F:=Euclidean4×EuclideanSpace ℝ (Fin 1))
      (V:=fun x : CappedCylinder (U:Set P)=>TangentSpace nativeModel x) (s:=X0) hG.smooth0).add_section
      (hp1.smul_section (I:=nativeModel) (F:=Euclidean4×EuclideanSpace ℝ (Fin 1))
        (V:=fun x : CappedCylinder (U:Set P)=>TangentSpace nativeModel x) (s:=X1) hG.smooth1)).add_section
      (((contMDiff_const.sub hp0).sub hp1).smul_section (I:=nativeModel)
        (F:=Euclidean4×EuclideanSpace ℝ (Fin 1))
        (V:=fun x : CappedCylinder (U:Set P)=>TangentSpace nativeModel x) (s:=Y0) A.smooth.neg_section)
  let C := tsupport p0∪tsupport p1∪tsupport A.V
  have hC : IsCompact C := (hp0c.union hp1c).union A.compact
  have hCO : C⊆O := by
    intro x hx
    rcases hx with (hx | hx) | hx
    · exact hG.subset0 (hp0Q hx).1
    · exact hG.subset1 (hp1Q hx).1
    · exact A.support hx
  have hsup : tsupport Y⊆C := by
    apply closure_minimal ?_ hC.isClosed
    intro x hx
    by_contra hn
    have h0 : p0 x=0 := image_eq_zero_of_notMem_tsupport (fun ht=>hn (Or.inl (Or.inl ht)))
    have h1 : p1 x=0 := image_eq_zero_of_notMem_tsupport (fun ht=>hn (Or.inl (Or.inr ht)))
    have hA : A.V x=0 := image_eq_zero_of_notMem_tsupport (fun ht=>hn (Or.inr ht))
    exact hx (by dsimp [Y,Y0];rw [h0,h1,hA];simp)
  let R0 : CappedCylinder (U:Set P)→ℝ := fun x=>mfderiv nativeModel 𝓘(ℝ,ℝ) g x (X0 x)
  let R1 : CappedCylinder (U:Set P)→ℝ := fun x=>mfderiv nativeModel 𝓘(ℝ,ℝ) g x (X1 x)
  have hrate : ∀ x∈A.N,LT.lt (α:=ℝ) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (Y x)) 0 := by
    intro x hx
    have hform : (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (Y x) : ℝ)=
        p0 x*R0 x+p1 x*R1 x+(1-p0 x-p1 x)*(-1) := by
      dsimp [Y,Y0]
      rw [map_add,map_add,map_smul,map_smul,map_smul,map_neg,A.unitNative x hx]
      rfl
    rw [hform]
    by_cases h0 : p0 x=0
    · rw [h0]
      by_cases h1 : p1 x=0
      · simp [h1]
      · simpa using blend_negative (hp1bounds x) (hG.negative1 x (hactive1 x h1)) (by norm_num : (-1:ℝ)<0)
    · rw [hz1 x (hactive0 x h0)]
      simpa using blend_negative (hp0bounds x) (hG.negative0 x (hactive0 x h0)) (by norm_num : (-1:ℝ)<0)
  have halong : ∀ t∈Icc a b,Y (gamma t)= -mfderiv 𝓘(ℝ,ℝ) nativeModel gamma t (1:ℝ) := by
    intro t ht
    have h0 : p0 (gamma t) • X0 (gamma t)=
        p0 (gamma t) • (-mfderiv 𝓘(ℝ,ℝ) nativeModel gamma t (1:ℝ)) := by
      by_cases hp : p0 (gamma t)=0
      · simp [hp]
      · rw [hG.agrees0 t ht (hactive0 _ hp)]
    have h1 : p1 (gamma t) • X1 (gamma t)=
        p1 (gamma t) • (-mfderiv 𝓘(ℝ,ℝ) nativeModel gamma t (1:ℝ)) := by
      by_cases hp : p1 (gamma t)=0
      · simp [hp]
      · rw [hG.agrees1 t ht (hactive1 _ hp)]
    dsimp [Y,Y0]
    rw [h0,h1,hm t ht,←add_smul,←add_smul]
    convert one_smul ℝ (-mfderiv 𝓘(ℝ,ℝ) nativeModel gamma t (1:ℝ)) using 1 <;> congr 1 <;> ring
  refine ⟨{
    V := Y
    smooth := hs
    compact := hC.of_isClosed_subset (isClosed_tsupport Y) hsup
    support := hsup.trans hCO
    N := A.N
    openN := A.openN
    contains := A.contains
    subset := A.subset
    negativeNative := hrate
    negativeFive := ?_
    along := halong
    E0 := interior B0
    open0 := isOpen_interior
    contains0 := hKB0
    subset0 := fun x hx=>(hB0Q (interior_subset hx)).1
    germ0 := ?_
    E1 := interior B1
    open1 := isOpen_interior
    contains1 := hKB1
    subset1 := fun x hx=>(hB1Q (interior_subset hx)).1
    germ1 := ?_
    endOpen := Cᶜ
    openEnd := hC.isClosed.isOpen_compl
    containsEnds := ?_
    zeroEnds := ?_ }⟩
  · intro x hx
    rw [toFiveField_rate g D₀.smooth]
    exact hrate x hx
  · intro x hx
    change p0 x • X0 x+p1 x • X1 x+(1-p0 x-p1 x) • Y0 x=X0 x
    rw [hp0one x (interior_subset hx),hz1 x (hB0Q (interior_subset hx)).1]
    simp
  · intro x hx
    change p0 x • X0 x+p1 x • X1 x+(1-p0 x-p1 x) • Y0 x=X1 x
    rw [hp1one x (interior_subset hx),hz0 x (hB1Q (interior_subset hx)).1]
    simp
  · intro x hx hc
    apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp (hInt x (hCO hc))
    change x∈nativeModel.boundary (CappedCylinder (U:Set P))
    rw [CappedBoundary.boundary_eq_ends (E:=Euclidean4) U]
    exact hx
  · intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun ht=>hx (hsup ht))

#print axioms actualProtectedConnectorFieldTarget_holds
end Poincare4D.ProtectedConnectorField
