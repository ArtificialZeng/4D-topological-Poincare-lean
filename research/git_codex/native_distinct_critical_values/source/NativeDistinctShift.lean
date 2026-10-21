import NativeDistinctTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeDistinctShift
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open ActualNativeCriticalValueShift NativeDistinctTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- Quantitative smallness is DERIVED from a true ModifiedWithin output in
a narrow band. No new bump or transition estimate is needed. -/
theorem small_of_modified {M : Type*} {g h : M→ℝ} {c η : ℝ}
    (hη : 0<η) (hm : ModifiedWithin g (c-η/2) (c+η/2) h) : ∀ x,|h x-g x|<η := by
  intro x
  by_cases hx : g x∈Ioo (c-η/2) (c+η/2)
  · have hh := hm.mapsTo hx
    exact abs_lt.mpr ⟨by linarith [hx.2,hh.1],by linarith [hx.1,hh.2]⟩
  · rw [hm.eqOn hx,sub_self,abs_zero]
    exact hη

/-- OUTPUT of the existing actual local shift, with arbitrary prescribed
open spatial support and a derived global quantitative bound. -/
structure ShiftResult (D₀ : OriginalMorseData U g f₀ f₁) (p : CappedCylinder (U:Set P))
    (O : Set (CappedCylinder (U:Set P))) (η ε : ℝ)
    (h : CappedCylinder (U:Set P)→ℝ) (Dh : OriginalMorseData U h f₀ f₁)
    (K : Set (CappedCylinder (U:Set P))) : Prop where
  compact : IsCompact K
  subset : K⊆O
  band : K⊆g ⁻¹' Ioo (g p-η/2) (g p+η/2)
  interior : ∀ x∈K,nativeModel.IsInteriorPoint x
  unique : ∀ x∈K,IsCriticalPointAt nativeModel g x→x=p
  outside : EqOn h g Kᶜ
  shape : ∀ x,LocalShiftShape (I:=nativeModel) g h ε x
  preserved : Preservation g h
  value : h p=g p+ε
  others : ∀ x,IsCriticalPointAt nativeModel g x→x≠p→h x=g x
  small : ∀ x,|h x-g x|<η
  neighborhood : Dh.neighborhood=D₀.neighborhood
  bottom : Dh.bottom_neighborhood=D₀.bottom_neighborhood\K
  top : Dh.top_neighborhood=D₀.top_neighborhood\K

/-- Reuse the true native-interior local-bump supplier and original-record
builder. This outer wrapper only prescribes the open region and narrow band;
the existing bump/transition argument is not reproved. -/
theorem eventually_supported_shift (D₀ : OriginalMorseData U g f₀ f₁)
    (p : CappedCylinder (U:Set P)) (hc : IsCriticalPointAt nativeModel g p)
    (O : Set (CappedCylinder (U:Set P))) (hO : IsOpen O) (hpO : p∈O)
    (η : ℝ) (hη : 0<η) :
    ∀ᶠ ε in 𝓝 (0:ℝ),∃ (h : CappedCylinder (U:Set P)→ℝ)
      (Dh : OriginalMorseData U h f₀ f₁) (K : Set (CappedCylinder (U:Set P))),
      ShiftResult D₀ p O η ε h Dh K := by
  let C := DifferentialGeometry.Manifold.interiorChart nativeModel ∞ p
  have hpC : p∈C.source :=
    (DifferentialGeometry.Manifold.mem_interiorChart_source_iff nativeModel ∞ p).mpr
      (ActualRelativeIndexOrdering.original_critical_interior D₀ p hc).2
  let V₀ := (O∩C.source)∩g ⁻¹' Ioo (g p-η/2) (g p+η/2)
  have hV₀ : IsOpen V₀ := (hO.inter C.open_source).inter
    (isOpen_Ioo.preimage D₀.smooth.continuous)
  have hpV₀ : p∈V₀ := ⟨⟨hpO,hpC⟩,by constructor <;> linarith⟩
  obtain ⟨V,hV,hpV,hVV,hunique⟩ := exists_isolating_neighborhood D₀.finite V₀ hV₀ hpV₀
  have hev := eventually_exists_local_bump_shift D₀.smooth C V hV hpV
    (fun x hx=>(hVV hx).1.2) (fun x hx=>(hVV hx).2) hunique
  filter_upwards [hev] with ε he
  obtain ⟨h,K,hK,hKV,heq,hs,hm,hshape,hp,hothers⟩ := he
  have hKi : ∀ x∈K,nativeModel.IsInteriorPoint x := by
    intro x hx
    exact DifferentialGeometry.Manifold.isInteriorPoint_of_mem_interiorChart_source
      nativeModel ∞ (by simp) ((hVV (hKV hx)).1.2)
  let Dh := originalMorseDataOfLocalShift D₀ hK hKi heq hs hshape
  have hend : range (bottom (U:Set P))∪range (top (U:Set P)) ⊆ Kᶜ := by
    intro x hx
    exact interior_support_avoids_ends hKi x hx
  refine ⟨h,Dh,K,hK,fun x hx=>(hVV (hKV hx)).1.1,
    fun x hx=>(hVV (hKV hx)).2,hKi,fun x hx=>hunique x (hKV hx),heq,hshape,?_,
    hp,hothers,small_of_modified hη hm,rfl,rfl,rfl⟩
  exact ⟨fun x=>(hshape x).critical_iff D₀.smooth,
    fun x hx=>(hshape x).index_eq hx,Kᶜ,hK.isClosed.isOpen_compl,hend,heq⟩

/-- The finite-forbidden-value argument from the named reference
DistinctValues API, independent of its boundaryless Morse-shift theorem. -/
theorem eventually_avoid_finite {F : Set ℝ} (hF : F.Finite) :
    ∀ᶠ ε in 𝓝[≠] (0:ℝ),ε∉F := by
  rw [eventually_nhdsWithin_iff]
  have hopen : IsOpen (F\{0})ᶜ := hF.sdiff.isClosed.isOpen_compl
  have hzero : (0:ℝ)∈(F\{0})ᶜ := fun h=>h.2 rfl
  filter_upwards [hopen.mem_nhds hzero] with ε hε hne hmem
  exact hε ⟨hmem,hne⟩

end Poincare4D.NativeDistinctShift
