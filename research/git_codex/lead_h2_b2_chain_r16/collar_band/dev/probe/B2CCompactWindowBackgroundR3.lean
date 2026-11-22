import ActualChartBackground
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeRelativeCriticalSwap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open DifferentialGeometry.Topology.Morse.CellAttachment
open ActualGlobalSpatialFamilyField ActualUnconditionalSpatialFamilyField

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ}

/-- The compact regular-complement constructor needs no global Morse
condition at the two physical ends when the working compact set misses them. -/
theorem b2c_native_regular_background_of_clear_window
    [SigmaCompactSpace (CappedCylinder (U : Set P))]
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (K : Set (CappedCylinder (U : Set P))) (hK : IsCompact K)
    (hreg : ∀ x ∈ K, ¬ IsCriticalPointAt nativeModel g x)
    (hint : ∀ x ∈ K, nativeModel.IsInteriorPoint x) :
    Nonempty (NativeRegularBackground U g K) := by
  let W := CappedCylinder (U:Set P)
  let H : W×ℝ → ℝ := fun z => g z.1
  let J : Set (W×ℝ) := K ×ˢ ({0} : Set ℝ)
  have hH : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ H :=
    hg.comp contMDiff_fst
  have hJ : IsCompact J := hK.prod isCompact_singleton
  have hlocal : ∀ z ∈ J, LocalSpatialFieldAt U H z := by
    apply local_spatial_fields_of_boundary_inputs U H hH J
    · exact fun z hz => hreg z.1 hz.1
    · intro s x hx
      have hi := hint _ hx.1
      have hn := (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint _).mp hi
      change bottom (U : Set P) x ∉ nativeModel.boundary W at hn
      rw [CappedBoundary.boundary_eq_ends (E := Euclidean4) U] at hn
      exact (hn (Or.inl (mem_range_self x))).elim
    · intro s x hx
      have hi := hint _ hx.1
      have hn := (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint _).mp hi
      change top (U : Set P) x ∉ nativeModel.boundary W at hn
      rw [CappedBoundary.boundary_eq_ends (E := Euclidean4) U] at hn
      exact (hn (Or.inr (mem_range_self x))).elim
    · exact bottom_local_spatial_field U H hH
    · exact top_local_spatial_field U H hH
  obtain ⟨F⟩ := spatial_family_field_of_local_inputs U H J hJ hlocal
  let V : (x:W) → TangentSpace nativeModel x := fun x => F.V (x,0)
  have hV : ContMDiff nativeModel nativeModel.tangent ∞
      (fun x => (⟨x,V x⟩ : TangentBundle nativeModel W)) :=
    F.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hsupp : Function.support V ⊆ Prod.fst '' tsupport F.V := by
    intro x hx
    exact ⟨(x,0),subset_tsupport F.V hx,rfl⟩
  have hcompact : IsCompact (tsupport V) :=
    (F.compact_support.image continuous_fst).of_isClosed_subset (isClosed_tsupport V)
      (closure_minimal hsupp (F.compact_support.image continuous_fst).isClosed)
  exact ⟨{ V := V
           smooth := hV
           compact := hcompact
           rate := fun x hx => F.rate (x,0) ⟨hx,mem_singleton 0⟩
           bounds := fun x => F.rate_bounds (x,0)
           tangent_ends := fun x hx => F.tangent_ends (x,0) hx }⟩

omit [T2Space P] in
/-- A true original critical point has the precise normal chart required
by gradient-strip constructions, entirely inside a prescribed ORIGINAL
open neighborhood, while the whole native W retains its physical boundary. -/
private theorem b2c_native_chart_at_interior_point
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (p : CappedCylinder (U : Set P)) (hpint : nativeModel.IsInteriorPoint p)
    (hnd : IsNondegenerateCriticalPointAt nativeModel g p)
    (O : Set (CappedCylinder (U:Set P))) (hO : IsOpen O) (hpO : p∈O)
    (R₀ : ℝ) (hR₀ : 0<R₀) :
    ∃d : MorseNormalChart fiveModel g p,
      d.R≤R₀ ∧ 8*d.r₀<d.R ∧
      d.χ '' Metric.ball 0 d.R' ⊆ O ∧
      ∀x∈d.χ '' Metric.ball 0 d.R', nativeModel.IsInteriorPoint x := by
  let W := CappedCylinder (U:Set P)
  let : IsManifold fiveModel ∞ W := by
    change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ W
    infer_instance
  let e : W ≃ₘ^∞⟮nativeModel,fiveModel⟯ W :=
    ContinuousLinearEquiv.toTransContinuousLinearEquiv nativeModel W fiveCoordinates
  have hInt (x:W) : nativeModel.IsInteriorPoint x ↔ fiveModel.IsInteriorPoint x :=
    (e.isLocalDiffeomorph x).isInteriorPoint_iff (by simp)
  have hg5 : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g :=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
      (I:=nativeModel) fiveCoordinates).mpr hg
  have hnd5 : IsNondegenerateCriticalPointAt fiveModel g p :=
    (DifferentialGeometry.Morse.isNondegenerateCriticalPointAt_transContinuousLinearEquiv_iff nativeModel
      fiveCoordinates hg hpint).mpr hnd
  obtain ⟨D,hDp,h0,hpt,hDO,hDI,hnorm⟩ := exists_morse_chart_in fiveModel hg5 p
    ((hInt p).mp hpint) (morseIndex fiveModel g p) (morseIndex_le p) hnd5 rfl O hO hpO
  obtain ⟨d,hdχ,hdk,hdR,hdr⟩ := exists_normal_chart_of_handle_chart D hDp rfl R₀ hR₀
  refine ⟨d,hdR,hdr,?_,?_⟩
  · rintro x ⟨y,hy,rfl⟩
    apply hDO
    rw [←hdχ]
    exact d.χ.map_source (d.hball hy)
  · intro x hx
    apply (hInt x).mpr
    apply hDI
    obtain ⟨y,hy,rfl⟩ := hx
    rw [←hdχ]
    exact d.χ.map_source (d.hball hy)

theorem b2c_native_chart_background_in_room
    [SigmaCompactSpace (CappedCylinder (U : Set P))]
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) {a b : ℝ}
    (hband : IsCompact (g ⁻¹' Icc a b))
    (hFin : {x | g x ∈ Icc a b ∧ IsCriticalPointAt nativeModel g x}.Finite)
    (ha : ∀ x, g x = a → ¬ IsCriticalPointAt nativeModel g x)
    (hb : ∀ x, g x = b → ¬ IsCriticalPointAt nativeModel g x)
    (hnd : ∀ x, g x ∈ Icc a b → IsCriticalPointAt nativeModel g x →
      IsNondegenerateCriticalPointAt nativeModel g x)
    (hint : ∀ x, g x ∈ Icc a b → nativeModel.IsInteriorPoint x)
    (room : Set (CappedCylinder (U : Set P))) (hRoomOpen : IsOpen room)
    (hRoom : ∀ x, g x ∈ Icc a b → IsCriticalPointAt nativeModel g x → x ∈ room) :
    ∃ B : NativeChartBackground U g a b,
      ∀ p hp, (B.chart p hp).χ '' Metric.ball 0 (B.chart p hp).R' ⊆ room := by
  let W := CappedCylinder (U : Set P)
  let A : Set W := {x | g x∈Icc a b ∧ IsCriticalPointAt nativeModel g x}
  have hA : A.Finite := hFin
  let crit := hA.toFinset
  have hcrit (x:W) : x∈crit ↔ g x∈Ioo a b ∧ IsCriticalPointAt nativeModel g x := by
    rw [Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨hx,hc⟩
      exact ⟨⟨lt_of_le_of_ne hx.1 (fun h=>ha x h.symm hc),
        lt_of_le_of_ne hx.2 (fun h=>hb x h hc)⟩,hc⟩
    · rintro ⟨hx,hc⟩
      exact ⟨⟨hx.1.le,hx.2.le⟩,hc⟩
  obtain ⟨O,hO,hdisj⟩ := hA.t2_separation
  have hex (p:W) (hp:p∈crit) : ∃d : MorseNormalChart fiveModel g p,
      8*d.r₀<d.R ∧ d.χ '' Metric.ball 0 d.R' ⊆ (O p ∩ g ⁻¹' Ioo a b) ∩ room ∧
      ∀x∈d.χ '' Metric.ball 0 d.R', nativeModel.IsInteriorPoint x := by
    have hpA : p∈A := (Set.Finite.mem_toFinset hA).mp hp
    obtain ⟨d,_,hdr,hdsub,hdint⟩ := b2c_native_chart_at_interior_point hg p
      (hint p hpA.1) (hnd p hpA.1 hpA.2) ((O p ∩ g ⁻¹' Ioo a b) ∩ room)
      (((hO p).2.inter (isOpen_Ioo.preimage hg.continuous)).inter hRoomOpen)
      ⟨⟨(hO p).1,((hcrit p).mp hp).1⟩,hRoom p hpA.1 hpA.2⟩ 1 zero_lt_one
    exact ⟨d,hdr,hdsub,hdint⟩
  choose chart hchart using hex
  have hclosed : IsCompact (g ⁻¹' Icc a b \ normalSmallBalls chart) := by
    apply hband.diff
    apply isOpen_iUnion
    intro q
    apply (chart q.1 q.2).isOpen_image_of_lt
    linarith [(chart q.1 q.2).hr₀R,(chart q.1 q.2).hRR', (chart q.1 q.2).hr₀]
  have hreg : ∀x∈g ⁻¹' Icc a b \ normalSmallBalls chart,
      ¬IsCriticalPointAt nativeModel g x := by
    rintro x ⟨hx,hnot⟩ hc
    have hxA : x∈A := ⟨hx,hc⟩
    have hxc : x∈crit := (Set.Finite.mem_toFinset hA).mpr hxA
    apply hnot
    exact mem_iUnion.mpr ⟨⟨x,hxc⟩,(chart x hxc).p_mem_image_lt (chart x hxc).hr₀⟩
  obtain ⟨F⟩ := b2c_native_regular_background_of_clear_window hg _ hclosed hreg
    (fun x hx => hint x hx.1)
  refine ⟨{ crit := crit
            critical := hcrit
            chart := chart
            radius := fun p hp=>(hchart p hp).1
            disjoint := ?_
            inStrip := fun p hp => (hchart p hp).2.1.trans (inter_subset_left.trans inter_subset_right)
            interior := fun p hp=>(hchart p hp).2.2
            regularComplement_compact := hclosed
            background := F },fun p hp => (hchart p hp).2.1.trans inter_subset_right⟩
  intro p hp q hq hpq
  exact (hdisj ((Set.Finite.mem_toFinset hA).mp hp)
    ((Set.Finite.mem_toFinset hA).mp hq) hpq).mono
    ((hchart p hp).2.1.trans (inter_subset_left.trans inter_subset_left))
    ((hchart q hq).2.1.trans (inter_subset_left.trans inter_subset_left))

theorem b2c_native_chart_background_of_compact_window
    [SigmaCompactSpace (CappedCylinder (U : Set P))]
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) {a b : ℝ}
    (hband : IsCompact (g ⁻¹' Icc a b))
    (hFin : {x | g x ∈ Icc a b ∧ IsCriticalPointAt nativeModel g x}.Finite)
    (ha : ∀ x, g x = a → ¬ IsCriticalPointAt nativeModel g x)
    (hb : ∀ x, g x = b → ¬ IsCriticalPointAt nativeModel g x)
    (hnd : ∀ x, g x ∈ Icc a b → IsCriticalPointAt nativeModel g x →
      IsNondegenerateCriticalPointAt nativeModel g x)
    (hint : ∀ x, g x ∈ Icc a b → nativeModel.IsInteriorPoint x) :
    Nonempty (NativeChartBackground U g a b) := by
  obtain ⟨B,_⟩ := b2c_native_chart_background_in_room hg hband hFin ha hb hnd hint
    univ isOpen_univ (fun _ _ _ => mem_univ _)
  exact ⟨B⟩

end Poincare4D.NativeRelativeCriticalSwap
