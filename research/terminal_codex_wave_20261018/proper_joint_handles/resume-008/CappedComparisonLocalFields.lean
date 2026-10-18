import NativeEndFamilyFields

noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace Function Manifold
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeComparisonTransport
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism BoundaryCompatibleSeed RegularSlabFields
open NativeCriticalAttachment ProperMorseHandleCharts

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)
private local instance chartedCap : ChartedSpace Euclidean4 U :=
  TopologicalSpace.Opens.instChartedSpace (s:=U)
abbrev nativeModel := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)

/-- The thin strip forces each ORIGINAL end value into its original regular
band. This is an arithmetic consequence of the actual comparison formula. -/
theorem original_band_of_shifted_strip (v c a ε τ s : ℝ)
    (hε : 0≤ε) (hwidth : ε+2*τ≤a) (hs : s∈Icc 0 1)
    (hv : |v-c+ε*(1-2*s)|≤2*τ) : v∈Icc (c-a) (c+a) := by
  have hprod : -ε≤ε*(1-2*s) ∧ ε*(1-2*s)≤ε := by
    constructor <;> nlinarith [hs.1,hs.2]
  obtain ⟨hl,hu⟩ := abs_le.mp hv
  constructor <;> linarith [hprod.1,hprod.2]

omit [T2Space P] in
/-- Actual full-W local family fields on the entire exact comparison strip.
The collar branches are derived from the original end fields. The interior
branch uses native interior coordinates and has a proved zero time component. -/
theorem exists_comparison_local_fields
    (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hf₀ : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f₀)
    (hf₁ : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f₁)
    {k : ℕ} {hk : k≤5} {c a : ℝ} {D : MorseChart 5 k hk c fiveModel g}
    {S : Set (CappedCylinder (U:Set P))} (T : InteriorRounding U g f₀ f₁ D S a)
    (hreg : ∀x,g x∈Icc (c-a) (c+a) → x=D.p ∨ ¬IsCriticalPointAt nativeModel g x)
    (hr₀ : ∀x,f₀ x∈Icc (c-a) (c+a) → ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₀ x)
    (hr₁ : ∀x,f₁ x∈Icc (c-a) (c+a) → ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₁ x)
    (z : CappedCylinder (U:Set P)×ℝ)
    (hz : |comparisonFamily (roundingChart D) T.q z.2 z.1|≤2*T.q.τ ∧ z.2∈Icc 0 1) :
    ∃O : Set (CappedCylinder (U:Set P)×ℝ),z∈O ∧ IsOpen O ∧
      ∃Z : (y:CappedCylinder (U:Set P)×ℝ)→TangentSpace (nativeModel.prod 𝓘(ℝ,ℝ)) y,
        ContMDiffOn (nativeModel.prod 𝓘(ℝ,ℝ)) (nativeModel.prod 𝓘(ℝ,ℝ)).tangent ∞
          (fun y=>(⟨y,Z y⟩ : TangentBundle (nativeModel.prod 𝓘(ℝ,ℝ)) _)) O ∧
        (∀y∈O,(Z y).2=0) ∧
        (∀y∈O,(mfderiv nativeModel 𝓘(ℝ,ℝ) (comparisonFamily (roundingChart D) T.q y.2)
          y.1 (Z y).1 : ℝ)=-1) ∧
        ∀y∈O,y.1∈range (bottom (U:Set P)) ∪ range (top (U:Set P)) →
          (mfderiv nativeModel 𝓘(ℝ,ℝ) (height U) y.1 (Z y).1 : ℝ)=0 := by
  let F : CappedCylinder (U:Set P)×ℝ→ℝ :=
    fun y=>comparisonFamily (roundingChart D) T.q y.2 y.1
  obtain ⟨NB,NT,hNB,hNT,hBN,hTN,_hTU,hB,hTop,_hBr,_hTr,hBF,hTF⟩ := T.product_germs
  have hshiftB : ∀s,EqOn (fun x=>F (x,s)) (fun x=>g x+(-c+T.q.ε*(1-2*s))) NB := by
    intro s x hx
    change comparisonFamily _ _ s x=_
    rw [hBF s hx]
    dsimp only
    rw [hB hx]
    ring
  have hshiftT : ∀s,EqOn (fun x=>F (x,s)) (fun x=>g x+(-c+T.q.ε*(1-2*s))) NT := by
    intro s x hx
    change comparisonFamily _ _ s x=_
    rw [hTF s hx]
    dsimp only
    rw [hTop hx]
    ring
  by_cases hb : z.1∈range (bottom (U:Set P))
  · obtain ⟨p,hp⟩ := hb
    have hpstrip : |f₀ p-c+T.q.ε*(1-2*z.2)|≤2*T.q.τ := by
      rw [←T.bottom_value z.2 p,hp]
      exact hz.1
    have hpreg : ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₀ z.1.val.1 := by
      rw [←hp]
      exact hr₀ p (original_band_of_shifted_strip _ _ _ _ _ _
        T.q.ε_pos.le T.q.width hz.2 hpstrip)
    obtain ⟨O,hzO,hO,hON,V,hV,hVr,hVh⟩ :=
      exists_bottom_local_field U g f₀ hf₀ NB hNB hB z.1 (hBN ⟨p,hp⟩) hpreg
    obtain ⟨Z,hZ,hZt,hZr,hZh⟩ := lift_local_shift_field nativeModel F g (height U) hg NB hNB
      (fun s=>-c+T.q.ε*(1-2*s)) hshiftB O hO hON V hV hVr hVh
    exact ⟨O ×ˢ univ,⟨hzO,mem_univ _⟩,hO.prod isOpen_univ,
      Z,hZ,hZt,hZr,fun y hy _=>hZh y hy⟩
  by_cases ht : z.1∈range (top (U:Set P))
  · obtain ⟨p,hp⟩ := ht
    have hpstrip : |f₁ p-c+T.q.ε*(1-2*z.2)|≤2*T.q.τ := by
      rw [←T.top_value z.2 p,hp]
      exact hz.1
    have hxU : z.1.val.1∈U := by rw [←hp]; exact p.property
    have hpreg : ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₁ ⟨z.1.val.1,hxU⟩ := by
      have he : (⟨z.1.val.1,hxU⟩:U)=p := Subtype.ext (congrArg (fun y=>y.val.1) hp).symm
      rw [he]
      exact hr₁ p (original_band_of_shifted_strip _ _ _ _ _ _
        T.q.ε_pos.le T.q.width hz.2 hpstrip)
    obtain ⟨O,hzO,hO,hON,V,hV,hVr,hVh⟩ :=
      exists_top_local_field U g f₁ hf₁ NT hNT hTop z.1 (hTN ⟨p,hp⟩) hxU hpreg
    obtain ⟨Z,hZ,hZt,hZr,hZh⟩ := lift_local_shift_field nativeModel F g (height U) hg NT hNT
      (fun s=>-c+T.q.ε*(1-2*s)) hshiftT O hO hON V hV hVr hVh
    exact ⟨O ×ˢ univ,⟨hzO,mem_univ _⟩,hO.prod isOpen_univ,
      Z,hZ,hZt,hZr,fun y hy _=>hZh y hy⟩
  have hbdy : nativeModel.boundary (CappedCylinder (U:Set P))=
      range (bottom (U:Set P)) ∪ range (top (U:Set P)) := CappedBoundary.boundary_eq_ends U
  have hxint : nativeModel.IsInteriorPoint z.1 :=
    (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint z.1).mpr (by
      intro hx
      have he : z.1∈range (bottom (U:Set P)) ∪ range (top (U:Set P)) := hbdy ▸ hx
      exact he.elim hb ht)
  obtain ⟨O,hzO,hO,hOint,Z,hZ,hZt,hZr⟩ := exists_interior_family_field nativeModel F
    T.native_family_smooth z.1 z.2 hxint (T.native_family_regular hreg z.2 hz.2 z.1 hz.1)
  refine ⟨O,hzO,hO,Z,hZ,hZt,hZr,?_⟩
  intro y hy hyb
  exact False.elim (Set.disjoint_left.mp nativeModel.disjoint_interior_boundary
    (hOint hy).1 (hbdy.symm ▸ hyb))
end Poincare4D.NativeComparisonTransport
