import CappedHorizontalFlow

/-! Complete thin-collar transport for the ORIGINAL capped function. Compactness
of its actual band is used to rule out missed points outside the end-flow support. -/
noncomputable section
set_option autoImplicit false
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ProperMorseSlabTransport
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse ProperCobordism
variable {P : Type*} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped

omit [ChartedSpace Euclidean4 P] [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] [T2Space P] in
private def bottomRay (U : Opens P) (p : P) (t : unitInterval) : CappedCylinder (U:Set P) :=
  ⟨(p,⟨(t:ℝ)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩),
    Or.inl (by change (t:ℝ)/2<1;linarith [t.property.2])⟩

omit [ChartedSpace Euclidean4 P] [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] [T2Space P] in
private theorem uniform_bottom_neighborhood (U : Opens P) {C : Set P} (hC : IsCompact C)
    {N : Set (CappedCylinder (U:Set P))} (hN : IsOpen N)
    (hbottom : range (bottom (U:Set P))⊆N) :
    ∃d:ℝ,0<d ∧ d≤1/4 ∧ ∀z:CappedCylinder (U:Set P),
      z.val.1∈C→(z.val.2:ℝ)≤d→z∈N := by
  have hev : ∀ᶠt:unitInterval in 𝓝 0,∀p∈C,bottomRay U p t∈N := by
    apply hC.eventually_forall_of_forall_eventually
    intro p _
    have hh : Continuous (fun q:unitInterval×P=>bottomRay U q.2 q.1) := by unfold bottomRay;fun_prop
    have hz : bottomRay U p 0=bottom (U:Set P) p := by
      apply Subtype.ext;simp [bottomRay,bottom]
    exact (hN.preimage hh).mem_nhds (by
      change bottomRay U p 0∈N
      rw [hz]
      exact hbottom ⟨p,rfl⟩)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hev
  let d := min (r/4) (1/4)
  have hd : 0<d := lt_min (by linarith) (by norm_num)
  refine ⟨d,hd,min_le_right _ _,?_⟩
  intro z hz ht
  let t:unitInterval := ⟨2*(z.val.2:ℝ),by
    constructor
    · exact mul_nonneg (by norm_num) z.val.2.property.1
    · have hh : d≤1/4 := min_le_right _ _
      linarith⟩
  have htr : t∈Metric.ball (0:unitInterval) r := by
    rw [Metric.mem_ball]
    change dist (2*(z.val.2:ℝ)) 0<r
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (by norm_num) z.val.2.property.1)]
    have hh : d≤r/4 := min_le_left _ _
    linarith
  have hh := hball htr z.val.1 hz
  have he : bottomRay U z.val.1 t=z := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    apply Subtype.ext
    change 2*(z.val.2:ℝ)/2=(z.val.2:ℝ)
    ring
  exact he ▸ hh

/-- The actual original-g sublevels are transported on the ENTIRE thin bottom
collar, not only on selected trajectories or on the flow support. The ambient
diffeomorphism fixes the complete top and preserves height everywhere.

The end band is required to be critical-free; this is the regular part of a
slab-crossing argument, not the theorem crossing its critical half-handles. -/
theorem exists_original_bottom_collar_transport [SigmaCompactSpace P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ)
    (hproper : IsProperMap g) (f : P→ℝ)
    (hf : ContMDiff 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) ∞ f)
    (N : Set (CappedCylinder (U:Set P))) (hN : IsOpen N)
    (hBN : range (bottom (U:Set P))⊆N)
    (hform : EqOn g (fun z=>f z.val.1+(z.val.2:ℝ)) N)
    (a b e : ℝ) (hab : a≤b) (he : 0<e)
    (hcompact : IsCompact (f ⁻¹' Icc (a-e) b))
    (hregular : ∀x∈f ⁻¹' Icc (a-e) b,¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f x) :
    ∃d:ℝ,0<d ∧ d≤1/4 ∧
    ∃Φ:Diffeomorph ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (CappedCylinder (U:Set P)) (CappedCylinder (U:Set P)) ∞,
      (∀z,(Φ z).val.2=z.val.2) ∧
      (∀p:U,Φ (top (U:Set P) p)=top (U:Set P) p) ∧
      (∀z,1/2≤(z.val.2:ℝ)→Φ z=z) ∧
      Φ '' {z | (z.val.2:ℝ)≤d ∧ g z≤a}=
        {z | (z.val.2:ℝ)≤d ∧ g z≤b} := by
  let d₀ := min (e/2) (1/4)
  have hd₀ : 0<d₀ := lt_min (half_pos he) (by norm_num)
  have hd₀1 : d₀≤1/2 := (min_le_right _ _).trans (by norm_num)
  have hd₀e : d₀≤e := (min_le_left _ _).trans (by linarith)
  obtain ⟨K,hK,hstrip,Ψ,hzero,hadd,hheight,htop,hfix,htransport⟩ :=
    exists_capped_horizontal_transport U f hf a b e hab hcompact hregular d₀ hd₀ hd₀1 hd₀e
  let L := (fun z:CappedCylinder (U:Set P)=>z.val.1) '' (g ⁻¹' Icc a b)
  have hL : IsCompact L := (hproper.isCompact_preimage isCompact_Icc).image (by fun_prop)
  obtain ⟨d₁,hd₁,hd₁1,hnear⟩ := uniform_bottom_neighborhood U (hK.union hL) hN hBN
  let d := min d₀ d₁
  have hd : 0<d := lt_min hd₀ hd₁
  have hdd₀ : d≤d₀ := min_le_left _ _
  have hdd₁ : d≤d₁ := min_le_right _ _
  let Φ := Ψ (a-b)
  have hKinv (z:CappedCylinder (U:Set P)) : (Φ z).val.1∈K ↔ z.val.1∈K := by
    constructor
    · intro hy
      by_contra hx
      have hh := hfix (a-b) z (Or.inl hx)
      exact hx (hh ▸ hy)
    · intro hx
      by_contra hy
      have hh := hfix (a-b) (Φ z) (Or.inl hy)
      have heq : z=Φ z := Φ.injective hh.symm
      exact hy (heq ▸ hx)
  have hproduct (z:CappedCylinder (U:Set P)) (hz:z.val.1∈K∪L) (ht:(z.val.2:ℝ)≤d) :
      g z=f z.val.1+(z.val.2:ℝ) := hform (hnear z hz (ht.trans hdd₁))
  have hbandK (z:CappedCylinder (U:Set P)) (ht:(z.val.2:ℝ)≤d)
      (hz:g z∈Icc a b) : z.val.1∈K := by
    have hp := hproduct z (Or.inr ⟨z,hz,rfl⟩) ht
    apply hstrip
    change a-e≤f z.val.1 ∧ f z.val.1≤b
    constructor
    · linarith [hz.1,ht,hdd₀,hd₀e]
    · linarith [hz.2,z.val.2.property.1]
  have htf (t:unitInterval) (ht:(t:ℝ)≤d) := htransport t (ht.trans hdd₀)
  refine ⟨d,hd,hdd₁.trans hd₁1,Φ,hheight (a-b),htop (a-b),?_,?_⟩
  · intro z hz
    apply hfix (a-b) z
    right
    have hh : d₀≤1/4 := min_le_right _ _
    linarith
  ·
    ext z
    constructor
    · rintro ⟨x,⟨hxt,hxa⟩,rfl⟩
      refine ⟨?_,?_⟩
      · change ((Ψ (a-b) x).val.2:ℝ)≤d
        rw [hheight];exact hxt
      · by_cases hx:x.val.1∈K
        · have hy : (Φ x).val.1∈K := (hKinv x).mpr hx
          rw [hproduct (Φ x) (Or.inl hy) (by rw [hheight];exact hxt)]
          have hh : Φ x∈{z | z.val.2=x.val.2 ∧ f z.val.1+(x.val.2:ℝ)≤b} := by
            rw [←htf x.val.2 hxt]
            refine ⟨x,⟨rfl,?_⟩,rfl⟩
            rwa [←hproduct x (Or.inl hx) hxt]
          have hval := hh.2
          change f (Φ x).val.1+((Φ x).val.2:ℝ)≤b
          rw [hheight]
          exact hval
        · have hh := hfix (a-b) x (Or.inl hx)
          change g (Ψ (a-b) x)≤b
          rw [hh]
          exact hxa.trans hab
    · intro hz
      by_cases hzk:z.val.1∈K
      · have hp := hproduct z (Or.inl hzk) hz.1
        have hh : z∈{z' | z'.val.2=z.val.2 ∧ f z'.val.1+(z.val.2:ℝ)≤b} := ⟨rfl,by linarith [hz.2]⟩
        rw [←htf z.val.2 hz.1] at hh
        obtain ⟨x,⟨hxt,hxa⟩,hxz⟩ := hh
        have hxk : x.val.1∈K := (hKinv x).mp (by rw [show Φ x=z from hxz];exact hzk)
        refine ⟨x,⟨by rw [hxt];exact hz.1,?_⟩,hxz⟩
        rw [hproduct x (Or.inl hxk) (by rw [hxt];exact hz.1),hxt]
        exact hxa
      · have hza : g z≤a := by
          by_contra hh
          exact hzk (hbandK z hz.1 ⟨(not_le.mp hh).le,hz.2⟩)
        exact ⟨z,⟨hz.1,hza⟩,hfix (a-b) z (Or.inl hzk)⟩
end Poincare4D.ProperMorseSlabTransport
