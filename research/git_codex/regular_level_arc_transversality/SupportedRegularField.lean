import ActualRegularArcTube
import DifferentialGeometry.Topology.Manifold.RegularLevel.Coordinates
import DifferentialGeometry.Topology.VectorField.Transport
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Manifold Topology
open scoped Manifold ContDiff
namespace Poincare4D.RegularLevelArcTransversality
open DifferentialGeometry DifferentialGeometry.VectorField

variable {M:Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ M] [T2Space M]
local notation "I4" => 𝓘(ℝ,Euclidean4)
local notation "I1" => 𝓘(ℝ,ℝ)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Actual original-model local normalized field, produced from genuine
regularity by the inverse-function coordinate theorem. -/
theorem exists_local_normalized_field {f:M→ℝ}(hf:ContMDiff I4 I1 ∞ f)
    {x:M}(hr:mfderiv I4 I1 f x≠0) :
    ∃O:Set M,IsOpen O ∧ x∈O ∧ ∃V:(y:M)→TangentSpace I4 y,
      ContMDiffOn I4 (I4).tangent ∞ (fun y=>(⟨y,V y⟩:TangentBundle I4 M)) O ∧
      ∀y∈O,(mfderiv I4 I1 f y) (V y)=(1:ℝ) := by
  obtain ⟨C₀,hx₀,_hsub,hcoord₀⟩ :=
    DifferentialGeometry.Manifold.RegularLevel.exists_product_coordinates_of_contMDiffOn
      (I:=I4) (m:=3) (by simp) isOpen_univ hf.contMDiffOn (mem_univ x) hr
  let e : Diffeomorph ((I1).prod 𝓘(ℝ,E3)) 𝓘(ℝ,ℝ×E3) (ℝ×E3) (ℝ×E3) ∞ :=
    { toEquiv := Equiv.refl _
      contMDiff_toFun := contMDiff_fst.prodMk_space contMDiff_snd
      contMDiff_invFun := contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff }
  let C := C₀.trans e.toPartialDiffeomorph
  have hx : x∈C.source := ⟨hx₀,mem_univ _⟩
  have hcoord (y:M)(hy:y∈C.source) : (C y).1=f y := hcoord₀ y hy.1
  let J := 𝓘(ℝ,ℝ×E3)
  let p : (ℝ×E3)→L[ℝ]ℝ := ContinuousLinearMap.fst ℝ ℝ E3
  let B : (z:ℝ×E3)→TangentSpace J z := fun _=>(1,0)
  let V := _root_.VectorField.mpullback I4 J C B
  have hB : ContMDiff J J.tangent ∞
      (fun z=>(⟨z,B z⟩:TangentBundle J (ℝ×E3))) := by
    intro z
    apply Bundle.contMDiffAt_totalSpace.mpr
    refine ⟨contMDiffAt_id,?_⟩
    simpa [B,J] using (contMDiffAt_const (c:=((1:ℝ),(0:E3))))
  refine ⟨C.source,C.open_source,hx,V,
    contMDiffOn_mpullback_partialDiffeomorph C (by simp) hB.contMDiffOn,?_⟩
  intro y hy
  have heq : f ∘ C.symm =ᶠ[𝓝 (C y)] (fun z:ℝ×E3=>p z) := by
    filter_upwards [C.open_target.mem_nhds (C.map_source hy)] with z hz
    have hc := hcoord (C.symm z) (C.map_target hz)
    erw [C.right_inv hz] at hc
    exact hc.symm
  have hD := mfderiv_comp (C y) ((hf (C.symm (C y))).mdifferentiableAt (by simp))
    (C.symm.mdifferentiableAt (by simp) (C.map_source hy))
  have hp : mfderiv J I1 (f ∘ C.symm) (C y)=p := by
    rw [mfderiv_eq_fderiv,heq.fderiv_eq]
    exact p.fderiv
  erw [hp,C.left_inv hy] at hD
  have hv := DFunLike.congr_fun hD (B (C y))
  change (mfderiv I4 I1 f y) ((mfderiv I4 J C y).inverse (B (C y)))=1
  rw [inverse_mfderiv_partialDiffeomorph C (by simp) hy]
  exact hv.symm.trans (by rfl)

/-- Genuine compactly supported normalized field near ANY actual compact
regular set. Its full support is produced inside the prescribed open G. -/
theorem exists_supported_normalized_field [SigmaCompactSpace M]
    {f:M→ℝ}(hf:ContMDiff I4 I1 ∞ f){K G:Set M}(hK:IsCompact K)
    (hG:IsOpen G)(hKG:K⊆G)(hr:∀x∈K,mfderiv I4 I1 f x≠0) :
    ∃O:Set M,IsOpen O ∧ K⊆O ∧ ∃V:(y:M)→TangentSpace I4 y,
      ContMDiff I4 (I4).tangent ∞ (fun y=>(⟨y,V y⟩:TangentBundle I4 M)) ∧
      IsCompact (tsupport V) ∧ tsupport V⊆G ∧
      ∀y∈O,(mfderiv I4 I1 f y) (V y)=(1:ℝ) := by
  classical
  have hlocal := fun x:K=>exists_local_normalized_field hf (hr x x.2)
  choose U hU hxU V hV hdf using hlocal
  have hcover : K⊆(⋃x:K,U x)∩G := by
    intro x hx
    exact ⟨mem_iUnion.mpr ⟨⟨x,hx⟩,hxU ⟨x,hx⟩⟩,hKG hx⟩
  letI : LocallyCompactSpace M := _root_.Manifold.locallyCompact_of_finiteDimensional I4
  obtain ⟨W,hW,hKW,hclW,hWc⟩ := exists_open_between_and_isCompact_closure
    hK ((isOpen_iUnion hU).inter hG) hcover
  obtain ⟨O,hO,hKO,hclO,hOc⟩ := exists_open_between_and_isCompact_closure hK hW hKW
  have hcoverO : closure O⊆⋃x:K,U x := by
    intro y hy
    exact (hclW (subset_closure (hclO hy))).1
  obtain ⟨s,hs⟩ := hOc.elim_finite_subcover U hU hcoverO
  let A : Type := ↥s
  let D : A→Set M := fun i=>U i.1∩W
  have hD : ∀i,IsOpen (D i) := fun i=>(hU i.1).inter hW
  have hcoverD : closure O⊆⋃i:A,D i := by
    intro y hy
    obtain ⟨i,hi,hyi⟩ := mem_iUnion₂.mp (hs hy)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hyi,hclO hy⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I:=I4)
    isClosed_closure D hD hcoverD
  have hρzero : ∀i:A,∀y∉D i,ρ i y=0 := by
    intro i y hy
    exact image_eq_zero_of_notMem_tsupport (fun h=>hy (hρ i h))
  let Z : (y:M)→TangentSpace I4 y := fun y=>∑i:A,ρ i y • V i.1 y
  have hZ : ContMDiff I4 (I4).tangent ∞
      (fun y=>(⟨y,Z y⟩:TangentBundle I4 M)) := by
    apply ContMDiff.sum_section
    intro i _
    exact ContMDiffOn.smul_section_of_tsupport
      (ρ i).contMDiff.contMDiffOn (hD i) (hρ i)
      ((hV i.1).mono inter_subset_left)
  have hsupp : Function.support Z⊆W := by
    intro y hy
    by_contra hn
    apply hy
    change ∑i:A,ρ i y • V i.1 y=0
    apply Finset.sum_eq_zero
    intro i _
    rw [hρzero i y (fun hyD=>hn hyD.2),zero_smul]
  refine ⟨O,hO,hKO,Z,hZ,
    hWc.of_isClosed_subset (isClosed_tsupport Z) (closure_mono hsupp),
    (closure_mono hsupp).trans (fun _ hy=>(hclW hy).2),?_⟩
  intro y hy
  let L : TangentSpace I4 y→L[ℝ]ℝ := mfderiv I4 I1 f y
  have hterm : ∀i:A,L (ρ i y • V i.1 y)=ρ i y := by
    intro i
    by_cases hyD:y∈D i
    · have hv : L (V i.1 y)=1 := hdf i.1 y hyD.1
      rw [map_smul,hv]
      simp
    · rw [hρzero i y hyD,zero_smul,map_zero]
  have hsum : ∑i:A,ρ i y=1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (subset_closure hy)
  change L (∑i:A,ρ i y • V i.1 y)=1
  rw [map_sum]
  simp_rw [hterm]
  exact hsum

/-- The actual compact crossing set and support avoiding BOTH original
endpoints are internally produced from the original level and same curve. -/
theorem exists_arc_level_supported_field [SigmaCompactSpace M]
    {f:M→ℝ}(hf:ContMDiff I4 I1 ∞ f)(a:ℝ)
    (ha:∀x:M,f x=a → mfderiv I4 I1 f x≠0)
    (γ:ℝ→M)(hγ:Continuous γ){D:Set M}(hD:IsOpen D)
    (hγD:∀t∈Icc (0:ℝ) 1,γ t∈D)(h0:f (γ 0)≠a)(h1:f (γ 1)≠a) :
    ∃O:Set M,IsOpen O ∧ (∀t∈Icc (0:ℝ) 1,f (γ t)=a → γ t∈O) ∧
      ∃V:(y:M)→TangentSpace I4 y,
        ContMDiff I4 (I4).tangent ∞ (fun y=>(⟨y,V y⟩:TangentBundle I4 M)) ∧
        IsCompact (tsupport V) ∧ tsupport V⊆D ∧
        γ 0∉tsupport V ∧ γ 1∉tsupport V ∧
        ∀y∈O,(mfderiv I4 I1 f y) (V y)=(1:ℝ) := by
  let K : Set M := (γ '' Icc (0:ℝ) 1)∩f ⁻¹' {a}
  let G : Set M := D \ {γ 0,γ 1}
  have hK : IsCompact K := (isCompact_Icc.image hγ).inter_right
    (isClosed_singleton.preimage hf.continuous)
  have hpair : IsClosed ({γ 0,γ 1}:Set M) := by
    simpa only [singleton_union] using
      (isClosed_singleton (x:=γ 0)).union (isClosed_singleton (x:=γ 1))
  have hG : IsOpen G := hD.sdiff hpair
  have hKG : K⊆G := by
    rintro x ⟨⟨t,ht,rfl⟩,hfx⟩
    refine ⟨hγD t ht,?_⟩
    intro he
    rcases he with he|he
    · exact h0 ((congrArg f he.symm).trans hfx)
    · exact h1 ((congrArg f (mem_singleton_iff.mp he).symm).trans hfx)
  obtain ⟨O,hO,hKO,V,hV,hcomp,hsupp,hdf⟩ :=
    exists_supported_normalized_field hf hK hG hKG (fun x hx=>ha x hx.2)
  refine ⟨O,hO,fun t ht hft=>hKO ⟨⟨t,ht,rfl⟩,hft⟩,V,hV,hcomp,
    hsupp.trans sdiff_subset,?_,?_,hdf⟩
  · intro hx
    exact (hsupp hx).2 (by simp)
  · intro hx
    exact (hsupp hx).2 (by simp)

end Poincare4D.RegularLevelArcTransversality
