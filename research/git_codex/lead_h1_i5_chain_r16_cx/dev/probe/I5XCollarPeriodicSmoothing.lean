import I5XCollarPeriodicSlice
import ReferenceSmoothLoopApproximation

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport IndexOnePartner

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Periodic smoothing can be followed by a smooth retraction to the
original scalar level, in its original band. -/
theorem smooth_periodic_neat_level_in_band {X B : Set (W U)}
    (N : NeatFrontier U X) (hB : IsOpen B)
    {γ : ℝ → I5CollarInterior U} (hγ : Continuous γ) (hp : Periodic γ 1)
    (hLev : ∀ t, N.ρ (γ t).val = N.c) (hBand : ∀ t, (γ t).val ∈ B)
    {A : Set (W U × W U)} (hA : IsOpen A) (hDiag : ∀ w, (w,w) ∈ A) :
    ∃ g : ℝ → W U, ContMDiff 𝓘(ℝ) nativeModel ∞ g ∧ Periodic g 1 ∧
      ∀ t, g t ∈ B ∩ interiorStratum U ∧ N.ρ (g t) = N.c ∧ ((γ t).val,g t) ∈ A := by
  let f : ℝ → W U := Subtype.val ∘ γ
  let K := range f
  have hK : IsCompact K := (hp.comp Subtype.val).compact_of_continuous one_ne_zero
    (continuous_subtype_val.comp hγ)
  have hKV : K ⊆ B ∩ interiorStratum U := by
    rintro _ ⟨t,rfl⟩
    refine ⟨hBand t,?_⟩
    rw [I3Middle.physical_interior_native]
    exact (γ t).property
  obtain ⟨O,ε,F,hO,hKO,hε,hF,hFZero,hFLev,hFIn⟩ :=
    DGP.compact_native_level_window N hK (by rintro _ ⟨t,rfl⟩; exact hLev t)
      (hB.inter DGP.interior_open) hKV
  let d (w : W U) := N.c - N.ρ w
  let T := O ∩ d ⁻¹' Ioo (-ε) ε
  have hds : ContMDiff nativeModel 𝓘(ℝ) ∞ d := contMDiff_const.sub N.smooth
  have hT : IsOpen T := hO.inter (isOpen_Ioo.preimage hds.continuous)
  have hKT (t : ℝ) : f t ∈ T := by
    refine ⟨hKO (mem_range_self t),?_⟩
    change N.c - N.ρ (γ t).val ∈ Ioo (-ε) ε
    rw [hLev t,sub_self]
    exact ⟨neg_lt_zero.mpr hε,hε⟩
  let V := (Subtype.val : I5CollarInterior U → W U) ⁻¹' T
  let L := range γ
  have hL : IsCompact L := hp.compact_of_continuous one_ne_zero hγ
  have hV : IsOpen V := hT.preimage continuous_subtype_val
  let rr (w : W U) := F (w,d w)
  have hrr : ContMDiffOn nativeModel nativeModel ∞ rr T :=
    hF.comp (contMDiff_id.prodMk hds).contMDiffOn (fun _ hw => hw)
  let j (z : I5CollarInterior U × I5CollarInterior U) := (z.1.val,rr z.2.val)
  have hj : ContinuousOn j (univ ×ˢ V) :=
    (continuous_subtype_val.comp continuous_fst).continuousOn.prodMk
      (hrr.continuousOn.comp (continuous_subtype_val.comp continuous_snd).continuousOn (fun _ hz => hz.2))
  let D := ((univ ×ˢ V) ∩ j ⁻¹' A) ∪ (Lᶜ ×ˢ univ)
  have hD : IsOpen D := (hj.isOpen_inter_preimage (isOpen_univ.prod hV) hA).union
    (hL.isClosed.isOpen_compl.prod isOpen_univ)
  have hdiag (w : I5CollarInterior U) : (w,w) ∈ D := by
    by_cases hw : w ∈ L
    · obtain ⟨t,rfl⟩ := hw
      refine Or.inl ⟨⟨mem_univ _,hKT t⟩,?_⟩
      change ((γ t).val,F ((γ t).val,N.c - N.ρ (γ t).val)) ∈ A
      have hfix := hFZero _ (hKT t).1
      change F ((γ t).val,0) = (γ t).val at hfix
      rw [hLev t,sub_self,hfix]
      exact hDiag _
    · exact Or.inr ⟨hw,mem_univ _⟩
  obtain ⟨γ',hγ',hp',_,hclose⟩ := exists_smooth_loop_approx (I := i5CollarInteriorModel)
    hγ hp (U := ∅) (P := ∅) isOpen_empty (fun _ => Iff.rfl) contMDiffOn_empty
    isClosed_empty (fun _ => Iff.rfl) subset_rfl hD hdiag
  let f' : ℝ → W U := Subtype.val ∘ γ'
  have hf' : ContMDiff 𝓘(ℝ) nativeModel ∞ f' := i5CollarInterior_val_smooth.comp hγ'
  let g (t : ℝ) := rr (f' t)
  have hf'T (t : ℝ) : f' t ∈ T ∧ ((γ t).val,g t) ∈ A := by
    rcases hclose t with h | h
    · exact ⟨h.1.2,h.2⟩
    · exact (h.1 (mem_range_self t)).elim
  refine ⟨g,?_,fun t => congrArg rr (congrArg Subtype.val (hp' t)),fun t => ?_⟩
  · intro t
    exact ((hrr _ (hf'T t).1).contMDiffAt (hT.mem_nhds (hf'T t).1)).comp t hf'.contMDiffAt
  · refine ⟨hFIn (hf'T t).1,?_,(hf'T t).2⟩
    rw [show N.ρ (g t) = N.ρ (f' t) + d (f' t) from hFLev _ (hf'T t).1.1 _ (hf'T t).1.2]
    simp [d]

/-- The controlled smoothing input is inhabited on the actual first
positive anchored frontier, for every open diagonal control. -/
theorem anchored_i5_controlled_periodic_read (R : OriginalRealization U)
    {A : Set (W U × W U)} (hA : IsOpen A) (hD : ∀ w, (w,w) ∈ A) :
    let S := H1F.anchoredOriginalRealization R
    let N := originalNeat S 4
    ∃ (b : ℕ) (_ : 4 ≤ b) (x : I5CollarInterior U) (g : ℝ → W U),
      x.val ∈ band S 0 b ∧ N.ρ x.val = N.c ∧
      ContMDiff 𝓘(ℝ) nativeModel ∞ g ∧ Periodic g 1 ∧
      ∀ t, g t ∈ band S 0 b ∩ interiorStratum U ∧ N.ρ (g t) = N.c ∧ (x.val,g t) ∈ A := by
  let S := H1F.anchoredOriginalRealization R
  let N := originalNeat S 4
  obtain ⟨b,x,ψ,i,r,hb,hx,hr,_,hψ0,hB,_,_,_⟩ := anchored_i5_interior_level_chart R
  have hxB : x.val ∈ band S 0 b := by
    rw [← hψ0]
    exact hB (Metric.mem_ball_self hr)
  rw [neat_frontier_eq N] at hx
  obtain ⟨g,hg,hp,hInside⟩ := smooth_periodic_neat_level_in_band N (isOpen_band S 0 b)
    (γ := fun _ => x) continuous_const (fun _ => rfl) (fun _ => hx)
    (fun _ => hxB) hA hD
  exact ⟨b,hb,x,g,hxB,hx,hg,hp,hInside⟩

end Poincare4D.H1.Handle.I5X
