import H2KGerms
import H2KAxisSlice

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem tailDepth_zero_iff (O : AnchoredOutput seed) (n : ℕ) (x : W U) :
    (a3TailDepth O n).value x = 0 ↔ x ∈ frontier (O.ends.raw.tail n) := by
  let D := a3TailDepth O n
  constructor
  · intro h
    exact ⟨subset_closure ((D.tail_iff x).2 h.ge),fun hx => by
      have hpos := (D.interior_iff x).1 hx
      linarith⟩
  · intro h
    exact le_antisymm (le_of_not_gt (fun hx => h.2 ((D.interior_iff x).2 hx)))
      ((D.tail_iff x).1 ((O.ends.raw.closed n).frontier_subset h))


structure RidgeDepthData (O : AnchoredOutput seed) (i : ℕ) (j : Bool × CutRole) (C : Set (W U)) where
  cut : W U → ℝ
  smooth : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ cut
  read : EqOn cut ((a3TailDepth O (cutIndex O i j.2)).value ∘ endRead (squeezeScale O i) j.1)
    (C ∩ endReadBand (squeezeScale O i) j.1)
  zero_iff : ∀ x ∈ C, (cut x,ridgeDepth O i j.1 x) = (0,0) ↔ x ∈ ridgeAt O i j
  local_axis : ∀ v : ℝ × ℝ, LocalAxisFields cut (ridgeDepth O i j.1) v (ridgeAt O i j)

private theorem bottom_depthData (O : AnchoredOutput seed) (i : ℕ) (k : CutRole)
    {C : Set (W U)} : Nonempty (RidgeDepthData O i (false,k) C) := by
  let n := cutIndex O i k
  let b := squeezeScale O i
  have hb : 0 < b := squeezeScale_pos O i
  have hb' : b ≤ 1/4 := (squeezeScale_le O i).trans (by norm_num)
  let g := ridgeDepth O i false
  let d := a3TailDepth O n
  let j := bottomSlice U hb hb'
  obtain ⟨f,hfs,hread⟩ := smooth_bottom_read seed hb hb' d.smooth
  have jLev (q : P) : level U (j q) = b/2 := bottomSlice_level hb hb' q
  have hband (q : P) : j q ∈ bottomReadBand (U := U) b := by
    change level U (j q) ∈ Icc (b/2) (3*b/4)
    rw [jLev]
    exact ⟨le_rfl,by linarith⟩
  have hsread (q : P) : f (j q) = d.value (bottom (U : Set P) q) :=
    (hread (hband q)).trans (congrArg d.value (bottomSlice_read hb hb' q))
  have hlocal (v : ℝ × ℝ) : LocalAxisFields f g v (bottomRidge O i n) := by
    rintro _ ⟨p,hp,rfl⟩
    have he : f ∘ j = d.value ∘ bottom (U : Set P) := funext hsread
    have hpR : ¬ Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4) (f ∘ j) p := by
      rw [he]
      exact d.bottom_regular p ((tailDepth_zero_iff O n _).2 hp)
    exact axis_from_slice v hfs j (bottomSlice_smooth hb hb')
      ⟨by positivity,by linarith⟩ jLev p hpR _ rfl
  refine ⟨⟨f,hfs,fun x hx => hread hx.2,?_,fun v => hlocal v⟩⟩
  intro x _
  constructor
  · intro hx
    have hxg : level U x = b/2 := sub_eq_zero.mp (congrArg Prod.snd hx)
    let p := x.val.1
    have he : j p = x := Subtype.ext (Prod.ext rfl (Subtype.ext ((jLev p).trans hxg.symm)))
    have hf0 : f (j p) = 0 := he.symm ▸ congrArg Prod.fst hx
    rw [hsread] at hf0
    exact ⟨p,(tailDepth_zero_iff O n _).1 hf0,he⟩
  · rintro ⟨p,hp,rfl⟩
    apply Prod.ext
    · change f (j p) = 0
      rw [hsread]
      exact (tailDepth_zero_iff O n _).2 hp
    · change level U (j p)-b/2 = 0
      rw [jLev,sub_self]

private theorem top_depthData (O : AnchoredOutput seed) (i : ℕ) (k : CutRole)
    {C : Set (W U)} (hC : IsCompact C) (hcap : C ⊆ backedByCap U)
    (hrC : topRidge O i (cutIndex O i k) ⊆ interior C) :
    Nonempty (RidgeDepthData O i (true,k) C) := by
  let n := cutIndex O i k
  let b := squeezeScale O i
  have hb : 0 < b := squeezeScale_pos O i
  have hb' : b ≤ 1/4 := (squeezeScale_le O i).trans (by norm_num)
  let g := ridgeDepth O i true
  let j := topSlice U hb hb'
  let r := topRidge O i n
  let d := a3TailDepth O n
  have hband : C ∩ topReadBand b = C ∩ level U ⁻¹' Icc (1-3*b/4) (1-b/2) := by
    ext x
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hcap h.1,h.2⟩⟩
  have hclosed : IsClosed (C ∩ topReadBand b) := by
    rw [hband]
    exact hC.isClosed.inter (isClosed_Icc.preimage (continuous_level U))
  obtain ⟨f,hfs,hread⟩ := smooth_top_read_on_closed seed hb hb' d.smooth hclosed inter_subset_right
  have hlev (p : U) : level U (j p) = 1-b/2 := topSlice_level hb hb' p
  have hsBand (p : U) : j p ∈ topReadBand b := by
    refine ⟨p.property,?_⟩
    change level U (j p) ∈ Icc (1-3*b/4) (1-b/2)
    rw [hlev]
    exact ⟨by linarith [hb],le_rfl⟩
  have hz (x : W U) : d.value x = 0 ↔ x ∈ frontier (O.ends.raw.tail n) := by
    constructor
    · intro h
      exact ⟨subset_closure ((d.tail_iff x).2 h.ge),fun hx => by
        have hp := (d.interior_iff x).1 hx
        linarith⟩
    · intro h
      exact le_antisymm (le_of_not_gt (fun hx => h.2 ((d.interior_iff x).2 hx)))
        ((d.tail_iff x).1 ((O.ends.raw.closed n).frontier_subset h))
  have hsread (p : U) (hp : j p ∈ C) : f (j p) = d.value (top (U : Set P) p) :=
    (hread ⟨hp,hsBand p⟩).trans (congrArg d.value (topSlice_read hb hb' p))

  have hlocal (v : ℝ × ℝ) : LocalAxisFields f g v r := by
    rintro _ ⟨p,hp,rfl⟩
    have hpC : j p ∈ interior C := hrC ⟨p,hp,rfl⟩
    have hnear : ∀ᶠ q in 𝓝 p, j q ∈ C := Filter.mem_of_superset
      ((topSlice_smooth (U := U) hb hb').continuous.continuousAt (isOpen_interior.mem_nhds hpC)) (fun q h => show j q ∈ C from interior_subset (show j q ∈ interior C from h))
    have heq : f ∘ j =ᶠ[𝓝 p] fun q : U => d.value (top (U : Set P) q) := by
      filter_upwards [hnear] with q hq
      exact hsread q hq
    have hreg : ¬ Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4) (f ∘ j) p := by
      intro h0
      apply d.top_regular p ((hz _).2 hp)
      have h₁ : mvfderiv 𝓘(ℝ,Euclidean4) (f ∘ j) p =
          mvfderiv 𝓘(ℝ,Euclidean4) (fun q : U => d.value (top (U : Set P) q)) p := by
        apply ContinuousLinearMap.ext
        intro v
        exact congrArg (fun L : Euclidean4 →L[ℝ] ℝ => L v)
          (heq.mfderiv_eq (I := 𝓘(ℝ,Euclidean4)) (I' := 𝓘(ℝ)))
      exact h₁.symm.trans h0
    have haxis := axis_from_slice (v.1,-v.2) hfs j (topSlice_smooth hb hb')
      ⟨by linarith [hb'],by linarith [hb]⟩ hlev p hreg
    obtain ⟨A,hA,V,hV,hreadV⟩ := haxis (j p) rfl
    refine ⟨A,hA,V,hV,fun x hx => ⟨(hreadV x hx).1,?_⟩⟩
    have he : (fun y => 1-b/2-level U y) = -(fun y => level U y-(1-b/2)) := by
      funext y
      change 1-b/2-level U y = -(level U y-(1-b/2))
      ring
    change mvfderiv nativeModel (fun y => 1-b/2-level U y) x (V x) = v.2
    rw [he,mvfderiv_neg,ContinuousLinearMap.neg_apply,(hreadV x hx).2,neg_neg]
  refine ⟨⟨f,hfs,fun _ h => hread h,?_,fun v => hlocal v⟩⟩
  intro x hxC
  constructor
  · intro hx
    have hxg : level U x = 1-b/2 := (sub_eq_zero.mp (congrArg Prod.snd hx)).symm
    let p : U := ⟨x.val.1,hcap hxC⟩
    have he : j p = x := by
      apply Subtype.ext
      apply Prod.ext
      · rfl
      apply Subtype.ext
      change level U (j p) = level U x
      rw [hlev,hxg]
    have hf0 : f (j p) = 0 := he.symm ▸ congrArg Prod.fst hx
    rw [hsread p (he.symm ▸ hxC)] at hf0
    exact ⟨p,(hz _).1 hf0,he⟩
  · rintro ⟨p,hp,rfl⟩
    apply Prod.ext
    · change f (j p) = 0
      rw [hsread p hxC]
      exact (hz _).2 hp
    · change 1-b/2-level U (j p) = 0
      rw [hlev,sub_self]


theorem ridgeDepthData_nonempty (O : AnchoredOutput seed) (i : ℕ) (j : Bool × CutRole)
    {C : Set (W U)} (hC : IsCompact C) (hCG : C ⊆ germRegion O i j)
    (hrC : ridgeAt O i j ⊆ interior C) : Nonempty (RidgeDepthData O i j C) := by
  rcases j with ⟨s,k⟩
  cases s
  · exact bottom_depthData O i k
  · exact top_depthData O i k hC (fun x hx => (hCG hx).1.1) hrC

end Poincare4D.H2K
