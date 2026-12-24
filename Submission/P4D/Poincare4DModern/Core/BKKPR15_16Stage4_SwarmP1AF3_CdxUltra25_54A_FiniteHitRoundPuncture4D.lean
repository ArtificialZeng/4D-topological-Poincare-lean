import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_52A_LowSweepStandardPuncture4D
import Mathlib.Geometry.Manifold.Instances.Sphere

set_option maxSynthPendingDepth 3

noncomputable section


/-! One smooth disk in the parameter torus can contain an arbitrary
finite collision set.  Choose two poles off the coordinate projections
of the hits, then use a product stereographic chart and a large round
disk there. The two complete circle slices through the poles are
retained. No assertion is made about the resulting puncture seam
being the prescribed seam of a Stage-2 finger. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

local instance : Fact (Module.finrank ℝ (Euc 2) = 1 + 1) :=
  ⟨by rw [finrank_euclideanSpace_fin]⟩

private theorem circleInfinite54 : (Set.univ : Set BoundaryS1).Infinite := by
  let p : BoundaryS1 := ⟨torusBaseE0,mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩
  refine Set.infinite_univ_iff.mpr (Infinite.of_injective
    (fun t : ℝ => (stereographic' 1 p).symm (WithLp.toLp 2 ![t])) ?_)
  intro t u h
  have he := congrArg (stereographic' 1 p) h
  rw [(stereographic' 1 p).right_inv (by simp),(stereographic' 1 p).right_inv (by simp)] at he
  exact congrArg (fun v : Euc 1 => v 0) he

/-- Product stereographic patch in a single round Euclidean plane. -/
def cdxUltra25_productStereo (p q : BoundaryS1) (x : Euc 2) : BoundaryS1 × BoundaryS1 :=
  ((stereographic' 1 p).symm (WithLp.toLp 2 ![x 0]),
   (stereographic' 1 q).symm (WithLp.toLp 2 ![x 1]))

theorem cdxUltra25_productStereo_inj (p q : BoundaryS1) :
    Injective (cdxUltra25_productStereo p q) := by
  intro x y h
  have hp := congrArg (fun z : BoundaryS1 × BoundaryS1 => stereographic' 1 p z.1) h
  have hq := congrArg (fun z : BoundaryS1 × BoundaryS1 => stereographic' 1 q z.2) h
  change stereographic' 1 p ((stereographic' 1 p).symm _) =
    stereographic' 1 p ((stereographic' 1 p).symm _) at hp
  change stereographic' 1 q ((stereographic' 1 q).symm _) =
    stereographic' 1 q ((stereographic' 1 q).symm _) at hq
  rw [(stereographic' 1 p).right_inv (by simp), (stereographic' 1 p).right_inv (by simp)] at hp
  rw [(stereographic' 1 q).right_inv (by simp), (stereographic' 1 q).right_inv (by simp)] at hq
  ext i; fin_cases i
  · exact congrArg (fun w : Euc 1 => w 0) hp
  · exact congrArg (fun w : Euc 1 => w 0) hq

theorem cdxUltra25_productStereo_continuous (p q : BoundaryS1) :
    Continuous (cdxUltra25_productStereo p q) := by
  have h1 : Continuous (fun x : Euc 2 => (WithLp.toLp 2 ![x 0] : Euc 1)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp
      (continuous_pi fun i => by fin_cases i; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)
  have h2 : Continuous (fun x : Euc 2 => (WithLp.toLp 2 ![x 1] : Euc 1)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp
      (continuous_pi fun i => by fin_cases i; exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hp : Continuous (stereographic' 1 p).symm :=
    continuousOn_univ.mp (by simpa only [stereographic'_target] using (stereographic' 1 p).continuousOn_symm)
  have hq : Continuous (stereographic' 1 q).symm :=
    continuousOn_univ.mp (by simpa only [stereographic'_target] using (stereographic' 1 q).continuousOn_symm)
  exact (hp.comp h1).prodMk (hq.comp h2)

/-- The Euclidean coordinate map of the patch is globally smooth. -/
theorem cdxUltra25_productStereo_smooth (p q : BoundaryS1) :
    ContDiff ℝ ∞ (fun x : Euc 2 =>
      ((cdxUltra25_productStereo p q x).1.1,(cdxUltra25_productStereo p q x).2.1)) := by
  have hInv (v : BoundaryS1) : ContDiff ℝ ∞
      (fun z : Euc 1 => ((stereographic' 1 v).symm z : Euc 2)) := by
    let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 1
      (ne_zero_of_mem_unit_sphere v)).repr
    exact (contDiff_stereoInvFunAux (m := ∞)).comp
      ((ℝ ∙ (v:Euc 2))ᗮ.subtypeL.contDiff.comp U.symm.contDiff)
  have h1 : ContDiff ℝ ∞ (fun x : Euc 2 => (WithLp.toLp 2 ![x 0] : Euc 1)) := by
    apply PiLp.contDiff_toLp.comp
    apply contDiff_pi.mpr
    intro i; fin_cases i
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h2 : ContDiff ℝ ∞ (fun x : Euc 2 => (WithLp.toLp 2 ![x 1] : Euc 1)) := by
    apply PiLp.contDiff_toLp.comp
    apply contDiff_pi.mpr
    intro i; fin_cases i
    exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact ((hInv p).comp h1).prodMk ((hInv q).comp h2)

private def productStereoInv54 (p q : BoundaryS1) (w : BoundaryS1 × BoundaryS1) : Euc 2 :=
  WithLp.toLp 2 ![(stereographic' 1 p w.1) 0,(stereographic' 1 q w.2) 0]

private theorem productStereo_rightInv54 (p q : BoundaryS1) (w : BoundaryS1 × BoundaryS1)
    (hp : w.1 ≠ p) (hq : w.2 ≠ q) :
    cdxUltra25_productStereo p q (productStereoInv54 p q w) = w := by
  have he₁ : (WithLp.toLp 2 ![productStereoInv54 p q w 0] : Euc 1) = stereographic' 1 p w.1 := by
    ext i; fin_cases i; rfl
  have he₂ : (WithLp.toLp 2 ![productStereoInv54 p q w 1] : Euc 1) = stereographic' 1 q w.2 := by
    ext i; fin_cases i; rfl
  unfold cdxUltra25_productStereo
  rw [he₁,he₂,(stereographic' 1 p).left_inv (by simpa using hp),
    (stereographic' 1 q).left_inv (by simpa using hq)]

theorem cdxUltra25_productStereo_avoids_poles (p q : BoundaryS1) (x : Euc 2) :
    (cdxUltra25_productStereo p q x).1 ≠ p ∧ (cdxUltra25_productStereo p q x).2 ≠ q := by
  have h1 := (stereographic' 1 p).map_target (show (WithLp.toLp 2 ![x 0] : Euc 1) ∈
    (stereographic' 1 p).target by simp)
  have h2 := (stereographic' 1 q).map_target (show (WithLp.toLp 2 ![x 1] : Euc 1) ∈
    (stereographic' 1 q).target by simp)
  exact ⟨by simpa [cdxUltra25_productStereo] using h1,by simpa [cdxUltra25_productStereo] using h2⟩

private theorem productStereo_leftInv54 (p q : BoundaryS1) (x : Euc 2) :
    productStereoInv54 p q (cdxUltra25_productStereo p q x) = x := by
  unfold productStereoInv54 cdxUltra25_productStereo
  rw [(stereographic' 1 p).right_inv (by simp),(stereographic' 1 q).right_inv (by simp)]
  ext i; fin_cases i <;> rfl

/-- The disk interior is genuinely open in the parameter torus. -/
theorem cdxUltra25_productStereo_openDisk (p q : BoundaryS1) (R : ℝ) :
    IsOpen (cdxUltra25_productStereo p q '' ball (0:Euc 2) R) := by
  let U := (stereographic' 1 p).source ×ˢ (stereographic' 1 q).source
  have hU : IsOpen U := (stereographic' 1 p).open_source.prod (stereographic' 1 q).open_source
  have h1 : ContinuousOn (fun w : BoundaryS1 × BoundaryS1 => stereographic' 1 p w.1) U :=
    (stereographic' 1 p).continuousOn.comp continuous_fst.continuousOn (fun w hw => hw.1)
  have h2 : ContinuousOn (fun w : BoundaryS1 × BoundaryS1 => stereographic' 1 q w.2) U :=
    (stereographic' 1 q).continuousOn.comp continuous_snd.continuousOn (fun w hw => hw.2)
  have hInv : ContinuousOn (productStereoInv54 p q) U := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp_continuousOn
    apply continuousOn_pi.mpr
    intro i; fin_cases i
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp_continuousOn h1
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp_continuousOn h2
  have heq : cdxUltra25_productStereo p q '' ball (0:Euc 2) R =
      U ∩ productStereoInv54 p q ⁻¹' ball (0:Euc 2) R := by
    ext w; constructor
    · rintro ⟨x,hx,rfl⟩
      have h := cdxUltra25_productStereo_avoids_poles p q x
      refine ⟨⟨by simpa using h.1,by simpa using h.2⟩,?_⟩
      change productStereoInv54 p q (cdxUltra25_productStereo p q x) ∈ ball (0:Euc 2) R
      rwa [productStereo_leftInv54]
    · intro hw
      have hwp : w.1 ≠ p := by simpa using hw.1.1
      have hwq : w.2 ≠ q := by simpa using hw.1.2
      exact ⟨productStereoInv54 p q w,hw.2,productStereo_rightInv54 p q w hwp hwq⟩
  rw [heq]
  exact hInv.isOpen_inter_preimage hU isOpen_ball

/-- The retained compact punctured torus includes its smooth rim. -/
theorem cdxUltra25_productStereo_retained_compact (p q : BoundaryS1) (R : ℝ) :
    IsCompact (Set.univ \ cdxUltra25_productStereo p q '' ball (0:Euc 2) R) := by
  letI : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0:Euc 2) 1)
  exact (isCompact_univ : IsCompact (Set.univ : Set (BoundaryS1 × BoundaryS1))).diff
    (cdxUltra25_productStereo_openDisk p q R)

/-- Any finite collision set fits inside one round open disk in a
product stereographic chart, with a compact closed disk embedded in the
torus and meridian/longitude slices outside it. -/
theorem cdxUltra25_finite_hits_in_one_round_disk
    (F : Set (BoundaryS1 × BoundaryS1)) (hF : F.Finite) :
    ∃ p q : BoundaryS1, ∃ R : ℝ, 0 < R ∧
      F ⊆ cdxUltra25_productStereo p q '' ball (0:Euc 2) R ∧
      IsCompact (cdxUltra25_productStereo p q '' closedBall (0:Euc 2) R) ∧
      Disjoint (cdxUltra25_productStereo p q '' closedBall (0:Euc 2) R)
        (({p} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {q})) := by
  obtain ⟨p,_,hp⟩ := (circleInfinite54.sdiff (hF.image Prod.fst)).nonempty
  obtain ⟨q,_,hq⟩ := (circleInfinite54.sdiff (hF.image Prod.snd)).nonempty
  have hBound : BddAbove ((fun w => ‖productStereoInv54 p q w‖) '' F) := (hF.image _).bddAbove
  obtain ⟨L,hL⟩ := hBound
  let R := max L 0 + 1
  refine ⟨p,q,R,by dsimp [R]; positivity,?_,?_,?_⟩
  · intro w hw
    have hw1 : w.1 ≠ p := fun he => hp ⟨w,hw,he⟩
    have hw2 : w.2 ≠ q := fun he => hq ⟨w,hw,he⟩
    refine ⟨productStereoInv54 p q w,mem_ball_zero_iff.mpr ?_,productStereo_rightInv54 p q w hw1 hw2⟩
    have hb := hL (show ‖productStereoInv54 p q w‖ ∈ (fun w => ‖productStereoInv54 p q w‖) '' F from ⟨w,hw,rfl⟩)
    dsimp [R]; linarith [le_max_left L 0]
  · exact (isCompact_closedBall _ _).image (cdxUltra25_productStereo_continuous p q)
  · rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ (h|h)
    · exact (cdxUltra25_productStereo_avoids_poles p q x).1 h.1
    · exact (cdxUltra25_productStereo_avoids_poles p q x).2 h.2

/-- A finite intersection of the full low sweep with any forbidden set
can be removed by one round parameter disk. The two essential slices
remain in the unpunctured carrier. -/
theorem cdxUltra25_finite_lowSweep_hits_puncturable (α : ℝ) (Z : Set Euc4)
    (hFinite : {w : BoundaryS1 × BoundaryS1 |
      cdxUltra25_lowSweep α (w.1.1,w.2.1) ∈ Z}.Finite) :
    ∃ p q : BoundaryS1, ∃ R : ℝ, 0 < R ∧
      Disjoint ((fun w : BoundaryS1 × BoundaryS1 => cdxUltra25_lowSweep α (w.1.1,w.2.1)) ''
        (Set.univ \ cdxUltra25_productStereo p q '' ball (0:Euc 2) R)) Z ∧
      ({p} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {q}) ⊆
        Set.univ \ cdxUltra25_productStereo p q '' ball (0:Euc 2) R := by
  obtain ⟨p,q,R,hR,hSub,hK,hD⟩ := cdxUltra25_finite_hits_in_one_round_disk _ hFinite
  refine ⟨p,q,R,hR,?_,?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨w,hw,rfl⟩ hz
    exact hw.2 (hSub hz)
  · intro w hw
    refine ⟨mem_univ _,?_⟩
    intro h
    exact Set.disjoint_left.mp hD (Set.image_mono ball_subset_closedBall h) hw

/-- Applies directly to finite ambient intersections after Sard
translation, with no restriction on the ambient forbidden set. -/
theorem cdxUltra25_finite_ambient_hits_puncturable
    {M : Type*} (f : BoundaryS1 × BoundaryS1 → M) (hf : Injective f)
    (Z : Set M) (hFinite : (Set.range f ∩ Z).Finite) :
    ∃ p q : BoundaryS1, ∃ R : ℝ, 0 < R ∧
      Disjoint (f '' (Set.univ \ cdxUltra25_productStereo p q '' ball (0:Euc 2) R)) Z ∧
      ({p} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {q}) ⊆
        Set.univ \ cdxUltra25_productStereo p q '' ball (0:Euc 2) R := by
  have hFin : {w : BoundaryS1 × BoundaryS1 | f w ∈ Z}.Finite :=
    (hFinite.preimage hf.injOn).subset (fun w hw => ⟨⟨w,rfl⟩,hw⟩)
  obtain ⟨p,q,R,hR,hSub,hK,hD⟩ := cdxUltra25_finite_hits_in_one_round_disk _ hFin
  refine ⟨p,q,R,hR,?_,?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨w,hw,rfl⟩ hz
    exact hw.2 (hSub hz)
  · intro w hw
    refine ⟨mem_univ _,?_⟩
    intro h
    exact Set.disjoint_left.mp hD (Set.image_mono ball_subset_closedBall h) hw

#print axioms cdxUltra25_productStereo_openDisk
#print axioms cdxUltra25_productStereo_retained_compact
#print axioms cdxUltra25_productStereo_smooth
#print axioms cdxUltra25_finite_ambient_hits_puncturable
#print axioms cdxUltra25_productStereo_inj
#print axioms cdxUltra25_productStereo_continuous
#print axioms cdxUltra25_productStereo_avoids_poles
#print axioms cdxUltra25_finite_hits_in_one_round_disk
#print axioms cdxUltra25_finite_lowSweep_hits_puncturable
end Poincare4DModern.Core
