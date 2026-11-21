import I3CCutRadial
import I3CArcStability
import I3CExchangeMoves

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

private def lineCoord : Disk 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)

private theorem lineCoord_abs (z : Disk 1) : |lineCoord z| = ‖z‖ := by
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_one,Real.norm_eq_abs,sq_abs,Real.sqrt_sq_eq_abs]
  rfl

/-- The flat arc of an innermost half-disk is an actual half index-one
site. Its two old feet are connected by the curved frontier arc. -/
theorem half_exchange_of_interval_on_side {B O X : Set (W U)} {N : NeatFrontier U X}
    (hO : IsOpen O) (hOB : O ⊆ B) (s : Side) (f : ℝ → W U)
    (hf : ContMDiff 𝓘(ℝ,ℝ) nativeModel ∞ f) {a b : ℝ} (hab : a < b)
    (hInj : InjOn f (Icc a b))
    (hRank : ∀ t ∈ Icc a b, mfderiv 𝓘(ℝ,ℝ) nativeModel f t 1 ≠ 0)
    (hImage : MapsTo f (Icc a b) (O ∩ sideSet U s))
    (hA : N.ρ (f a) = N.c) (hB : N.ρ (f b) = N.c)
    (hAr : deriv (N.ρ ∘ f) a ≠ 0) (hBr : deriv (N.ρ ∘ f) b ≠ 0)
    (hCore : ∀ t ∈ Ioo a b, N.ρ (f t) ≠ N.c)
    (hCurve : JoinedIn (frontier X) (f a) (f b)) :
    ∃ M : HalfExchange B N, M.side = s ∧ M.window = O ∧ M.site.disk = f '' Icc a b := by
  let d := (b-a)/2
  have hd : 0 < d := half_pos (sub_pos.mpr hab)
  let L : Disk 1 →L[ℝ] ℝ := d • lineCoord.toContinuousLinearMap
  let u (z : Disk 1) := (a+b)/2 + L z
  have hu (z : Disk 1) : u z = (a+b)/2 + d * lineCoord z := rfl
  have hD (z : Disk 1) : HasFDerivAt u L z := L.hasFDerivAt.const_add _
  have hUs : ContDiff ℝ ∞ u := contDiff_const.add L.contDiff
  have hLI : Injective L := fun x y he =>
    lineCoord.injective (mul_left_cancel₀ hd.ne' he)
  have hLS : Surjective L := by
    intro x
    obtain ⟨z,hz⟩ := lineCoord.surjective (x/d)
    refine ⟨z,?_⟩
    change d * lineCoord z = x
    rw [hz,mul_comm,div_mul_cancel₀ _ hd.ne']
  have hUieq : u '' closedBall 0 1 = Icc a b := by
    ext t
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hn := mem_closedBall_zero_iff.mp hz
      have ha := abs_le.mp ((lineCoord_abs z).trans_le hn)
      rw [hu]
      constructor <;> dsimp [d] <;> nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) (by linarith [ha.1] : 0 ≤ lineCoord z+1),
        mul_nonneg (sub_nonneg.mpr hab.le) (by linarith [ha.2] : 0 ≤ 1-lineCoord z)]
    · intro ht
      obtain ⟨z,hz⟩ := lineCoord.surjective ((t-(a+b)/2)/d)
      have hp : d * lineCoord z = t-(a+b)/2 := by rw [hz,mul_comm,div_mul_cancel₀ _ hd.ne']
      refine ⟨z,mem_closedBall_zero_iff.mpr ?_,?_⟩
      · rw [← lineCoord_abs,hz,abs_le,le_div_iff₀ hd,div_le_iff₀ hd]
        exact ⟨by dsimp [d]; linarith [ht.1],by dsimp [d]; linarith [ht.2]⟩
      · rw [hu,hp]; ring
  have hUB (z : Disk 1) (hz : z ∈ ball 0 1) : u z ∈ Ioo a b := by
    have hn := mem_ball_zero_iff.mp hz
    have ha := abs_lt.mp ((lineCoord_abs z).trans_lt hn)
    rw [hu]
    constructor <;> dsimp [d] <;> nlinarith [
      mul_pos (sub_pos.mpr hab) (by linarith [ha.1] : 0 < lineCoord z+1),
      mul_pos (sub_pos.mpr hab) (by linarith [ha.2] : 0 < 1-lineCoord z)]
  have hUS (z : Disk 1) (hz : z ∈ sphere 0 1) : u z = a ∨ u z = b := by
    have hm := (lineCoord_abs z).trans (mem_sphere_zero_iff_norm.mp hz)
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hm with h | h
    · right; rw [hu,h]; dsimp [d]; ring
    · left; rw [hu,h]; dsimp [d]; ring
  let g := f ∘ u
  have hg : ContMDiff 𝓘(ℝ,Disk 1) nativeModel ∞ g := hf.comp hUs.contMDiff
  have hUI : MapsTo u (closedBall 0 1) (Icc a b) := fun z hz => hUieq ▸ mem_image_of_mem _ hz
  have hGInj : InjOn g (closedBall 0 1) := by
    intro x hx y hy he
    apply hLI
    exact add_left_cancel (hInj (hUI hx) (hUI hy) he)
  have hGR (z : Disk 1) (hz : z ∈ closedBall 0 1) :
      Injective (mfderiv 𝓘(ℝ,Disk 1) nativeModel g z) := by
    have hM : @Eq (Disk 1 →L[ℝ] ℝ) (mfderiv 𝓘(ℝ,Disk 1) 𝓘(ℝ,ℝ) u z) L := by
      rw [mfderiv_eq_fderiv,(hD z).fderiv]
      rfl
    rw [mfderiv_comp z (hf.mdifferentiableAt (by simp)) ((hD z).differentiableAt.mdifferentiableAt),hM]
    exact (arc_linear_injective _ (hRank _ (hUI hz))).comp hLI
  let h := N.ρ ∘ g
  have hh : ContDiff ℝ ∞ h := contMDiff_iff_contDiff.mp (N.smooth.comp hg)
  have hcc (z : Disk 1) (hz : z ∈ sphere 0 1) : h z = N.c :=
    (hUS z hz).elim (fun he => congrArg (N.ρ ∘ f) he |>.trans hA)
      (fun he => congrArg (N.ρ ∘ f) he |>.trans hB)
  have hhR (z : Disk 1) (hz : z ∈ sphere 0 1) : fderiv ℝ h z ≠ 0 := by
    have hsc : ContDiff ℝ ∞ (N.ρ ∘ f) := contMDiff_iff_contDiff.mp (N.smooth.comp hf)
    have h' : deriv (N.ρ ∘ f) (u z) ≠ 0 :=
      (hUS z hz).elim (fun he => he.symm ▸ hAr) (fun he => he.symm ▸ hBr)
    change fderiv ℝ ((N.ρ ∘ f) ∘ u) z ≠ 0
    rw [((hsc.differentiable (by simp) (u z)).hasFDerivAt.comp z (hD z)).fderiv]
    obtain ⟨v,hv⟩ := hLS 1
    intro hzero
    apply h'
    have hEq := DFunLike.congr_fun hzero v
    rw [ContinuousLinearMap.comp_apply,hv,fderiv_apply_one_eq_deriv] at hEq
    exact hEq
  have hSign : (∀ z ∈ ball 0 1, h z < N.c) ∨ (∀ z ∈ ball 0 1, N.c < h z) :=
    (convex_ball (0 : Disk 1) 1).isPreconnected.subset_or_subset
      (isOpen_lt hh.continuous continuous_const) (isOpen_lt continuous_const hh.continuous)
      (disjoint_left.mpr (fun z hp hn => lt_asymm (show h z < N.c from hp) (show N.c < h z from hn)))
      (fun z hz => (lt_or_gt_of_ne (hCore _ (hUB z hz))).elim Or.inl Or.inr)
  have hSite (mode : Mode) (hSide : MapsTo g (ball 0 1) (coreSide X mode))
      (hTrans : ∀ z ∈ sphere 0 1, Transverse mode h z) :
      ∃ S : HandleSiteR2 X N mode, S.k = 1 ∧ S.placement = .half s ∧ S.disk = f '' Icc a b := by
    let S : HandleSiteR2 X N mode := {
      k := 1
      one_le := le_rfl
      le_two := by decide
      placement := .half s
      core := g
      smooth := hg
      injOn := hGInj
      immersion := hGR
      in_stratum := by rintro _ ⟨z,hz,rfl⟩; exact (hImage (hUI hz)).2
      attaching := by
        rintro _ ⟨z,hz,rfl⟩
        rw [neat_frontier_eq N]
        exact hcc z hz
      side := by
        rintro w ⟨z,hz,rfl⟩
        have h₁ : ‖z‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp hz.1)
          (fun h => hz.2 (mem_sphere_zero_iff_norm.mpr h))
        exact hSide (mem_ball_zero_iff.mpr h₁)
      transverse := hTrans
      face_transverse := trivial }
    refine ⟨S,rfl,rfl,?_⟩
    change g '' closedBall 0 1 = _
    rw [image_comp,hUieq]
  have hAttach (S : HandleSiteR2 X N .attach) (hEq : S.disk = f '' Icc a b) (hNeg : ∀ z ∈ ball 0 1, h z < N.c) :
      ∃ a₀ : X, a₀.val ∈ S.disk ∧ ∀ w ∈ S.disk ∩ X, JoinedIn X a₀.val w := by
    have hLeft : f a ∈ frontier X := by rw [neat_frontier_eq N]; exact hA
    have hRight : f b ∈ frontier X := by rw [neat_frontier_eq N]; exact hB
    have hs := (neat_isClosed N).frontier_subset
    refine ⟨⟨f a,hs hLeft⟩,hEq.symm ▸ mem_image_of_mem _ ⟨le_rfl,hab.le⟩,?_⟩
    rintro w ⟨hw,hX⟩
    obtain ⟨t,ht,rfl⟩ := hEq ▸ hw
    by_cases h1 : t = a
    · subst t
      exact ⟨Path.refl _,fun _ => hs hLeft⟩
    · by_cases h2 : t = b
      · subst t
        exact hCurve.mono hs
      · exfalso
        have hAB : t ∈ Ioo a b :=
          ⟨lt_of_le_of_ne ht.1 (fun he => h1 he.symm),lt_of_le_of_ne ht.2 h2⟩
        have hBD : t ∈ u '' closedBall 0 1 := hUieq.symm ▸ ht
        obtain ⟨z,hz,rfl⟩ := hBD
        have hzO : z ∈ ball 0 1 := mem_ball_zero_iff.mpr
          (lt_of_le_of_ne (mem_closedBall_zero_iff.mp hz) (fun h => (hUS z
            (mem_sphere_zero_iff_norm.mpr h)).elim hAB.1.ne' hAB.2.ne))
        rw [N.eq] at hX
        exact (not_le_of_gt (hNeg z hzO)) hX
  have hImageO : f '' Icc a b ⊆ O := by
    rintro _ ⟨z,hz,rfl⟩
    exact (hImage hz).1
  rcases hSign with hNeg | hPos
  · obtain ⟨S,hi,hp,hEq⟩ := hSite .attach (by
      intro z hz
      change g z ∉ X
      rw [N.eq]
      exact not_le_of_gt (hNeg z hz))
      (fun z hz => disk_cut_radial_positive hh.contDiffAt hcc hz (hhR z hz) hNeg)
    exact ⟨⟨.attach,s,S,hi,hp,O,hO,hEq.symm ▸ hImageO,hOB,
      fun _ => hAttach S hEq hNeg⟩,rfl,rfl,hEq⟩
  · obtain ⟨S,hi,hp,hEq⟩ := hSite .subtract (by
      intro z hz
      change g z ∈ interior X
      rw [neat_interior_eq N]
      exact hPos z hz)
      (fun z hz => disk_cut_radial_negative hh.contDiffAt hcc hz (hhR z hz) hPos)
    exact ⟨⟨.subtract,s,S,hi,hp,O,hO,hEq.symm ▸ hImageO,hOB,
      fun he => by cases he⟩,rfl,rfl,hEq⟩

end Poincare4D.H1.Handle.I3C
