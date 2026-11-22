import DGPBasic
import I3CMarkedInteriorPush
import H1I3MarkedAnnulusSmallerShell
import DifferentialGeometry.Topology.Manifold.OpenSubtype

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.DGP
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3DiskSource I3Collar I3Middle I3SmoothMiddle I3UpperSide I3AttachingCircle I3AttachingAnnulus
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

def diskTotal (F : C(ClosedDisk,W U)) (z : ℂ) : W U := by
  classical
  exact if h : z ∈ I3C.complexDisk then F ⟨z,h⟩ else F ⟨0,by simp [I3C.complexDisk]⟩

theorem diskTotal_val (F : C(ClosedDisk,W U)) (z : ClosedDisk) : diskTotal F z.val = F z := by
  simp only [diskTotal,dite_eq_left z.property]

private theorem puncture_shell_map (r : ℝ) :
    MapsTo (Subtype.val : puncturedComplex → ℂ) (puncturedShell r) (shell ℂ r) :=
  fun _ hz => ⟨mem_closedBall_zero_iff.mpr hz.2,hz.1⟩

private theorem puncture_shell_derivative
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
    {f : ℂ → M} {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    {z : puncturedComplex} (hz : z ∈ puncturedShell r)
    (hf : MDifferentiableWithinAt 𝓘(ℝ,ℂ) I f (shell ℂ r) z.val) :
    @Eq (ℂ →L[ℝ] E)
      (mfderivWithin 𝓘(ℝ,ℂ) I (f ∘ (Subtype.val : puncturedComplex → ℂ)) (puncturedShell r) z)
      (mfderivWithin 𝓘(ℝ,ℂ) I f (shell ℂ r) z.val) := by
  have hU := puncturedShell_uniqueMDiff hr hr₁ z hz
  have hV : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Subtype.val : puncturedComplex → ℂ) z :=
    (hasMFDerivAt_subtype_val (I := 𝓘(ℝ,ℂ)) puncturedComplex z).mdifferentiableAt
  have h := mfderivWithin_comp z hf hV.mdifferentiableWithinAt (puncture_shell_map r) hU
  rw [mfderivWithin_eq_mfderiv hU hV,
    mfderiv_subtype_val (I := 𝓘(ℝ,ℂ)) puncturedComplex z] at h
  ext w
  exact congrArg (fun L : ℂ →L[ℝ] E => L w) h

private theorem puncture_mfderiv_eqOn
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
    {f g : puncturedComplex → M} {S : Set puncturedComplex} {z : puncturedComplex}
    (hEq : EqOn f g S) (hz : z ∈ S) :
    @Eq (ℂ →L[ℝ] E) (mfderivWithin 𝓘(ℝ,ℂ) I f S z)
      (mfderivWithin 𝓘(ℝ,ℂ) I g S z) := by
  ext w
  exact congrArg (fun L : ℂ →L[ℝ] E => L w)
    (mfderivWithin_congr (I := 𝓘(ℝ,ℂ)) (I' := I) hEq (hEq hz))

variable {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
  {s : Side} {p q : W U} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
  {D : EmbeddedLowerMiddle T} {E : FullLowerEmbedding D} {K : FullUpperEmbedding T}

def admittedDisk_of_marked_read (M : OriginalMarkedAnnulus E K) (hM : I3C.AdmittedCollar M)
    {v : ℝ} (hv : M.r < v) (hv₁ : v < 1) (F : C(ClosedDisk,W U))
    (hF : ∀ z, F z ∈ H1.band R m b)
    (hI : ∀ z, diskRadius z < 1 → F z ∈ interiorStratum U)
    (hEq : ∀ z (hz : v ≤ diskRadius z), F z = M.collar (diskInAnnulus z (hv.le.trans hz))) :
    AdmittedDisk N (H1.band R m b) (H1.band R m b ∩ interiorStratum U) ℂ := by
  let f := diskTotal F
  have hv₀ := M.r_pos.trans hv
  let e := openSubtypePartialDiffeomorph (𝓘(ℝ,ℂ)) puncturedComplex ⟨⟨1,one_ne_zero⟩⟩
  have hPunc {z : ℂ} (hz : z ∈ shell ℂ v) : z ∈ puncturedComplex :=
    norm_pos_iff.mp (hv₀.trans_le hz.2)
  have hP {z : ℂ} (hz : z ∈ shell ℂ v) : z ∈ e.target := by
    rw [openSubtypePartialDiffeomorph_target]
    exact hPunc hz
  have hES {z : ℂ} (hz : z ∈ shell ℂ v) : e.symm z ∈ puncturedShell v := by
    have he := openSubtypePartialDiffeomorph_symm_apply (𝓘(ℝ,ℂ)) puncturedComplex
      ⟨⟨1,one_ne_zero⟩⟩ (hPunc hz)
    rw [he]
    exact ⟨hz.2,mem_closedBall_zero_iff.mp hz.1⟩
  have hfEq (z : puncturedComplex) (hz : z ∈ puncturedShell v) : f z.val = M.read z := by
    let x : ClosedDisk := ⟨z.val, (puncture_shell_map v hz).1⟩
    have h := hEq x hz.1
    exact (diskTotal_val F x).trans (h.trans (M.restrict_read _))
  have hSmall := M.smaller_shell hv.le hv₁
  have hfSmooth : ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ f (shell ℂ v) := by
    apply (hSmall.1.comp (e.symm.contMDiffOn_toFun.mono (fun _ hz => hP hz))
      (fun _ hz => hES hz)).congr
    intro z hz
    have he := openSubtypePartialDiffeomorph_symm_apply (𝓘(ℝ,ℂ)) puncturedComplex
      ⟨⟨1,one_ne_zero⟩⟩ (hPunc hz)
    have hev : (e.symm z).val = z := congrArg Subtype.val he
    change f z = M.read (e.symm z)
    exact (congrArg f hev).symm.trans (hfEq (e.symm z) (hES hz))
  refine ⟨f,?_,?_,?_,v,hv₀,hv₁,hfSmooth,?_,?_,?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact F.continuous.congr (fun z => (diskTotal_val F z).symm)
  · intro z hz
    rw [show f z = F ⟨z,hz⟩ from diskTotal_val F ⟨z,hz⟩]
    exact hF ⟨z,hz⟩
  · intro z hz
    let x : ClosedDisk := ⟨z,ball_subset_closedBall hz⟩
    rw [show f z = F x from diskTotal_val F x]
    exact ⟨hF x,hI x (mem_ball_zero_iff.mp hz)⟩
  · intro x hx y hy hxy
    let x' : ClosedDisk := ⟨x,hx.1⟩
    let y' : ClosedDisk := ⟨y,hy.1⟩
    have he : M.collar (diskInAnnulus x' (hv.le.trans hx.2)) =
        M.collar (diskInAnnulus y' (hv.le.trans hy.2)) :=
      (hEq x' hx.2).symm.trans
        ((diskTotal_val F x').symm.trans (hxy.trans ((diskTotal_val F y').trans (hEq y' hy.2))))
    exact congrArg Subtype.val (M.embedding.injective he)
  · intro x hx
    let z : puncturedComplex := ⟨x,hPunc hx⟩
    have hz : z ∈ puncturedShell v := ⟨hx.2,mem_closedBall_zero_iff.mp hx.1⟩
    have hs : EqOn (f ∘ (Subtype.val : puncturedComplex → ℂ)) M.read (puncturedShell v) := hfEq
    have hd := puncture_shell_derivative nativeModel hv₀ hv₁ hz
      ((hfSmooth x hx).mdifferentiableWithinAt (by simp))
    rw [← hd,puncture_mfderiv_eqOn _ hs hz]
    exact hSmall.2 z hz
  · intro x hx hρ
    let z : puncturedComplex := ⟨x,hPunc hx⟩
    have hz : z ∈ puncturedShell v := ⟨hx.2,mem_closedBall_zero_iff.mp hx.1⟩
    have hs : EqOn ((N.ρ ∘ f) ∘ (Subtype.val : puncturedComplex → ℂ)) (N.ρ ∘ M.read)
        (puncturedShell v) := fun z hz => congrArg N.ρ (hfEq z hz)
    have hD := puncture_shell_derivative (𝓘(ℝ,ℝ)) hv₀ hv₁ hz
      (((N.smooth.comp_contMDiffOn hfSmooth) x hx).mdifferentiableWithinAt (by simp))
    rw [puncture_mfderiv_eqOn _ hs hz] at hD
    have hsub : puncturedShell v ⊆ puncturedShell M.r := fun _ h => ⟨hv.le.trans h.1,h.2⟩
    have hDiff := ((N.smooth.comp_contMDiffOn M.smooth) z (hsub hz)).mdifferentiableWithinAt (by simp)
    rw [hDiff.mfderivWithin_mono (puncturedShell_uniqueMDiff hv₀ hv₁ z hz) hsub] at hD
    have he := hM.1 z (hsub hz) ((congrArg N.ρ (hfEq z hz)).symm.trans hρ)
    intro h
    apply he
    rw [hD,mfderivWithin_eq_fderivWithin,h]
    rfl

theorem markedRelativeGeneralPosition_of_diskGeneralPosition
    (h : DiskGeneralPosition U) : I3C.MarkedRelativeGeneralPosition U := by
  intro R m b X N s p q L A T D E K M hM v hv hv₁ F hF hEq
  obtain ⟨F',hF',hI',hEq'⟩ := I3C.marked_filling_with_interior_read M hv hv₁ F hF hEq
  let B := H1.band R m b
  let Q := admittedDisk_of_marked_read M hM hv hv₁ F' hF' hI' hEq'
  have hB : IsOpen B :=
    (isOpen_lt continuous_const R.data.smooth.continuous).inter
      (isOpen_lt R.data.smooth.continuous continuous_const)
  obtain ⟨G,-⟩ := h ℂ (LinearIsometryEquiv.refl ℝ ℂ) N B hB (k := 1)
    (fun _ => B ∩ interiorStratum U) (fun _ => hB.inter interior_open)
    (fun _ => Subset.rfl) (fun _ => Q) (fun i j hij => (hij (Subsingleton.elim i j)).elim)
  let g := G (0 : Fin 1)
  refine ⟨g.radius,hv.trans g.thin,g.thin,g.radius_lt_one,
    ⟨⟨g.read,g.smooth,g.injOn,g.rank,g.band,(fun z hz => (g.moving hz).2),?_,g.regular⟩⟩⟩
  intro z hz
  exact (g.exact_shell ⟨z.property,hz⟩).trans
    ((diskTotal_val F' z).trans (hEq' z (g.thin.le.trans hz)))

end Poincare4D.H1.Handle.DGP
