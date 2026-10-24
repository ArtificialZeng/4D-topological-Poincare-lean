import CompactNormalRadius

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRelativeAnnularFullFeet
attribute [local instance] ActualFiniteChartRelativeAvoidance.blockTopology
open Set Metric Topology unitInterval
open scoped ContDiff
open GlobalSelfPlumbing (Ambient Plane)
open DifferentialGeometry.Topology (loopCircle)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)
open ActualTerminalCompactChartCover (nativeBand)
open ActualRelativeNativeAnnularAvoidance (nativeEnds)
open ActualNativeAnnularFullDiskNext (fullBand nativeAnnularFullDiskTarget)

/-- Compactness upgrades the SAME proved relative isotopy to entire normal feet
and entire closed normal thickenings. Main supplies the actual fullBand producer. -/
theorem fullFeet_of_actual_fullBand (hfull : nativeAnnularFullDiskTarget) :
    relativeAnnularFullFeetTarget := by
  intro n sign κ _ k r s hrs ι _ c D f U hD hf hfs hU hAU hAE
  classical
  let A : Set (FiniteKinkPlumbing.Space sign) :=
    ⋃ j, chartMap sign (c j) '' (Subtype.val ⁻¹' (f j '' D j))
  have hAc : IsCompact A := ActualNativeFiniteAvoidance.curveImage_compact
    ⟨ι,inferInstance,c,D,f,hD,hf,hfs,rfl⟩
  obtain ⟨G,K,hc,hi,hzero,htail,hK,hKU,hKE,hfix,hclosure,hbd,hends,he,hd,hclear⟩ :=
    ActualRelativeNativeAnnularAvoidance.relativeNativeAnnularTarget_holds
      n sign κ k r s hrs ι c D f U hD hf hfs hU hAU hAE
  have hchoose : ∀ l, ∃ δ : ℝ, 0 < δ ∧ δ < ExplicitFiniteGeneratorTubes.radius sign (k l) ∧
      (∀ (z : loopCircle) (w : closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign (k l))), ‖(w : Plane)‖ ≤ δ →
        fullBand sign (k l) (r l) (s l) ((z,0),w) ∉ K ∧
        fullBand sign (k l) (r l) (s l) ((z,1),w) ∉ K) ∧
      (∀ (q : loopCircle × I) (w : closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign (k l))), ‖(w : Plane)‖ ≤ δ → G 1 (fullBand sign (k l) (r l) (s l) (q,w)) ∉ A) := by
    intro l
    have hR := ExplicitFiniteGeneratorTubes.radius_pos sign (k l)
    have hF := (hfull.1 n sign (k l) (r l) (s l) (hrs l).1 (hrs l).2.1).1
    have hend0 : ∀ z, fullBand sign (k l) (r l) (s l)
        ((z,0), ⟨0,by simpa using hR.le⟩) ∉ K := by
      intro z hx
      rw [hfull.2.1 n sign (k l) (r l) (s l) (z,0) _ rfl] at hx
      exact Set.disjoint_left.mp hKE hx (mem_iUnion.mpr ⟨l,Or.inl ⟨z,rfl⟩⟩)
    have hend1 : ∀ z, fullBand sign (k l) (r l) (s l)
        ((z,1), ⟨0,by simpa using hR.le⟩) ∉ K := by
      intro z hx
      rw [hfull.2.1 n sign (k l) (r l) (s l) (z,1) _ rfl] at hx
      exact Set.disjoint_left.mp hKE hx (mem_iUnion.mpr ⟨l,Or.inr ⟨z,rfl⟩⟩)
    obtain ⟨a,ha,haR,hfa⟩ := exists_normal_radius _ hR
      (fun p : loopCircle × closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign (k l)) =>
        fullBand sign (k l) (r l) (s l) ((p.1,0),p.2))
      (hF.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)) K hK.isClosed hend0
    obtain ⟨b,hb,hbR,hfb⟩ := exists_normal_radius _ hR
      (fun p : loopCircle × closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign (k l)) =>
        fullBand sign (k l) (r l) (s l) ((p.1,1),p.2))
      (hF.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)) K hK.isClosed hend1
    obtain ⟨d,hδ,hδR,hfd⟩ := exists_normal_radius _ hR
      (fun p => G 1 (fullBand sign (k l) (r l) (s l) p))
      ((G 1).continuous.comp hF) A hAc.isClosed (by
        intro q hx
        rw [hfull.2.1 n sign (k l) (r l) (s l) q _ rfl] at hx
        exact Set.disjoint_left.mp hclear (mem_iUnion.mpr ⟨l,q,rfl⟩) hx)
    refine ⟨min a (min b d),lt_min ha (lt_min hb hδ),
      (min_le_left _ _).trans_lt haR,?_,?_⟩
    · intro z w hw
      exact ⟨hfa z w (hw.trans (min_le_left _ _)),
        hfb z w (hw.trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
    · intro q w hw
      exact hfd q w (hw.trans ((min_le_right _ _).trans (min_le_right _ _)))
  choose δ hδpos hδR hδfeet hδclear using hchoose
  have hKfeet : Disjoint K (normalFeet sign k r s δ) := by
    apply Set.disjoint_left.mpr
    intro x hx hfoot
    obtain ⟨l,hfoot⟩ := mem_iUnion.mp hfoot
    rcases hfoot with ⟨p,⟨hp,hend⟩,rfl⟩ | ⟨p,⟨hp,hend⟩,rfl⟩
    · have h := (hδfeet l p.1.1 p.2 hp).1
      apply h
      have heq : ((p.1.1,0),p.2) = p := by
        exact Prod.ext (Prod.ext rfl hend.symm) rfl
      simpa only [heq] using hx
    · have h := (hδfeet l p.1.1 p.2 hp).2
      apply h
      have heq : ((p.1.1,1),p.2) = p := by
        exact Prod.ext (Prod.ext rfl hend.symm) rfl
      simpa only [heq] using hx
  refine ⟨G,K,δ,fun l => ⟨hδpos l,hδR l⟩,hc,hi,hzero,htail,hK,hKU,
    hKfeet,hfix,hclosure,hbd,?_,?_,?_,?_⟩
  · intro t x hx
    exact hfix t x (fun hkx => Set.disjoint_left.mp hKfeet hkx hx)
  · intro t l
    exact (G t).isClosedEmbedding.comp
      (hfull.1 n sign (k l) (r l) (s l) (hrs l).1 (hrs l).2.1).2
  · intro t l l' hll
    apply Set.disjoint_left.mpr
    rintro x ⟨p,hp⟩ ⟨q,hq⟩
    have hpq := (G t).injective (hp.trans hq.symm)
    exact Set.disjoint_left.mp
      (hfull.2.2.2 n sign (k l) (k l') (r l) (s l) (r l') (s l') hll
        (hrs l).1 (hrs l).2.1 (hrs l').1 (hrs l').2.1) ⟨p,rfl⟩ ⟨q,hpq.symm⟩
  · apply Set.disjoint_left.mpr
    rintro x ⟨y,hy,rfl⟩ hxA
    obtain ⟨l,p,hp,rfl⟩ := mem_iUnion.mp hy
    exact hδclear l p.1 p.2 hp hxA

end Poincare4D.ActualRelativeAnnularFullFeet
