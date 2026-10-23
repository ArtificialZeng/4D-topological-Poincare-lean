import ReflectedMovingSourceTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualReflectedMovingSourceMatch
open CleanArcRealization WhitneyBoundaryRealization
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualCollarImmersionBridge

/-- The same source chart is reflected, then the existing band is restricted by
actual source and native target reads. All inverse cancellation is on target. -/
theorem reflectedMovingSourceMatchTarget_holds : reflectedMovingSourceMatchTarget := by
  intro X M _ _ _ Φ cM R f δ Fm JM UM Om hR hJM hIJ hJMtarget hshared
    hUM haxisUM hUMtarget hΦtarget hOm haxisOm hplane
  let b' := cM.trans R.symm.toHomeomorph.toOpenPartialHomeomorph
  have hinv (z : ℂ) : b'.symm z = cM.symm (R z) := rfl
  have hsource : b'.source = cM.source := by
    simp [b']
  have htarget : b'.target = R ⁻¹' cM.target := by
    simp [b']
  have hreal (t : ℝ) : b'.symm (t : ℂ) = cM.symm (t : ℂ) := by
    rw [hinv,hR]
  have hRU : IsOpen (R ⁻¹' UM) := hUM.preimage R.continuous
  have haxisRU : Complex.ofReal '' Icc (-1:ℝ) 1 ⊆ R ⁻¹' UM := by
    rintro z ⟨t,ht,rfl⟩
    change R (t : ℂ) ∈ UM
    rw [hR]
    exact haxisUM ⟨t,ht,rfl⟩
  have hRUtarget : R ⁻¹' UM ⊆ b'.target := by
    intro z hz
    rw [htarget]
    exact hUMtarget hz
  have hRUΦ : MapsTo (f ∘ b'.symm) (R ⁻¹' UM) Φ.target := by
    intro z hz
    change f (b'.symm z) ∈ Φ.target
    rw [hinv]
    exact hΦtarget hz
  let read : FourSpace → ℂ := fun p => ⟨p.1.re,p.2.re⟩
  have hread : Continuous read := by
    convert Complex.equivRealProdCLM.symm.continuous.comp
      ((Complex.continuous_re.comp continuous_fst).prodMk
        (Complex.continuous_re.comp continuous_snd)) using 1
    funext p
    apply Complex.ext <;> simp [read,Complex.equivRealProdCLM_symm_apply]
  let V : Set FourSpace := Om ∩ (fun p : FourSpace => p.1.re) ⁻¹' JM ∩ read ⁻¹' (R ⁻¹' UM)
  have hV : IsOpen V := (hOm.inter (hJM.preimage (by fun_prop))).inter
    (hRU.preimage hread)
  have haxisV : movingZero ⊆ V := by
    rintro p ⟨t,ht,rfl⟩
    refine ⟨⟨haxisOm ⟨t,ht,rfl⟩,hIJ ht⟩,?_⟩
    exact haxisRU ⟨t,ht,rfl⟩
  refine ⟨b',rfl,hinv,hsource,htarget,?_,hRU,haxisRU,hRUtarget,hRUΦ,
    V,hV,haxisV,fun p hp => hp.1.1,?_,?_⟩
  · intro t ht
    refine ⟨?_,?_⟩
    · rw [htarget]
      change R (t : ℂ) ∈ cM.target
      rw [hR]
      exact hJMtarget t ht
    · rw [hreal]
      exact hshared t ht
  · intro p hp
    exact ⟨hp.1.2,hp.2,hRUtarget hp.2,hRUΦ hp.2⟩
  · intro t u hp
    have hclock : (Φ.symm ∘ f ∘ cM.symm ∘ R) (t : ℂ) =
        (Φ.symm ∘ δ) (t : ℂ) := by
      simp only [Function.comp_apply,hR]
      rw [hshared t hp.1.2]
    have hF : Fm ((t : ℂ),(u : ℂ)) =
        Φ.symm (f (b'.symm (⟨t,u⟩ : ℂ))) := by
      rw [hplane _ hp.1.1 (by simp)]
      rw [movingBoundaryMap_sheet _ _ t u hclock]
      rfl
    have hpoint : f (b'.symm (⟨t,u⟩ : ℂ)) ∈ Φ.target := hRUΦ hp.2
    have hz : (t : ℂ) + (u : ℂ) * Complex.I = (⟨t,u⟩ : ℂ) := by
      apply Complex.ext <;> simp
    rw [hF,hz]
    exact Φ.right_inv hpoint

end Poincare4D.ActualReflectedMovingSourceMatch

#print axioms Poincare4D.ActualReflectedMovingSourceMatch.reflectedMovingSourceMatchTarget_holds
