import ActualEndBoundaryExtensions

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport DifferentialGeometry.Topology.Morse

variable {S : Type} [TopologicalSpace S] [ChartedSpace Euclidean4 S]

/-- Subtracting the target value does not change a genuinely noncritical
endpoint derivative; differentiability follows from noncriticality itself. -/
theorem noncritical_sub_const (f : S → ℝ) (p : S) (c : ℝ)
    (hr : ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f p) :
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x => f x-c) p := by
  have hd : MDifferentiableAt 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) f p := by
    by_contra h
    exact hr (mfderiv_zero_of_not_mdifferentiableAt h)
  let df : Euclidean4 →L[ℝ] ℝ := mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) f p
  let dc : Euclidean4 →L[ℝ] ℝ := mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) (fun _ : S => c) p
  have hdc : dc=0 := mfderiv_const
  have hsub : (mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) (f - fun _ => c) p :
      Euclidean4 →L[ℝ] ℝ) = df := by
    have hh : (mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) (f - fun _ => c) p :
        Euclidean4 →L[ℝ] ℝ) = df-dc := by
      exact mfderiv_sub hd mdifferentiableAt_const
    exact hh.trans ((congrArg (fun L : Euclidean4 →L[ℝ] ℝ => df-L) hdc).trans (sub_zero _))
  change (mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) (f - fun _ => c) p :
    Euclidean4 →L[ℝ] ℝ) ≠ 0
  rw [hsub]
  exact hr

/-- A nonzero tangential derivative on the zero section supplies the genuine
rank-two boundary transversality, including arbitrary normal derivative. -/
theorem surjective_value_depth_of_slice_noncritical
    (G : S × ℝ → ℝ) (p : S)
    (hG : MDifferentiableAt ((𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) G (p,0))
    (hr : ¬ IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : S => G (x,0)) p) :
    Surjective (mfderiv ((𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ × ℝ)
      (fun z : S × ℝ => (G z,z.2)) (p,0)) := by
  let d : (Euclidean4 × ℝ) →L[ℝ] ℝ := mfderiv ((𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) G (p,0)
  have heq : mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) (fun x : S => G (x,0)) p =
      d.comp (ContinuousLinearMap.inl ℝ (TangentSpace 𝓘(ℝ,Euclidean4) p) ℝ) := by
    exact (mfderiv_comp p hG (mdifferentiableAt_id.prodMk mdifferentiableAt_const)).trans
      (congrArg (fun L => d.comp L) mfderiv_prod_left)
  have hv : ∃ v : Euclidean4, d (v,0) ≠ 0 := by
    by_contra hn
    apply hr
    unfold IsCriticalPointAt
    rw [heq]
    ext v
    exact not_ne_iff.mp (not_exists.mp hn v)
  obtain ⟨v,hv⟩ := hv
  let dp : (Euclidean4 × ℝ) →L[ℝ] (ℝ × ℝ) :=
    mfderiv ((𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ × ℝ)
      (fun z : S × ℝ => (G z,z.2)) (p,0)
  have hdp : dp = d.prod (ContinuousLinearMap.snd ℝ Euclidean4 ℝ) := by
    have hsd : HasMFDerivAt ((𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ)
        (fun z : S × ℝ => z.2) (p,0) (ContinuousLinearMap.snd ℝ Euclidean4 ℝ) :=
      hasMFDerivAt_snd (p,0)
    have hd : HasMFDerivAt ((𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ × ℝ)
        (fun z : S × ℝ => (G z,z.2)) (p,0)
        (d.prod (ContinuousLinearMap.snd ℝ Euclidean4 ℝ)) :=
      ⟨hG.hasMFDerivAt.1.prodMk hsd.1, hG.hasMFDerivAt.2.prodMk hsd.2⟩
    exact hd.mfderiv
  change ∀ q : ℝ × ℝ, ∃ w : Euclidean4 × ℝ, dp w = q
  intro q
  let a : ℝ := (q.1-q.2*d (0,1))/d (v,0)
  refine ⟨a • (v,0) + q.2 • (0,1),?_⟩
  rw [hdp]
  change (d (a • (v,0)+q.2 • (0,1)), ((a • (v,(0:ℝ))+q.2 • ((0:Euclidean4),(1:ℝ))) : Euclidean4 × ℝ).2) = q
  apply Prod.ext
  · simp only [map_add,map_smul,smul_eq_mul]
    dsimp [a]
    field_simp
    ring
  · simp


/-- Exact zero-section agreement transfers original endpoint regularity to
rank-two transversality of the actual smooth extension, without asking for
any ambient collar formula. -/
theorem extension_value_depth_surjective
    (V : Set (S × ℝ)) (hV : IsOpen V) (p : S) (hp : (p,0) ∈ V)
    (G : S × ℝ → ℝ)
    (hG : ContMDiffOn ((𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ G V)
    (f : S → ℝ) (heq : ∀ x : S, (x,0) ∈ V → G (x,0) = f x)
    (hr : ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f p) :
    Surjective (mfderiv ((𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ × ℝ)
      (fun z : S × ℝ => (G z,z.2)) (p,0)) := by
  apply surjective_value_depth_of_slice_noncritical G p
    ((hG.contMDiffAt (hV.mem_nhds hp)).mdifferentiableAt (by simp))
  have hh : (fun x : S => G (x,0)) =ᶠ[𝓝 p] f := by
    filter_upwards [((continuous_id.prodMk continuous_const).continuousAt.tendsto
      (hV.mem_nhds hp))] with x hx
    exact heq x hx
  change mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) (fun x : S => G (x,0)) p ≠ 0
  rw [hh.mfderiv_eq]
  exact hr

end Poincare4D.ActualRegularMiddleLevelBoundary
