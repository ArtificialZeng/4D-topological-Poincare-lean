import FinitePatchFamilyConsumer

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.FiniteNativePatchFamily
open ManifoldRelativeImmersion CoreReembedding.WhitneyGeneralPosition ParametricImmersionSeparation

/-- Genuine downstream use: choose the finite master family FIRST, then get
ONE uniform near-diagonal exclusion scale for that SAME family. All old
future chart constraints persist on the common smaller parameter neighborhood. -/
theorem exists_master_uniform_near_diagonal
    {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d)
    (e : Fin n→PartialDiffeomorph JFour ICoord X Ambient ∞)
    (ρ : Fin n→ℂ→ℝ) (hρ : ∀i,ContDiff ℝ ∞ (ρ i))
    (K : Fin n→Set ℂ) (hK : ∀i,IsCompact (K i)) (hsupp : ∀i,tsupport (ρ i)⊆K i)
    (hbound : ∀i x,‖ρ i x‖≤1) (hchart : ∀i,MapsTo d (K i) (e i).source)
    (S : Set ℂ) (hS : IsCompact S)
    (himm : ∀x∈S,Injective (mfderiv IPlane JFour d x))
    (hint : ∀x∈S,JFour.IsInteriorPoint (d x)) :
    ∃V : Set (Parameters n),IsOpen V ∧ (0:Parameters n)∈V ∧ ∃ε : ℝ,0<ε ∧
      (∀v∈V,∀x∈S,∀y∈S,dist x y<ε→masterFamily e ρ d v x=masterFamily e ρ d v y→x=y) ∧
      (∀v∈V,∀k : Fin (n+1),∀j,MapsTo (prefixFamily e ρ d k.val v) (K j) (e j).source) := by
  obtain ⟨hzero,_hfixed,V,hVo,h0V,hsm,hfuture,_htarget⟩ :=
    finiteNativePatchFamilyTarget_holds n X d hd e ρ hρ K hK hsupp hbound hchart
  have hm : ContMDiffOn (JointModel n) JFour ∞ (uncurry (masterFamily e ρ d)) (V ×ˢ univ) := by
    have hh := hsm ⟨n,Nat.lt_succ_self n⟩
    change ContMDiffOn (JointModel n) JFour ∞ (uncurry (prefixFamily e ρ d n)) _ at hh
    rw [prefix_length] at hh
    exact hh
  have hfun : masterFamily e ρ d 0=d := funext hzero
  have him : ∀x∈S,Injective (mfderiv IPlane JFour (masterFamily e ρ d 0) x) := by
    rw [hfun]
    exact himm
  have hin : ∀x∈S,JFour.IsInteriorPoint (masterFamily e ρ d 0 x) := by
    rw [hfun]
    exact hint
  obtain ⟨W,hWo,h0W,ε,hε,hsep⟩ := parametric_uniform_separation (masterFamily e ρ d) S hS
    (fun x _=>hm.contMDiffAt ((hVo.prod isOpen_univ).mem_nhds ⟨h0V,mem_univ x⟩)) him hin
  refine ⟨V∩W,hVo.inter hWo,⟨h0V,h0W⟩,ε,hε,?_,?_⟩
  · intro v hv
    exact hsep v hv.2
  · intro v hv k j
    exact hfuture v hv.1 k j
end Poincare4D.FiniteNativePatchFamily
