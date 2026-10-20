import SameTubePushforward

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalTransverseEndTubes
open ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalDisjointEndTubes
  RegularLevelArcTransversality
variable {M:Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ M] [T2Space M]

/-- Actual produced supported perturbation of one fixed original tube. -/
structure SupportedTubePush (f:M→ℝ)(a:ℝ)(V:Set M)
    {D:Set M}{p q:M}(T:RegularArcTube D p q) where
  ambient : Diffeomorph 𝓘(ℝ,Euclidean4) 𝓘(ℝ,Euclidean4) M M ∞
  support : Set M
  compact : IsCompact support
  support_subset : support⊆V
  fixed : ∀x∉support,ambient x=x
  inverse_fixed : ∀x∉support,ambient.symm x=x
  initial : ambient p=p
  terminal : ambient q=q
  transverse : ∀t∈Icc (0:ℝ) 1,f (ambient (T.center t))=a →
    deriv (fun s=>f (ambient (T.center s))) t≠0

/-- Deterministic pushforward of THAT original tube, without reselection. -/
def SupportedTubePush.outgoing {f:M→ℝ}{a:ℝ}{V D:Set M}{p q:M}
    {T:RegularArcTube D p q}(P:SupportedTubePush f a V T)(hVD:V⊆D) :
    RegularArcTube D p q :=
  pushForwardTube T P.ambient P.initial P.terminal
    (mapsTo_of_inverse_fixed_outside P.ambient (P.support_subset.trans hVD) P.inverse_fixed)

theorem center_mem_tubeRange {D:Set M}{p q:M}(T:RegularArcTube D p q)
    {t:ℝ}(ht:t∈Icc (0:ℝ) 1) : T.center t∈tubeRange T := by
  refine ⟨(⟨t,ht⟩,⟨0,Metric.mem_closedBall_self T.radius_pos.le⟩),?_⟩
  exact T.axis t

theorem SupportedTubePush.outgoing_range_subset
    {f:M→ℝ}{a:ℝ}{V D:Set M}{p q:M}{T:RegularArcTube D p q}
    (P:SupportedTubePush f a V T)(hVD:V⊆D)(hrange:tubeRange T⊆V) :
    tubeRange (P.outgoing hVD)⊆V := by
  rintro x ⟨z,rfl⟩
  change P.ambient (arcTubeMap 𝓘(ℝ,Euclidean4) T.chart T.radius z)∈V
  exact mapsTo_of_inverse_fixed_outside P.ambient P.support_subset P.inverse_fixed
    (hrange ⟨z,rfl⟩)

theorem SupportedTubePush.outgoing_transverse
    {f:M→ℝ}{a:ℝ}{V D:Set M}{p q:M}{T:RegularArcTube D p q}
    (P:SupportedTubePush f a V T)(hVD:V⊆D) :
    ∀t∈Icc (0:ℝ) 1,f ((P.outgoing hVD).center t)=a →
      deriv (fun s=>f ((P.outgoing hVD).center s)) t≠0 := P.transverse

/-- Produce actual compact-supported perturbations for the SAME finite family
of original tubes, retaining original radii/domains and separated regions. -/
theorem exists_transverse_pushes_for_same_tubes [SigmaCompactSpace M]
    {f:M→ℝ}(hf:ContMDiff 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) ∞ f)(a:ℝ)
    (ha:∀x:M,f x=a → mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) f x≠0)
    {N:ℕ}{D:Set M}{p q:Fin N→M}(T:∀i,RegularArcTube D (p i) (q i))
    (V:Fin N→Set M)(hV:∀i,IsOpen (V i) ∧ V i⊆D)
    (hrange:∀i,tubeRange (T i)⊆V i)
    (hdisj:Pairwise fun i j=>Disjoint (V i) (V j))
    (h0:∀i,f (p i)≠a)(h1:∀i,f (q i)≠a) :
    ∃P:∀i,SupportedTubePush f a (V i) (T i),
      (∀i,tubeRange ((P i).outgoing (hV i).2)⊆V i) ∧
      Pairwise (fun i j=>Disjoint (tubeRange ((P i).outgoing (hV i).2))
        (tubeRange ((P j).outgoing (hV j).2))) := by
  classical
  have hex (i:Fin N) : Nonempty (SupportedTubePush f a (V i) (T i)) := by
    obtain ⟨F,K,hK,hKV,hfix,hinv,hF0,hF1,htrans⟩ :=
      exists_supported_regular_level_arc_transversality hf a ha (T i).center
        (T i).smooth (T i).center_regular (T i).center_inj (hV i).1
        (fun t ht=>hrange i (center_mem_tubeRange (T i) ht))
        (by rw [(T i).initial];exact h0 i)
        (by rw [(T i).terminal];exact h1 i)
    exact ⟨⟨F,K,hK,hKV,hfix,hinv,by simpa only [(T i).initial] using hF0,
      by simpa only [(T i).terminal] using hF1,htrans⟩⟩
  let P : ∀i,SupportedTubePush f a (V i) (T i) := fun i=>(hex i).some
  have hnew (i:Fin N) : tubeRange ((P i).outgoing (hV i).2)⊆V i :=
    (P i).outgoing_range_subset (hV i).2 (hrange i)
  exact ⟨P,hnew,fun _ _ hne=>(hdisj hne).mono (hnew _) (hnew _)⟩
end Poincare4D.ActualOriginalTransverseEndTubes
