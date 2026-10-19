import Poincare4D.LocalGraphMove

/-! One actual Connelly graph-region homeomorphism, glued to identity on
the whole closed complement. Both overlap directions are derived. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ConnellyCollaring
open Set Topology unitInterval
variable {X : Type*} [TopologicalSpace X]

private theorem setCongr_val {Y:Type*} [TopologicalSpace Y] {S T:Set Y}
    (he:S=T) (p:S) : (Homeomorph.setCongr he p:Y)=p.val:=rfl

private theorem new_region_cover (B:Set X) (U:Set B) (h:C(closure U×unitInterval,X))
    (hz:∀x:closure U,h (x,0)=x.val.val) (f χ:C(B,ℝ))
    (hf:∀b,-1≤f b ∧ f b≤0) (hχ:∀b,0≤χ b ∧ χ b≤1) (hχ0:∀b∉U,χ b=0) :
    localImage B U h hz (loweredGraph f χ) ∪ fixedPart B U h f=
      graphRegion B (loweredGraph f χ) := by
  rw [←fixedPart_lowered_eq B U h f χ hχ0]
  exact localImage_union_fixedPart B U h hz _ (loweredGraph_bounds f χ hf hχ)

/-- The entire graph region changes by a genuine two-sided homeomorphism.
The fixed part is proved literally equal for the old and new graphs. -/
def graphRegionMove (B:Set X) [T2Space X] [CompactSpace B] (U:Set B) (hU:IsOpen U)
    (h:C(closure U×unitInterval,X)) (hz:∀x:closure U,h (x,0)=x.val.val)
    (hinj:Function.Injective h) (hB:∀p:closure U×unitInterval,h p∈B↔p.2=0)
    (ho:IsOpen (localInitial B U h)) (f χ:C(B,ℝ))
    (hf:∀b,-1≤f b ∧ f b≤0) (hχ:∀b,0≤χ b ∧ χ b≤1) (hχ0:∀b∉U,χ b=0) :
    graphRegion B f ≃ₜ graphRegion B (loweredGraph f χ) := by
  let fg:=loweredGraph f χ
  let hfg:=loweredGraph_bounds f χ hf hχ
  let e:=localImageMove B U h hz hinj hB f fg hf hfg
  have hfix:∀q:localImage B U h hz f,q.val∈fixedPart B U h f→(e q:ExtensionSpace B)=q.val:=by
    apply localImageMove_fixed
    intro b hb
    exact (loweredGraph_eq_self f χ b (hχ0 b hb)).symm
  have hinvfix:∀q:localImage B U h hz fg,q.val∈fixedPart B U h f→(e.symm q:ExtensionSpace B)=q.val:=by
    intro q hq
    change ((localImageMove B U h hz hinj hB f fg hf hfg).symm q:ExtensionSpace B)=q.val
    rw [localImageMove_symm]
    apply localImageMove_fixed B U h hz hinj hB fg f hfg hf
    · intro b hb
      exact loweredGraph_eq_self f χ b (hχ0 b hb)
    · change q.val∈fixedPart B U h (loweredGraph f χ)
      rw [fixedPart_lowered_eq B U h f χ hχ0]
      exact hq
  exact ((Homeomorph.setCongr (localImage_union_fixedPart B U h hz f hf).symm).trans
    (closedReplacementHomeomorph (isClosed_localImage B U h hz hinj hB f)
      (isClosed_localImage B U h hz hinj hB fg) (isClosed_fixedPart B U hU h ho f)
      e hfix hinvfix)).trans
    (Homeomorph.setCongr (new_region_cover B U h hz f χ hf hχ hχ0))

theorem graphRegionMove_on_local (B:Set X) [T2Space X] [CompactSpace B]
    (U:Set B) (hU:IsOpen U) (h:C(closure U×unitInterval,X))
    (hz:∀x:closure U,h (x,0)=x.val.val) (hinj:Function.Injective h)
    (hB:∀p:closure U×unitInterval,h p∈B↔p.2=0) (ho:IsOpen (localInitial B U h))
    (f χ:C(B,ℝ)) (hf:∀b,-1≤f b ∧ f b≤0) (hχ:∀b,0≤χ b ∧ χ b≤1)
    (hχ0:∀b∉U,χ b=0) (p:localStrip B U f) (q:graphRegion B f)
    (hq:q.val=extendedPatch B U h hz p) :
    (graphRegionMove B U hU h hz hinj hB ho f χ hf hχ hχ0 q:ExtensionSpace B)=
      extendedPatch B U h hz (localStripMove B U f (loweredGraph f χ) hf
        (loweredGraph_bounds f χ hf hχ) p) := by
  unfold graphRegionMove
  simp only [Homeomorph.trans_apply,setCongr_val]
  rw [closedReplacementHomeomorph_on_left _ _ _ _ _ _ _ (show q.val∈localImage B U h hz f from hq.symm ▸ ⟨p.val,p.property,rfl⟩)]
  simp only [setCongr_val]
  have he : (⟨q.val,hq ▸ ⟨p.val,p.property,rfl⟩⟩:localImage B U h hz f)=
      ⟨extendedPatch B U h hz p,⟨p.val,p.property,rfl⟩⟩:=Subtype.ext hq
  rw [he]
  exact localImageMove_image B U h hz hinj hB f (loweredGraph f χ) hf
    (loweredGraph_bounds f χ hf hχ) p

theorem graphRegionMove_on_fixed (B:Set X) [T2Space X] [CompactSpace B]
    (U:Set B) (hU:IsOpen U) (h:C(closure U×unitInterval,X))
    (hz:∀x:closure U,h (x,0)=x.val.val) (hinj:Function.Injective h)
    (hB:∀p:closure U×unitInterval,h p∈B↔p.2=0) (ho:IsOpen (localInitial B U h))
    (f χ:C(B,ℝ)) (hf:∀b,-1≤f b ∧ f b≤0) (hχ:∀b,0≤χ b ∧ χ b≤1)
    (hχ0:∀b∉U,χ b=0) (q:graphRegion B f) (hq:q.val∈fixedPart B U h f) :
    (graphRegionMove B U hU h hz hinj hB ho f χ hf hχ hχ0 q:ExtensionSpace B)=q.val := by
  unfold graphRegionMove
  simp only [Homeomorph.trans_apply,setCongr_val]
  exact closedReplacementHomeomorph_on_right _ _ _ _ _ _ _ hq

/-- The new whole boundary is exactly the new graph, including points
outside the chosen local collar. -/
theorem graphRegionMove_boundary (B:Set X) [T2Space X] [CompactSpace B]
    (U:Set B) (hU:IsOpen U) (h:C(closure U×unitInterval,X))
    (hz:∀x:closure U,h (x,0)=x.val.val) (hinj:Function.Injective h)
    (hB:∀p:closure U×unitInterval,h p∈B↔p.2=0) (ho:IsOpen (localInitial B U h))
    (f χ:C(B,ℝ)) (hf:∀b,-1≤f b ∧ f b≤0) (hχ:∀b,0≤χ b ∧ χ b≤1)
    (hχ0:∀b∉U,χ b=0) (b:B) (q:graphRegion B f)
    (hq:q.val=added B (b,⟨f b,hf b⟩)) :
    (graphRegionMove B U hU h hz hinj hB ho f χ hf hχ hχ0 q:ExtensionSpace B)=
      added B (b,⟨loweredGraph f χ b,loweredGraph_bounds f χ hf hχ b⟩) := by
  by_cases hb:b∈closure U
  · let p:localStrip B U f:=
      ⟨(⟨b,hb⟩,⟨f b,(hf b).1,(hf b).2.trans (by norm_num)⟩),by change f b≤f b;exact le_rfl⟩
    have hqp:q.val=extendedPatch B U h hz p:=by
      rw [extendedPatch_nonpos B U h hz p.val (hf b).2]
      exact hq
    rw [graphRegionMove_on_local B U hU h hz hinj hB ho f χ hf hχ hχ0 p q hqp]
    have he:(localStripMove B U f (loweredGraph f χ) hf
        (loweredGraph_bounds f χ hf hχ) p).val=
        (⟨b,hb⟩,⟨loweredGraph f χ b,(loweredGraph_bounds f χ hf hχ b).1,
          (loweredGraph_bounds f χ hf hχ b).2.trans (by norm_num)⟩) := by
      apply Prod.ext (show (localStripMove B U f (loweredGraph f χ) hf
        (loweredGraph_bounds f χ hf hχ) p).val.1=⟨b,hb⟩ from rfl)
      apply Subtype.ext
      exact fibreValue_bottom (f b) (loweredGraph f χ b)
    rw [he,extendedPatch_nonpos B U h hz _ (loweredGraph_bounds f χ hf hχ b).2]
  · have hbU:b∉U:=fun h=>hb (subset_closure h)
    rw [graphRegionMove_on_fixed B U hU h hz hinj hB ho f χ hf hχ hχ0 q
      (hq ▸ Or.inr ⟨(b,⟨f b,hf b⟩),⟨hbU,le_rfl⟩,rfl⟩),hq]
    congr 2
    exact Subtype.ext (loweredGraph_eq_self f χ b (hχ0 b hbU)).symm

/-- Connelly's good-pair induction step, derived from the actual local
collar, cutoff and closed-piece homeomorphism. -/
theorem goodPair_push (B:Set X) [CompactSpace X] [T2Space X] [CompactSpace B]
    (U:Set B) (hU:IsOpen U) (h:C(closure U×unitInterval,X))
    (hz:∀x:closure U,h (x,0)=x.val.val) (hinj:Function.Injective h)
    (hB:∀p:closure U×unitInterval,h p∈B↔p.2=0) (ho:IsOpen (localInitial B U h))
    (f χ:C(B,ℝ)) (hχ:∀b,0≤χ b ∧ χ b≤1) (hχ0:∀b∉U,χ b=0)
    (g:C(X,ExtensionSpace B)) (hg:GoodPair B f g) :
    ∃g':C(X,ExtensionSpace B),GoodPair B (loweredGraph f χ) g' := by
  rcases hg with ⟨hf,hge,hgr,hgb⟩
  let E:X≃ₜgraphRegion B f:=hge.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hgr)
  let e:=graphRegionMove B U hU h hz hinj hB ho f χ hf hχ hχ0
  let F:X≃ₜgraphRegion B (loweredGraph f χ):=E.trans e
  let g':C(X,ExtensionSpace B):=⟨fun x=>(F x).val,continuous_subtype_val.comp F.continuous⟩
  refine ⟨g',loweredGraph_bounds f χ hf hχ,?_,?_,?_⟩
  · exact g'.continuous.isClosedEmbedding (fun x y he=>F.injective (Subtype.ext he))
  · ext q
    constructor
    · rintro ⟨x,rfl⟩
      exact (F x).property
    · intro hq
      exact ⟨F.symm ⟨q,hq⟩,congrArg Subtype.val (F.apply_symm_apply ⟨q,hq⟩)⟩
  · intro b
    exact graphRegionMove_boundary B U hU h hz hinj hB ho f χ hf hχ hχ0 b (E b) (hgb b)

end Poincare4D.ConnellyCollaring
