import H2NModelBridge
import TriadR5ModelTransfer
import H2LJoint

/-! T4(b), layer 2: component-level collar/germ/band package and its exact
disjoint-union gluing across `disjointTriadUnion`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K ProperMorseHandleCharts B2S
open DifferentialGeometry.Topology TriadContractR5
open CompactTriadInterface (Corner5 triadModel CollaredFace)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

local instance : IsManifold fiveModel ∞ (W U) := instIsManifoldFiveModel

/-- All geometric collar, germ, and protected-band data on one compact triad component. -/
structure ComponentCollarData (Z : RelTriad U) where
  piece : CorneredPiece Z.carrier
  lower : letI := piece.charts; CollaredFace Z.carrier {x | x.val ∈ Z.lower}
  upper : letI := piece.charts; CollaredFace Z.carrier {x | x.val ∈ Z.upper}
  side : letI := piece.charts; CollaredFace Z.carrier {x | x.val ∈ Z.side}
  germ : A3ProductGerm Z
  bands : A3ProtectedBands germ

def ComponentCollarData.toMarkedCollarSupply {Z : RelTriad U} (C : ComponentCollarData Z)
    (hSide : Z.side.Nonempty) (s : W U) (hsIn : s ∈ interior Z.carrier)
    (hsMid : C.germ.height s ∈ Ioo C.bands.δ (1 - C.bands.δ)) (hsOff : s ∉ C.bands.side) :
    MarkedCollarSupply Z :=
  ⟨C.piece,C.lower,C.upper,C.side,hSide,C.germ,C.bands,s,hsIn,hsMid,hsOff⟩

/-- Disjoint union of two `CorneredPiece`s over disjoint compact sets. -/
def sumCorneredPiece {S T : Set (W U)} (hS : IsCompact S) (hT : IsCompact T) (hd : Disjoint S T)
    (pS : CorneredPiece S) (pT : CorneredPiece T) : CorneredPiece (S ∪ T : Set (W U)) := by
  letI := pS.charts; letI := pT.charts
  haveI : IsManifold triadModel ∞ S := pS.manifold
  haveI : IsManifold triadModel ∞ T := pT.manifold
  let e : S ⊕ T ≃ₜ (S ∪ T : Set (W U)) := unionHomeo hS hT hd
  letI : ChartedSpace Corner5 (S ∪ T : Set (W U)) := carrierCharts (H := Corner5) e
  haveI hM : IsManifold triadModel ∞ (S ∪ T : Set (W U)) := carrier_manifold triadModel e
  let hD : (S ⊕ T) ≃ₘ^∞⟮triadModel,triadModel⟯ (S ∪ T : Set (W U)) := carrierDiffeomorph triadModel e
  have hval : (Subtype.val : (S ∪ T : Set (W U)) → W U) =
      (Sum.elim Subtype.val Subtype.val) ∘ hD.symm := by
    funext x; obtain ⟨z,rfl⟩ := e.surjective x
    change (e z).val = Sum.elim Subtype.val Subtype.val (e.symm (e z))
    rw [e.symm_apply_apply]; cases z <;> rfl
  have hinc : ContMDiff triadModel nativeModel ∞ (Subtype.val : (S ∪ T : Set (W U)) → W U) := by
    rw [hval]; exact (pS.inclusion_smooth.sumElim pT.inclusion_smooth).comp hD.symm.contMDiff
  refine ⟨inferInstance,hM,hinc,?_⟩
  intro x u v huv
  have h1 := mfderiv_comp (I := triadModel) (I' := triadModel) (I'' := nativeModel) x
    (((pS.inclusion_smooth.sumElim pT.inclusion_smooth) (hD.symm x)).mdifferentiableAt (by simp))
    ((hD.symm.contMDiff x).mdifferentiableAt (by simp))
  rw [← hval] at h1
  have h2 := congrArg (fun L : TangentSpace triadModel x →L[ℝ] TangentSpace nativeModel x.val => L u) h1
  have h3 := congrArg (fun L : TangentSpace triadModel x →L[ℝ] TangentSpace nativeModel x.val => L v) h1
  have hinj_el : Injective (mfderiv triadModel nativeModel
      (Sum.elim (Subtype.val : S → W U) (Subtype.val : T → W U)) (hD.symm x)) := by
    cases hz : hD.symm x with
    | inl a =>
      have hc := mfderiv_comp (I := triadModel) (I' := triadModel) (I'' := nativeModel) a
        (((pS.inclusion_smooth.sumElim pT.inclusion_smooth) (Sum.inl a)).mdifferentiableAt (by simp))
        ((ContMDiff.inl (I := triadModel) (n := ∞) a).mdifferentiableAt (by simp))
      rw [(hasMFDerivAt_inl (I := triadModel)).mfderiv] at hc
      intro w₁ w₂ hw; apply pS.inclusion_tangent a
      exact (congrArg (fun L => L w₁) hc).trans (hw.trans (congrArg (fun L => L w₂) hc).symm)
    | inr b =>
      have hc := mfderiv_comp (I := triadModel) (I' := triadModel) (I'' := nativeModel) b
        (((pS.inclusion_smooth.sumElim pT.inclusion_smooth) (Sum.inr b)).mdifferentiableAt (by simp))
        ((ContMDiff.inr (I := triadModel) (n := ∞) b).mdifferentiableAt (by simp))
      rw [(hasMFDerivAt_inr (I := triadModel)).mfderiv] at hc
      intro w₁ w₂ hw; apply pT.inclusion_tangent b
      exact (congrArg (fun L => L w₁) hc).trans (hw.trans (congrArg (fun L => L w₂) hc).symm)
  have hmid := hinj_el (h2.symm.trans (huv.trans h3))
  have hinv := mfderiv_comp (I := triadModel) (I' := triadModel) (I'' := triadModel) x
    ((hD.contMDiff (hD.symm x)).mdifferentiableAt (by simp))
    ((hD.symm.contMDiff x).mdifferentiableAt (by simp))
  rw [show (hD ∘ hD.symm) = id from funext hD.apply_symm_apply,mfderiv_id] at hinv
  exact (congrArg (fun L => L u) hinv).trans
    ((congrArg (mfderiv triadModel triadModel hD (hD.symm x)) hmid).trans (congrArg (fun L => L v) hinv).symm)

private def sumCollarPartial {α α' β β' γ : Type*}
    [TopologicalSpace α] [TopologicalSpace α'] [TopologicalSpace β] [TopologicalSpace β']
    [TopologicalSpace γ]
    (e₁ : OpenPartialHomeomorph α (β × γ)) (e₂ : OpenPartialHomeomorph α' (β' × γ)) :
    OpenPartialHomeomorph (α ⊕ α') ((β ⊕ β') × γ) where
  toFun := Sum.elim (fun a => (Sum.inl (e₁ a).1,(e₁ a).2)) (fun a' => (Sum.inr (e₂ a').1,(e₂ a').2))
  invFun := fun p => match p.1 with
    | Sum.inl b => Sum.inl (e₁.symm (b,p.2))
    | Sum.inr b' => Sum.inr (e₂.symm (b',p.2))
  source := Sum.inl '' e₁.source ∪ Sum.inr '' e₂.source
  target := (fun p : β × γ => (Sum.inl p.1,p.2)) '' e₁.target ∪
    (fun p : β' × γ => (Sum.inr p.1,p.2)) '' e₂.target
  map_source' := by rintro _ (⟨a,ha,rfl⟩ | ⟨a',ha',rfl⟩); · exact Or.inl ⟨e₁ a,e₁.map_source ha,rfl⟩
                    · exact Or.inr ⟨e₂ a',e₂.map_source ha',rfl⟩
  map_target' := by rintro _ (⟨⟨b,c⟩,hb,rfl⟩ | ⟨⟨b',c⟩,hb',rfl⟩); · exact Or.inl ⟨e₁.symm (b,c),e₁.map_target hb,rfl⟩
                    · exact Or.inr ⟨e₂.symm (b',c),e₂.map_target hb',rfl⟩
  left_inv' := by rintro _ (⟨a,ha,rfl⟩ | ⟨a',ha',rfl⟩); · simp [e₁.left_inv ha]
                  · simp [e₂.left_inv ha']
  right_inv' := by rintro _ (⟨⟨b,c⟩,hb,rfl⟩ | ⟨⟨b',c⟩,hb',rfl⟩); · dsimp; rw [e₁.right_inv hb]
                   · dsimp; rw [e₂.right_inv hb']
  open_source := (IsOpenEmbedding.inl.isOpenMap _ e₁.open_source).union
    (IsOpenEmbedding.inr.isOpenMap _ e₂.open_source)
  open_target := ((IsOpenEmbedding.inl.prodMap IsOpenEmbedding.id).isOpenMap _ e₁.open_target).union
    ((IsOpenEmbedding.inr.prodMap IsOpenEmbedding.id).isOpenMap _ e₂.open_target)
  continuousOn_toFun := by
    intro x hx; rcases hx with ⟨a,ha,rfl⟩ | ⟨a',ha',rfl⟩
    · exact (IsOpenEmbedding.inl.continuousAt_iff.mp
        (((continuous_inl.comp continuous_fst).continuousAt.prodMk continuous_snd.continuousAt).comp
          (e₁.continuousOn.continuousAt (e₁.open_source.mem_nhds ha)))).continuousWithinAt
    · exact (IsOpenEmbedding.inr.continuousAt_iff.mp
        (((continuous_inr.comp continuous_fst).continuousAt.prodMk continuous_snd.continuousAt).comp
          (e₂.continuousOn.continuousAt (e₂.open_source.mem_nhds ha')))).continuousWithinAt
  continuousOn_invFun := by
    intro p hp; rcases hp with ⟨⟨b,c⟩,hb,rfl⟩ | ⟨⟨b',c⟩,hb',rfl⟩
    · let pr : (β ⊕ β') × γ → β × γ := Prod.map (Sum.elim id (fun _ => b)) id
      have hpr : ContinuousAt pr (Sum.inl b,c) :=
        ((continuous_id.sumElim continuous_const).prodMap continuous_id).continuousAt
      have h1 : ContinuousAt (fun q => Sum.inl (e₁.symm (pr q)) : (β ⊕ β') × γ → α ⊕ α') (Sum.inl b,c) :=
        continuous_inl.continuousAt.comp
          (ContinuousAt.comp (g := e₁.symm) (f := pr)
            (e₁.continuousOn_symm.continuousAt (e₁.open_target.mem_nhds hb)) hpr)
      apply (h1.congr _).continuousWithinAt
      filter_upwards [(IsOpenEmbedding.inl.isOpen_range.preimage continuous_fst).mem_nhds (mem_range_self b)] with q hq
      obtain ⟨u,hu⟩ := hq; rcases q with ⟨q₁,q₂⟩; dsimp at hu; subst hu; rfl
    · let pr : (β ⊕ β') × γ → β' × γ := Prod.map (Sum.elim (fun _ => b') id) id
      have hpr : ContinuousAt pr (Sum.inr b',c) :=
        ((continuous_const.sumElim continuous_id).prodMap continuous_id).continuousAt
      have h1 : ContinuousAt (fun q => Sum.inr (e₂.symm (pr q)) : (β ⊕ β') × γ → α ⊕ α') (Sum.inr b',c) :=
        continuous_inr.continuousAt.comp
          (ContinuousAt.comp (g := e₂.symm) (f := pr)
            (e₂.continuousOn_symm.continuousAt (e₂.open_target.mem_nhds hb')) hpr)
      apply (h1.congr _).continuousWithinAt
      filter_upwards [(IsOpenEmbedding.inr.isOpen_range.preimage continuous_fst).mem_nhds (mem_range_self b')] with q hq
      obtain ⟨v,hv⟩ := hq; rcases q with ⟨q₁,q₂⟩; dsimp at hv; subst hv; rfl

private def faceSumHomeo {S T FS FT : Set (W U)} (hFS : IsCompact FS) (hFT : IsCompact FT)
    (hd : Disjoint S T) (hFSA : FS ⊆ S) (hFTB : FT ⊆ T) :
    ({x : S | x.val ∈ FS} ⊕ {x : T | x.val ∈ FT}) ≃ₜ
      {x : (S ∪ T : Set (W U)) | x.val ∈ FS ∪ FT} := by
  let e1 : {x : S | x.val ∈ FS} ≃ₜ FS :=
    ⟨⟨fun a => ⟨a.val.val,a.property⟩,fun a => ⟨⟨a.val,hFSA a.property⟩,a.property⟩,fun _ => rfl,fun _ => rfl⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let e2 : {x : T | x.val ∈ FT} ≃ₜ FT :=
    ⟨⟨fun b => ⟨b.val.val,b.property⟩,fun b => ⟨⟨b.val,hFTB b.property⟩,b.property⟩,fun _ => rfl,fun _ => rfl⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let e3 : (FS ∪ FT : Set (W U)) ≃ₜ {x : (S ∪ T : Set (W U)) | x.val ∈ FS ∪ FT} :=
    ⟨⟨fun c => ⟨⟨c.val,c.property.imp (fun h => hFSA h) (fun h => hFTB h)⟩,c.property⟩,
      fun c => ⟨c.val.val,c.property⟩,fun _ => rfl,fun _ => rfl⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  exact (e1.sumCongr e2).trans ((unionHomeo hFS hFT (hd.mono hFSA hFTB)).trans e3)

/-- Disjoint union of two `CollaredFace`s over disjoint compact components. -/
def sumCollaredFace {S T FS FT : Set (W U)} (hS : IsCompact S) (hT : IsCompact T)
    (hFS : IsCompact FS) (hFT : IsCompact FT) (hd : Disjoint S T) (hFSA : FS ⊆ S) (hFTB : FT ⊆ T)
    (pS : CorneredPiece S) (pT : CorneredPiece T)
    (cS : letI := pS.charts; CollaredFace S {x | x.val ∈ FS})
    (cT : letI := pT.charts; CollaredFace T {x | x.val ∈ FT}) :
    letI := (sumCorneredPiece hS hT hd pS pT).charts
    CollaredFace (S ∪ T : Set (W U)) {x | x.val ∈ FS ∪ FT} := by
  letI := pS.charts; letI := pT.charts
  haveI : IsManifold triadModel ∞ S := pS.manifold; haveI : IsManifold triadModel ∞ T := pT.manifold
  letI := cS.charts; letI := cT.charts
  haveI : IsManifold (𝓡∂ 4) ∞ {x : S | x.val ∈ FS} := cS.manifold
  haveI : IsManifold (𝓡∂ 4) ∞ {x : T | x.val ∈ FT} := cT.manifold
  let e := unionHomeo hS hT hd; let eF := faceSumHomeo hFS hFT hd hFSA hFTB
  letI : ChartedSpace Corner5 (S ∪ T : Set (W U)) := (sumCorneredPiece hS hT hd pS pT).charts
  haveI : IsManifold triadModel ∞ (S ∪ T : Set (W U)) := (sumCorneredPiece hS hT hd pS pT).manifold
  letI : ChartedSpace (EuclideanHalfSpace 4) {x : (S ∪ T : Set (W U)) | x.val ∈ FS ∪ FT} :=
    carrierCharts (H := EuclideanHalfSpace 4) eF
  haveI hMF : IsManifold (𝓡∂ 4) ∞ {x : (S ∪ T : Set (W U)) | x.val ∈ FS ∪ FT} := carrier_manifold (𝓡∂ 4) eF
  let hD := carrierDiffeomorph triadModel e; let hDF := carrierDiffeomorph (𝓡∂ 4) eF
  let C0 := sumCollarPartial cS.collar cT.collar
  let col : OpenPartialHomeomorph (S ∪ T : Set (W U))
      ({x : (S ∪ T : Set (W U)) | x.val ∈ FS ∪ FT} × EuclideanHalfSpace 1) :=
    (e.symm.toOpenPartialHomeomorph.trans C0).trans
      (eF.prodCongr (Homeomorph.refl _)).toOpenPartialHomeomorph
  have hval : (Subtype.val : {x : (S ∪ T : Set (W U)) | x.val ∈ FS ∪ FT} → (S ∪ T : Set (W U))) =
      hD ∘ (Sum.map Subtype.val Subtype.val) ∘ hDF.symm := by
    funext x; obtain ⟨z,rfl⟩ := eF.surjective x; apply Subtype.ext
    change (eF z).val.val = (e (Sum.map Subtype.val Subtype.val (eF.symm (eF z)))).val
    rw [eF.symm_apply_apply]; cases z <;> rfl
  have hsm : ContMDiff (𝓡∂ 4) triadModel ∞
      (Subtype.val : {x : (S ∪ T : Set (W U)) | x.val ∈ FS ∪ FT} → (S ∪ T : Set (W U))) := by
    rw [hval]
    exact hD.contMDiff.comp (((ContMDiff.inl.comp cS.smooth).sumElim (ContMDiff.inr.comp cT.smooth)).comp hDF.symm.contMDiff)
  have hC0_fwd : ContMDiffOn triadModel triadModel ∞ C0 C0.source := by
    intro z hz; rcases hz with ⟨a,ha,rfl⟩ | ⟨b,hb,rfl⟩
    · let pr : S ⊕ T → S := Sum.elim id (fun _ => a)
      have h1 : ContMDiffAt triadModel triadModel ∞ (fun w : S ⊕ T => (Sum.inl (cS.collar (pr w)).1,(cS.collar (pr w)).2) :
          S ⊕ T → ({x : S | x.val ∈ FS} ⊕ {x : T | x.val ∈ FT}) × EuclideanHalfSpace 1) (Sum.inl a) :=
        (ContMDiff.inl.prodMap contMDiff_id).contMDiffAt.comp _
          (((cS.forward_smooth a ha).contMDiffAt (cS.collar.open_source.mem_nhds ha)).comp _ ((contMDiff_id.sumElim contMDiff_const) _))
      apply (h1.congr_of_eventuallyEq _).contMDiffWithinAt
      filter_upwards [IsOpenEmbedding.inl.isOpen_range.mem_nhds (mem_range_self a)] with w ⟨u,hu⟩; subst hu; rfl
    · let pr : S ⊕ T → T := Sum.elim (fun _ => b) id
      have h1 : ContMDiffAt triadModel triadModel ∞ (fun w : S ⊕ T => (Sum.inr (cT.collar (pr w)).1,(cT.collar (pr w)).2) :
          S ⊕ T → ({x : S | x.val ∈ FS} ⊕ {x : T | x.val ∈ FT}) × EuclideanHalfSpace 1) (Sum.inr b) :=
        (ContMDiff.inr.prodMap contMDiff_id).contMDiffAt.comp _
          (((cT.forward_smooth b hb).contMDiffAt (cT.collar.open_source.mem_nhds hb)).comp _ ((contMDiff_const.sumElim contMDiff_id) _))
      apply (h1.congr_of_eventuallyEq _).contMDiffWithinAt
      filter_upwards [IsOpenEmbedding.inr.isOpen_range.mem_nhds (mem_range_self b)] with w ⟨v,hv⟩; subst hv; rfl
  have hC0_inv : ContMDiffOn triadModel triadModel ∞ C0.symm C0.target := by
    intro q hq; rcases hq with ⟨⟨a,s⟩,ha,rfl⟩ | ⟨⟨b,s⟩,hb,rfl⟩
    · let pr : ({x : S | x.val ∈ FS} ⊕ {x : T | x.val ∈ FT}) × EuclideanHalfSpace 1 → {x : S | x.val ∈ FS} × EuclideanHalfSpace 1 :=
        Prod.map (Sum.elim id (fun _ => a)) id
      have h1 : ContMDiffAt triadModel triadModel ∞ (fun p => Sum.inl (cS.collar.symm (pr p)) : _ → S ⊕ T) (Sum.inl a,s) :=
        ContMDiff.inl.contMDiffAt.comp (Sum.inl a,s)
          (((cS.inverse_smooth (a,s) ha).contMDiffAt (cS.collar.open_target.mem_nhds ha)).comp
            (Sum.inl a,s) (((contMDiff_id.sumElim contMDiff_const).prodMap contMDiff_id) (Sum.inl a,s)))
      apply (h1.congr_of_eventuallyEq _).contMDiffWithinAt
      filter_upwards [(IsOpenEmbedding.inl.isOpen_range.preimage continuous_fst).mem_nhds (mem_range_self a)] with ⟨p₁,p₂⟩ ⟨u,hu⟩
      dsimp at hu; subst hu; rfl
    · let pr : ({x : S | x.val ∈ FS} ⊕ {x : T | x.val ∈ FT}) × EuclideanHalfSpace 1 → {x : T | x.val ∈ FT} × EuclideanHalfSpace 1 :=
        Prod.map (Sum.elim (fun _ => b) id) id
      have h1 : ContMDiffAt triadModel triadModel ∞ (fun p => Sum.inr (cT.collar.symm (pr p)) : _ → S ⊕ T) (Sum.inr b,s) :=
        ContMDiff.inr.contMDiffAt.comp (Sum.inr b,s)
          (((cT.inverse_smooth (b,s) hb).contMDiffAt (cT.collar.open_target.mem_nhds hb)).comp
            (Sum.inr b,s) (((contMDiff_const.sumElim contMDiff_id).prodMap contMDiff_id) (Sum.inr b,s)))
      apply (h1.congr_of_eventuallyEq _).contMDiffWithinAt
      filter_upwards [(IsOpenEmbedding.inr.isOpen_range.preimage continuous_fst).mem_nhds (mem_range_self b)] with ⟨p₁,p₂⟩ ⟨v,hv⟩
      dsimp at hv; subst hv; rfl
  have hfwd : ContMDiffOn triadModel triadModel ∞ col col.source :=
    (hDF.prodCongr (Diffeomorph.refl (𝓡∂ 1) _ ∞)).contMDiff.comp_contMDiffOn
      (hC0_fwd.comp hD.symm.contMDiff.contMDiffOn (fun _ hx => hx.1.2))
  have hinv : ContMDiffOn triadModel triadModel ∞ col.symm col.target :=
    hD.contMDiff.comp_contMDiffOn (hC0_inv.comp
      (hDF.prodCongr (Diffeomorph.refl (𝓡∂ 1) _ ∞)).symm.contMDiff.contMDiffOn (fun _ hx => hx.2.1))
  let cz := CompactTriadInterface.collarZero
  have hz_in : ∀ a : {x : (S ∪ T : Set (W U)) | x.val ∈ FS ∪ FT}, (a,cz) ∈ col.target := by
    intro a; obtain ⟨z,rfl⟩ := eF.surjective a
    refine ⟨trivial,?_ ,trivial⟩
    change (eF.symm (eF z),cz) ∈ C0.target; rw [eF.symm_apply_apply]
    cases z with
    | inl u => exact Or.inl ⟨(u,cz),cS.zero_in u,rfl⟩
    | inr v => exact Or.inr ⟨(v,cz),cT.zero_in v,rfl⟩
  have hz_eq : ∀ a : {x : (S ∪ T : Set (W U)) | x.val ∈ FS ∪ FT}, col.symm (a,cz) = a.val := by
    intro a; obtain ⟨z,rfl⟩ := eF.surjective a
    apply Subtype.ext
    change (e (C0.symm (eF.symm (eF z),cz))).val = (eF z).val.val; rw [eF.symm_apply_apply]
    cases z with
    | inl u => change (cS.collar.symm (u,cz)).val = u.val.val; rw [cS.zero_eq u]
    | inr v => change (cT.collar.symm (v,cz)).val = v.val.val; rw [cT.zero_eq v]
  have hf_iff : ∀ x ∈ col.source, x.val ∈ FS ∪ FT ↔ (col x).2.val 0 = 0 := by
    intro x hx; obtain ⟨z,rfl⟩ := e.surjective x
    have hz : z ∈ C0.source := by simpa [col,e] using hx.1.2
    cases z with
    | inl a =>
      have ha : a ∈ cS.collar.source := by rcases hz with ⟨u,hu,he⟩ | ⟨_,_,he⟩; · exact Sum.inl.inj he ▸ hu
                                           · cases he
      have hc : (col (e (Sum.inl a))).2 = (cS.collar a).2 := by
        change (C0 (e.symm (e (Sum.inl a)))).2 = (cS.collar a).2; rw [e.symm_apply_apply]; rfl
      rw [hc]; exact (or_iff_left (fun h => disjoint_left.1 hd a.property (hFTB h))).trans (cS.face_iff a ha)
    | inr b =>
      have hb : b ∈ cT.collar.source := by rcases hz with ⟨_,_,he⟩ | ⟨u,hu,he⟩; · cases he
                                           · exact Sum.inr.inj he ▸ hu
      have hc : (col (e (Sum.inr b))).2 = (cT.collar b).2 := by
        change (C0 (e.symm (e (Sum.inr b)))).2 = (cT.collar b).2; rw [e.symm_apply_apply]; rfl
      rw [hc]; exact (or_iff_right (fun h => disjoint_left.1 hd (hFSA h) b.property)).trans (cT.face_iff b hb)
  have htan : ∀ a : {x : (S ∪ T : Set (W U)) | x.val ∈ FS ∪ FT},
      Injective (mfderiv (𝓡∂ 4) triadModel (Subtype.val : _ → (S ∪ T : Set (W U))) a) := by
    intro a
    have ht := hz_in a
    have hs : a.val ∈ col.source := by rw [← hz_eq a]; exact col.map_target ht
    have hc := (hfwd a.val hs).contMDiffAt (col.open_source.mem_nhds hs)
    have he (b : {x : (S ∪ T : Set (W U)) | x.val ∈ FS ∪ FT}) : (col b.val).1 = b := by
      rw [← hz_eq b,col.right_inv (hz_in b)]
    have hm := mfderiv_comp a ((contMDiffAt_fst.comp a.val hc).mdifferentiableAt (by simp))
      ((hsm a).mdifferentiableAt (by simp))
    have hh : (fun b : {x : (S ∪ T : Set (W U)) | x.val ∈ FS ∪ FT} => (col b.val).1) = id := funext he
    change mfderiv (𝓡∂ 4) (𝓡∂ 4) (fun b => (col b.val).1) a = _ at hm
    rw [hh,mfderiv_id] at hm
    intro u v huv
    have h := congrArg (mfderiv triadModel (𝓡∂ 4) (fun x => (col x).1) a.val) huv
    exact (congrArg (fun f => f u) hm).trans (h.trans (congrArg (fun f => f v) hm).symm)
  exact ⟨inferInstance,hMF,hsm,htan,col,hz_in,hz_eq,hf_iff,hfwd,hinv⟩

end Poincare4D.H2N
