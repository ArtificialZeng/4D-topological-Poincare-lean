import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.MultiCoordinateBlock
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.CompactEmbeddingFamily
import Submission.P4D.DifferentialGeometry.Topology.InvarianceOfDomainManifold
import Mathlib.Topology.Connected.Clopen

noncomputable section

/-! The actual index-four handle: compact-open deformation of the original
boundary-fixed cube embeddings. Surjectivity is proved, never assumed. -/
noncomputable section
set_option autoImplicit false
open Set Topology Function
open scoped ContinuousMap
namespace EdwardsKirbyTopHandle

abbrev E4 := Fin 4 → ℝ
def cube : Set E4 := {x | ∀ i, |x i| ≤ 1}
abbrev Q4 := cube

def boundary : Set Q4 := {x | ∃ i, |x.val i| = 1}

theorem mem_cube_iff (x : E4) : x ∈ cube ↔ ‖x‖ ≤ 1 := by
  simp only [cube, mem_ofPred_eq, pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1),
    Real.norm_eq_abs]

theorem isCompact_cube : IsCompact cube := by
  have he : cube = Metric.closedBall (0:E4) 1 := by
    ext x
    simp only [Metric.mem_closedBall, dist_zero_right, mem_cube_iff]
  rw [he]
  exact isCompact_closedBall _ _

instance : CompactSpace Q4 := isCompact_iff_compactSpace.mp isCompact_cube

def zero : Q4 := ⟨0, by intro i; simp⟩
instance : Nonempty Q4 := ⟨zero⟩

theorem boundary_iff (x : Q4) : x ∈ boundary ↔ ‖x.val‖ = 1 := by
  have hle := (mem_cube_iff x.val).mp x.property
  constructor
  · rintro ⟨i,hi⟩
    have hn := norm_le_pi_norm x.val i
    rw [Real.norm_eq_abs,hi] at hn
    exact le_antisymm hle hn
  · intro hx
    by_contra h
    have hlt : ‖x.val‖ < 1 := (pi_norm_lt_iff (by norm_num : (0:ℝ)<1)).mpr (by
      intro i
      rw [Real.norm_eq_abs]
      exact lt_of_le_of_ne (x.property i) (fun hi=>h ⟨i,hi⟩))
    linarith

/-- The original compact-open space: only injection and literal boundary fixation. -/
abbrev Emb4Top := {e : C(Q4,Q4) // Injective e ∧ EqOn e id boundary}

def inclusion : Emb4Top := ⟨ContinuousMap.id Q4,fun _ _ h=>h,fun _ _=>rfl⟩
instance : Nonempty Emb4Top := ⟨inclusion⟩

/-- Proper boundary preimage is a theorem about the original embedding. -/
theorem boundary_preimage_iff (e : Emb4Top) (x : Q4) : e.val x ∈ boundary ↔ x ∈ boundary := by
  constructor
  · intro hx
    have he : e.val (e.val x)=e.val x := e.property.2 hx
    have h := e.property.1 he
    exact h ▸ hx
  · intro hx
    rw [e.property.2 hx]
    exact hx

private def cubeBlock : Q4 ≃ₜ MultiCoordinateBlock.Block Finset.univ :=
  Homeomorph.setCongr (by ext x; simp [cube,MultiCoordinateBlock.carrier])

private def clamp (x : E4) : Q4 := cubeBlock.symm (MultiCoordinateBlock.clamp Finset.univ x)

private theorem continuous_clamp : Continuous clamp :=
  cubeBlock.symm.continuous.comp (MultiCoordinateBlock.continuous_clamp Finset.univ)

private theorem clamp_val (x : Q4) : clamp x.val=x := by
  apply cubeBlock.injective
  change MultiCoordinateBlock.clamp Finset.univ x.val=cubeBlock x
  exact MultiCoordinateBlock.clamp_val Finset.univ (cubeBlock x)

/-- Preliminary identity pasting of an actual embedding, before any inverse exists. -/
private def pasted (e : Emb4Top) (x : E4) : E4 :=
  if ‖x‖≤1 then (e.val (clamp x)).val else x

private theorem pasted_mem (e : Emb4Top) (x : Q4) : pasted e x.val=(e.val x).val := by
  rw [pasted,ite_eq_left ((mem_cube_iff x.val).mp x.property),clamp_val]

private theorem pasted_fixed (e : Emb4Top) {x:E4} (hx:1≤‖x‖) : pasted e x=x := by
  by_cases hm : ‖x‖≤1
  · let y:Q4:=⟨x,(mem_cube_iff x).mpr hm⟩
    rw [pasted_mem e y,e.property.2 ((boundary_iff y).mpr (le_antisymm hm hx))]
    rfl
  · rw [pasted,ite_eq_right hm]

private theorem continuous_pasted : Continuous (fun q:Emb4Top×E4=>pasted q.1 q.2) := by
  have hh : Continuous (fun q:Emb4Top×E4=>(q.1.val (clamp q.2)).val) :=
    continuous_subtype_val.comp (continuous_eval.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_clamp.comp continuous_snd)))
  apply hh.if_le continuous_snd continuous_snd.norm continuous_const
  intro q hq
  let x:Q4:=⟨q.2,(mem_cube_iff q.2).mpr hq.le⟩
  have hx:clamp q.2=x := clamp_val x
  change (q.1.val (clamp q.2)).val=q.2
  rw [hx,q.1.property.2 ((boundary_iff x).mpr hq)]
  rfl

private theorem pasted_injective (e : Emb4Top) : Injective (pasted e) := by
  intro x y h
  by_cases hx:x∈cube
  · let a:Q4:=⟨x,hx⟩
    by_cases hy:y∈cube
    · let b:Q4:=⟨y,hy⟩
      rw [pasted_mem e a,pasted_mem e b] at h
      exact congrArg Subtype.val (e.property.1 (Subtype.ext h))
    · rw [pasted_mem e a,pasted,ite_eq_right (fun hn=>hy ((mem_cube_iff y).mpr hn))] at h
      exact False.elim (hy (h ▸ (e.val a).property))
  · by_cases hy:y∈cube
    · let b:Q4:=⟨y,hy⟩
      rw [pasted_mem e b,pasted,ite_eq_right (fun hn=>hx ((mem_cube_iff x).mpr hn))] at h
      exact False.elim (hx (h.symm ▸ (e.val b).property))
    · simpa only [pasted,ite_eq_right (fun hn=>hx ((mem_cube_iff x).mpr hn)),
        ite_eq_right (fun hn=>hy ((mem_cube_iff y).mpr hn))] using h

private theorem pasted_surjective (e : Emb4Top) : Surjective (pasted e) := by
  have hc:Continuous (pasted e) := continuous_pasted.comp (continuous_const.prodMk continuous_id)
  have hopen:IsOpen (range (pasted e)) := by
    rw [←image_univ]
    exact DifferentialGeometry.Topology.invariance_of_domain_isOpen_image_of_finrank_eq rfl
      isOpen_univ hc.continuousOn (pasted_injective e).injOn
  have he : range (pasted e) = pasted e '' cube ∪ {x:E4 | 1≤‖x‖} := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      by_cases hx:x∈cube
      · exact Or.inl ⟨x,hx,rfl⟩
      · have hn:1≤‖x‖ := le_of_not_ge (fun hm=>hx ((mem_cube_iff x).mpr hm))
        exact Or.inr (by rw [pasted_fixed e hn]; exact hn)
    · rintro (⟨x,hx,rfl⟩|hy)
      · exact mem_range_self x
      · exact ⟨y,pasted_fixed e hy⟩
  have hclosed:IsClosed (range (pasted e)) := by
    rw [he]
    exact (isCompact_cube.image hc).isClosed.union (isClosed_le continuous_const continuous_norm)
  exact range_eq_univ.mp ((show IsClopen (range (pasted e)) from ⟨hclosed,hopen⟩).eq_univ
    (range_nonempty (pasted e)))

/-- Actual surjectivity, obtained on full R4 rather than by IoD on a closed cube. -/
theorem embedding_surjective (e : Emb4Top) : Surjective e.val := by
  intro y
  obtain ⟨x,hx⟩:=pasted_surjective e y.val
  have hm:x∈cube := by
    by_contra hn
    have he:pasted e x=x := pasted_fixed e (le_of_not_ge (fun hm=>hn ((mem_cube_iff x).mpr hm)))
    have hxy:x=y.val := he.symm.trans hx
    exact hn (hxy.symm ▸ y.property)
  exact ⟨⟨x,hm⟩,Subtype.ext ((pasted_mem e ⟨x,hm⟩).symm.trans hx)⟩

/-- The homeomorphism is constructed from the actual embedding's proved surjectivity. -/
def cubeHomeomorph (e : Emb4Top) : Q4 ≃ₜ Q4 :=
  (Equiv.ofBijective e.val ⟨e.property.1,embedding_surjective e⟩).toHomeomorphOfContinuousClosed
    e.val.continuous e.val.continuous.isClosedMap

@[simp] theorem cubeHomeomorph_apply (e : Emb4Top) (x:Q4) : cubeHomeomorph e x=e.val x := rfl

private def evaluation : C(Emb4Top×Q4,Q4) :=
  ⟨fun q=>q.1.val q.2,continuous_eval.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩

private def evaluationImage : C(Emb4Top×Q4,CompactEmbeddingFamily.Image evaluation) := by
  have h : ∀q:Emb4Top×Q4,q∈CompactEmbeddingFamily.Image evaluation := by
    intro q
    obtain ⟨x,hx⟩:=embedding_surjective q.1 q.2
    exact ⟨(q.1,x),Prod.ext rfl hx⟩
  exact ⟨fun q=>⟨q,h q⟩,continuous_id.subtype_mk h⟩

/-- Joint inverse continuity is derived from actual compact-source inversion. -/
theorem continuous_cubeHomeomorph_symm :
    Continuous (fun q:Emb4Top×Q4=>(cubeHomeomorph q.1).symm q.2) := by
  let hf := fun e:Emb4Top=>e.property.1
  have hc := (CompactEmbeddingFamily.inverse evaluation hf).continuous.comp evaluationImage.continuous
  apply hc.congr
  intro q
  apply (cubeHomeomorph q.1).injective
  have ha:=CompactEmbeddingFamily.apply_inverse evaluation hf (evaluationImage q)
  change q.1.val (CompactEmbeddingFamily.inverse evaluation hf (evaluationImage q))=q.2 at ha
  exact ha.trans ((cubeHomeomorph q.1).apply_symm_apply q.2).symm

private def blockHomeomorph (e:Emb4Top) :
    MultiCoordinateBlock.Block Finset.univ ≃ₜ MultiCoordinateBlock.Block Finset.univ :=
  (cubeBlock.symm.trans (cubeHomeomorph e)).trans cubeBlock

private theorem blockHomeomorph_fixed (e:Emb4Top) :
    ∀x,x∈MultiCoordinateBlock.boundary Finset.univ→blockHomeomorph e x=x := by
  intro x hx
  obtain ⟨i,_,hi⟩:=hx
  change cubeBlock (e.val (cubeBlock.symm x))=x
  rw [e.property.2 (show cubeBlock.symm x∈boundary from ⟨i,hi⟩)]
  exact cubeBlock.apply_symm_apply x

/-- The accepted all-coordinate identity extension now consumes a constructed homeomorphism. -/
def whole (e:Emb4Top) : E4 ≃ₜ E4 :=
  MultiCoordinateBlock.identityExtension Finset.univ (blockHomeomorph e) (blockHomeomorph_fixed e)

@[simp] theorem whole_mem (e:Emb4Top) (x:Q4) : whole e x.val=(e.val x).val := by
  change MultiCoordinateBlock.identityExtension Finset.univ (blockHomeomorph e)
    (blockHomeomorph_fixed e) (cubeBlock x).val = _
  rw [MultiCoordinateBlock.identityExtension_mem]
  simp only [blockHomeomorph,Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
  rfl

theorem whole_fixed (e:Emb4Top) {x:E4} (hx:1≤‖x‖) : whole e x=x := by
  by_cases hm:x∈cube
  · let y:Q4:=⟨x,hm⟩
    rw [whole_mem e y,e.property.2 ((boundary_iff y).mpr
      (le_antisymm ((mem_cube_iff x).mp hm) hx))]
    rfl
  · apply (MultiCoordinateBlock.identityExtension_outside Finset.univ
      (blockHomeomorph e) (blockHomeomorph_fixed e) ?_).1
    simpa only [cube,MultiCoordinateBlock.carrier,Finset.mem_univ,forall_true_left] using hm

theorem continuous_whole :
    Continuous (fun q:Emb4Top×E4=>whole q.1 q.2) ∧
    Continuous (fun q:Emb4Top×E4=>(whole q.1).symm q.2) := by
  apply MultiCoordinateBlock.continuous_identityExtension Finset.univ blockHomeomorph
  · exact cubeBlock.continuous.comp (evaluation.continuous.comp
      (continuous_fst.prodMk (cubeBlock.symm.continuous.comp continuous_snd)))
  · exact cubeBlock.continuous.comp (continuous_cubeHomeomorph_symm.comp
      (continuous_fst.prodMk (cubeBlock.symm.continuous.comp continuous_snd)))

private theorem whole_bound (e:Emb4Top) (x:E4) : ‖whole e x-x‖≤2 := by
  simpa only [mul_one] using (whole e).norm_sub_le_of_fixed_outside_ball (by norm_num : (0:ℝ)≤1)
    (fun y hy=>whole_fixed e (by
      simpa only [mem_compl_iff,Metric.mem_ball,dist_zero_right,not_lt] using hy)) x

@[simp] theorem whole_inclusion : whole inclusion=Homeomorph.refl E4 := by
  apply Homeomorph.ext
  intro x
  by_cases hm:x∈cube
  · exact whole_mem inclusion ⟨x,hm⟩
  · exact whole_fixed inclusion (le_of_not_ge (fun hn=>hm ((mem_cube_iff x).mpr hn)))

/-- Literal reversed shrinking Alexander path, including the genuine shrinking seam. -/
def alexander (e:Emb4Top) (t:unitInterval) : E4 ≃ₜ E4 := (whole e).rescale (1-(t:ℝ))

theorem continuous_alexander :
    Continuous (fun q:Emb4Top×unitInterval×E4=>alexander q.1 q.2.1 q.2.2) ∧
    Continuous (fun q:Emb4Top×unitInterval×E4=>(alexander q.1 q.2.1).symm q.2.2) := by
  have ht : Continuous (fun q:Emb4Top×unitInterval×E4=>1-(q.2.1:ℝ)) :=
    continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
  have hc : Continuous (fun q:Emb4Top×ℝ×E4=>(whole q.1).rescale q.2.1 q.2.2) :=
    Homeomorph.continuous_parametric_rescale whole continuous_whole.1 (C:=2) whole_bound
  have hi : Continuous (fun q:Emb4Top×ℝ×E4=>((whole q.1).rescale q.2.1).symm q.2.2) :=
    Homeomorph.continuous_parametric_rescale_symm whole continuous_whole.2 (C:=2) whole_bound
  change Continuous (fun q:Emb4Top×unitInterval×E4=>(whole q.1).rescale (1-(q.2.1:ℝ)) q.2.2) ∧
    Continuous (fun q:Emb4Top×unitInterval×E4=>((whole q.1).rescale (1-(q.2.1:ℝ))).symm q.2.2)
  exact ⟨hc.comp (f:=fun q:Emb4Top×unitInterval×E4=>(q.1,1-(q.2.1:ℝ),q.2.2))
      (continuous_fst.prodMk (ht.prodMk (continuous_snd.comp continuous_snd))),
    hi.comp (f:=fun q:Emb4Top×unitInterval×E4=>(q.1,1-(q.2.1:ℝ),q.2.2))
      (continuous_fst.prodMk (ht.prodMk (continuous_snd.comp continuous_snd)))⟩

private theorem alexander_fixed (e:Emb4Top) (t:unitInterval) {x:E4} (hx:1≤‖x‖) :
    alexander e t x=x := by
  apply (whole e).rescale_eq_self_of_le_norm (fun _ hy=>whole_fixed e hy)
  rw [abs_of_nonneg (sub_nonneg.mpr t.property.2),mul_one]
  exact (sub_le_self _ t.property.1).trans hx

private theorem alexander_mem (e:Emb4Top) (t:unitInterval) (x:Q4) :
    alexander e t x.val∈cube := by
  apply (mem_cube_iff _).mpr
  by_contra hn
  have hfix:=alexander_fixed e t (le_of_not_ge hn)
  have he:alexander e t x.val=x.val := (alexander e t).injective hfix
  exact hn (he.symm ▸ (mem_cube_iff x.val).mp x.property)

/-- Every state is an embedding of the actual original compact cube into itself. -/
def deformationEmbedding (e:Emb4Top) (t:unitInterval) : Emb4Top :=
  ⟨⟨fun x=>⟨alexander e t x.val,alexander_mem e t x⟩,
    ((alexander e t).continuous.comp continuous_subtype_val).subtype_mk _⟩,
    fun _ _ h=>Subtype.ext ((alexander e t).injective (congrArg Subtype.val h)),by
      intro x hx
      apply Subtype.ext
      exact alexander_fixed e t ((boundary_iff x).mp hx).ge⟩

theorem continuous_deformationEmbedding :
    Continuous (fun q:Emb4Top×unitInterval=>deformationEmbedding q.1 q.2) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply Continuous.subtype_mk
  exact continuous_alexander.1.comp
    (f:=fun q:(Emb4Top×unitInterval)×Q4=>(q.1.1,q.1.2,q.2.val))
    ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))

def deformation : C(Emb4Top×unitInterval,Emb4Top) :=
  ⟨fun q=>deformationEmbedding q.1 q.2,continuous_deformationEmbedding⟩

@[simp] theorem deformation_zero (e:Emb4Top) : deformation (e,0)=e := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change (whole e).rescale (1-(0:ℝ)) x.val=(e.val x).val
  simpa only [sub_zero,Homeomorph.rescale_one] using whole_mem e x

@[simp] theorem deformation_one (e:Emb4Top) : deformation (e,1)=inclusion := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change (whole e).rescale (1-(1:ℝ)) x.val=x.val
  simp only [sub_self,Homeomorph.rescale_zero,Homeomorph.refl_apply,id_eq]

@[simp] theorem deformation_inclusion (t:unitInterval) : deformation (inclusion,t)=inclusion := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change (whole inclusion).rescale (1-(t:ℝ)) x.val=x.val
  rw [whole_inclusion,Homeomorph.rescale_refl]
  rfl

/-- The actual k=4,n=0 handle consumer, with arbitrary compact-open neighborhood control. -/
theorem exists_top_index_handle_deformation (Q:TopologicalSpace.Opens Emb4Top)
    (hQ:inclusion∈Q) :
    ∃(P:TopologicalSpace.Opens Emb4Top)(hi:inclusion∈P)(Ψ:C(P×unitInterval,Emb4Top)),
      (∀e,Ψ (e,0)=e.val) ∧
      (∀e,Ψ (e,1)=inclusion) ∧
      (∀e t x,x∈boundary→(Ψ (e,t)).val x=x) ∧
      (∀e t x,(Ψ (e,t)).val x∈boundary↔x∈boundary) ∧
      (∀t,Ψ (⟨inclusion,hi⟩,t)=inclusion) ∧
      (∀e t,Ψ (e,t)∈Q) := by
  let P:TopologicalSpace.Opens Emb4Top :=
    ⟨{e | MapsTo (deformation.curry e) univ Q},
      (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ Q.isOpen).preimage
        deformation.curry.continuous⟩
  have hi:inclusion∈P := by
    intro t _
    change deformation (inclusion,t)∈Q
    rw [deformation_inclusion]
    exact hQ
  let Ψ:C(P×unitInterval,Emb4Top):=deformation.comp
    ⟨fun q=>(q.1.val,q.2),(continuous_subtype_val.comp continuous_fst).prodMk continuous_snd⟩
  refine ⟨P,hi,Ψ,fun e=>deformation_zero e.val,fun e=>deformation_one e.val,
    fun e t x hx=>(Ψ (e,t)).property.2 hx,
    fun e t x=>boundary_preimage_iff (Ψ (e,t)) x,fun t=>deformation_inclusion t,?_⟩
  intro e t
  exact e.property (mem_univ t)

/-- Nonvacuity beyond inclusion: a supported compressed translation moves the cube center. -/
theorem exists_nontrivial_embedding : ∃e:Emb4Top,e≠inclusion := by
  let v:E4:=fun _=>1/2
  have hv:‖v‖≤1 := (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr (by
    intro i
    norm_num [v])
  let τ:E4≃ₜE4:=Homeomorph.addRight v
  have hb:∀x:E4,‖τ x-x‖≤1 := by
    intro x
    change ‖x+v-x‖≤1
    simpa only [add_sub_cancel_left] using hv
  let K:=τ.radialCompactification hb
  let H:=K.rescale (1/2)
  have hf:∀x:E4,1≤‖x‖→H x=x := by
    intro x hx
    apply K.rescale_eq_self_of_le_norm (R:=2) (fun y hy=>
      (τ.radialCompactification_eqOn_compl hb).1 (by
        simpa only [mem_compl_iff,Metric.mem_ball,dist_zero_right,not_lt] using hy))
    norm_num
    exact hx
  have hm:∀x:Q4,H x.val∈cube := by
    intro x
    apply (mem_cube_iff _).mpr
    by_contra hn
    have he:H x.val=x.val := H.injective (hf _ (le_of_not_ge hn))
    exact hn (he.symm ▸ (mem_cube_iff x.val).mp x.property)
  let e:Emb4Top:=⟨⟨fun x=>⟨H x.val,hm x⟩,
    (H.continuous.comp continuous_subtype_val).subtype_mk _⟩,
    fun _ _ h=>Subtype.ext (H.injective (congrArg Subtype.val h)),by
      intro x hx
      exact Subtype.ext (hf x.val ((boundary_iff x).mp hx).ge)⟩
  have hk:K 0=v := by
    change τ.radialCompactification hb (0:E4)=v
    calc
      _=τ 0 := τ.radialCompactification_apply_of_norm_le hb (x:=0) (by norm_num) (by
        change ‖(0:E4)+v‖≤1
        simpa only [zero_add] using hv)
      _=v := zero_add v
  have hmove:(e.val zero).val 0=(1/4:ℝ) := by
    change (K.rescale (1/2) (0:E4)) 0=(1/4:ℝ)
    rw [Homeomorph.rescale_apply_of_ne_zero K (by norm_num),smul_zero,hk]
    norm_num [v]
  refine ⟨e,?_⟩
  intro he
  have hh:=congrArg (fun d:Emb4Top=>(d.val zero).val 0) he
  rw [hmove] at hh
  norm_num [inclusion,zero] at hh

/-- An actual nonconstant boundary-fixed homeomorphism family, with joint inverse continuity. -/
theorem exists_nontrivial_homeomorphism_family :
    ∃A:unitInterval→(Q4≃ₜQ4),
      Continuous (fun q:unitInterval×Q4=>A q.1 q.2) ∧
      Continuous (fun q:unitInterval×Q4=>(A q.1).symm q.2) ∧
      A 0≠Homeomorph.refl Q4 ∧ A 1=Homeomorph.refl Q4 ∧
      ∀t x,x∈boundary→A t x=x := by
  obtain ⟨e,hne⟩:=exists_nontrivial_embedding
  let F:unitInterval→Emb4Top:=fun t=>deformation (e,t)
  have hc:Continuous F := deformation.continuous.comp (continuous_const.prodMk continuous_id)
  let A:unitInterval→(Q4≃ₜQ4):=fun t=>cubeHomeomorph (F t)
  refine ⟨A,?_,?_,?_,?_,?_⟩
  · exact evaluation.continuous.comp ((hc.comp continuous_fst).prodMk continuous_snd)
  · exact continuous_cubeHomeomorph_symm.comp
      ((hc.comp continuous_fst).prodMk continuous_snd)
  · intro h
    apply hne
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    change e.val x=x
    have he:=congrArg (fun H:Q4≃ₜQ4=>H x) h
    simpa only [A,F,cubeHomeomorph_apply,deformation_zero,Homeomorph.refl_apply,id_eq] using he
  · apply Homeomorph.ext
    intro x
    change (deformation (e,1)).val x=x
    rw [deformation_one]
    rfl
  · intro t x hx
    exact (F t).property.2 hx

end EdwardsKirbyTopHandle
