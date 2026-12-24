import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.ParametricOpenEmbedding
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.BundleMapRepresentatives

noncomputable section

/-! Milnor 6.4 for actual microbundle representatives. A representative is
only shrunk near the entire section; no chart or openness away from that
section is silently assumed. -/

noncomputable section
set_option autoImplicit false
open Set Topology Function
open scoped ContinuousMap
namespace PunctureSmoothing.Microbundle

variable {E B T T' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace B] [TopologicalSpace T] [TopologicalSpace T']
  {ξ : Microbundle E B T} {η : Microbundle E B T'}

private theorem isOpen_image_in_charts
    (F : BundleMapRepresentative ξ η (ContinuousMap.id B))
    (c : OpenPartialHomeomorph T (B×E)) (d : OpenPartialHomeomorph T' (B×E))
    (hcproj : ∀z∈c.source,(c z).1=ξ.projection z)
    (hdproj : ∀z∈d.source,(d z).1=η.projection z)
    {Q : Set T} (hQ : IsOpen Q) (hQF : Q⊆F.source) (hQc : Q⊆c.source)
    (hQd : ∀z∈Q,F.toFun z∈d.source) : IsOpen (F.toFun '' Q) := by
  let D : Set (B×E) := c.target ∩ c.symm ⁻¹' Q
  let k : B×E→B×E := fun q=>d (F.toFun (c.symm q))
  have hD : IsOpen D := c.isOpen_inter_preimage_symm hQ
  have hcD (q : B×E) (hq : q∈D) : c.symm q∈c.source := c.map_target hq.1
  have hdD (q : B×E) (hq : q∈D) : F.toFun (c.symm q)∈d.source := hQd _ hq.2
  have hk : ContinuousOn k D := d.continuousOn.comp
    (F.continuousOn_toFun.comp (c.continuousOn_symm.mono inter_subset_left)
      (fun q hq=>hQF hq.2)) hdD
  have hbase (q : B×E) (hq : q∈D) : (k q).1=q.1 := by
    calc
      (k q).1=η.projection (F.toFun (c.symm q)) := hdproj _ (hdD q hq)
      _ = ξ.projection (c.symm q) := F.projection_eq _ (hQF hq.2)
      _ = (c (c.symm q)).1 := (hcproj _ (hcD q hq)).symm
      _ = q.1 := congrArg Prod.fst (c.right_inv hq.1)
  have hkinj : InjOn k D := by
    intro q hq r hr he
    apply c.symm.injOn hq.1 hr.1
    apply F.injOn_of_injective_base Function.injective_id (hQF hq.2) (hQF hr.2)
    exact d.injOn (hdD q hq) (hdD r hr) he
  have hopen : IsOpen (k '' D) := isOpen_image_of_fiberwise_injective hD hk hbase (by
    intro b x hx y hy he
    have hxy : k (b,x)=k (b,y) :=
      Prod.ext ((hbase (b,x) hx).trans (hbase (b,y) hy).symm) he
    exact congrArg Prod.snd (hkinj hx hy hxy))
  have himage : F.toFun '' Q = d.source ∩ d ⁻¹' (k '' D) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨hQd x hx,c x,⟨c.map_source (hQc hx),?_⟩,?_⟩
      · change c.symm (c x)∈Q
        simpa only [c.left_inv (hQc hx)] using hx
      · change d (F.toFun (c.symm (c x)))=d (F.toFun x)
        rw [c.left_inv (hQc hx)]
    · rintro ⟨hz,q,hq,he⟩
      exact ⟨c.symm q,hq.2,d.injOn (hdD q hq) hz he⟩
  rw [himage]
  exact d.isOpen_inter_preimage hopen

namespace BundleMapRepresentative

/-- A genuine open restriction near the ENTIRE section. Its openness is
produced in actual microbundle charts using parametric invariance of domain.
Nothing is required of the original representative away from this restriction. -/
theorem exists_open_restriction_of_identity_base
    (F : BundleMapRepresentative ξ η (ContinuousMap.id B)) :
    ∃U : Set T, IsOpen U ∧ U⊆F.source ∧
      (∀b,ξ.sectionMap b∈U) ∧ IsOpenMap (U.domRestrict F.toFun) := by
  classical
  choose A c hAb hcs hcb hcproj hcsection hctarget using ξ.localChart
  choose A' d hAb' hds hdb hdproj hdsection hdtarget using η.localChart
  let piece (b : B) : Set T := (F.source ∩ (c b).source) ∩ F.toFun ⁻¹' (d b).source
  have hpiece (b : B) : IsOpen (piece b) :=
    (F.continuousOn_toFun.mono inter_subset_left).isOpen_inter_preimage
      (F.open_source.inter (c b).open_source) (d b).open_source
  let U := ⋃b,piece b
  have hU : IsOpen U := isOpen_iUnion hpiece
  have hUF : U⊆F.source := iUnion_subset (fun b=>fun z hz=>hz.1.1)
  have hs (b : B) : ξ.sectionMap b∈U := by
    apply mem_iUnion.mpr
    refine ⟨b,⟨F.section_mem_source b,hcs b b (hAb b)⟩,?_⟩
    change F.toFun (ξ.sectionMap b)∈(d b).source
    rw [F.map_section]
    exact hds b b (hAb' b)
  refine ⟨U,hU,hUF,hs,?_⟩
  intro S hS
  let Q : Set T := Subtype.val '' S
  have hQ : IsOpen Q := hU.isOpenMap_subtype_val S hS
  have hQU : Q⊆U := by rintro z ⟨p,_,rfl⟩;exact p.property
  have hcover : Q=⋃b,Q∩piece b := by
    ext z
    constructor
    · intro hz
      obtain ⟨b,hb⟩ := mem_iUnion.mp (hQU hz)
      exact mem_iUnion.mpr ⟨b,hz,hb⟩
    · intro hz
      obtain ⟨b,hb⟩ := mem_iUnion.mp hz
      exact hb.1
  have he : U.domRestrict F.toFun '' S = F.toFun '' Q := by
    rw [← image_comp]
    rfl
  rw [he,hcover,image_iUnion]
  apply isOpen_iUnion
  intro b
  exact isOpen_image_in_charts F (c b) (d b) (hcproj b) (hdproj b)
    (hQ.inter (hpiece b)) (fun z hz=>hz.2.1.1) (fun z hz=>hz.2.1.2)
    (fun z hz=>hz.2.2)

/-- Milnor Lemma 6.4, with an actual chosen germ equivalence as output. No
openness certificate is an input: the preceding theorem constructs it after
shrinking the original representative near every section point. -/
def toGermEquivOfIdentityBase
    (F : BundleMapRepresentative ξ η (ContinuousMap.id B)) : GermEquiv ξ η := by
  classical
  let U := Classical.choose F.exists_open_restriction_of_identity_base
  have h := Classical.choose_spec F.exists_open_restriction_of_identity_base
  exact (F.restrict U h.1 h.2.1 h.2.2.1).toGermEquivOfOpen h.2.2.2

end BundleMapRepresentative
end PunctureSmoothing.Microbundle
