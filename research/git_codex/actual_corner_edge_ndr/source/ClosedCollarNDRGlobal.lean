import ClosedCollarNDRCoordinates

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualCornerEdgeNDR
open Set Topology Function ContinuousMap unitInterval
variable {Z B : Type*} [TopologicalSpace Z] [TopologicalSpace B]
variable (e : C(Z × I,B)) (he : IsClosedEmbedding e)

def collarMotion (p : I × B) : B := by
  classical
  exact if hb : p.2∈range e then
    let q := he.isEmbedding.toHomeomorph.symm ⟨p.2,hb⟩
    e (q.1,depthMotion (p.1,q.2)) else p.2

def collarDistance (b : B) : I := by
  classical
  exact if hb : b∈range e then
    depthDistance (he.isEmbedding.toHomeomorph.symm ⟨b,hb⟩).2 else 1

theorem collarMotion_chart (s : I) (q : Z × I) :
    collarMotion e he (s,e q)=e (q.1,depthMotion (s,q.2)) := by
  simp [collarMotion,he.isEmbedding.toHomeomorph_symm_apply]

theorem collarDistance_chart (q : Z × I) : collarDistance e he (e q)=depthDistance q.2 := by
  simp [collarDistance,he.isEmbedding.toHomeomorph_symm_apply]

def collarSupport : Set B := e '' {p : Z × I | (p.2:ℝ)≤3/4}

include he in
theorem isClosed_collarSupport : IsClosed (collarSupport e) :=
  he.isClosedMap _ (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)

theorem collarSupport_subset_initial : collarSupport e ⊆ e '' {p : Z × I | (p.2:ℝ)<1} := by
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨p,by dsimp at hp ⊢; linarith,rfl⟩

theorem collarMotion_far (s : I) (b : B) (hb : b∉collarSupport e) : collarMotion e he (s,b)=b := by
  by_cases hu : b∈range e
  · obtain ⟨p,rfl⟩ := hu
    have ht : (3/4:ℝ)≤p.2 := le_of_lt (not_le.mp (fun h=>hb ⟨p,h,rfl⟩))
    rw [collarMotion_chart,depthMotion_far _ _ ht]
  · simp [collarMotion,hu]

theorem collarDistance_far (b : B) (hb : b∉collarSupport e) : collarDistance e he b=1 := by
  by_cases hu : b∈range e
  · obtain ⟨p,rfl⟩ := hu
    have ht : (3/4:ℝ)≤p.2 := le_of_lt (not_le.mp (fun h=>hb ⟨p,h,rfl⟩))
    rw [collarDistance_chart,depthDistance_far _ ht]
  · simp [collarDistance,hu]

theorem continuousOn_collarMotion : ContinuousOn (collarMotion e he) (Prod.snd ⁻¹' range e) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let inv : {p : I × B | p.2∈range e} → Z × I :=
    fun p=>he.isEmbedding.toHomeomorph.symm ⟨p.val.2,p.property⟩
  have hi : Continuous inv := he.isEmbedding.toHomeomorph.symm.continuous.comp
    (continuous_snd.comp continuous_subtype_val |>.subtype_mk _)
  have hc : Continuous (fun p : {p : I × B | p.2∈range e} =>
      e ((inv p).1,depthMotion (p.val.1,(inv p).2))) :=
    e.continuous.comp (hi.fst.prodMk (depthMotion.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk hi.snd)))
  apply hc.congr
  intro p
  change e ((inv p).1,depthMotion (p.val.1,(inv p).2))=collarMotion e he p.val
  unfold collarMotion
  split
  · rfl
  · rename_i h
    exact (h p.property).elim

theorem continuousOn_collarDistance : ContinuousOn (collarDistance e he) (range e) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous (fun b : range e =>
      depthDistance (he.isEmbedding.toHomeomorph.symm b).2) :=
    depthDistance.continuous.comp he.isEmbedding.toHomeomorph.symm.continuous.snd
  apply hc.congr
  intro b
  simp [collarDistance,b.property]

variable (ho : IsOpen (e '' {p : Z × I | (p.2:ℝ)<1}))

include ho in
theorem continuous_collarMotion : Continuous (collarMotion e he) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hu : p.2∈e '' {q : Z × I | (q.2:ℝ)<1}
  · apply (continuousOn_collarMotion e he).continuousAt
    apply Filter.mem_of_superset ((ho.preimage continuous_snd).mem_nhds hu)
    rintro q ⟨z,_,hz⟩
    exact ⟨z,hz⟩
  · have hp : p.2∈(collarSupport e)ᶜ := fun h=>hu (collarSupport_subset_initial e h)
    have hc : ContinuousOn (collarMotion e he) (Prod.snd ⁻¹' (collarSupport e)ᶜ) :=
      continuous_snd.continuousOn.congr (fun q hq=>collarMotion_far e he q.1 q.2 hq)
    exact hc.continuousAt (((isClosed_collarSupport e he).isOpen_compl.preimage continuous_snd).mem_nhds hp)

include ho in
theorem continuous_collarDistance : Continuous (collarDistance e he) := by
  rw [continuous_iff_continuousAt]
  intro b
  by_cases hu : b∈e '' {q : Z × I | (q.2:ℝ)<1}
  · apply (continuousOn_collarDistance e he).continuousAt
    apply Filter.mem_of_superset (ho.mem_nhds hu)
    rintro q ⟨z,_,hz⟩
    exact ⟨z,hz⟩
  · have hb : b∈(collarSupport e)ᶜ := fun h=>hu (collarSupport_subset_initial e h)
    have hc : ContinuousOn (collarDistance e he) (collarSupport e)ᶜ :=
      continuous_const.continuousOn.congr (fun q hq=>collarDistance_far e he q hq)
    exact hc.continuousAt ((isClosed_collarSupport e he).isOpen_compl.mem_nhds hb)

end Poincare4D.ActualCornerEdgeNDR
