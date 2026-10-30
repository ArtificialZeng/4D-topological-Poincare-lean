import PlanarTranslationLocal

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFinitePlanarClosedDiskMotion
open Set Function Metric Filter Topology

theorem TranslationMotion.refl (U : Set ℂ) (p : ℂ) : TranslationMotion U p p := by
  refine ⟨Homeomorph.refl ℂ,∅,isCompact_empty,empty_subset _,?_,?_⟩
  · exact fun _ _ => ⟨rfl,rfl⟩
  · exact Eventually.of_forall (fun _ => by simp)

theorem TranslationMotion.symm {U : Set ℂ} {p q : ℂ} (h : TranslationMotion U p q) :
    TranslationMotion U q p := by
  obtain ⟨F,K,hK,hKU,hfix,hg⟩ := h
  have hFp : F p=q := hg.eq_of_nhds.trans (by abel)
  have hInv : F.symm q=p := by rw [←hFp,F.symm_apply_apply]
  have ht : Tendsto F.symm (𝓝 q) (𝓝 p) := by
    simpa only [hInv] using (show ContinuousAt F.symm q from F.symm.continuous.continuousAt).tendsto
  have hpull := hg.comp_tendsto ht
  refine ⟨F.symm,K,hK,hKU,(fun z hz => ⟨(hfix z hz).2,(hfix z hz).1⟩),?_⟩
  filter_upwards [hpull] with z hz
  have he : F.symm z+(q-p)=z := hz.symm.trans (F.apply_symm_apply z)
  calc
    F.symm z=F.symm z+(q-p)+(p-q) := by abel
    _=z+(p-q) := congrArg (fun x => x+(p-q)) he

theorem TranslationMotion.trans {U : Set ℂ} {p q r : ℂ}
    (h : TranslationMotion U p q) (h' : TranslationMotion U q r) :
    TranslationMotion U p r := by
  obtain ⟨F,K,hK,hKU,hfix,hf⟩ := h
  obtain ⟨G,L,hL,hLU,hgfix,hg⟩ := h'
  have hFp : F p=q := hf.eq_of_nhds.trans (by abel)
  have ht : Tendsto F (𝓝 p) (𝓝 q) := by simpa only [hFp] using (show ContinuousAt F p from F.continuous.continuousAt).tendsto
  have hpull := hg.comp_tendsto ht
  refine ⟨F.trans G,K∪L,hK.union hL,union_subset hKU hLU,?_,?_⟩
  · intro z hz
    have hzK : z∉K := fun h => hz (Or.inl h)
    have hzL : z∉L := fun h => hz (Or.inr h)
    constructor
    · change G (F z)=z
      rw [(hfix z hzK).1,(hgfix z hzL).1]
    · change F.symm (G.symm z)=z
      rw [(hgfix z hzL).2,(hfix z hzK).2]
  · filter_upwards [hf,hpull] with z hfz hgz
    change G (F z)=z+(r-p)
    change G (F z)=F z+(r-q) at hgz
    rw [hgz,hfz]
    abel

/-- A real compact motion is produced from open-room connectivity and local
closed-ball translations. No path or successful assembled motion is assumed. -/
theorem translation_motion_of_preconnected (U : Set ℂ) (hU : IsOpen U)
    (hc : IsPreconnected U) (x y : ℂ) (hx : x∈U) (hy : y∈U) :
    TranslationMotion U x y := by
  let S : Set U := {z | TranslationMotion U x z.val}
  have hopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨V,hV,_,hlocal⟩ := local_translation_motion U hU z.val z.property
    apply Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hV)
    intro w hw
    exact hz.trans (hlocal w.val hw)
  have hclosed : IsClosed S := by
    rw [←isOpen_compl_iff]
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨V,hV,_,hlocal⟩ := local_translation_motion U hU z.val z.property
    apply Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hV)
    intro w hw hwS
    exact hz (hwS.trans (hlocal w.val hw).symm)
  let _ : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hc
  have hne : S.Nonempty := ⟨⟨x,hx⟩,TranslationMotion.refl U x⟩
  have hSuniv : S=univ := IsClopen.eq_univ ⟨hclosed,hopen⟩ hne
  exact (show (⟨y,hy⟩:U)∈S from hSuniv ▸ mem_univ _)

/-- Every finite protected-center corridor is supplied internally. -/
theorem finite_point_translation_motion (R : ℝ) (hR : 0<R) (K : Set ℂ) (hK : K.Finite)
    (x y : ℂ) (hx : x∈ball (0:ℂ) R \ K) (hy : y∈ball (0:ℂ) R \ K) :
    TranslationMotion (ball (0:ℂ) R \ K) x y :=
  translation_motion_of_preconnected _ (isOpen_ball.sdiff hK.isClosed)
    (finite_point_room_preconnected R hR K hK) x y hx hy

end Poincare4D.ActualFinitePlanarClosedDiskMotion
#print axioms Poincare4D.ActualFinitePlanarClosedDiskMotion.finite_point_translation_motion
