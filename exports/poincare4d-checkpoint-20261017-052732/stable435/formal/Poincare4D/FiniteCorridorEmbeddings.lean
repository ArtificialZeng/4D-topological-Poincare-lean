import Poincare4D.FiniteGeneratorCorridor

/-! Actual open outside-piece embeddings from a common, larger corridor.
Distinct finite-index corridor images are disjoint. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteKinkGeneratorTubes
open Set Metric Topology Function GlobalSelfPlumbing
open TwoKinkGeneratorTubes (corridor isOpen_corridor CorridorBase NormalDisk CorridorOutside
  oldOutside isOpenEmbedding_oldOutside port_mem_corridor old_not_mem_hole)
variable {n:ℕ}
abbrev CommonOutside (n:ℕ) := Σ _ : Fin n,CorridorOutside

def translatedBase (k : Fin n) : CorridorBase→FiniteKinkPorts.Base n :=
  fun z=>⟨translation k z,translation_mem_base k z.1.2 z.2⟩

theorem old_mem_base_of_translated (k : Fin n) {z : Plane} (hc : z∈corridor)
    (hz : translation k z∈FiniteKinkPorts.outsideBase n) : z∈GlobalSelfPlumbing.outsideBase := by
  refine ⟨mem_closedBall_zero_iff.mpr ?_,?_⟩
  · exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith [hc.1,hc.2])
  · intro h
    rcases h with h|h
    · exact hz.2 (mem_iUnion.mpr ⟨(k,false),
        (translation_mem_same_hole_iff k false z).mpr (by simpa [GlobalSelfPlumbing.center] using h)⟩)
    · exact hz.2 (mem_iUnion.mpr ⟨(k,true),
        (translation_mem_same_hole_iff k true z).mpr (by simpa [GlobalSelfPlumbing.center] using h)⟩)

theorem isEmbedding_translatedBase (k : Fin n) : IsEmbedding (translatedBase k) := by
  apply (IsEmbedding.of_comp_iff (g:=(Subtype.val : FiniteKinkPorts.Base n→Plane)) IsEmbedding.subtypeVal).mp
  exact (translation k).isEmbedding.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)

theorem range_translatedBase (k : Fin n) : range (translatedBase k)=
    {z : FiniteKinkPorts.Base n | (translation k).symm z∈corridor} := by
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    change (translation k).symm (translation k w)∈corridor
    rw [Homeomorph.symm_apply_apply]
    exact w.2
  · intro hz
    have hw : (translation k).symm z∈GlobalSelfPlumbing.outsideBase :=
      old_mem_base_of_translated k hz (by rw [Homeomorph.apply_symm_apply];exact z.2)
    refine ⟨⟨⟨(translation k).symm z,hw⟩,hz⟩,Subtype.ext ?_⟩
    exact (translation k).apply_symm_apply z

theorem isOpenEmbedding_translatedBase (k : Fin n) : IsOpenEmbedding (translatedBase k) := by
  refine ⟨isEmbedding_translatedBase k,?_⟩
  rw [range_translatedBase]
  exact isOpen_corridor.preimage ((translation k).symm.continuous.comp continuous_subtype_val)

def translatedOutside (k : Fin n) : CorridorOutside→FiniteKinkPorts.Outside n :=
  Prod.map (translatedBase k) id

theorem isOpenEmbedding_translatedOutside (k : Fin n) : IsOpenEmbedding (translatedOutside k) :=
  (isOpenEmbedding_translatedBase k).prodMap IsOpenEmbedding.id

def oldOutsideFamily : CommonOutside n→Σ _ : Fin n,GlobalSelfPlumbing.Outside :=
  Sigma.map id (fun _=>oldOutside)

theorem isOpenEmbedding_oldOutsideFamily : IsOpenEmbedding (oldOutsideFamily (n:=n)) :=
  (Topology.isOpenEmbedding_sigmaMap Function.injective_id).mpr (fun _=>isOpenEmbedding_oldOutside)

def actualOutsideFamily : CommonOutside n→FiniteKinkPorts.Outside n :=
  fun p=>translatedOutside p.1 p.2

theorem injective_actualOutsideFamily : Injective (actualOutsideFamily (n:=n)) := by
  rintro ⟨k,p⟩ ⟨j,q⟩ h
  have he : translation k p.1=translation j q.1 :=
    congrArg (fun a:FiniteKinkPorts.Outside n=>(a.1:Plane)) h
  have hkj:k=j := by
    by_contra hkj
    apply Set.disjoint_left.mp (disjoint_translated_corridors n hkj)
    · exact ⟨(p.1:Plane),p.1.2,rfl⟩
    · exact ⟨(q.1:Plane),q.1.2,he.symm⟩
  subst j
  exact congrArg (Sigma.mk k) ((isOpenEmbedding_translatedOutside k).injective h)

theorem isOpenEmbedding_actualOutsideFamily : IsOpenEmbedding (actualOutsideFamily (n:=n)) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact continuous_sigma (fun k=>(isOpenEmbedding_translatedOutside k).continuous)
  · exact injective_actualOutsideFamily
  · exact isOpenMap_sigma.mpr (fun k=>(isOpenEmbedding_translatedOutside k).isOpenMap)

def commonPort (a : FiniteKinkPorts.Trace n) : CommonOutside n :=
  ⟨a.1.1,(⟨(outsidePorts (a.1.2,a.2)).1,port_mem_corridor a.1.2 a.2.1⟩,a.2.2)⟩

theorem oldOutsideFamily_port (a : FiniteKinkPorts.Trace n) :
    oldOutsideFamily (commonPort a)=⟨a.1.1,outsidePorts (a.1.2,a.2)⟩ := rfl

theorem actualOutsideFamily_port (a : FiniteKinkPorts.Trace n) :
    actualOutsideFamily (commonPort a)=FiniteKinkPorts.outsidePort a := by
  apply Prod.ext
  · apply Subtype.ext
    exact translation_hole a.1.1 a.1.2 a.2.1
  · rfl

end Poincare4D.FiniteKinkGeneratorTubes
