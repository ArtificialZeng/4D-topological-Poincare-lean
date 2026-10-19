import Poincare4D.GeneratorCorridor

/-! Actual open outside-piece embeddings from a common, larger corridor.
The new images for the two kink indices are disjoint. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoKinkGeneratorTubes
open Set Metric Topology Function GlobalSelfPlumbing
abbrev CorridorBase := {z : GlobalSelfPlumbing.outsideBase | (z:Plane)∈corridor}
abbrev NormalDisk := closedBall (0:Plane) normalRadius
abbrev CorridorOutside := CorridorBase×NormalDisk
abbrev CommonOutside := Σ _ : Bool,CorridorOutside

def oldBase : CorridorBase→GlobalSelfPlumbing.outsideBase := Subtype.val

theorem isOpenEmbedding_oldBase : IsOpenEmbedding oldBase :=
  (isOpen_corridor.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal

def compressedBase (k : Bool) : CorridorBase→TwoKinkPorts.Base :=
  fun z=>⟨shiftedCompression k z,shiftedCompression_mem_base k z.1.2 z.2⟩

theorem old_mem_base_of_compressed (k : Bool) {z : Plane} (hc : z∈corridor)
    (hz : shiftedCompression k z∈TwoKinkPorts.outsideBase) : z∈GlobalSelfPlumbing.outsideBase := by
  refine ⟨mem_closedBall_zero_iff.mpr ?_,?_⟩
  · exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith [hc.1,hc.2])
  · rintro (h|h)
    · have ho := (shiftedCompression_mem_same_hole_iff k false z).mpr (by simpa [GlobalSelfPlumbing.center] using h)
      exact hz.2 (mem_iUnion.mpr ⟨(k,true),ho⟩)
    · have ho := (shiftedCompression_mem_same_hole_iff k true z).mpr (by simpa [GlobalSelfPlumbing.center] using h)
      exact hz.2 (mem_iUnion.mpr ⟨(k,false),ho⟩)

theorem isEmbedding_compressedBase (k : Bool) : IsEmbedding (compressedBase k) := by
  apply (IsEmbedding.of_comp_iff (g:=(Subtype.val : TwoKinkPorts.Base→Plane)) IsEmbedding.subtypeVal).mp
  exact (shiftedCompression k).isEmbedding.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)

theorem range_compressedBase (k : Bool) : range (compressedBase k)=
    {z : TwoKinkPorts.Base | (shiftedCompression k).symm z∈corridor} := by
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    change (shiftedCompression k).symm (shiftedCompression k w)∈corridor
    rw [Homeomorph.symm_apply_apply]
    exact w.2
  · intro hz
    have hw : (shiftedCompression k).symm z∈GlobalSelfPlumbing.outsideBase :=
      old_mem_base_of_compressed k hz (by rw [Homeomorph.apply_symm_apply];exact z.2)
    refine ⟨⟨⟨(shiftedCompression k).symm z,hw⟩,hz⟩,Subtype.ext ?_⟩
    exact (shiftedCompression k).apply_symm_apply z

theorem isOpenEmbedding_compressedBase (k : Bool) : IsOpenEmbedding (compressedBase k) := by
  refine ⟨isEmbedding_compressedBase k,?_⟩
  rw [range_compressedBase]
  exact isOpen_corridor.preimage ((shiftedCompression k).symm.continuous.comp continuous_subtype_val)

def oldOutside : CorridorOutside→GlobalSelfPlumbing.Outside := Prod.map oldBase id

theorem isOpenEmbedding_oldOutside : IsOpenEmbedding oldOutside :=
  isOpenEmbedding_oldBase.prodMap IsOpenEmbedding.id

def compressedOutside (k : Bool) : CorridorOutside→TwoKinkPorts.Outside :=
  Prod.map (compressedBase k) id

theorem isOpenEmbedding_compressedOutside (k : Bool) : IsOpenEmbedding (compressedOutside k) :=
  (isOpenEmbedding_compressedBase k).prodMap IsOpenEmbedding.id

def oldOutsideFamily : CommonOutside→Σ _ : Bool,GlobalSelfPlumbing.Outside :=
  Sigma.map id (fun _=>oldOutside)

theorem isOpenEmbedding_oldOutsideFamily : IsOpenEmbedding oldOutsideFamily :=
  (Topology.isOpenEmbedding_sigmaMap Function.injective_id).mpr (fun _=>isOpenEmbedding_oldOutside)

def actualOutsideFamily : CommonOutside→TwoKinkPorts.Outside :=
  fun p=>compressedOutside p.1 p.2

theorem injective_actualOutsideFamily : Injective actualOutsideFamily := by
  rintro ⟨k,p⟩ ⟨j,q⟩ h
  have he : shiftedCompression k p.1=shiftedCompression j q.1 :=
    congrArg (fun a:TwoKinkPorts.Outside=>(a.1:Plane)) h
  have hkj:k=j := by
    by_contra hkj
    apply Set.disjoint_left.mp (disjoint_shifted_corridors hkj)
    · exact ⟨(p.1:Plane),p.1.2,rfl⟩
    · exact ⟨(q.1:Plane),q.1.2,he.symm⟩
  subst j
  exact congrArg (Sigma.mk k) ((isOpenEmbedding_compressedOutside k).injective h)

theorem isOpenEmbedding_actualOutsideFamily : IsOpenEmbedding actualOutsideFamily := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact continuous_sigma (fun k=>(isOpenEmbedding_compressedOutside k).continuous)
  · exact injective_actualOutsideFamily
  · exact isOpenMap_sigma.mpr (fun k=>(isOpenEmbedding_compressedOutside k).isOpenMap)

theorem port_mem_corridor (b : Bool) (z : sphere (0:Plane) portRadius) :
    GlobalSelfPlumbing.center b+(z:Plane)∈corridor := by
  have hz := mem_sphere_zero_iff_norm.mp z.2
  have hr := Complex.abs_re_le_norm (z:Plane)
  have hi := Complex.abs_im_le_norm (z:Plane)
  rw [hz] at hr hi
  have hb := abs_add_le (GlobalSelfPlumbing.center b).re (z:Plane).re
  have hc : |(GlobalSelfPlumbing.center b).re|=1 := by cases b <;> norm_num [GlobalSelfPlumbing.center]
  have hc' : (GlobalSelfPlumbing.center b).im=0 := by cases b <;> simp [GlobalSelfPlumbing.center]
  constructor
  · change |(GlobalSelfPlumbing.center b).re+(z:Plane).re|<11/8
    rw [hc] at hb
    norm_num [portRadius] at hr
    linarith
  · change |(GlobalSelfPlumbing.center b).im+(z:Plane).im|<1/2
    rw [hc',zero_add]
    norm_num [portRadius] at hi
    linarith

def commonPort (a : TwoKinkPorts.Trace) : CommonOutside :=
  ⟨a.1.1,(⟨(outsidePorts (a.1.2,a.2)).1,port_mem_corridor a.1.2 a.2.1⟩,a.2.2)⟩

theorem oldOutsideFamily_port (a : TwoKinkPorts.Trace) :
    oldOutsideFamily (commonPort a)=⟨a.1.1,outsidePorts (a.1.2,a.2)⟩ := rfl

theorem actualOutsideFamily_port (a : TwoKinkPorts.Trace) :
    actualOutsideFamily (commonPort a)=TwoKinkPorts.outsidePort ⟨(a.1.1,!a.1.2),a.2⟩ := by
  apply Prod.ext
  · apply Subtype.ext
    exact shiftedCompression_hole a.1.1 a.1.2 a.2.1 (mem_sphere_zero_iff_norm.mp a.2.1.2).le
  · rfl

end Poincare4D.TwoKinkGeneratorTubes
