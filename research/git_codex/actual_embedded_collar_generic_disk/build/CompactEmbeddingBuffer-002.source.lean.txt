import LocalCollarInjection

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Classical
namespace Poincare4D.ActualEmbeddedCollarGenericDisk
open WholeWhitneyCollar

/-- Local injection plus injection on a compact set gives a genuinely
injective compact buffer. Remote equal-image pairs are removed with the
compact tube lemma; no noncompact injective-immersion embedding inference. -/
theorem compact_injective_buffer {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (f : Plane→Y) (K G : Set Plane) (hK : IsCompact K) (hG : IsOpen G)
    (hKG : K⊆G) (hf : ContinuousOn f G) (hinj : InjOn f K)
    (hloc : ∀ x∈G, ∃ V : Set Plane, IsOpen V ∧ x∈V ∧ InjOn f V) :
    ∃ V : Set Plane, IsOpen V ∧ K⊆V ∧ IsCompact (closure V) ∧
      closure V⊆G ∧ InjOn f (closure V) := by
  obtain ⟨W,hWo,hKW,hWG,hWc⟩ := exists_open_between_and_isCompact_closure hK hG hKG
  let D := closure W
  have hD : IsCompact D := hWc
  have hlocD : ∀ x : D, ∃ V : Set Plane, IsOpen V ∧ x.val∈V ∧ InjOn f V :=
    fun x=>hloc x.val (hWG x.property)
  choose V hVo hxV hVi using hlocD
  have hcover : D⊆⋃ x : D,V x := fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,hxV _⟩
  obtain ⟨ε,hε,hballs⟩ := lebesgue_number_lemma_of_metric hD hVo hcover
  have hnear : ∀ x∈D, ∀ y∈D, dist x y<ε → f x=f y → x=y := by
    intro x hx y _hy hxy he
    obtain ⟨z,hz⟩ := hballs x hx
    exact hVi z (hz (mem_ball_self hε)) (hz (by simpa only [mem_ball,dist_comm] using hxy)) he
  letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let C : Set (D×D) := {p | ε≤dist p.1.val p.2.val ∧ f p.1.val=f p.2.val}
  have hfd : Continuous (fun x : D=>f x.val) := (hf.mono hWG).restrict
  have hCc : IsCompact C := IsClosed.isCompact
    ((isClosed_le continuous_const ((continuous_subtype_val.comp continuous_fst).dist
      (continuous_subtype_val.comp continuous_snd))).inter
      (isClosed_eq (hfd.comp continuous_fst) (hfd.comp continuous_snd)))
  let R : Set (Plane×Plane) := (fun p : D×D=>(p.1.val,p.2.val)) '' C
  have hR : IsCompact R := hCc.image
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have hKR : K×ˢK⊆Rᶜ := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩ ⟨p,hp,he⟩
    have hpx : p.1.val=x := congrArg Prod.fst he
    have hpy : p.2.val=y := congrArg Prod.snd he
    have heq : f x=f y := by simpa only [hpx,hpy] using hp.2
    have hxy : x=y := hinj hx hy heq
    have hdist : ε≤dist x y := by simpa only [hpx,hpy] using hp.1
    rw [hxy,dist_self] at hdist
    exact (not_le_of_gt hε) hdist
  obtain ⟨U₁,U₂,hU₁,hU₂,hKU₁,hKU₂,hUR⟩ :=
    generalized_tube_lemma hK hK hR.isClosed.isOpen_compl hKR
  let Z := (U₁∩U₂)∩W
  have hZo : IsOpen Z := (hU₁.inter hU₂).inter hWo
  have hKZ : K⊆Z := fun x hx=>⟨⟨hKU₁ hx,hKU₂ hx⟩,hKW hx⟩
  obtain ⟨V,hVo,hKV,hVZ,hVc⟩ := exists_open_between_and_isCompact_closure hK hZo hKZ
  have hVD : closure V⊆D := hVZ.trans (inter_subset_right.trans subset_closure)
  refine ⟨V,hVo,hKV,hVc,hVD.trans hWG,?_⟩
  intro x hx y hy heq
  by_cases hxy : dist x y<ε
  · exact hnear x (hVD hx) y (hVD hy) hxy heq
  · have hRxy : (x,y)∈R := ⟨(⟨x,hVD hx⟩,⟨y,hVD hy⟩),⟨le_of_not_gt hxy,heq⟩,rfl⟩
    exact False.elim (hUR ⟨(hVZ hx).1.1,(hVZ hy).1.2⟩ hRxy)

end Poincare4D.ActualEmbeddedCollarGenericDisk
