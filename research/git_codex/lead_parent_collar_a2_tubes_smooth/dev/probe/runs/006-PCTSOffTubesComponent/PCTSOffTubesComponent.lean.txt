import PCA2MainS

noncomputable section
set_option autoImplicit false
open Set Metric
namespace Poincare4D.ParentCollarLead
namespace PCTS
open ThreeStageSmoothAtlas PCA2
open GlobalSelfPlumbing (normalRadius portRadius)

/-- The actual point lifts to the original common component with the given label. -/
def HasLabel {n : ℕ} (sign : Fin n → Bool) (k : Fin n)
    (p : FiniteKinkPlumbing.Space sign) : Prop :=
  ∃ c : FiniteKinkGeneratorTubes.CommonSpace sign,
    FiniteKinkGeneratorTubes.actualMap sign c = p ∧
    (FiniteKinkGeneratorTubes.oldMap sign c).1 = k

theorem local_hasLabel {n : ℕ} (sign : Fin n → Bool) (k : Fin n)
    (p : GlobalSelfPlumbing.LocalPatch (sign k)) :
    HasLabel sign k (FiniteKinkPlumbing.localInclusion sign k p) := by
  exact ⟨_, FiniteKinkGeneratorTubes.actualMap_local sign k p, rfl⟩

theorem attach_hasLabel {n : ℕ} (sign : Fin n → Bool) (count : Fin n → ℕ)
    (k : Fin n) (a : FiniteKinkPorts.OuterTorus (count k)) :
    HasLabel sign k (CoreFramedTubeBridge.explicitAttachMap sign count k a) := by
  refine ⟨_, rfl, ?_⟩
  rw [ExplicitFiniteGeneratorTubes.coordinateLift_spec,
    ExplicitFiniteGeneratorTubes.oldTube_apply]

theorem eq_label {n : ℕ} (sign : Fin n → Bool) {k k' : Fin n}
    {p p' : FiniteKinkPlumbing.Space sign} (hp : HasLabel sign k p)
    (hp' : HasLabel sign k' p') (he : p = p') : k = k' := by
  obtain ⟨c, hc, hk⟩ := hp
  obtain ⟨c', hc', hk'⟩ := hp'
  have hec := (FiniteKinkGeneratorTubes.isOpenEmbedding_actualMap sign).injective
    (hc.trans (he.trans hc'.symm))
  exact hk.symm.trans ((congrArg (fun x => (FiniteKinkGeneratorTubes.oldMap sign x).1) hec).trans hk')

theorem outside_hasLabel {n : ℕ} (sign : Fin n → Bool) (k : Fin n)
    (o : FiniteKinkPorts.Outside n)
    (hc : (FiniteKinkGeneratorTubes.translation k).symm (o.1 : ℂ) ∈ TwoKinkGeneratorTubes.corridor) :
    HasLabel sign k (FiniteKinkPlumbing.outsideInclusion sign o) := by
  let z := (FiniteKinkGeneratorTubes.translation k).symm (o.1 : ℂ)
  have hz : z ∈ GlobalSelfPlumbing.outsideBase :=
    FiniteKinkGeneratorTubes.old_mem_base_of_translated k hc (by simpa [z] using o.1.2)
  let v : TwoKinkGeneratorTubes.CorridorOutside := (⟨⟨z, hz⟩, hc⟩, o.2)
  have hv : FiniteKinkGeneratorTubes.translatedOutside k v = o := by
    apply Prod.ext
    · apply Subtype.ext
      exact (FiniteKinkGeneratorTubes.translation k).apply_symm_apply (o.1 : ℂ)
    · rfl
  refine ⟨DifferentialGeometry.Topology.adjunctionLower (i := FiniteKinkPlumbing.localPorts sign) FiniteKinkGeneratorTubes.commonPort ⟨k,v⟩, ?_, rfl⟩
  exact (FiniteKinkGeneratorTubes.actualMap_outside sign k v).trans (congrArg _ hv)

theorem near_port_corridor {n : ℕ} (k : Fin n) (j : Bool) (b : ℂ)
    (hb : dist b (FiniteKinkPorts.center (k,j)) < 3/8) :
    (FiniteKinkGeneratorTubes.translation k).symm b ∈ TwoKinkGeneratorTubes.corridor := by
  rw [dist_eq_norm] at hb
  have hr := (Complex.abs_re_le_norm (b - FiniteKinkPorts.center (k,j))).trans_lt hb
  have hi := (Complex.abs_im_le_norm (b - FiniteKinkPorts.center (k,j))).trans_lt hb
  have he : (FiniteKinkGeneratorTubes.translation k).symm b = b - FiniteKinkGeneratorTubes.blockCenter k := by
    apply (FiniteKinkGeneratorTubes.translation k).injective
    rw [Homeomorph.apply_symm_apply]
    change b = FiniteKinkGeneratorTubes.blockCenter k + (b - FiniteKinkGeneratorTubes.blockCenter k)
    abel
  rw [he]
  change |(b - FiniteKinkGeneratorTubes.blockCenter k).re| < 11/8 ∧
    |(b - FiniteKinkGeneratorTubes.blockCenter k).im| < 1/2
  rw [← FiniteKinkGeneratorTubes.center_formula k j] at hr hi
  have him : (FiniteKinkGeneratorTubes.blockCenter k).im = 0 := by
    simp [FiniteKinkGeneratorTubes.blockCenter]
  cases j <;> simp only [GlobalSelfPlumbing.center, Bool.false_eq_true, ↓reduceIte,
    Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, him] at *
  all_goals constructor <;> apply abs_lt.mpr <;> obtain ⟨_, _⟩ := abs_lt.mp hr <;>
    obtain ⟨_, _⟩ := abs_lt.mp hi <;> constructor <;> linarith

theorem cdisk_hasLabel {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (j : Bool)
    (p : cReg (k,j)) (hb : dist (p : ℂ × ℂ).1 (FiniteKinkPorts.center (k,j)) < 3/8) :
    HasLabel sign k (cdisk sign (k,j) p) := by
  unfold cdisk
  split_ifs
  · exact outside_hasLabel sign k _ (near_port_corridor k j _ hb)
  · exact local_hasLabel sign k _

end PCTS
end Poincare4D.ParentCollarLead
