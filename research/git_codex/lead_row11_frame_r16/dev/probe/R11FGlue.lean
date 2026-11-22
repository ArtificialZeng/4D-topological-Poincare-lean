import R11FAnnulus

noncomputable section

namespace Poincare4D.R11F

open Set Function Metric Topology
open scoped ContinuousMap unitInterval

abbrev disk (r : ℝ) := closedBall (0 : ℂ) r

private theorem coreNorm {r : ℝ} (z : disk r) : ‖z.val‖ ≤ r :=
  mem_closedBall_zero_iff.mp z.property

def RootRead.innerPoint {r : ℝ} (a : RootRead r) (t : unitInterval) : disk r :=
  ⟨a.root t, mem_closedBall_zero_iff.mpr (a.norm_root t).le⟩

structure CoreShadowInput (S : Type) [TopologicalSpace S] (r : ℝ) where
  root : RootRead r
  core : C(disk r,S)
  core_emb : IsClosedEmbedding core
  shadow : C(unitInterval × unitInterval,S)
  shadow_closed : ∀ s, shadow (s,0) = shadow (s,1)
  shadow_emb : InjOn shadow {st : unitInterval × unitInterval | st.2.val < 1}
  attached : ∀ t, shadow (0,t) = core (root.innerPoint t)
  shadow_off_core : ∀ s t : unitInterval, 0 < s.val → shadow (s,t) ∉ range core

variable {S : Type} [TopologicalSpace S] {r : ℝ} (d : CoreShadowInput S r)

def CoreShadowInput.includeCore (z : disk r) : disk (2 * r) :=
  ⟨z.val,mem_closedBall_zero_iff.mpr ((coreNorm z).trans (by linarith [d.root.positive]))⟩

def annulusInDisk (z : annulus r) : disk (2 * r) :=
  ⟨z.val,mem_closedBall_zero_iff.mpr z.property.2⟩

private def gluedValue (z : disk (2 * r)) : S :=
  if h : ‖z.val‖ ≤ r then d.core ⟨z.val, mem_closedBall_zero_iff.mpr h⟩
  else d.root.shadowOnAnnulus d.shadow d.shadow_closed
    ⟨z.val,⟨(lt_of_not_ge h).le,coreNorm z⟩⟩

private theorem gluedValue_core (z : disk r) :
    gluedValue d (d.includeCore z) = d.core z := by
  have h : ‖(d.includeCore z).val‖ ≤ r := coreNorm z
  simp only [gluedValue,dite_eq_left h]
  rfl

private theorem gluedValue_annulus (z : annulus r) :
    gluedValue d (annulusInDisk z) = d.root.shadowOnAnnulus d.shadow d.shadow_closed z := by
  have hz : r ≤ ‖z.val‖ := z.property.1
  rcases hz.lt_or_eq with h | h
  · have hh : ¬ ‖(annulusInDisk z).val‖ ≤ r := not_le_of_gt h
    simp only [gluedValue,dite_eq_right hh]
    rfl
  · obtain ⟨t,ht⟩ := d.root.covers z.val h.symm
    have hp : d.root.annulusMap (0,t) = z := by
      apply Subtype.ext
      change (1 + ((0 : unitInterval).val : ℂ)) * d.root.root t = z.val
      change (1 + (0 : ℂ)) * d.root.root t = z.val
      simpa using ht
    rw [← hp, d.root.shadowOnAnnulus_eq, d.attached]
    have hx : annulusInDisk (d.root.annulusMap (0,t)) = d.includeCore (d.root.innerPoint t) := by
      apply Subtype.ext
      change (1 + (0 : ℂ)) * d.root.root t = d.root.root t
      simp
    rw [hx,gluedValue_core]

private theorem gluedValue_continuous : Continuous (gluedValue d) := by
  let K : Set (disk (2*r)) := {z | ‖z.val‖ ≤ r}
  let A : Set (disk (2*r)) := {z | r ≤ ‖z.val‖}
  have hcover : K ∪ A = univ := by
    ext z
    exact ⟨fun _ => mem_univ _,fun _ => le_total ‖z.val‖ r⟩
  have hK : ContinuousOn (gluedValue d) K := by
    rw [continuousOn_iff_continuous_domRestrict]
    let f : K → disk r := fun z => ⟨z.val.val,mem_closedBall_zero_iff.mpr z.property⟩
    have hf : Continuous f := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have he : K.domRestrict (gluedValue d) = d.core ∘ f := by
      funext z
      exact gluedValue_core d (f z)
    rw [he]
    exact d.core.continuous.comp hf
  have hA : ContinuousOn (gluedValue d) A := by
    rw [continuousOn_iff_continuous_domRestrict]
    let f : A → annulus r := fun z => ⟨z.val.val,⟨z.property,coreNorm z.val⟩⟩
    have hf : Continuous f := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have he : A.domRestrict (gluedValue d) = d.root.shadowOnAnnulus d.shadow d.shadow_closed ∘ f := by
      funext z
      exact gluedValue_annulus d (f z)
    rw [he]
    exact (d.root.shadowOnAnnulus d.shadow d.shadow_closed).continuous.comp hf
  apply continuousOn_univ.mp
  rw [← hcover]
  exact hK.union_of_isClosed hA (isClosed_le continuous_subtype_val.norm continuous_const)
    (isClosed_le continuous_const continuous_subtype_val.norm)

def CoreShadowInput.glue : C(disk (2*r),S) :=
  ⟨gluedValue d,gluedValue_continuous d⟩

theorem CoreShadowInput.glue_core (z : disk r) : d.glue (d.includeCore z) = d.core z :=
  gluedValue_core d z

theorem CoreShadowInput.glue_shadow (st : unitInterval × unitInterval) :
    d.glue (annulusInDisk (d.root.annulusMap st)) = d.shadow st :=
  (gluedValue_annulus d _).trans (d.root.shadowOnAnnulus_eq _ _ _)

private theorem outer_off_core (z : disk (2*r)) (hz : r < ‖z.val‖) :
    d.glue z ∉ range d.core := by
  let x : annulus r := ⟨z.val,⟨hz.le,coreNorm z⟩⟩
  obtain ⟨st,hst⟩ := d.root.annulusMap_surjective x
  have he : annulusInDisk (d.root.annulusMap st) = z := by rw [hst]; rfl
  have hnorm : (1 + st.1.val) * r = ‖z.val‖ := by
    rw [← d.root.radial_norm]
    exact congrArg (fun u : annulus r => ‖u.val‖) hst
  have ht : 0 < st.1.val := by nlinarith [d.root.positive]
  rw [← he,d.glue_shadow]
  exact d.shadow_off_core st.1 st.2 ht

theorem CoreShadowInput.glue_embedding [T2Space S] : IsClosedEmbedding d.glue := by
  apply d.glue.continuous.isClosedEmbedding
  intro x y he
  by_cases hx : ‖x.val‖ ≤ r
  · have hxCore : d.glue x ∈ range d.core := ⟨⟨x.val,mem_closedBall_zero_iff.mpr hx⟩,
      d.glue_core _ |>.symm⟩
    have hy : ‖y.val‖ ≤ r := le_of_not_gt (fun h => outer_off_core d y h (he ▸ hxCore))
    let ax : disk r := ⟨x.val,mem_closedBall_zero_iff.mpr hx⟩
    let ay : disk r := ⟨y.val,mem_closedBall_zero_iff.mpr hy⟩
    have hax : d.glue x = d.core ax := d.glue_core ax
    have hay : d.glue y = d.core ay := d.glue_core ay
    exact Subtype.ext (congrArg (fun z : disk r => z.val)
      (d.core_emb.injective (hax.symm.trans (he.trans hay))))
  · have hy : r < ‖y.val‖ := by
      by_contra! hy
      have hyCore : d.glue y ∈ range d.core := ⟨⟨y.val,mem_closedBall_zero_iff.mpr hy⟩,
        d.glue_core _ |>.symm⟩
      exact outer_off_core d x (lt_of_not_ge hx) (he.symm ▸ hyCore)
    let a : annulus r := ⟨x.val,⟨(lt_of_not_ge hx).le,coreNorm x⟩⟩
    let b : annulus r := ⟨y.val,⟨hy.le,coreNorm y⟩⟩
    have he' : d.root.shadowOnAnnulus d.shadow d.shadow_closed a =
        d.root.shadowOnAnnulus d.shadow d.shadow_closed b :=
      (gluedValue_annulus d a).symm.trans (he.trans (gluedValue_annulus d b))
    exact Subtype.ext (congrArg (fun z : annulus r => z.val)
      (d.root.shadowOnAnnulus_injective _ _ d.shadow_emb he'))

theorem CoreShadowInput.glue_boundary :
    d.glue '' {z : disk (2*r) | ‖z.val‖ = 2*r} = range (fun t : unitInterval => d.shadow (1,t)) := by
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩
    let x : annulus r := ⟨z.val,⟨by linarith [show ‖z.val‖ = 2*r from hz,d.root.positive],coreNorm z⟩⟩
    obtain ⟨st,hst⟩ := d.root.annulusMap_surjective x
    have he : annulusInDisk (d.root.annulusMap st) = z := by rw [hst]; rfl
    have hnorm : (1 + st.1.val) * r = 2*r := by
      rw [← d.root.radial_norm]
      exact (congrArg (fun u : annulus r => ‖u.val‖) hst).trans hz
    have ht : st.1 = 1 := Subtype.ext (by
      change st.1.val = 1
      nlinarith [d.root.positive,st.1.property.2])
    exact ⟨st.2,by rw [← ht,← he,d.glue_shadow]⟩
  · rintro ⟨t,rfl⟩
    refine ⟨annulusInDisk (d.root.annulusMap (1,t)), ?_, d.glue_shadow (1,t)⟩
    change ‖d.root.radial (1,t)‖ = 2*r
    rw [d.root.radial_norm]
    norm_num

theorem CoreShadowInput.glue_range :
    range d.glue = range d.core ∪ range d.shadow := by
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    by_cases hz : ‖z.val‖ ≤ r
    · exact Or.inl ⟨⟨z.val,mem_closedBall_zero_iff.mpr hz⟩, (d.glue_core _).symm⟩
    · let x : annulus r := ⟨z.val,⟨(lt_of_not_ge hz).le,coreNorm z⟩⟩
      obtain ⟨st,hst⟩ := d.root.annulusMap_surjective x
      have h : annulusInDisk (d.root.annulusMap st) = z := by rw [hst]; rfl
      exact Or.inr ⟨st, (d.glue_shadow st).symm.trans (congrArg d.glue h)⟩
  · rintro (⟨z,rfl⟩ | ⟨st,rfl⟩)
    · exact ⟨d.includeCore z, d.glue_core z⟩
    · exact ⟨annulusInDisk (d.root.annulusMap st), d.glue_shadow st⟩

theorem CoreShadowInput.glue_contacts (sheets : Set S)
    (hcore : Disjoint (range d.core) sheets)
    (hinner : ∀ s t : unitInterval, s.val < 1 → d.shadow (s,t) ∉ sheets)
    (houter : ∀ t : unitInterval, d.shadow (1,t) ∈ sheets) :
    range d.glue ∩ sheets = range (fun t : unitInterval => d.shadow (1,t)) := by
  rw [d.glue_range]
  ext p
  constructor
  · rintro ⟨hc | ⟨⟨s,t⟩,rfl⟩,hp⟩
    · exact (disjoint_left.mp hcore hc hp).elim
    · have hs : s = 1 := Subtype.ext (le_antisymm s.property.2
        (le_of_not_gt (fun hs => hinner s t hs hp)))
      exact ⟨t,congrArg (fun u : unitInterval => d.shadow (u,t)) hs.symm⟩
  · rintro ⟨t,rfl⟩
    exact ⟨Or.inr (mem_range_self (1,t)),houter t⟩

end Poincare4D.R11F
