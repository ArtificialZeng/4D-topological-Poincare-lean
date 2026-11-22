import R11FLeaves
import R11FGlue

noncomputable section

namespace Poincare4D.R11F

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval
open OriginalCountableMorseDecomposition FiniteBranchingPlumbingTower
open Section10Skeleton H2R5Port H2R5PortBridge
open Poincare4D.H2R5 (BlueprintR21)
open Poincare4D.H3 Poincare4D.H45 Poincare4D.H456

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {R : OriginalRealization U}

section Return
variable {S₀ S₁ : Set (W U)} {T : LevelTree} {ρ : ThreadingRequestR3 R S₀ S₁ T}

def readRoot (hNormal : 0 < GlobalSelfPlumbing.normalRadius)
    (u : C(unitInterval,CoreCassonTarget.OpenAttachingRegion T))
    (hclosed : u 0 = u 1)
    (hn : ∀ t, ((u t).2 : ℂ) = 0)
    (hcover : ∀ z : CoreCassonTarget.OpenAttachingRegion T, (z.2 : ℂ) = 0 → ∃ t, u t = z)
    (hsimple : InjOn u {t : unitInterval | t.val < 1}) : RootRead (rootR T) where
  positive := FiniteKinkPorts.outerRadius_pos _
  root := ⟨fun t => (u t).1.val, (continuous_subtype_val.comp continuous_fst).comp u.continuous⟩
  norm_root := fun t => mem_sphere_zero_iff_norm.mp (u t).1.property
  covers := by
    intro z hz
    let v : CoreCassonTarget.OpenAttachingRegion T :=
      (⟨z,mem_sphere_zero_iff_norm.mpr hz⟩, ⟨0,mem_ball_zero_iff.mpr (by rw [norm_zero]; exact hNormal)⟩)
    obtain ⟨t,ht⟩ := hcover v rfl
    exact ⟨t,congrArg (fun x : CoreCassonTarget.OpenAttachingRegion T => x.1.val) ht⟩
  closed := congrArg (fun x : CoreCassonTarget.OpenAttachingRegion T => x.1.val) hclosed
  simple := by
    intro s hs t ht h
    exact hsimple hs ht (Prod.ext (Subtype.ext h) (Subtype.ext ((hn s).trans (hn t).symm)))

theorem returnedCore_in_tower (c : ReturnedChartR3 ρ) :
    range (returnedCore c) ⊆ range ρ.targetFrame.framed.tower.e := by
  rintro _ ⟨z,rfl⟩
  exact c.returned.in_original_tower (mem_range_self (z,zeroNormal _ ρ.radius_ok.1.le))

/-- The root seam is forced by the exact returned normal coordinates, with the
standard attaching map and the marked six-stage root on this same tower. -/
theorem returnedCore_at_root (c : ReturnedChartR3 ρ)
    (z : CoreCassonTarget.OpenAttachingRegion T) (hz : (z.2 : ℂ) = 0) :
    returnedCore c ⟨z.1.val,sphere_subset_closedBall z.1.property⟩ =
      ρ.targetFrame.framed.tower.e (ThreadingContract.rootOpenIn T z) := by
  let x : ThreadingContract.CompactHandle T ρ.radius :=
    (⟨z.1.val,sphere_subset_closedBall z.1.property⟩,zeroNormal _ ρ.radius_ok.1.le)
  have hcut : ρ.targetFrame.framed.cut < ‖(x.1 : ℂ)‖ := by
    change ρ.targetFrame.framed.cut < ‖(z.1 : ℂ)‖
    rw [mem_sphere_zero_iff_norm.mp z.1.property]
    exact ρ.targetFrame.framed.cut_lt
  let a : ThreadingContract.OpenCollar T ρ.targetFrame.framed.cut :=
    ⟨ThreadingContract.compactInOpen T ρ.radius ρ.radius_ok.2 x,hcut⟩
  have ha : a.val = CoreCassonTarget.standardAttachingMap T z := by
    apply Prod.ext
    · exact Subtype.ext rfl
    · exact Subtype.ext hz.symm
  exact (returned_full_mark c x hcut).trans (ρ.targetFrame.framed.frame_root z a ha)

end Return


section GenericReturn
variable {O : H1.H1Output R} {B : BlueprintR21 O} {F : FlowExportR3 B}
    (Pk : PackageR3 B F)

/-- The embedded core and its actual B-minus shadow, before any assertion that
the combined disk has a prescribed adapted product neighborhood. -/
def bCoreShadowOfReturn (i : ℕ) (j : Fin (Pk.T.Bconstructed (i+1)).count)
    (c : ReturnedChartR3 (Pk.d.base.minusRequest i j)) :
    CoreShadowInput (Pk.T.N (i+1) 7) (rootR ((Pk.T.Bconstructed (i+1)).tree j)) := by
  let att := Pk.d.base.minus_attachment i j
  let ρ := Pk.d.base.minusRequest i j
  let a := readRoot (ρ.radius_ok.1.trans ρ.radius_ok.2) att.root att.root_closed att.root_normal_zero
    att.root_covers att.root_simple
  refine ⟨a, returnedCore c, returnedCore_embedding c, att.shadow, att.shadow_closed, att.shadow_injective,
    ?_, ?_⟩
  · intro t
    exact (att.shadow_root t).trans (returnedCore_at_root c (att.root t) (att.root_normal_zero t)).symm
  · intro s t hs ht
    have hh := returnedCore_in_tower c ht
    change att.shadow (s,t) ∈ range ρ.targetFrame.framed.tower.e at hh
    rw [Pk.d.base.minus_target i j] at hh
    exact att.shadow_off_towers s t hs j hh

/-- The corresponding embedded X core plus its exact post-pass shadow. -/
def xCoreShadowOfReturn (i : ℕ) (j : Fin (Pk.X.XT i).count)
    (c : ReturnedChartR3 (Pk.J.Xrequest i j)) :
    CoreShadowInput (Pk.T.M2 i) (rootR ((Pk.X.XT i).tree j)) := by
  let att := Pk.X.attachment i j
  let ρ := Pk.J.Xrequest i j
  let a := readRoot (ρ.radius_ok.1.trans ρ.radius_ok.2) att.root att.root_closed att.root_normal_zero
    att.root_covers att.root_simple
  refine ⟨a, returnedCore c, returnedCore_embedding c, att.shadow, att.shadow_closed,
    Pk.d.base.Xshadow_injective i j, ?_, ?_⟩
  · intro t
    exact (att.shadow_root t).trans (returnedCore_at_root c (att.root t) (att.root_normal_zero t)).symm
  · intro s t hs ht
    have hh := returnedCore_in_tower c ht
    change att.shadow (s,t) ∈ range (Pk.X.targetFrame i j).framed.tower.e at hh
    rw [Pk.X.target_tower i j] at hh
    exact Pk.d.base.Xshadow_off_towers i j s t hs j hh

/-- This is a pointwise H3/H4 consequence for the real selected B tower. -/
theorem bDisk_embedded_of_return (i : ℕ) (j : Fin (Pk.T.Bconstructed (i+1)).count)
    (c : ReturnedChartR3 (Pk.d.base.minusRequest i j)) :
    IsClosedEmbedding (bCoreShadowOfReturn Pk i j c).glue ∧
    (bCoreShadowOfReturn Pk i j c).glue ''
      {z | ‖(z : ℂ)‖ = 2 * rootR ((Pk.T.Bconstructed (i+1)).tree j)} =
      range (Pk.d.base.minus_attachment i j).loop := by
  let d := bCoreShadowOfReturn Pk i j c
  refine ⟨d.glue_embedding, d.glue_boundary.trans ?_⟩
  exact congrArg range (funext (Pk.d.base.minus_attachment i j).shadow_loop)

theorem xDisk_embedded_of_return (i : ℕ) (j : Fin (Pk.X.XT i).count)
    (c : ReturnedChartR3 (Pk.J.Xrequest i j)) :
    IsClosedEmbedding (xCoreShadowOfReturn Pk i j c).glue ∧
    (xCoreShadowOfReturn Pk i j c).glue ''
      {z | ‖(z : ℂ)‖ = 2 * rootR ((Pk.X.XT i).tree j)} =
      range (Pk.X.attachment i j).loop := by
  let d := xCoreShadowOfReturn Pk i j c
  refine ⟨d.glue_embedding, d.glue_boundary.trans ?_⟩
  exact congrArg range (funext (Pk.X.attachment i j).shadow_loop)

private theorem mem_of_halves {S : Type} (c : unitInterval → S) (A : Set S)
    (h₀ : ∀ t, c (firstHalf t) ∈ A) (h₁ : ∀ t, c (secondHalf t) ∈ A) (t : unitInterval) :
    c t ∈ A := by
  by_cases ht : t.val ≤ 1 / 2
  · let u : unitInterval := ⟨2*t.val,by constructor <;> linarith [t.property.1]⟩
    have he : firstHalf u = t := Subtype.ext (by change (2*t.val)/2 = t.val; ring)
    exact he ▸ h₀ u
  · let u : unitInterval := ⟨2*t.val-1,by constructor <;> linarith [t.property.2]⟩
    have he : secondHalf u = t := Subtype.ext (by change (1+(2*t.val-1))/2 = t.val; ring)
    exact he ▸ h₁ u

/-- The actual B glued disk meets all original sheets precisely on the recorded
Whitney loop. Flatness and the normal product across the shadow are separate. -/
theorem bDisk_contacts_of_return (i : ℕ) (j : Fin (Pk.T.Bconstructed (i+1)).count)
    (c : ReturnedChartR3 (Pk.d.base.minusRequest i j)) :
    range (bCoreShadowOfReturn Pk i j c).glue ∩
      sheetUnion (Pk.a.bsys (i+1)).d (Pk.a.bsys (i+1)).a =
      range (Pk.d.base.minus_attachment i j).loop := by
  let d := bCoreShadowOfReturn Pk i j c
  let b := Pk.a.bsys (i+1)
  let att := Pk.d.base.minus_attachment i j
  let p := b.cover.pair j
  have hcore : Disjoint (range d.core) (sheetUnion b.d b.a) := by
    apply disjoint_left.mpr
    rintro _ ⟨z,rfl⟩
    have ht := returnedCore_in_tower c (mem_range_self z)
    change returnedCore c z ∈ range (Pk.d.base.minusRequest i j).targetFrame.framed.tower.e at ht
    rw [Pk.d.base.minus_target i j] at ht
    obtain ⟨v,hv⟩ := ht
    change returnedCore c z ∉ sheetUnion b.d b.a
    rw [← hv]
    exact b.towers_off_sheets j v
  have hout (t : unitInterval) : d.shadow (1,t) ∈ sheetUnion b.d b.a := by
    change att.shadow (1,t) ∈ sheetUnion b.d b.a
    rw [att.shadow_loop]
    apply mem_of_halves att.loop _ _ _ t
    · intro u
      change att.loop ⟨u.val/2, (firstHalf u).property⟩ ∈ sheetUnion b.d b.a
      rw [att.d_half]
      exact Or.inl ⟨p.k,mem_range_self (p.dArc u)⟩
    · intro u
      have he : secondHalf u = ⟨(u.val+1)/2, by constructor <;> linarith [u.property.1,u.property.2]⟩ :=
        Subtype.ext (by change (1+u.val)/2 = (u.val+1)/2; rw [add_comm 1 u.val])
      rw [he, att.a_half]
      exact Or.inr ⟨p.j,mem_range_self (p.aArc u)⟩
  exact (d.glue_contacts _ hcore att.shadow_off_sheets hout).trans
    (congrArg range (funext att.shadow_loop))

/-- The actual X disk meets all original passed/augmented sheets precisely on
the original excess pair's loop, before the B and X motions. -/
theorem xDisk_contacts_of_return (i : ℕ) (j : Fin (Pk.X.XT i).count)
    (c : ReturnedChartR3 (Pk.J.Xrequest i j)) :
    range (xCoreShadowOfReturn Pk i j c).glue ∩
      ((⋃ k, range (Pk.N.descending i k)) ∪ (⋃ a, range (ascending Pk.T i a))) =
      range (Pk.X.attachment i j).loop := by
  let d := xCoreShadowOfReturn Pk i j c
  let att := Pk.X.attachment i j
  let p := Pk.X.pair i j
  let sheets : Set (Pk.T.M2 i) :=
    (⋃ k, range (Pk.N.descending i k)) ∪ (⋃ a, range (ascending Pk.T i a))
  have hcore : Disjoint (range d.core) sheets := by
    apply disjoint_left.mpr
    rintro _ ⟨z,rfl⟩
    have ht := returnedCore_in_tower c (mem_range_self z)
    change returnedCore c z ∈ range (Pk.X.targetFrame i j).framed.tower.e at ht
    rw [Pk.X.target_tower i j] at ht
    obtain ⟨v,hv⟩ := ht
    change returnedCore c z ∉ sheets
    rw [← hv]
    rintro (hD | hA)
    · obtain ⟨k,hk⟩ := mem_iUnion.mp hD
      exact Pk.d.base.X_off_D i j v k hk
    · obtain ⟨a,ha⟩ := mem_iUnion.mp hA
      exact Pk.d.base.X_off_A i j v a ha
  have hin (s t : unitInterval) (h : s.val < 1) : d.shadow (s,t) ∉ sheets := by
    obtain ⟨hD,hA⟩ := Pk.d.base.Xshadow_off_sheets i j s t h
    rintro (hd | ha)
    · obtain ⟨k,hk⟩ := mem_iUnion.mp hd
      exact hD k hk
    · obtain ⟨a,ha'⟩ := mem_iUnion.mp ha
      exact hA a ha'
  have hout (t : unitInterval) : d.shadow (1,t) ∈ sheets := by
    change att.shadow (1,t) ∈ sheets
    rw [att.shadow_loop]
    apply mem_of_halves att.loop _ _ _ t
    · intro u
      change att.loop ⟨u.val/2, (firstHalf u).property⟩ ∈ sheets
      rw [att.d_half]
      exact Or.inl (mem_iUnion.mpr ⟨p.k,mem_range_self (p.dArc u)⟩)
    · intro u
      have he : secondHalf u = ⟨(u.val+1)/2, by constructor <;> linarith [u.property.1,u.property.2]⟩ :=
        Subtype.ext (by change (1+u.val)/2 = (u.val+1)/2; rw [add_comm 1 u.val])
      rw [he, att.a_half]
      exact Or.inr (mem_iUnion.mpr ⟨p.a,mem_range_self (p.aArc u)⟩)
  exact (d.glue_contacts sheets hcore hin hout).trans (congrArg range (funext att.shadow_loop))

end GenericReturn

variable {O : H1.H1Output R} {B : BlueprintR21 O} {Q : JointExportR4 B}
    (Pk : PackageR4 B Q) (Ho : H4OutputR4 Pk)

/-- Specialization to the frozen H456 H4 return. The per-return construction
also applies when the placement comes from the canonical retained R4 standard. -/
def actualBCoreShadow (i : ℕ) (j : Fin (Pk.toR3.T.Bconstructed (i+1)).count) :
    CoreShadowInput (Pk.toR3.T.N (i+1) 7) (rootR ((Pk.toR3.T.Bconstructed (i+1)).tree j)) :=
  bCoreShadowOfReturn Pk.toR3 i j (Ho.Hm.chosen i j)

def actualXCoreShadow (i : ℕ) (j : Fin (Pk.toR3.X.XT i).count) :
    CoreShadowInput (Pk.toR3.T.M2 i) (rootR ((Pk.toR3.X.XT i).tree j)) :=
  xCoreShadowOfReturn Pk.toR3 i j (Ho.H.Xchosen i j)

theorem actualB_disk_embedded (i : ℕ) (j : Fin (Pk.toR3.T.Bconstructed (i+1)).count) :
    IsClosedEmbedding (actualBCoreShadow Pk Ho i j).glue ∧
    (actualBCoreShadow Pk Ho i j).glue ''
      {z | ‖(z : ℂ)‖ = 2 * rootR ((Pk.toR3.T.Bconstructed (i+1)).tree j)} =
      range (bRead Pk i j).loop :=
  bDisk_embedded_of_return Pk.toR3 i j (Ho.Hm.chosen i j)

theorem actualX_disk_embedded (i : ℕ) (j : Fin (Pk.toR3.X.XT i).count) :
    IsClosedEmbedding (actualXCoreShadow Pk Ho i j).glue ∧
    (actualXCoreShadow Pk Ho i j).glue ''
      {z | ‖(z : ℂ)‖ = 2 * rootR ((Pk.toR3.X.XT i).tree j)} =
      range (xRead Pk i j).loop :=
  xDisk_embedded_of_return Pk.toR3 i j (Ho.H.Xchosen i j)

theorem actualB_disk_contacts (i : ℕ) (j : Fin (Pk.toR3.T.Bconstructed (i+1)).count) :
    range (actualBCoreShadow Pk Ho i j).glue ∩
      sheetUnion (Pk.toR3.a.bsys (i+1)).d (Pk.toR3.a.bsys (i+1)).a =
      range (bRead Pk i j).loop :=
  bDisk_contacts_of_return Pk.toR3 i j (Ho.Hm.chosen i j)

theorem actualX_disk_contacts (i : ℕ) (j : Fin (Pk.toR3.X.XT i).count) :
    range (actualXCoreShadow Pk Ho i j).glue ∩
      ((⋃ k, range (Pk.toR3.N.descending i k)) ∪ (⋃ a, range (ascending Pk.toR3.T i a))) =
      range (xRead Pk i j).loop :=
  xDisk_contacts_of_return Pk.toR3 i j (Ho.H.Xchosen i j)

end Poincare4D.R11F
