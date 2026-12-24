import Submission.P4D.Port436
import Submission.P4D.AmbientPullback
import Mathlib.Topology.Metrizable.Uniformity

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle
open LashofFormalSpatialGerms LashofFormalRebase

namespace LashofFormalHornRestriction

variable {E M Q : Type*} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace M] [TopologicalSpace Q]
  [ChartedSpace E M] [ChartedSpace E Q]

def nativeHornInclusion (n : ℕ) (i : Fin (n+2)) : C(HornSpatial.horn i,HornSpatial.Simplex (n+1)) :=
  ⟨Subtype.val,continuous_subtype_val⟩

/-- Genuine representative-level lifting, retaining the original ambient τM.
Only X is closed; K and the original representative domains are not replaced. -/
theorem exists_native_representative_extension [TopologicalSpace.MetrizableSpace M]
    {X K : Set M} (hX : IsClosed X) (hXK : X ⊆ K)
    (n : ℕ) (i : Fin (n+2))
    (G : FormalRepresentative (E := E) (HornSpatial.horn i) M Q K)
    (b : FormalRepresentative (E := E) (HornSpatial.Simplex (n+1)) M Q X)
    (hcompat : UniformlyAgree (restrictRepresentative hXK G)
      (b.reparam (nativeHornInclusion n i))) :
    ∃ F : FormalRepresentative (E := E) (HornSpatial.Simplex (n+1)) M Q K,
      UniformlyAgree (F.reparam (nativeHornInclusion n i)) G ∧
      UniformlyAgree (restrictRepresentative hXK F) b := by
  classical
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨W,hXW,hWG,hWb,S,hS,hsS,heS⟩ := hcompat
  let v : C(G.domain,M) := ⟨Subtype.val,continuous_subtype_val⟩
  let ξ := pullback (tangentMicrobundle (E := E) (M := M)) v
  let η := tangentMicrobundle (E := E) (M := Q)
  let U : Set G.domain := Subtype.val ⁻¹' (W : Set M)
  let C : Set G.domain := Subtype.val ⁻¹' X
  have hC : IsClosed C := hX.preimage continuous_subtype_val
  have hU : IsOpen U := W.isOpen.preimage continuous_subtype_val
  have hCU : C ⊆ U := fun _ hx => hXW hx
  let Ψ := toNested (tangentMicrobundle (E := E) (M := M)) η v
    (ContinuousMap.snd : C(HornSpatial.horn i × G.domain,G.domain)) G.base G.map
  let q := HornSpatial.neighbourhoodProjection (HornSpatial.Simplex (n+1)) U
  let j : C(HornSpatial.Simplex (n+1) × U,HornSpatial.Simplex (n+1) × b.domain) :=
    ⟨fun z => (z.1,⟨z.2.val.val,hWb z.2.property⟩),by fun_prop⟩
  let b' := rebaseRepresentative (tangentMicrobundle (E := E) (M := M)) η
    (spatialProjection (HornSpatial.Simplex (n+1)) b.domain) (v.comp q)
    j (fun _ => rfl) b.base b.map
  let Φ := toNested (tangentMicrobundle (E := E) (M := M)) η v q (b.base.comp j) b'
  let L : C(PullbackTotal ξ (HornSpatial.neighbourhoodProjection (HornSpatial.horn i) U),
      FamilyTotal (E := E) (HornSpatial.horn i) M W) :=
    ⟨fun z => ⟨((z.val.1.1,⟨z.val.2.val.1.val,
      (congrArg Subtype.val z.property) ▸ z.val.1.2.property⟩),z.val.2.val.2),
        z.val.2.property⟩,by fun_prop⟩
  have hLsec (p : HornSpatial.horn i) (x : U) :
      L ((pullback ξ (HornSpatial.neighbourhoodProjection (HornSpatial.horn i) U)).sectionMap (p,x)) =
        (FamilyBundle (E := E) (HornSpatial.horn i) M W).sectionMap
          (p,⟨x.val.val,x.property⟩) := by apply Subtype.ext; rfl
  have hcompat' : ∀ z ∈ L ⁻¹' S,
      HornSpatial.overlapToHorn ξ i U z ∈ Ψ.source ∧
      HornSpatial.overlapToSpatial ξ i U z ∈ Φ.source ∧
      Ψ.toFun (HornSpatial.overlapToHorn ξ i U z) = Φ.toFun (HornSpatial.overlapToSpatial ξ i U z) := by
    intro z hz
    have h := heS (L z) hz
    let eH := pullbackCompositionHomeomorph
      (tangentMicrobundle (E := E) (M := M)) v
      (ContinuousMap.snd : C(HornSpatial.horn i × G.domain,G.domain))
    let eU := pullbackCompositionHomeomorph
      (tangentMicrobundle (E := E) (M := M)) v q
    let JB := rebasePoint (tangentMicrobundle (E := E) (M := M))
      (spatialProjection (HornSpatial.Simplex (n+1)) b.domain) (v.comp q) j (fun _ => rfl)
    have hGP : eH (HornSpatial.overlapToHorn ξ i U z) =
        totalInclusion (E := E) hWG (L z) := by
      apply Subtype.ext
      apply Prod.ext
      · apply Prod.ext
        · rfl
        · apply Subtype.ext
          exact congrArg (fun x : G.domain => x.val) z.property
      · rfl
    have hBP : JB (eU (HornSpatial.overlapToSpatial ξ i U z)) =
        parameterTotal (E := E) (nativeHornInclusion n i) b.domain
          (totalInclusion (E := E) hWb (L z)) := by
      apply Subtype.ext
      apply Prod.ext
      · apply Prod.ext
        · rfl
        · apply Subtype.ext
          exact congrArg (fun x : G.domain => x.val) z.property
      · rfl
    change eH (HornSpatial.overlapToHorn ξ i U z) ∈ G.map.source ∧
      JB (eU (HornSpatial.overlapToSpatial ξ i U z)) ∈ b.map.source ∧
      G.map.toFun (eH (HornSpatial.overlapToHorn ξ i U z)) =
        b.map.toFun (JB (eU (HornSpatial.overlapToSpatial ξ i U z)))
    rw [hGP,hBP]
    exact h
  obtain ⟨V,hV,hCV,hVU,f,R,hRH,hRb⟩ :=
    HornSpatial.exists_horn_representative_extension i ξ η C U hC hU hCU
      G.base (b.base.comp j) Ψ Φ (L ⁻¹' S) (hS.preimage L.continuous)
      (fun z => by change L _ ∈ S; rcases z with ⟨p,x⟩; rw [hLsec]; exact hsS _) hcompat'
  let RF := toFlat (tangentMicrobundle (E := E) (M := M)) η v
    (ContinuousMap.snd : C(HornSpatial.Simplex (n+1) × G.domain,G.domain)) f R
  let F : FormalRepresentative (E := E) (HornSpatial.Simplex (n+1)) M Q K :=
    ⟨G.domain,G.contains,f,RF⟩
  refine ⟨F,?_,?_⟩
  · let T := (F.reparam (nativeHornInclusion n i)).map.source
    refine ⟨G.domain,G.contains,le_rfl,le_rfl,T,
      (F.reparam (nativeHornInclusion n i)).map.open_source,
      (F.reparam (nativeHornInclusion n i)).map.section_mem_source,?_⟩
    intro z hz
    rw [totalInclusion_id]
    have h := hRH
      ((pullbackCompositionHomeomorph (tangentMicrobundle (E := E) (M := M)) v
        (ContinuousMap.snd : C(HornSpatial.Simplex (n+1) × G.domain,G.domain))).symm
        (parameterTotal (E := E) (nativeHornInclusion n i) G.domain z)) hz z.val.1.1.property
    exact ⟨hz,h⟩
  · let O : TopologicalSpace.Opens M :=
      ⟨Subtype.val '' V,G.domain.isOpen.isOpenMap_subtype_val _ hV⟩
    have hXO : X ⊆ O := by
      intro x hx
      exact ⟨⟨x,G.contains (hXK hx)⟩,hCV hx,rfl⟩
    have hOG : O ≤ G.domain := by
      rintro x ⟨y,_hy,rfl⟩
      exact y.property
    have hOb : O ≤ b.domain := by
      rintro x ⟨y,hy,rfl⟩
      exact hWb (hVU hy)
    let J := totalInclusion (E := E) (P := HornSpatial.Simplex (n+1)) hOG
    let T := J ⁻¹' RF.source
    refine ⟨O,hXO,hOG,hOb,T,RF.open_source.preimage J.continuous,?_,?_⟩
    · intro z
      change totalInclusion (E := E) hOG ((FamilyBundle (E := E) (HornSpatial.Simplex (n+1)) M O).sectionMap z) ∈ RF.source
      rw [totalInclusion_section]
      exact RF.section_mem_source _
    · intro z hz
      let z' := (pullbackCompositionHomeomorph (tangentMicrobundle (E := E) (M := M)) v
        (ContinuousMap.snd : C(HornSpatial.Simplex (n+1) × G.domain,G.domain))).symm (J z)
      have hx : ξ.projection z'.val.2 ∈ V := by
        obtain ⟨y,hy,he⟩ := z.val.1.2.property
        have he' : y = (J z).val.1.2 := Subtype.ext he
        change (J z).val.1.2 ∈ V
        exact he' ▸ hy
      have h := hRb z' hz hx
      exact ⟨hz,h⟩

/-- Whole native horn lifting on the actual spatial-germ quotient. -/
theorem exists_native_horn_extension [TopologicalSpace.MetrizableSpace M]
    {X K : Set M} (hX : IsClosed X) (hXK : X ⊆ K)
    (n : ℕ) (i : Fin (n+2))
    (G : FormalGerm (E := E) (HornSpatial.horn i) M Q K)
    (b : FormalGerm (E := E) (HornSpatial.Simplex (n+1)) M Q X)
    (hcompat : restrict hXK G = reparam b (nativeHornInclusion n i)) :
    ∃ F : FormalGerm (E := E) (HornSpatial.Simplex (n+1)) M Q K,
      reparam F (nativeHornInclusion n i) = G ∧ restrict hXK F = b := by
  obtain ⟨G,rfl⟩ := exists_representative G
  obtain ⟨b,rfl⟩ := exists_representative b
  have h := (germ_eq_iff _ _).mp hcompat
  obtain ⟨F,hFG,hFb⟩ := exists_native_representative_extension hX hXK n i G b h
  exact ⟨germ F,Quotient.sound hFG,Quotient.sound hFb⟩

end LashofFormalHornRestriction
