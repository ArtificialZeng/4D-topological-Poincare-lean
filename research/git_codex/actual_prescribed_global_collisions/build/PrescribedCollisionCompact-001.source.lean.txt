import PrescribedCollisionLocal

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualPrescribedGlobalCollisions
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualPrescribedThickeningNextSpec

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ→X} {S O : Set ℂ} {u : ∀ z:ℂ,TangentSpace JFour (d z)}


open ActualPrescribedPlumbingNextSpec ActualSameHNonlinearPlumbing

open ActualPrescribedGlobalCollisionNextSpec ActualEmbeddedNormalNeighborhood
set_option linter.style.haveILetI false

variable {P : IsolatedDoublePointPacket d S} {δ ρ : ℝ}

def allowed_pair (Tn : PrescribedThickening d S O u)
    (J : ∀ i:P.representatives,SameHPairNormalization Tn P i δ ρ) (p q : Ambient) : Prop :=
  p=q ∨ prescribedPlumbingStep Tn P J p q ∨ prescribedPlumbingStep Tn P J q p

/-- The actual packet orbits supply every off-diagonal zero-pair neighborhood. -/
theorem zero_pair_good_near (Tn : PrescribedThickening d S O u)
    (J : ∀ i:P.representatives,SameHPairNormalization Tn P i δ ρ)
    (hδ : 0<δ) (hρ : 0<ρ) (hi : ∀ z∈S,JFour.IsInteriorPoint (d z))
    (x : ℂ) (hx : x∈S) (y : ℂ) (hy : y∈S) :
    ∀ᶠ pq : Ambient × Ambient in 𝓝 ((x,0),(y,0)),
      Tn.H pq.1=Tn.H pq.2 → allowed_pair Tn J pq.1 pq.2 := by
  by_cases hxy : x=y
  · subst y
    obtain ⟨U,hU,hinj⟩ := native_zero_injection_room Tn hi x hx
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hU,
      continuous_snd.continuousAt.preimage_mem_nhds hU] with pq hp hq
    intro he
    exact Or.inl (hinj hp hq he)
  · by_cases he : d x=d y
    · let a : selfPairs d S := ⟨(x,y),hx,hy,hxy,he⟩
      rcases (P.representative_orbits a).1 with hrep | hrep
      · let i : P.representatives := ⟨a,hrep⟩
        have hL := (left_collision_room_open Tn J i).mem_nhds (left_collision_room_center Tn J hδ hρ i)
        have hR := (right_collision_room_open Tn J i).mem_nhds (right_collision_room_center Tn J hδ hρ i)
        filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hL,
          continuous_snd.continuousAt.preimage_mem_nhds hR] with pq hp hq
        intro heq
        exact Or.inr (Or.inl ((local_collision_iff Tn J i hp hq).mp heq))
      · let i : P.representatives := ⟨P.mate a,hrep⟩
        have hfirst : i.val.val.1=y := congrArg Prod.fst (P.mate_swap a)
        have hsecond : i.val.val.2=x := congrArg Prod.snd (P.mate_swap a)
        have hL : left_collision_room Tn J i∈𝓝 (y,0) := by
          simpa only [hfirst] using (left_collision_room_open Tn J i).mem_nhds (left_collision_room_center Tn J hδ hρ i)
        have hR : right_collision_room Tn J i∈𝓝 (x,0) := by
          simpa only [hsecond] using (right_collision_room_open Tn J i).mem_nhds (right_collision_room_center Tn J hδ hρ i)
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hL,
          continuous_fst.continuousAt.preimage_mem_nhds hR] with pq hp hq
        intro heq
        exact Or.inr (Or.inr ((local_collision_iff Tn J i hp hq).mp heq.symm))
    · have hcontx : ContinuousAt Tn.H (x,0) := Tn.smooth.continuousOn.continuousAt
        ((Tn.omega_open.prod isOpen_ball).mem_nhds ⟨Tn.contains hx,mem_ball_self Tn.radius_pos⟩)
      have hconty : ContinuousAt Tn.H (y,0) := Tn.smooth.continuousOn.continuousAt
        ((Tn.omega_open.prod isOpen_ball).mem_nhds ⟨Tn.contains hy,mem_ball_self Tn.radius_pos⟩)
      have hn : Tn.H (x,0)≠Tn.H (y,0) := by
        simpa only [Tn.zero x (Tn.contains hx),Tn.zero y (Tn.contains hy)] using he
      have hcf : ContinuousAt (Prod.fst : Ambient × Ambient → Ambient) ((x,0),(y,0)) := continuous_fst.continuousAt
      have hcs : ContinuousAt (Prod.snd : Ambient × Ambient → Ambient) ((x,0),(y,0)) := continuous_snd.continuousAt
      have hcomp := (hcontx.comp (f:= (Prod.fst : Ambient × Ambient → Ambient)) hcf).prodMk
        (hconty.comp (f:= (Prod.snd : Ambient × Ambient → Ambient)) hcs)
      have hc : ContinuousAt (fun pq : Ambient × Ambient=>(Tn.H pq.1,Tn.H pq.2)) ((x,0),(y,0)) := by
        simpa only [Function.comp_apply] using! hcomp
      have hopen : IsOpen {p : X × X | p.1≠p.2} :=
        (isClosed_eq continuous_fst continuous_snd).isOpen_compl
      filter_upwards [hc.preimage_mem_nhds (hopen.mem_nhds hn)] with pq hp
      exact fun heq=>False.elim (hp heq)

/-- Actual bad-pair closure argument, with prescribed relation instead of InjOn. -/
theorem compact_actual_collision_room (Tn : PrescribedThickening d S O u)
    (J : ∀ i:P.representatives,SameHPairNormalization Tn P i δ ρ)
    (hδ : 0<δ) (hρ : 0<ρ) (hi : ∀ z∈S,JFour.IsInteriorPoint (d z)) (hS : IsCompact S) :
    ∃ U : Set Ambient,IsOpen U ∧ S ×ˢ ({0}:Set ℂ)⊆U ∧
      ∀ p∈U,∀ q∈U,Tn.H p=Tn.H q → allowed_pair Tn J p q := by
  let K : Set Ambient := S ×ˢ ({0}:Set ℂ)
  have hK : IsCompact K := hS.prod isCompact_singleton
  let B : Set (Ambient × Ambient) := {pq | Tn.H pq.1=Tn.H pq.2 ∧ ¬allowed_pair Tn J pq.1 pq.2}
  have hgood : K ×ˢ K⊆(closure B)ᶜ := by
    rintro ⟨⟨x,w⟩,⟨y,t⟩⟩ ⟨⟨hx,hw⟩,⟨hy,ht⟩⟩
    have hw0 : w=0 := mem_singleton_iff.mp hw
    have ht0 : t=0 := mem_singleton_iff.mp ht
    subst w
    subst t
    have hnear : Bᶜ∈𝓝 ((x,0),(y,0)) := by
      filter_upwards [zero_pair_good_near Tn J hδ hρ hi x hx y hy] with pq hp
      exact fun hb=>hb.2 (hp hb.1)
    have hh := mem_interior_iff_mem_nhds.mpr hnear
    simpa only [interior_compl] using hh
  obtain ⟨U,V,hU,hV,hKU,hKV,hprod⟩ :=
    generalized_tube_lemma hK hK isClosed_closure.isOpen_compl hgood
  refine ⟨U∩V,hU.inter hV,(fun p hp=>⟨hKU hp,hKV hp⟩),?_⟩
  intro p hp q hq he
  by_contra hn
  exact hprod (show (p,q)∈U ×ˢ V from ⟨hp.1,hq.2⟩)
    (subset_closure (show (p,q)∈B from ⟨he,hn⟩))

end Poincare4D.ActualPrescribedGlobalCollisions
