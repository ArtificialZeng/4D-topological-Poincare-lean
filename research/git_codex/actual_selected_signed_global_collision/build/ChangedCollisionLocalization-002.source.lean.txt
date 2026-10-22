import SelectedSignedGlobalTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSelectedSignedGlobalCollision
open ActualSelectedTriangularNormalization ActualRelativeGermFinite
open ActualRelativeGermPlumbing ActualDoublePointNormalForm
open ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualPrescribedThickeningNextSpec ActualPrescribedPlumbingNextSpec
open ActualGlobalPlumbingPasting ManifoldRelativeImmersion
open OriginalRawGenericWhitneyFilling ActualImmersionSelfPairs ActualDoublePointPlumbing
open ActualFinitePlumbingRooms ActualGlobalPlumbingCompatibility
open ActualTriangularPlumbingIsotopy ActualPrescribedGlobalCollisions

variable {X:Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d:ℂ→X} {S O:Set ℂ} {u:∀z:ℂ,TangentSpace JFour (d z)}

def corePair (P:IsolatedDoublePointPacket d S) (ε:ℝ) (p q:ℂ × ℂ) : Prop :=
  ∃i:P.representatives,centeredCore i.val.val.1 ε p ∧ centeredCore i.val.val.2 ε q

def coreAllowed (P:IsolatedDoublePointPacket d S) (ε:ℝ) (p q:ℂ × ℂ) : Prop :=
  p=q ∨ corePair P ε p q ∨ corePair P ε q p

theorem centered_core_eventually (c:ℂ) {ε:ℝ} (hε:0<ε) :
    ∀ᶠp:ℂ × ℂ in 𝓝 (c,0),centeredCore c ε p := by
  have hc : Continuous (fun p:ℂ × ℂ=>(p.1-c,p.2)) := by fun_prop
  have hn : (fun p:ℂ × ℂ=>(p.1-c,p.2)) ⁻¹' branchRoom ε ε∈𝓝 (c,0) := by
    apply hc.continuousAt.preimage_mem_nhds
    apply (isOpen_ball.prod isOpen_ball).mem_nhds
    change c-c∈ball (0:ℂ) ε ∧ (0:ℂ)∈ball (0:ℂ) ε
    rw [sub_self]
    exact ⟨mem_ball_self hε,mem_ball_self hε⟩
  filter_upwards [hn] with p hp
  exact ⟨ball_subset_closedBall hp.1,ball_subset_closedBall hp.2⟩

/-- Localize actual changed-map collisions near every zero pair. No signed
formula and no successful collision-localization input is used. -/
theorem zero_pair_core_near (Tn:PrescribedThickening d S O u)
    (P:IsolatedDoublePointPacket d S) (C:Diff)
    (hfix:∀z:ℂ,C (z,0)=(z,0))
    (hi:∀z∈S,JFour.IsInteriorPoint (d z)) {ε:ℝ} (hε:0<ε)
    (x:ℂ) (hx:x∈S) (y:ℂ) (hy:y∈S) :
    ∀ᶠpq:(ℂ × ℂ) × (ℂ × ℂ) in 𝓝 ((x,0),(y,0)),
      Tn.H (C pq.1)=Tn.H (C pq.2) → coreAllowed P ε pq.1 pq.2 := by
  by_cases hxy:x=y
  · subst y
    obtain ⟨U,hU,hinj⟩ := native_zero_injection_room Tn hi x hx
    have hpre : C ⁻¹' U∈𝓝 (x,0) :=
      C.continuous.continuousAt.preimage_mem_nhds (by simpa only [hfix] using hU)
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hpre,
      continuous_snd.continuousAt.preimage_mem_nhds hpre] with pq hp hq
    exact fun he=>Or.inl (C.injective (hinj hp hq he))
  · by_cases he:d x=d y
    · let a:selfPairs d S := ⟨(x,y),hx,hy,hxy,he⟩
      rcases (P.representative_orbits a).1 with hrep | hrep
      · let i:P.representatives := ⟨a,hrep⟩
        filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
          (centered_core_eventually x hε),continuous_snd.continuousAt.preimage_mem_nhds
          (centered_core_eventually y hε)] with pq hp hq
        exact fun _=>Or.inr (Or.inl ⟨i,hp,hq⟩)
      · let i:P.representatives := ⟨P.mate a,hrep⟩
        have hfirst:i.val.val.1=y := congrArg Prod.fst (P.mate_swap a)
        have hsecond:i.val.val.2=x := congrArg Prod.snd (P.mate_swap a)
        filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
          (centered_core_eventually x hε),continuous_snd.continuousAt.preimage_mem_nhds
          (centered_core_eventually y hε)] with pq hp hq
        change centeredCore x ε pq.1 at hp
        change centeredCore y ε pq.2 at hq
        exact fun _=>Or.inr (Or.inr ⟨i,by simpa only [hfirst] using hq,
          by simpa only [hsecond] using hp⟩)
    · have hcontx : ContinuousAt Tn.H (C (x,0)) := by
        rw [hfix]
        exact Tn.smooth.continuousOn.continuousAt
          ((Tn.omega_open.prod isOpen_ball).mem_nhds ⟨Tn.contains hx,mem_ball_self Tn.radius_pos⟩)
      have hconty : ContinuousAt Tn.H (C (y,0)) := by
        rw [hfix]
        exact Tn.smooth.continuousOn.continuousAt
          ((Tn.omega_open.prod isOpen_ball).mem_nhds ⟨Tn.contains hy,mem_ball_self Tn.radius_pos⟩)
      have hcx : ContinuousAt (fun p=>Tn.H (C p)) (x,0) :=
        hcontx.comp C.continuous.continuousAt
      have hcy : ContinuousAt (fun p=>Tn.H (C p)) (y,0) :=
        hconty.comp C.continuous.continuousAt
      have hn:Tn.H (C (x,0))≠Tn.H (C (y,0)) := by
        simpa only [hfix,Tn.zero x (Tn.contains hx),Tn.zero y (Tn.contains hy)] using he
      have hcf : ContinuousAt (Prod.fst : (ℂ × ℂ) × (ℂ × ℂ) → ℂ × ℂ) ((x,0),(y,0)) :=
        continuous_fst.continuousAt
      have hcs : ContinuousAt (Prod.snd : (ℂ × ℂ) × (ℂ × ℂ) → ℂ × ℂ) ((x,0),(y,0)) :=
        continuous_snd.continuousAt
      have hc := (hcx.comp (f:=(Prod.fst : (ℂ × ℂ) × (ℂ × ℂ) → ℂ × ℂ)) hcf).prodMk
        (hcy.comp (f:=(Prod.snd : (ℂ × ℂ) × (ℂ × ℂ) → ℂ × ℂ)) hcs)
      have hopen:IsOpen {p:X × X | p.1≠p.2} :=
        (isClosed_eq continuous_fst continuous_snd).isOpen_compl
      filter_upwards [hc.preimage_mem_nhds (hopen.mem_nhds hn)] with pq hp
      exact fun heq=>False.elim (hp heq)

/-- For ANY positive core size and ANY actual axis-fixing global source
change, compactness gives one room localizing every off-diagonal collision. -/
theorem compact_changed_collision_core (Tn:PrescribedThickening d S O u)
    (P:IsolatedDoublePointPacket d S) (C:Diff)
    (hfix:∀z:ℂ,C (z,0)=(z,0))
    (hi:∀z∈S,JFour.IsInteriorPoint (d z)) (hS:IsCompact S)
    {ε:ℝ} (hε:0<ε) :
    ∃U:Set (ℂ × ℂ),IsOpen U ∧ S ×ˢ ({0}:Set ℂ)⊆U ∧
      ∀p∈U,∀q∈U,Tn.H (C p)=Tn.H (C q) → coreAllowed P ε p q := by
  let K:Set (ℂ × ℂ):=S ×ˢ ({0}:Set ℂ)
  have hK:IsCompact K := hS.prod isCompact_singleton
  let B:Set ((ℂ × ℂ) × (ℂ × ℂ)) :=
    {pq | Tn.H (C pq.1)=Tn.H (C pq.2) ∧ ¬coreAllowed P ε pq.1 pq.2}
  have hgood:K ×ˢ K⊆(closure B)ᶜ := by
    rintro ⟨⟨x,w⟩,⟨y,t⟩⟩ ⟨⟨hx,hw⟩,⟨hy,ht⟩⟩
    have hw0:w=0 := mem_singleton_iff.mp hw
    have ht0:t=0 := mem_singleton_iff.mp ht
    subst w
    subst t
    have hnear:Bᶜ∈𝓝 ((x,0),(y,0)) := by
      filter_upwards [zero_pair_core_near Tn P C hfix hi hε x hx y hy] with pq hp
      exact fun hb=>hb.2 (hp hb.1)
    have hh:=mem_interior_iff_mem_nhds.mpr hnear
    simpa only [interior_compl] using hh
  obtain ⟨U,V,hU,hV,hKU,hKV,hprod⟩ :=
    generalized_tube_lemma hK hK isClosed_closure.isOpen_compl hgood
  refine ⟨U∩V,hU.inter hV,(fun p hp=>⟨hKU hp,hKV hp⟩),?_⟩
  intro p hp q hq he
  by_contra hn
  exact hprod (show (p,q)∈U ×ˢ V from ⟨hp.1,hq.2⟩)
    (subset_closure (show (p,q)∈B from ⟨he,hn⟩))

end Poincare4D.ActualSelectedSignedGlobalCollision
#print axioms Poincare4D.ActualSelectedSignedGlobalCollision.compact_changed_collision_core
