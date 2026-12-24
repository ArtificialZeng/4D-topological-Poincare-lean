import Submission.P4D.Port436
import Submission.P4D.DifferentialGeometry.Topology.InvarianceOfDomainManifold
import Mathlib.Topology.Connected.Clopen

noncomputable section

/-! Milnor's parametric openness lemma (Microbundles I, Lemma 6.4).
The parameter space is arbitrary. Compact-ball boundary separation and
connectedness supply the stable image coverage; openness is not assumed. -/

noncomputable section
set_option autoImplicit false
open Set Filter Metric Topology Function
namespace PunctureSmoothing.Microbundle

variable {B E : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem isOpen_pair_image {U : Set (B×E)} (hU : IsOpen U)
    {f : B×E→E} (hf : ContinuousOn f U)
    (hinj : ∀b,InjOn (fun x=>f (b,x)) {x | (b,x)∈U}) :
    IsOpen ((fun p : B×E=>(p.1,f p)) '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨⟨b₀,x₀⟩,hp,rfl⟩
  obtain ⟨A,V,hA,hV,hb,hx,hAV⟩ := isOpen_prod_iff.mp hU b₀ x₀ hp
  obtain ⟨R,hR,hRV⟩ := Metric.isOpen_iff.mp hV x₀ hx
  let r := R/2
  have hr : 0<r := half_pos hR
  have hRV' : closedBall x₀ r⊆V := by
    intro x hx
    apply hRV
    exact lt_of_le_of_lt hx (half_lt_self hR)
  have hsource (b : B) (hb : b∈A) (x : E) (hx : x∈closedBall x₀ r) :
      (b,x)∈U := hAV ⟨hb,hRV' hx⟩
  have hcont (b : B) (hb : b∈A) :
      ContinuousOn (fun x=>f (b,x)) (closedBall x₀ r) :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn (hsource b hb)
  let c := f (b₀,x₀)
  let J := (fun x=>f (b₀,x)) '' sphere x₀ r
  have hJ : IsCompact J := (isCompact_sphere x₀ r).image_of_continuousOn
    ((hcont b₀ hb).mono sphere_subset_closedBall)
  have hcJ : c∉J := by
    rintro ⟨y,hy,he⟩
    have he' : y=x₀ := hinj b₀
      (hsource b₀ hb y (sphere_subset_closedBall hy)) hp he
    subst y
    have hz : (0:ℝ)=r := by simpa only [mem_sphere,dist_self] using hy
    exact (ne_of_gt hr) hz.symm
  obtain ⟨δ,hδ,hδJ⟩ := Metric.isOpen_iff.mp hJ.isClosed.isOpen_compl c hcJ
  have hδhalf : 0<δ/2 := half_pos hδ
  have hbound : ∀ᶠ b in 𝓝 b₀,∀y∈sphere x₀ r,δ/2<dist (f (b,y)) c := by
    apply (isCompact_sphere x₀ r).eventually_forall_of_forall_eventually
    intro y hy
    have hd : δ≤dist (f (b₀,y)) c := by
      by_contra hn
      exact hδJ (lt_of_not_ge hn) ⟨y,hy,rfl⟩
    have hct : ContinuousAt (fun p : B×E=>dist (f p) c) (b₀,y) :=
      (hf.continuousAt (hU.mem_nhds (hsource b₀ hb y (sphere_subset_closedBall hy)))).dist
        continuousAt_const
    exact hct.preimage_mem_nhds (Ioi_mem_nhds ((half_lt_self hδ).trans_le hd))
  have hcenter : ∀ᶠ b in 𝓝 b₀,f (b,x₀)∈ball c (δ/2) := by
    have hct : ContinuousAt (fun b : B=>f (b,x₀)) b₀ := by
      exact ContinuousAt.comp (g:=f) (f:=fun b : B=>(b,x₀))
        (hf.continuousAt (hU.mem_nhds hp))
        (continuous_id.prodMk continuous_const).continuousAt
    exact hct.preimage_mem_nhds (ball_mem_nhds c hδhalf)
  have hparams : ∀ᶠ b in 𝓝 b₀,b∈A ∧
      (∀y∈sphere x₀ r,δ/2<dist (f (b,y)) c) ∧ f (b,x₀)∈ball c (δ/2) := by
    filter_upwards [hA.mem_nhds hb,hbound,hcenter] with b hb hd hc
    exact ⟨hb,hd,hc⟩
  rw [nhds_prod_eq]
  apply Filter.mem_of_superset (Filter.prod_mem_prod hparams (ball_mem_nhds c hδhalf))
  rintro ⟨b,z⟩ ⟨⟨hb,hboundary,hcenter⟩,hz⟩
  let D := (fun x=>f (b,x)) '' ball x₀ r
  let C := (fun x=>f (b,x)) '' closedBall x₀ r
  have hD : IsOpen D :=
    DifferentialGeometry.Topology.invariance_of_domain_isOpen_image_of_finrank_eq
      (E:=E) (F:=E) rfl isOpen_ball
      ((hcont b hb).mono ball_subset_closedBall)
      ((hinj b).mono (fun y hy=>hsource b hb y (ball_subset_closedBall hy)))
  have hC : IsClosed C :=
    ((isCompact_closedBall x₀ r).image_of_continuousOn (hcont b hb)).isClosed
  have hcl : closure D⊆C := closure_minimal (image_mono ball_subset_closedBall) hC
  have hlimit : closure D ∩ ball c (δ/2)⊆D := by
    rintro w ⟨hw,hwb⟩
    obtain ⟨y,hy,he⟩ := hcl hw
    have hyb : y∈ball x₀ r := by
      by_contra hn
      have hys : y∈sphere x₀ r := le_antisymm hy (le_of_not_gt hn)
      have hd := hboundary y hys
      change δ/2<dist (f (b,y)) c at hd
      change f (b,y)=w at he
      rw [he] at hd
      exact (lt_asymm hd hwb)
    exact ⟨y,hyb,he⟩
  have hcover : ball c (δ/2)⊆D :=
    (convex_ball c (δ/2)).isPreconnected.subset_of_closure_inter_subset hD
      ⟨f (b,x₀),hcenter,x₀,mem_ball_self hr,rfl⟩ hlimit
  obtain ⟨y,hy,he⟩ := hcover hz
  exact ⟨(b,y),hsource b hb y (ball_subset_closedBall hy),Prod.ext rfl he⟩

/-- A continuous fibre-preserving injection has open image on every open
source, with NO separation, local compactness, or manifold hypothesis on B. -/
theorem isOpen_image_of_fiberwise_injective {U : Set (B×E)} (hU : IsOpen U)
    {g : B×E→B×E} (hg : ContinuousOn g U)
    (hfst : ∀p∈U,(g p).1=p.1)
    (hinj : ∀b,InjOn (fun x=>(g (b,x)).2) {x | (b,x)∈U}) : IsOpen (g '' U) := by
  have he : g '' U=(fun p : B×E=>(p.1,(g p).2)) '' U := by
    apply image_congr
    intro p hp
    exact Prod.ext (hfst p hp) rfl
  rw [he]
  exact isOpen_pair_image hU hg.snd hinj

/-- Full-space parametric invariance of domain, Milnor Lemma 6.4.
The base B is an arbitrary topological space, not a Euclidean parameter. -/
theorem isOpenEmbedding_of_fiberwise_injective
    {g : B×E→B×E} (hg : Continuous g) (hfst : ∀p,(g p).1=p.1)
    (hinj : ∀b,Injective (fun x=>(g (b,x)).2)) : IsOpenEmbedding g := by
  have hi : Injective g := by
    rintro ⟨b,x⟩ ⟨b',y⟩ he
    have hb : b=b' := (hfst (b,x)).symm.trans ((congrArg Prod.fst he).trans (hfst (b',y)))
    subst b'
    exact Prod.ext rfl (hinj b (congrArg Prod.snd he))
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap hg hi
  intro U hU
  exact isOpen_image_of_fiberwise_injective hU hg.continuousOn
    (fun p _=>hfst p) (fun b=> (hinj b).injOn)

/-- Open-domain version needed by representatives of microbundle map germs. -/
theorem isOpenEmbedding_restrict_of_fiberwise_injective {U : Set (B×E)} (hU : IsOpen U)
    {g : B×E→B×E} (hg : ContinuousOn g U)
    (hfst : ∀p∈U,(g p).1=p.1)
    (hinj : ∀b,InjOn (fun x=>(g (b,x)).2) {x | (b,x)∈U}) :
    IsOpenEmbedding (U.domRestrict g) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap hg.domRestrict ?_ ?_
  · intro p q he
    apply Subtype.ext
    have hb : p.val.1=q.val.1 := (hfst p p.property).symm.trans
      ((congrArg Prod.fst he).trans (hfst q q.property))
    rcases p with ⟨⟨b,x⟩,hp⟩
    rcases q with ⟨⟨b',y⟩,hq⟩
    dsimp at hb
    subst b'
    exact Prod.ext rfl (hinj b hp hq (congrArg Prod.snd he))
  · intro S hS
    let T : Set (B×E) := Subtype.val '' S
    have hT : IsOpen T := hU.isOpenMap_subtype_val S hS
    have hTU : T⊆U := by rintro _ ⟨p,_,rfl⟩;exact p.property
    have he : U.domRestrict g '' S=g '' T := by rw [← image_comp];rfl
    rw [he]
    exact isOpen_image_of_fiberwise_injective hT (hg.mono hTU)
      (fun p hp=>hfst p (hTU hp)) (fun b=>(hinj b).mono (fun x hx=>hTU hx))
end PunctureSmoothing.Microbundle
