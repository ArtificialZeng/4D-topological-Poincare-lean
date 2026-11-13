import SBaseChildCompat

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
open Set Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.SBase
open SmoothStageLead (H4 Compat)
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open PlumbingCorner (Deficit radialWindow)
open BoundaryPhaseCoordinates (AngleWindow)
variable {n : ℕ}

def normalBase (n : ℕ) (c : ℂ) (η : ℝ) : Set ℂ := ball c η ∩ FiniteKinkAtlas.freeBase n

def normalParams (n : ℕ) (c : ℂ) (η : ℝ) :
    normalDomain (n := n) c η ≃ₜ normalBase n c η × (Deficit η × AngleWindow) where
  toFun u := (⟨Complex.equivRealProdCLM.symm (u.val.val 1,u.val.val 2),u.property.2.1,u.property.2.2.1⟩,
    ⟨u.val.val 0,u.val.property,u.property.1⟩,⟨u.val.val 3,abs_lt.mp u.property.2.2.2⟩)
  invFun p := ⟨⟨!₂[(p.2.1:ℝ),(p.1:ℂ).re,(p.1:ℂ).im,(p.2.2:ℝ)],p.2.1.property.1⟩,
    p.2.1.property.2,p.1.property.1,p.1.property.2,abs_lt.mpr p.2.2.property⟩
  left_inv u := by apply Subtype.ext; apply Subtype.ext; ext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨z,h,a⟩; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem normalDomain_open (n : ℕ) (c : ℂ) (η : ℝ) : IsOpen (normalDomain (n := n) c η) := by
  have hc : Continuous (fun u : H4 => Complex.equivRealProdCLM.symm (u.val 1,u.val 2)) := by fun_prop
  have h0 : Continuous (fun u : H4 => u.val 0) := by fun_prop
  have h3 : Continuous (fun u : H4 => u.val 3) := by fun_prop
  exact (isOpen_lt h0 continuous_const).inter
    ((isOpen_ball.preimage hc).inter (((FiniteKinkAtlas.isOpen_freeBase n).preimage hc).inter
      (isOpen_lt h3.abs continuous_const)))

theorem normalBase_open (n : ℕ) (c : ℂ) (η : ℝ) : IsOpen (normalBase n c η) :=
  isOpen_ball.inter (FiniteKinkAtlas.isOpen_freeBase n)

def normalBaseIn (n : ℕ) (c : ℂ) (η : ℝ) : normalBase n c η → FiniteKinkPorts.Base n :=
  fun z => ⟨z.val,FiniteKinkAtlas.freeBase_subset n z.property.2⟩

theorem normalBaseIn_open (n : ℕ) (c : ℂ) (η : ℝ) : IsOpenEmbedding (normalBaseIn n c η) :=
  open_codRestrict Subtype.val (normalBase_open n c η).isOpenEmbedding_subtypeVal _
    (fun z => FiniteKinkAtlas.freeBase_subset n z.property.2)

def normalOutside (c : ℂ) (θ η : ℝ) (hη : η ≤ normalRadius) :
    normalDomain (n := n) c η → FiniteKinkPorts.Outside n :=
  Prod.map (normalBaseIn n c η) (radialWindow normalRadius η hη θ) ∘ normalParams n c η

theorem normalOutside_open (c : ℂ) (θ η : ℝ) (hη : η ≤ normalRadius) :
    IsOpenEmbedding (normalOutside (n := n) c θ η hη) :=
  ((normalBaseIn_open n c η).prodMap (PlumbingCorner.isOpenEmbedding_radialWindow _ _ hη θ)).comp
    (normalParams n c η).isOpenEmbedding

theorem outside_open_away {X : Type*} [TopologicalSpace X] (sign : Fin n → Bool)
    (f : X → FiniteKinkPorts.Outside n) (hf : IsOpenEmbedding f)
    (hfree : ∀ x, ((f x).1 : ℂ) ∈ FiniteKinkAtlas.freeBase n) :
    IsOpenEmbedding (FiniteKinkPlumbing.outsideInclusion sign ∘ f) := by
  have ha : ∀ x, f x ∉ range (FiniteKinkPorts.outsidePort (n := n)) := by
    intro x h
    obtain ⟨a,he⟩ := h
    have hd := (hfree x).2 a.1
    rw [← he] at hd
    have hn : dist ((FiniteKinkPorts.outsidePort a).1 : ℂ) (FiniteKinkPorts.center a.1) = portRadius := by
      change dist (FiniteKinkPorts.center a.1 + (a.2.1 : ℂ)) (FiniteKinkPorts.center a.1) = portRadius
      rw [dist_eq_norm,add_sub_cancel_left]
      exact mem_sphere_zero_iff_norm.mp a.2.1.property
    rw [hn] at hd
    exact (lt_irrefl _) hd
  exact (AdjunctionOffTrace.isOpenEmbedding_parentAwayMap (FiniteKinkPlumbing.localPorts sign)
    FiniteKinkPorts.outsidePort (FiniteKinkPlumbing.injective_localPorts sign)
    (FiniteKinkPorts.isClosedEmbedding_outsidePort n).isClosed_range).comp
      (open_codRestrict f hf _ ha)

def normalMap (sign : Fin n → Bool) (c : ℂ) (θ η : ℝ) (hη : η ≤ normalRadius) :
    normalDomain (n := n) c η → Block sign :=
  FiniteKinkPlumbing.outsideInclusion sign ∘ normalOutside c θ η hη

theorem normalMap_open (sign : Fin n → Bool) (c : ℂ) (θ η : ℝ) (hη : η ≤ normalRadius) :
    IsOpenEmbedding (normalMap sign c θ η hη) :=
  outside_open_away sign _ (normalOutside_open c θ η hη) (fun u => u.property.2.2.1)

theorem normalDomain_nonempty (c : ℂ) (η : ℝ) (hc : c ∈ FiniteKinkAtlas.freeBase n) (hη : 0 < η) :
    Nonempty (normalDomain (n := n) c η) := by
  refine ⟨⟨⟨!₂[(0:ℝ),c.re,c.im,0],by simp⟩,hη,?_,hc,?_⟩⟩
  · change c ∈ ball c η
    simpa using hη
  · simpa using Real.pi_pos

def normalChart (sign : Fin n → Bool) (c : ℂ) (θ η : ℝ)
    (hc : c ∈ FiniteKinkAtlas.freeBase n) (hη0 : 0 < η) (hη : η < normalRadius) : Chart sign :=
  chartFrom (normalDomain (n := n) c η) (normalDomain_open n c η) (normalDomain_nonempty c η hc hη0)
    (normalMap sign c θ η hη.le) (normalMap_open sign c θ η hη.le)

theorem outside_none_source (sign : Fin n → Bool) (o : FiniteKinkPorts.Outside n)
    (hb : (o.1 : ℂ) ∈ FiniteKinkAtlas.freeBase n) (hn : ‖(o.2 : ℂ)‖ < normalRadius) :
    FiniteKinkPlumbing.outsideInclusion sign o ∈ (blockPatch sign none).half.source := by
  rw [SmoothStageLead.AmbientPatch.half_source]
  exact ⟨⟨outsideCoords o,hb,hn⟩,rfl⟩

theorem good_outside (sign : Fin n → Bool) (e : Chart sign) (A : OutsideCoordinates sign e)
    (hr : ∀ x ∈ e.source, x ∈ FiniteKinkBoundary.boundarySet sign ↔ (e x).val 0 = 0)
    (hb : ∀ u ∈ e.target, (A.F u.val).1 ∈ FiniteKinkAtlas.freeBase n) : GoodChart sign e := by
  apply good_of_none sign e hr (outside_coordinates_compat sign A (noneOutsideCoordinates sign))
  intro x hx hnb
  obtain ⟨o,hc,he⟩ := A.inverse _ (e.map_source hx)
  rw [e.left_inv hx] at he
  have hbase : (o.1 : ℂ) ∈ FiniteKinkAtlas.freeBase n := by
    have hh := hb _ (e.map_source hx)
    have hh' := congrArg Prod.fst hc
    rw [← hh'] at hh
    exact hh
  have hn : ‖(o.2 : ℂ)‖ < normalRadius := lt_of_le_of_ne (mem_closedBall_zero_iff.mp o.2.property) (by
    intro h
    apply hnb
    rw [he,FiniteKinkBoundary.outsideInclusion_mem_iff,FiniteKinkBoundary.outsideBoundary_iff]
    exact Or.inr h)
  rw [he]
  exact outside_none_source sign o hbase hn

theorem chartFrom_symm {X : Type*} [TopologicalSpace X] (V : Set H4) (hV : IsOpen V)
    (hne : Nonempty V) (f : V → X) (hf : IsOpenEmbedding f) (u : V) :
    (chartFrom V hV hne f hf).symm u = f u := by
  have hs : f u ∈ (chartFrom V hV hne f hf).source := by rw [chartFrom_source]; exact ⟨u,rfl⟩
  have he := (chartFrom V hV hne f hf).left_inv hs
  rwa [chartFrom_apply] at he

theorem normalChart_topology (sign : Fin n → Bool) (c : ℂ) (θ η : ℝ)
    (hc : c ∈ FiniteKinkAtlas.freeBase n) (hη0 : 0 < η) (hη : η < normalRadius) :
    (normalChart sign c θ η hc hη0 hη).target = normalDomain (n := n) c η ∧
    ∀ u ∈ normalDomain (n := n) c η,
      OutsideRep sign (normalF θ u.val) ((normalChart sign c θ η hc hη0 hη).symm u) := by
  refine ⟨chartFrom_target _ _ _ _ _, ?_⟩
  intro u hu
  refine ⟨normalOutside c θ η hη.le ⟨u,hu⟩,rfl,?_⟩
  exact chartFrom_symm _ _ _ _ _ ⟨u,hu⟩

theorem normalChart_reads (sign : Fin n → Bool) (c : ℂ) (θ η : ℝ)
    (hc : c ∈ FiniteKinkAtlas.freeBase n) (hη0 : 0 < η) (hη : η < normalRadius)
    (x : Block sign) (hx : x ∈ (normalChart sign c θ η hc hη0 hη).source) :
    x ∈ FiniteKinkBoundary.boundarySet sign ↔ (normalChart sign c θ η hc hη0 hη x).val 0 = 0 := by
  rw [normalChart,chartFrom_source] at hx
  obtain ⟨u,rfl⟩ := hx
  rw [normalChart,chartFrom_apply]
  change FiniteKinkPlumbing.outsideInclusion sign (normalOutside c θ η hη.le u) ∈ _ ↔ u.val.val 0 = 0
  rw [FiniteKinkBoundary.outsideInclusion_mem_iff,FiniteKinkBoundary.outsideBoundary_iff]
  have hb : ‖((normalOutside c θ η hη.le u).1 : ℂ)‖ < FiniteKinkPorts.outerRadius n := u.property.2.2.1.1
  rw [or_iff_right (ne_of_lt hb)]
  change ‖(radialWindow normalRadius η hη.le θ (normalParams n c η u).2 : ℂ)‖ = normalRadius ↔ _
  rw [PlumbingCorner.norm_radialWindow]
  change normalRadius - u.val.val 0 = normalRadius ↔ u.val.val 0 = 0
  constructor <;> intro h <;> linarith

theorem normalChart_good (sign : Fin n → Bool) (c : ℂ) (θ η : ℝ)
    (hc : c ∈ FiniteKinkAtlas.freeBase n) (hη0 : 0 < η) (hη : η < normalRadius) :
    GoodChart sign (normalChart sign c θ η hc hη0 hη) := by
  have ht := normalChart_topology sign c θ η hc hη0 hη
  apply good_outside sign _ (normalOutsideCoordinates sign c θ η hη _ ht.1 ht.2)
    (normalChart_reads sign c θ η hc hη0 hη)
  intro u hu
  rw [ht.1] at hu
  exact hu.2.2.1

theorem normalChart_normal (sign : Fin n → Bool) (c : ℂ) (θ η : ℝ)
    (hc : c ∈ FiniteKinkAtlas.freeBase n) (hη0 : 0 < η) (hη : η < normalRadius) :
    NormalChart sign c θ η (normalChart sign c θ η hc hη0 hη) :=
  ⟨(normalChart_topology sign c θ η hc hη0 hη).1,
    (normalChart_topology sign c θ η hc hη0 hη).2,normalChart_good sign c θ η hc hη0 hη⟩

theorem a1_outside_normal : A1OutsideNormal := by
  intro n sign c hc θ
  have hp : 0 < normalRadius/2 := by norm_num [normalRadius]
  have hl : normalRadius/2 < normalRadius := by norm_num [normalRadius]
  exact ⟨normalRadius/2,hp,hl,normalChart sign c θ _ hc hp hl,normalChart_normal sign c θ _ hc hp hl⟩

theorem normalChart_compat (sign : Fin n → Bool) (c d : ℂ) (θ φ η κ : ℝ)
    (hc : c ∈ FiniteKinkAtlas.freeBase n) (hd : d ∈ FiniteKinkAtlas.freeBase n)
    (hη0 : 0 < η) (hκ0 : 0 < κ) (hη : η < normalRadius) (hκ : κ < normalRadius) :
    Compat (normalChart sign c θ η hc hη0 hη) (normalChart sign d φ κ hd hκ0 hκ) := by
  have A := normalChart_topology sign c θ η hc hη0 hη
  have B := normalChart_topology sign d φ κ hd hκ0 hκ
  exact outside_coordinates_compat sign (normalOutsideCoordinates sign c θ η hη _ A.1 A.2)
    (normalOutsideCoordinates sign d φ κ hκ _ B.1 B.2)

theorem normal_sheet_coverage (sign : Fin n → Bool) (o : FiniteKinkPorts.Outside n)
    (hb : (o.1 : ℂ) ∈ FiniteKinkAtlas.freeBase n) (hn : ‖(o.2 : ℂ)‖ = normalRadius) :
    ∃ (θ η : ℝ) (hη0 : 0 < η) (hη : η < normalRadius),
      FiniteKinkPlumbing.outsideInclusion sign o ∈ (normalChart sign o.1 θ η hb hη0 hη).source := by
  let η := normalRadius/2
  have hp : 0 < η := by norm_num [η,normalRadius]
  have hl : η < normalRadius := by norm_num [η,normalRadius]
  let θ := SmoothStageLead.argNear 0 (o.2 : ℂ)
  let u : normalDomain (n := n) o.1 η := ⟨⟨!₂[(0:ℝ),(o.1:ℂ).re,(o.1:ℂ).im,0],by simp⟩,
    hp,by simpa using hp,hb,by simpa using Real.pi_pos⟩
  refine ⟨θ,η,hp,hl,?_⟩
  rw [normalChart,chartFrom_source]
  refine ⟨u,?_⟩
  apply congrArg (FiniteKinkPlumbing.outsideInclusion sign)
  apply Prod.ext <;> apply Subtype.ext
  · rfl
  · change (normalRadius - 0) • (Circle.exp (θ+0) : ℂ) = (o.2 : ℂ)
    simpa only [sub_zero,add_zero,hn,θ,SmoothStageLead.argNear,ThreeStageSmoothAtlas.argAt] using ThreeStageSmoothAtlas.norm_smul_argAt 0 (o.2 : ℂ)

end Poincare4D.SBase
