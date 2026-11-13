import SBaseBlockChartsPorts
import SBaseBlockChartsPlumbing

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.SBase
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open SmoothStageLead (H4 argNear)
open ThreeStageSmoothAtlas (collarRadius1 collarRadius2 collarRadialInv)
open InteriorHalfSpace (E4)
variable {n : ℕ}
abbrev Cross := KinkyPlumbing.closedCrossSet normalRadius portRadius

theorem plumbing_min_le (u : H4) : collarRadius1 (u.val 0) (u.val 1)≤normalRadius ∨
    collarRadius2 (u.val 0) (u.val 1)≤normalRadius := by
  by_cases hd : u.val 0=0
  · rcases (plumbing_boundary_iff _ _ u.property).mpr hd with h|h
    · exact Or.inl h.1.le
    · exact Or.inr h.1.le
  · exact (plumbing_positive_interior (lt_of_le_of_ne u.property (Ne.symm hd)) (u.val 1)).imp le_of_lt le_of_lt

theorem plumbingCoord_norms (σ η α β : ℝ) (u : plumbingDomain σ η) :
    ‖(plumbingCoord α β u).1‖=collarRadius1 (u.val.val 0) (u.val.val 1) ∧
    ‖(plumbingCoord α β u).2‖=collarRadius2 (u.val.val 0) (u.val.val 1) := by
  constructor
  · change ‖collarRadius1 (u.val.val 0) (u.val.val 1) • (Circle.exp (α+u.val.val 2):ℂ)‖=_
    rw [norm_smul,Circle.norm_coe,mul_one,Real.norm_of_nonneg u.property.2.2.2.2.1.le]
  · change ‖collarRadius2 (u.val.val 0) (u.val.val 1) • (Circle.exp (β+u.val.val 3):ℂ)‖=_
    rw [norm_smul,Circle.norm_coe,mul_one,Real.norm_of_nonneg u.property.2.2.2.2.2.2.1.le]

def plumbingCross (σ η α β : ℝ) (u : plumbingDomain σ η) : Cross :=
  ⟨plumbingCoord α β u,by
    change (‖(plumbingCoord α β u).1‖≤portRadius ∧ ‖(plumbingCoord α β u).2‖≤normalRadius) ∨
      (‖(plumbingCoord α β u).1‖≤normalRadius ∧ ‖(plumbingCoord α β u).2‖≤portRadius)
    rw [(plumbingCoord_norms σ η α β u).1,(plumbingCoord_norms σ η α β u).2]
    rcases plumbing_min_le u with h|h
    · exact Or.inr ⟨h,u.property.2.2.2.2.2.2.2.le⟩
    · exact Or.inl ⟨u.property.2.2.2.2.2.1.le,h⟩⟩

def plumbingImage (σ η α β : ℝ) : Set Cross :=
  {z | 0<‖z.val.1‖ ∧ ‖z.val.1‖<portRadius ∧ 0<‖z.val.2‖ ∧ ‖z.val.2‖<portRadius ∧
    z.val.1*(Circle.exp (-α):ℂ)∈Complex.slitPlane ∧ z.val.2*(Circle.exp (-β):ℂ)∈Complex.slitPlane ∧
    (collarRadialInv ‖z.val.1‖ ‖z.val.2‖).2<η ∧ |(collarRadialInv ‖z.val.1‖ ‖z.val.2‖).1-σ|<η}

theorem plumbingImage_open (σ η α β : ℝ) : IsOpen (plumbingImage σ η α β) := by
  have h1 : Continuous (fun z : Cross => ‖z.val.1‖) := by fun_prop
  have h2 : Continuous (fun z : Cross => ‖z.val.2‖) := by fun_prop
  have hd : Continuous (fun z : Cross => (collarRadialInv ‖z.val.1‖ ‖z.val.2‖).2) := by unfold collarRadialInv;fun_prop
  have hs : Continuous (fun z : Cross => |(collarRadialInv ‖z.val.1‖ ‖z.val.2‖).1-σ|) := by unfold collarRadialInv;fun_prop
  have ha : IsOpen {z : Cross | z.val.1*(Circle.exp (-α):ℂ)∈Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage (by fun_prop)
  have hb : IsOpen {z : Cross | z.val.2*(Circle.exp (-β):ℂ)∈Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage (by fun_prop)
  exact (isOpen_lt continuous_const h1).inter ((isOpen_lt h1 continuous_const).inter
    ((isOpen_lt continuous_const h2).inter ((isOpen_lt h2 continuous_const).inter
    (ha.inter (hb.inter ((isOpen_lt hd continuous_const).inter (isOpen_lt hs continuous_const)))))))

theorem plumbingCross_image (σ η α β : ℝ) (u : plumbingDomain σ η) : plumbingCross σ η α β u∈plumbingImage σ η α β := by
  have hn := plumbingCoord_norms σ η α β u
  have hr := ThreeStageSmoothAtlas.collarRadialInv_radius (u.val.val 1) (u.val.val 0)
  change 0<‖(plumbingCoord α β u).1‖ ∧ ‖(plumbingCoord α β u).1‖<portRadius ∧
    0<‖(plumbingCoord α β u).2‖ ∧ ‖(plumbingCoord α β u).2‖<portRadius ∧ _
  dsimp only [plumbingCross]
  rw [hn.1,hn.2,hr]
  exact ⟨u.property.2.2.2.2.1,u.property.2.2.2.2.2.1,u.property.2.2.2.2.2.2.1,u.property.2.2.2.2.2.2.2,
    polar_slit u.property.2.2.2.2.1 (by simpa using u.property.2.2.1),
    polar_slit u.property.2.2.2.2.2.2.1 (by simpa using u.property.2.2.2.1),u.property.1,u.property.2.1⟩

def plumbingInv (α β : ℝ) (z : Cross) : H4 :=
  ⟨!₂[(collarRadialInv ‖z.val.1‖ ‖z.val.2‖).2,(collarRadialInv ‖z.val.1‖ ‖z.val.2‖).1,
    argNear α z.val.1-α,argNear β z.val.2-β],by
    apply ThreeStageSmoothAtlas.collarRadialInv_nonneg
    rcases z.property with h|h
    · exact Or.inr h.2
    · exact Or.inl h.1⟩

theorem plumbingInv_target (σ η α β : ℝ) (z : plumbingImage σ η α β) : plumbingInv α β z.val∈plumbingDomain σ η := by
  have hR := ThreeStageSmoothAtlas.collarRadius_radialInv ‖z.val.val.1‖ ‖z.val.val.2‖
  change (collarRadialInv ‖z.val.val.1‖ ‖z.val.val.2‖).2<η ∧
    |(collarRadialInv ‖z.val.val.1‖ ‖z.val.val.2‖).1-σ|<η ∧
    |argNear α z.val.val.1-α|<Real.pi ∧ |argNear β z.val.val.2-β|<Real.pi ∧ _
  refine ⟨z.property.2.2.2.2.2.2.1,z.property.2.2.2.2.2.2.2,?_,?_,?_⟩
  · change |α+Complex.arg (z.val.val.1*(Circle.exp (-α):ℂ))-α|<Real.pi
    simpa using abs_lt.mpr ⟨Complex.neg_pi_lt_arg _,lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi z.property.2.2.2.2.1)⟩
  · change |β+Complex.arg (z.val.val.2*(Circle.exp (-β):ℂ))-β|<Real.pi
    simpa using abs_lt.mpr ⟨Complex.neg_pi_lt_arg _,lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi z.property.2.2.2.2.2.1)⟩
  · change 0<collarRadius1 (collarRadialInv ‖z.val.val.1‖ ‖z.val.val.2‖).2 (collarRadialInv ‖z.val.val.1‖ ‖z.val.val.2‖).1 ∧
      collarRadius1 (collarRadialInv ‖z.val.val.1‖ ‖z.val.val.2‖).2 (collarRadialInv ‖z.val.val.1‖ ‖z.val.val.2‖).1<portRadius ∧
      0<collarRadius2 (collarRadialInv ‖z.val.val.1‖ ‖z.val.val.2‖).2 (collarRadialInv ‖z.val.val.1‖ ‖z.val.val.2‖).1 ∧
      collarRadius2 (collarRadialInv ‖z.val.val.1‖ ‖z.val.val.2‖).2 (collarRadialInv ‖z.val.val.1‖ ‖z.val.val.2‖).1<portRadius
    rw [hR.1,hR.2]
    exact ⟨z.property.1,z.property.2.1,z.property.2.2.1,z.property.2.2.2.1⟩

theorem plumbingInv_cross (σ η α β : ℝ) (u : plumbingDomain σ η) : plumbingInv α β (plumbingCross σ η α β u)=u.val := by
  have hn := plumbingCoord_norms σ η α β u
  have hr := ThreeStageSmoothAtlas.collarRadialInv_radius (u.val.val 1) (u.val.val 0)
  have ha : argNear α (plumbingCoord α β u).1=α+u.val.val 2 := ThreeStageSmoothAtlas.argAt_polar u.property.2.2.2.2.1 (by simpa using u.property.2.2.1)
  have hb : argNear β (plumbingCoord α β u).2=β+u.val.val 3 := ThreeStageSmoothAtlas.argAt_polar u.property.2.2.2.2.2.2.1 (by simpa using u.property.2.2.2.1)
  apply Subtype.ext
  change !₂[(collarRadialInv ‖(plumbingCoord α β u).1‖ ‖(plumbingCoord α β u).2‖).2,
    (collarRadialInv ‖(plumbingCoord α β u).1‖ ‖(plumbingCoord α β u).2‖).1,
    argNear α (plumbingCoord α β u).1-α,argNear β (plumbingCoord α β u).2-β]=u.val.val
  rw [hn.1,hn.2,hr,ha,hb]
  ext i;fin_cases i <;> simp

theorem plumbingCross_inv (σ η α β : ℝ) (z : plumbingImage σ η α β) :
    plumbingCross σ η α β ⟨plumbingInv α β z.val,plumbingInv_target σ η α β z⟩=z.val := by
  have hR := ThreeStageSmoothAtlas.collarRadius_radialInv ‖z.val.val.1‖ ‖z.val.val.2‖
  apply Subtype.ext
  apply Prod.ext
  · change collarRadius1 (collarRadialInv ‖z.val.val.1‖ ‖z.val.val.2‖).2 (collarRadialInv ‖z.val.val.1‖ ‖z.val.val.2‖).1 •
      (Circle.exp (α+(argNear α z.val.val.1-α)):ℂ)=z.val.val.1
    rw [hR.1,show α+(argNear α z.val.val.1-α)=argNear α z.val.val.1 by ring]
    exact ThreeStageSmoothAtlas.norm_smul_argAt α z.val.val.1
  · change collarRadius2 (collarRadialInv ‖z.val.val.1‖ ‖z.val.val.2‖).2 (collarRadialInv ‖z.val.val.1‖ ‖z.val.val.2‖).1 •
      (Circle.exp (β+(argNear β z.val.val.2-β)):ℂ)=z.val.val.2
    rw [hR.2,show β+(argNear β z.val.val.2-β)=argNear β z.val.val.2 by ring]
    exact ThreeStageSmoothAtlas.norm_smul_argAt β z.val.val.2

def plumbingHomeo (σ η α β : ℝ) : plumbingDomain σ η ≃ₜ plumbingImage σ η α β where
  toFun u := ⟨plumbingCross σ η α β u,plumbingCross_image σ η α β u⟩
  invFun z := ⟨plumbingInv α β z.val,plumbingInv_target σ η α β z⟩
  left_inv u := by apply Subtype.ext;exact plumbingInv_cross σ η α β u
  right_inv z := by apply Subtype.ext;exact plumbingCross_inv σ η α β z
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have hc := ThreeStageSmoothAtlas.contDiff_expI.continuous
    change Continuous (fun u : plumbingDomain σ η =>
      (collarRadius1 (u.val.val 0) (u.val.val 1) • ThreeStageSmoothAtlas.expI (α+u.val.val 2),
       collarRadius2 (u.val.val 0) (u.val.val 1) • ThreeStageSmoothAtlas.expI (β+u.val.val 3)))
    unfold collarRadius1 collarRadius2
    fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro z
    have hd : Continuous (fun z : plumbingImage σ η α β => (collarRadialInv ‖z.val.val.1‖ ‖z.val.val.2‖).2) := by
      unfold collarRadialInv;fun_prop
    have hs : Continuous (fun z : plumbingImage σ η α β => (collarRadialInv ‖z.val.val.1‖ ‖z.val.val.2‖).1) := by
      unfold collarRadialInv;fun_prop
    have ha : ContinuousAt (fun z : plumbingImage σ η α β => argNear α z.val.val.1) z :=
      (ThreeStageSmoothAtlas.cda_argAt α z.property.2.2.2.2.1).continuousAt.comp (f := fun w : plumbingImage σ η α β => w.val.val.1) (x := z) (by fun_prop)
    have hb : ContinuousAt (fun z : plumbingImage σ η α β => argNear β z.val.val.2) z :=
      (ThreeStageSmoothAtlas.cda_argAt β z.property.2.2.2.2.2.1).continuousAt.comp (f := fun w : plumbingImage σ η α β => w.val.val.2) (x := z) (by fun_prop)
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).continuousAt.comp
    apply continuousAt_pi.mpr
    intro i
    fin_cases i
    · exact hd.continuousAt
    · exact hs.continuousAt
    · exact ha.sub continuousAt_const
    · exact hb.sub continuousAt_const

def plumbingLocal (sign : Fin n → Bool) (k : Fin n) (σ η α β : ℝ) (u : plumbingDomain σ η) : GlobalSelfPlumbing.LocalPatch (sign k) :=
  (KinkyPlumbing.closedPlumbingHomeomorph (sign k) (by norm_num : normalRadius≤portRadius)).symm (plumbingCross σ η α β u)

theorem plumbingLocal_open (sign : Fin n → Bool) (k : Fin n) (σ η α β : ℝ) : IsOpenEmbedding (plumbingLocal sign k σ η α β) :=
  (KinkyPlumbing.closedPlumbingHomeomorph (sign k) (by norm_num : normalRadius≤portRadius)).symm.isOpenEmbedding.comp
    ((plumbingImage_open σ η α β).isOpenEmbedding_subtypeVal.comp (plumbingHomeo σ η α β).isOpenEmbedding)

def plumbingBlock (sign : Fin n → Bool) (k : Fin n) (σ η α β : ℝ) : plumbingDomain σ η → Block sign :=
  FiniteKinkPlumbing.localInclusion sign k ∘ plumbingLocal sign k σ η α β

theorem plumbingBlock_open (sign : Fin n → Bool) (k : Fin n) (σ η α β : ℝ) : IsOpenEmbedding (plumbingBlock sign k σ η α β) := by
  have hnp : ∀ u : plumbingDomain σ η, (⟨k,plumbingLocal sign k σ η α β u⟩ : FiniteKinkPlumbing.LocalPatches sign)∉range (FiniteKinkPlumbing.localPorts sign) := by
    intro u
    apply ThreeStageSmoothAtlas.collar_not_port sign k
    · change ‖(plumbingCoord α β u).1‖<portRadius
      rw [(plumbingCoord_norms σ η α β u).1]
      exact u.property.2.2.2.2.2.1
    · change ‖(plumbingCoord α β u).2‖<portRadius
      rw [(plumbingCoord_norms σ η α β u).2]
      exact u.property.2.2.2.2.2.2.2
  let j : plumbingDomain σ η → AdjunctionOffTrace.CellAway (FiniteKinkPlumbing.localPorts sign) :=
    fun u => ⟨⟨k,plumbingLocal sign k σ η α β u⟩,hnp u⟩
  have hj : IsOpenEmbedding j := IsOpenEmbedding.of_comp _
    (FiniteKinkPlumbing.isClosedEmbedding_localPorts sign).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal
    (IsOpenEmbedding.sigmaMk.comp (plumbingLocal_open sign k σ η α β))
  exact (AdjunctionOffTrace.isOpenEmbedding_cellAwayMap (FiniteKinkPlumbing.localPorts sign) FiniteKinkPorts.outsidePort
    (FiniteKinkPorts.injective_outsidePort n) (FiniteKinkPlumbing.isClosedEmbedding_localPorts sign).isClosed_range).comp hj

def plumbingChart (sign : Fin n → Bool) (k : Fin n) (σ η α β : ℝ)
    (hσ : |σ|<portRadius-normalRadius) (hη : 0<η) : Chart sign :=
  chartFrom (plumbingDomain σ η) (plumbing_domain_open σ η)
    (by obtain ⟨u,hu⟩ := plumbing_domain_nonempty σ η hσ hη;exact ⟨⟨u,hu⟩⟩)
    (plumbingBlock sign k σ η α β) (plumbingBlock_open sign k σ η α β)

theorem plumbingChart_topology (sign : Fin n → Bool) (k : Fin n) (σ η α β : ℝ)
    (hσ : |σ|<portRadius-normalRadius) (hη : 0<η) :
    (plumbingChart sign k σ η α β hσ hη).target=plumbingDomain σ η ∧
    ∀ u∈plumbingDomain σ η, LocalRep sign k (plumbingCoord α β u) ((plumbingChart sign k σ η α β hσ hη).symm u) := by
  refine ⟨chartFrom_target _ _ _ _ _,?_⟩
  intro u hu
  rw [plumbingChart,chartFrom_symm _ _ _ _ _ ⟨u,hu⟩]
  exact ⟨plumbingLocal sign k σ η α β ⟨u,hu⟩,ThreeStageSmoothAtlas.realization_symm sign k (plumbingCross σ η α β ⟨u,hu⟩),rfl⟩

theorem plumbing_both_boundary_iff (D σ : ℝ) (hD : 0≤D) :
    (normalRadius≤collarRadius1 D σ ∧ normalRadius≤collarRadius2 D σ) ↔ D=0 := by
  constructor
  · intro h
    by_contra hn
    rcases plumbing_positive_interior (lt_of_le_of_ne hD (Ne.symm hn)) σ with ht|ht
    · exact not_lt_of_ge h.1 ht
    · exact not_lt_of_ge h.2 ht
  · intro h
    rcases (plumbing_boundary_iff D σ hD).mpr h with hb|hb
    · exact ⟨hb.1.ge,hb.2⟩
    · exact ⟨hb.2,hb.1.ge⟩

theorem plumbingChart_source (sign : Fin n → Bool) (k : Fin n) (σ η α β : ℝ)
    (hσ : |σ|<portRadius-normalRadius) (hη : 0<η) :
    (plumbingChart sign k σ η α β hσ hη).source=range (plumbingBlock sign k σ η α β) :=
  chartFrom_source _ _ _ _ _

theorem plumbingChart_apply (sign : Fin n → Bool) (k : Fin n) (σ η α β : ℝ)
    (hσ : |σ|<portRadius-normalRadius) (hη : 0<η) (u : plumbingDomain σ η) :
    plumbingChart sign k σ η α β hσ hη (plumbingBlock sign k σ η α β u)=u.val := chartFrom_apply _ _ _ _ _ u

theorem plumbingChart_reads (sign : Fin n → Bool) (k : Fin n) (σ η α β : ℝ)
    (hσ : |σ|<portRadius-normalRadius) (hη : 0<η) (x : Block sign)
    (hx : x∈(plumbingChart sign k σ η α β hσ hη).source) :
    x∈FiniteKinkBoundary.boundarySet sign ↔ (plumbingChart sign k σ η α β hσ hη x).val 0=0 := by
  rw [plumbingChart_source] at hx
  obtain ⟨u,rfl⟩ := hx
  rw [plumbingChart_apply]
  have hh := not_congr (ThreeStageSmoothAtlas.localInclusion_interior_iff sign k (plumbingLocal sign k σ η α β u))
  simp only [ThreeStageSmoothAtlas.blockInterior,mem_compl_iff,not_not,not_or,not_lt] at hh
  change FiniteKinkPlumbing.localInclusion sign k (plumbingLocal sign k σ η α β u)∈_ ↔ _
  rw [hh]
  dsimp only [plumbingLocal]
  rw [ThreeStageSmoothAtlas.realization_symm]
  change normalRadius≤‖(plumbingCoord α β u).1‖ ∧ normalRadius≤‖(plumbingCoord α β u).2‖ ↔ _
  rw [(plumbingCoord_norms σ η α β u).1,(plumbingCoord_norms σ η α β u).2]
  exact plumbing_both_boundary_iff _ _ u.val.property

open GlobalPlumbingInteriorAtlas (ambientEquiv)

def plumbingFE (α β : ℝ) (y : E4) : Ambient :=
  (collarRadius1 (y 0) (y 1) • ThreeStageSmoothAtlas.expI (α+y 2),
   collarRadius2 (y 0) (y 1) • ThreeStageSmoothAtlas.expI (β+y 3))
def plumbingGE (α β : ℝ) (z : Ambient) : E4 :=
  !₂[(collarRadialInv ‖z.1‖ ‖z.2‖).2,(collarRadialInv ‖z.1‖ ‖z.2‖).1,argNear α z.1-α,argNear β z.2-β]

theorem plumbingFE_smooth (α β : ℝ) (y : E4) (hy : 0<y 0) : ContDiffAt ℝ ∞ (plumbingFE α β) y := by
  have h0 : ContDiffAt ℝ ∞ (fun y : E4 => y 0) y := by fun_prop
  have h1 : ContDiffAt ℝ ∞ (fun y : E4 => y 1) y := by fun_prop
  have hr1 := ThreeStageSmoothAtlas.cda_collarRadius1 h0 h1 hy.ne'
  have hr2 := ThreeStageSmoothAtlas.cda_collarRadius2 h0 h1 hy.ne'
  have hc := ThreeStageSmoothAtlas.contDiff_expI
  unfold plumbingFE
  fun_prop

theorem plumbingGE_FE (σ η α β : ℝ) (u : plumbingDomain σ η) : plumbingGE α β (plumbingFE α β u.val.val)=u.val.val :=
  congrArg Subtype.val (plumbingInv_cross σ η α β u)

theorem plumbingGE_smooth (α β : ℝ) (z : Ambient) (hz1 : z.1≠0) (hz2 : z.2≠0)
    (ha : z.1*(Circle.exp (-α):ℂ)∈Complex.slitPlane) (hb : z.2*(Circle.exp (-β):ℂ)∈Complex.slitPlane)
    (hD : 0<(collarRadialInv ‖z.1‖ ‖z.2‖).2) : ContDiffAt ℝ ∞ (plumbingGE α β) z := by
  have hρ1 : ContDiffAt ℝ ∞ (fun z : Ambient => ‖z.1‖) z := (contDiffAt_norm ℝ hz1).comp z contDiffAt_fst
  have hρ2 : ContDiffAt ℝ ∞ (fun z : Ambient => ‖z.2‖) z := (contDiffAt_norm ℝ hz2).comp z contDiffAt_snd
  let m := ‖z.1‖+‖z.2‖-2*normalRadius
  let s := ‖z.1‖-‖z.2‖
  have hne : m^2+3*s^2≠0 := by
    intro h
    have hm : m=0 := by nlinarith [sq_nonneg m,sq_nonneg s]
    have hs : s=0 := by nlinarith [sq_nonneg m,sq_nonneg s]
    change 0<(-2*m+Real.sqrt (m^2+3*s^2))/3 at hD
    rw [hm,hs] at hD
    norm_num at hD
  have hM := (hρ1.add hρ2).sub (contDiffAt_const (c := 2*normalRadius))
  have hS := hρ1.sub hρ2
  have hQ := ((hM.pow 2).add ((hS.pow 2).const_smul (3:ℝ))).sqrt hne
  have hA := (ThreeStageSmoothAtlas.cda_argAt α ha).comp z contDiffAt_fst
  have hB := (ThreeStageSmoothAtlas.cda_argAt β hb).comp z contDiffAt_snd
  apply (contDiffAt_piLp 2).mpr
  intro i
  fin_cases i
  · exact ((hM.const_smul (-2:ℝ)).add hQ).div_const 3
  · exact hS
  · exact hA.sub contDiffAt_const
  · exact hB.sub contDiffAt_const

theorem plumbing_disk_collision (sign : Fin n → Bool) (k : Fin n) (b : Bool) (σ η α β : ℝ)
    (u : plumbingDomain σ η) (p : ThreeStageSmoothAtlas.diskSource (k,b))
    (he : plumbingBlock sign k σ η α β u=ThreeStageSmoothAtlas.diskChart sign (k,b) p) :
    p.val=ThreeStageSmoothAtlas.portMap sign (k,b) (plumbingCoord α β u)+(FiniteKinkPorts.center (k,b),0) ∧
    ThreeStageSmoothAtlas.patchCoord sign (k,b) p=plumbingCoord α β u := by
  by_cases hd : portRadius≤dist p.val.1 (FiniteKinkPorts.center (k,b))
  · rw [ThreeStageSmoothAtlas.diskChart_out sign (k,b) p hd] at he
    exfalso
    apply ThreeStageSmoothAtlas.cell_ne_lower sign k (plumbingLocal sign k σ η α β u) ?_ ?_ _ he
    · change ‖(KinkyPlumbing.closedRealization (sign k) _ ((ThreeStageSmoothAtlas.homeo sign k).symm (plumbingCross σ η α β u))).1‖<portRadius
      rw [ThreeStageSmoothAtlas.realization_symm]
      change ‖(plumbingCoord α β u).1‖<portRadius
      rw [(plumbingCoord_norms σ η α β u).1]
      exact u.property.2.2.2.2.2.1
    · change ‖(KinkyPlumbing.closedRealization (sign k) _ ((ThreeStageSmoothAtlas.homeo sign k).symm (plumbingCross σ η α β u))).2‖<portRadius
      rw [ThreeStageSmoothAtlas.realization_symm]
      change ‖(plumbingCoord α β u).2‖<portRadius
      rw [(plumbingCoord_norms σ η α β u).2]
      exact u.property.2.2.2.2.2.2.2
  · rw [ThreeStageSmoothAtlas.diskChart_in sign (k,b) p (not_le.mp hd)] at he
    have hq := (FiniteKinkPlumbing.isClosedEmbedding_localInclusion sign k).injective he
    have hr := congrArg (fun q : GlobalSelfPlumbing.LocalPatch (sign k) => (ThreeStageSmoothAtlas.homeo sign k q : Ambient)) hq
    dsimp only [plumbingLocal] at hr
    simp only [Homeomorph.apply_symm_apply] at hr
    change plumbingCoord α β u=ThreeStageSmoothAtlas.patchCoord sign (k,b) p at hr
    have hp := ThreeStageSmoothAtlas.diskPoint_patchCoord sign (k,b) p.val
    rw [← hr] at hp
    exact ⟨hp.symm,hr.symm⟩

open ThreeStageSmoothAtlas (expMap logMap modelChart_val)

theorem plumbingChart_symm (sign : Fin n → Bool) (k : Fin n) (σ η α β : ℝ)
    (hσ : |σ|<portRadius-normalRadius) (hη : 0<η) (u : plumbingDomain σ η) :
    (plumbingChart sign k σ η α β hσ hη).symm u=plumbingBlock sign k σ η α β u := chartFrom_symm _ _ _ _ _ u

theorem plumbing_positive_of_interior (sign : Fin n → Bool) (k : Fin n) (σ η α β : ℝ)
    (hσ : |σ|<portRadius-normalRadius) (hη : 0<η) (u : plumbingDomain σ η)
    (hn : plumbingBlock sign k σ η α β u∉FiniteKinkBoundary.boundarySet sign) : 0<u.val.val 0 := by
  apply lt_of_le_of_ne u.val.property
  intro h
  apply hn
  apply (plumbingChart_reads sign k σ η α β hσ hη _ (by rw [plumbingChart_source];exact ⟨u,rfl⟩)).mpr
  rw [plumbingChart_apply]
  exact h.symm

def plumbingDiskF (sign : Fin n → Bool) (k : Fin n) (b : Bool) (α β : ℝ) (y : E4) : E4 :=
  expMap (ambientEquiv (ThreeStageSmoothAtlas.portMap sign (k,b) (plumbingFE α β y)+(FiniteKinkPorts.center (k,b),0)))
def plumbingDiskG (sign : Fin n → Bool) (k : Fin n) (b : Bool) (α β : ℝ) (y : E4) : E4 :=
  plumbingGE α β (ThreeStageSmoothAtlas.patchCoord sign (k,b) (ambientEquiv.symm (logMap y)))

theorem plumbingDiskF_smooth (sign : Fin n → Bool) (k : Fin n) (b : Bool) (α β : ℝ) (y : E4) (hy : 0<y 0) :
    ContDiffAt ℝ ∞ (plumbingDiskF sign k b α β) y := by
  have hL : ContDiff ℝ ∞ (fun z : Ambient => ThreeStageSmoothAtlas.portMap sign (k,b) z+(FiniteKinkPorts.center (k,b),0)) :=
    (ThreeStageSmoothAtlas.portMap sign (k,b)).contDiff.add contDiff_const
  exact (ThreeStageSmoothAtlas.contDiff_expMap.comp (ambientEquiv.contDiff.comp hL)).contDiffAt.comp y
    (plumbingFE_smooth α β y hy)

theorem plumbing_forward_transition (sign : Fin n → Bool) (k : Fin n) (b : Bool) (σ η α β : ℝ)
    (hσ : |σ|<portRadius-normalRadius) (hη : 0<η) :
    ContDiffOn ℝ ∞ ((𝓡∂ 4) ∘ ((plumbingChart sign k σ η α β hσ hη).symm ≫ₕ (blockPatch sign (some (k,b))).half) ∘ (𝓡∂ 4).symm)
      ((𝓡∂ 4).symm ⁻¹' ((plumbingChart sign k σ η α β hσ hη).symm ≫ₕ (blockPatch sign (some (k,b))).half).source ∩ range (𝓡∂ 4)) := by
  let e := plumbingChart sign k σ η α β hσ hη
  let C := (blockPatch sign (some (k,b))).half
  let S := (𝓡∂ 4).symm ⁻¹' (e.symm ≫ₕ C).source ∩ range (𝓡∂ 4)
  have info (y : E4) (hy : y∈S) : 0<y 0 ∧
      ((𝓡∂ 4) ∘ (e.symm ≫ₕ C) ∘ (𝓡∂ 4).symm) y=plumbingDiskF sign k b α β y := by
    have hu := hy.1
    rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hu
    have hyv : ((𝓡∂ 4).symm y).val=y := (𝓡∂ 4).right_inv hy.2
    let u : plumbingDomain σ η := ⟨(𝓡∂ 4).symm y,by rw [← (plumbingChart_topology sign k σ η α β hσ hη).1];exact hu.1⟩
    have hex : e.symm ((𝓡∂ 4).symm y)=plumbingBlock sign k σ η α β u := plumbingChart_symm sign k σ η α β hσ hη u
    have hnb := blockPatch_source_interior sign (some (k,b)) hu.2
    rw [hex] at hnb
    have hp := plumbing_positive_of_interior sign k σ η α β hσ hη u hnb
    change 0<((𝓡∂ 4).symm y).val 0 at hp
    rw [hyv] at hp
    have hc := hu.2
    change e.symm ((𝓡∂ 4).symm y)∈C.source at hc
    rw [hex,SmoothStageLead.AmbientPatch.half_source] at hc
    obtain ⟨p,hp'⟩ := hc
    have hcol := plumbing_disk_collision sign k b σ η α β u p hp'.symm
    refine ⟨hp,?_⟩
    change (C (e.symm ((𝓡∂ 4).symm y))).val=_
    rw [hex,← hp',SmoothStageLead.AmbientPatch.half_apply,ThreeStageSmoothAtlas.modelChart_val,hcol.1]
    change expMap (ambientEquiv (ThreeStageSmoothAtlas.portMap sign (k,b) (plumbingFE α β (((𝓡∂ 4).symm y).val))+(FiniteKinkPorts.center (k,b),0)))=_
    rw [hyv]
    rfl
  have hs : ContDiffOn ℝ ∞ (plumbingDiskF sign k b α β) S :=
    fun y hy => (plumbingDiskF_smooth sign k b α β y (info y hy).1).contDiffWithinAt
  exact hs.congr (fun y hy => (info y hy).2)

theorem plumbing_reverse_transition (sign : Fin n → Bool) (k : Fin n) (b : Bool) (σ η α β : ℝ)
    (hσ : |σ|<portRadius-normalRadius) (hη : 0<η) :
    ContDiffOn ℝ ∞ ((𝓡∂ 4) ∘ ((blockPatch sign (some (k,b))).half.symm ≫ₕ plumbingChart sign k σ η α β hσ hη) ∘ (𝓡∂ 4).symm)
      ((𝓡∂ 4).symm ⁻¹' ((blockPatch sign (some (k,b))).half.symm ≫ₕ plumbingChart sign k σ η α β hσ hη).source ∩ range (𝓡∂ 4)) := by
  let e := plumbingChart sign k σ η α β hσ hη
  let C := (blockPatch sign (some (k,b))).half
  let S := (𝓡∂ 4).symm ⁻¹' (C.symm ≫ₕ e).source ∩ range (𝓡∂ 4)
  have info (y : E4) (hy : y∈S) :
      ((𝓡∂ 4) ∘ (C.symm ≫ₕ e) ∘ (𝓡∂ 4).symm) y=plumbingDiskG sign k b α β y ∧
      ContDiffAt ℝ ∞ (plumbingDiskG sign k b α β) y := by
    have hu := hy.1
    rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hu
    have hyv : ((𝓡∂ 4).symm y).val=y := (𝓡∂ 4).right_inv hy.2
    obtain ⟨p,hp⟩ := (blockPatch sign (some (k,b))).half_target_mem hu.1
    have hex : C.symm ((𝓡∂ 4).symm y)=(blockPatch sign (some (k,b))).map p := by
      rw [hp]
      exact (blockPatch sign (some (k,b))).half_symm_apply p
    have hs := hu.2
    change C.symm ((𝓡∂ 4).symm y)∈e.source at hs
    rw [hex,plumbingChart_source] at hs
    obtain ⟨u,he⟩ := hs
    have hcol := plumbing_disk_collision sign k b σ η α β u p he
    have hnb := blockPatch_source_interior sign (some (k,b)) (C.map_target hu.1)
    rw [hex,← he] at hnb
    have hpos := plumbing_positive_of_interior sign k σ η α β hσ hη u hnb
    have hyexp : y=expMap (ambientEquiv p.val) := by
      calc y=((𝓡∂ 4).symm y).val := hyv.symm
        _=(InteriorHalfSpace.modelChart (ambientEquiv p.val)).val := congrArg Subtype.val hp
        _=expMap (ambientEquiv p.val) := ThreeStageSmoothAtlas.modelChart_val _
    have hpraw : ambientEquiv.symm (logMap y)=p.val := by
      rw [hyexp,SmoothStageLead.AmbientPatch.logMap_expMap,ContinuousLinearEquiv.symm_apply_apply]
    have hval : plumbingDiskG sign k b α β y=u.val.val := by
      unfold plumbingDiskG
      rw [hpraw,hcol.2]
      exact plumbingGE_FE σ η α β u
    refine ⟨?_,?_⟩
    · change (e (C.symm ((𝓡∂ 4).symm y))).val=_
      rw [hex,← he,plumbingChart_apply]
      exact hval.symm
    · have hz1 : (plumbingCoord α β u).1≠0 := norm_pos_iff.mp (by rw [(plumbingCoord_norms σ η α β u).1];exact u.property.2.2.2.2.1)
      have hz2 : (plumbingCoord α β u).2≠0 := norm_pos_iff.mp (by rw [(plumbingCoord_norms σ η α β u).2];exact u.property.2.2.2.2.2.2.1)
      have ha : (plumbingCoord α β u).1*(Circle.exp (-α):ℂ)∈Complex.slitPlane := polar_slit u.property.2.2.2.2.1 (by simpa using u.property.2.2.1)
      have hb : (plumbingCoord α β u).2*(Circle.exp (-β):ℂ)∈Complex.slitPlane := polar_slit u.property.2.2.2.2.2.2.1 (by simpa using u.property.2.2.2.1)
      have hD : 0<(collarRadialInv ‖(plumbingCoord α β u).1‖ ‖(plumbingCoord α β u).2‖).2 := by
        rw [(plumbingCoord_norms σ η α β u).1,(plumbingCoord_norms σ η α β u).2,ThreeStageSmoothAtlas.collarRadialInv_radius]
        exact hpos
      have hG := plumbingGE_smooth α β (plumbingCoord α β u) hz1 hz2 ha hb hD
      have hraw : ThreeStageSmoothAtlas.patchCoord sign (k,b) (ambientEquiv.symm (logMap y))=plumbingCoord α β u := by
        rw [hpraw];exact hcol.2
      rw [← hraw] at hG
      have hP : ContDiff ℝ ∞ (ThreeStageSmoothAtlas.patchCoord sign (k,b)) := by
        unfold ThreeStageSmoothAtlas.patchCoord
        fun_prop
      exact hG.comp y (hP.contDiffAt.comp y ((diskPortCoordinates sign (k,b)).smooth_inverse y hu.1 hy.2))
  have hs : ContDiffOn ℝ ∞ (plumbingDiskG sign k b α β) S := fun y hy => (info y hy).2.contDiffWithinAt
  exact hs.congr (fun y hy => (info y hy).1)

theorem plumbingChart_disk_compat (sign : Fin n → Bool) (k : Fin n) (b : Bool) (σ η α β : ℝ)
    (hσ : |σ|<portRadius-normalRadius) (hη : 0<η) :
    SmoothStageLead.Compat (plumbingChart sign k σ η α β hσ hη) (blockPatch sign (some (k,b))).half := by
  refine mem_groupoid_of_pregroupoid.mpr ⟨plumbing_forward_transition sign k b σ η α β hσ hη,?_⟩
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,OpenPartialHomeomorph.symm_symm]
  exact plumbing_reverse_transition sign k b σ η α β hσ hη

theorem plumbing_diskSource_of_radius (sign : Fin n → Bool) (k : Fin n) (b : Bool) (σ η α β : ℝ)
    (u : plumbingDomain σ η)
    (h : if b then collarRadius1 (u.val.val 0) (u.val.val 1)<normalRadius else collarRadius2 (u.val.val 0) (u.val.val 1)<normalRadius) :
    ThreeStageSmoothAtlas.diskPoint sign (k,b) (plumbingLocal sign k σ η α β u)∈ThreeStageSmoothAtlas.diskSource (k,b) := by
  constructor
  · exact lt_of_le_of_lt (ThreeStageSmoothAtlas.diskPoint_dist sign (k,b) _) (by norm_num [portRadius])
  · unfold ThreeStageSmoothAtlas.diskPoint
    dsimp only [plumbingLocal]
    rw [Homeomorph.apply_symm_apply]
    cases b
    · simp only [ThreeStageSmoothAtlas.portMap,Bool.false_eq_true,↓reduceIte,ContinuousLinearMap.id_apply]
      change ‖(plumbingCoord α β u).2+0‖<normalRadius
      rw [add_zero,(plumbingCoord_norms σ η α β u).2]
      exact h
    · simp only [ThreeStageSmoothAtlas.portMap,↓reduceIte]
      change ‖KinkyPlumbing.planeTwist (sign k) (plumbingCoord α β u).1+0‖<normalRadius
      rw [add_zero,ThreeStageSmoothAtlas.norm_planeTwist,(plumbingCoord_norms σ η α β u).1]
      exact h

theorem plumbingChart_good (sign : Fin n → Bool) (k : Fin n) (σ η α β : ℝ)
    (hσ : |σ|<portRadius-normalRadius) (hη : 0<η) : GoodChart sign (plumbingChart sign k σ η α β hσ hη) := by
  refine ⟨plumbingChart_reads sign k σ η α β hσ hη,fun i => SmoothStageLead.compat_of_local ?_⟩
  intro y hy
  let e := plumbingChart sign k σ η α β hσ hη
  rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hy
  have hx := e.map_target hy.1
  rw [plumbingChart_source] at hx
  obtain ⟨u,he⟩ := hx
  have hnb := blockPatch_source_interior sign i hy.2
  rw [← he] at hnb
  have hp := plumbing_positive_of_interior sign k σ η α β hσ hη u hnb
  have hr := plumbing_positive_interior hp (u.val.val 1)
  have key (b : Bool) (hb : if b then collarRadius1 (u.val.val 0) (u.val.val 1)<normalRadius else collarRadius2 (u.val.val 0) (u.val.val 1)<normalRadius) :
      e.symm y∈(blockPatch sign (some (k,b))).half.source := by
    rw [← he,SmoothStageLead.AmbientPatch.half_source]
    let q := plumbingLocal sign k σ η α β u
    let p : ThreeStageSmoothAtlas.diskSource (k,b) := ⟨ThreeStageSmoothAtlas.diskPoint sign (k,b) q,plumbing_diskSource_of_radius sign k b σ η α β u hb⟩
    exact ⟨p,ThreeStageSmoothAtlas.diskChart_diskPoint sign (k,b) q p.property⟩
  rcases hr with hr|hr
  · exact ⟨(blockPatch sign (some (k,true))).half,key true hr,plumbingChart_disk_compat sign k true σ η α β hσ hη,blockPatch_compat sign (some (k,true)) i⟩
  · exact ⟨(blockPatch sign (some (k,false))).half,key false hr,plumbingChart_disk_compat sign k false σ η α β hσ hη,blockPatch_compat sign (some (k,false)) i⟩

theorem a1_plumbing : A1Plumbing := by
  intro n sign k σ α β hσ
  have hp : (0:ℝ)<1/32 := by norm_num
  exact ⟨1/32,hp,plumbingChart sign k σ _ α β hσ hp,(plumbingChart_topology sign k σ _ α β hσ hp).1,
    (plumbingChart_topology sign k σ _ α β hσ hp).2,plumbingChart_good sign k σ _ α β hσ hp⟩

theorem plumbing_boundary_coverage (sign : Fin n → Bool) (k : Fin n) (q : GlobalSelfPlumbing.LocalPatch (sign k))
    (hb : FiniteKinkPlumbing.localInclusion sign k q∈FiniteKinkBoundary.boundarySet sign)
    (hR1 : ‖(KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius≤portRadius) q).1‖<portRadius)
    (hR2 : ‖(KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius≤portRadius) q).2‖<portRadius) :
    ∃ (σ η α β : ℝ) (hσ : |σ|<portRadius-normalRadius) (hη : 0<η),
      FiniteKinkPlumbing.localInclusion sign k q∈(plumbingChart sign k σ η α β hσ hη).source := by
  let z : Cross := ThreeStageSmoothAtlas.homeo sign k q
  have h1 : normalRadius≤‖z.val.1‖ := by
    by_contra h
    exact ((ThreeStageSmoothAtlas.localInclusion_interior_iff sign k q).mpr (Or.inl (lt_of_not_ge h))) hb
  have h2 : normalRadius≤‖z.val.2‖ := by
    by_contra h
    exact ((ThreeStageSmoothAtlas.localInclusion_interior_iff sign k q).mpr (Or.inr (lt_of_not_ge h))) hb
  have hR1' : ‖z.val.1‖<portRadius := hR1
  have hR2' : ‖z.val.2‖<portRadius := hR2
  have hmin : ‖z.val.1‖≤normalRadius ∨ ‖z.val.2‖≤normalRadius := by
    rcases z.property with h|h
    · exact Or.inr h.2
    · exact Or.inl h.1
  have hD := ThreeStageSmoothAtlas.collarRadialInv_nonneg hmin
  have hRad := ThreeStageSmoothAtlas.collarRadius_radialInv ‖z.val.1‖ ‖z.val.2‖
  have hD0 : (collarRadialInv ‖z.val.1‖ ‖z.val.2‖).2=0 :=
    (plumbing_both_boundary_iff _ _ hD).mp (by rw [hRad.1,hRad.2];exact ⟨h1,h2⟩)
  let σ := (collarRadialInv ‖z.val.1‖ ‖z.val.2‖).1
  have hσ : |σ|<portRadius-normalRadius := by
    change |‖z.val.1‖-‖z.val.2‖|<portRadius-normalRadius
    rw [abs_lt]
    constructor <;> linarith
  let η : ℝ := 1/32
  have hη : 0<η := by norm_num [η]
  let α := argNear 0 z.val.1
  let β := argNear 0 z.val.2
  have hp1 : 0<‖z.val.1‖ := lt_of_lt_of_le (by norm_num [normalRadius]) h1
  have hp2 : 0<‖z.val.2‖ := lt_of_lt_of_le (by norm_num [normalRadius]) h2
  have he1 : ‖z.val.1‖ • (Circle.exp α:ℂ)=z.val.1 := by
    simpa only [α,SmoothStageLead.argNear,ThreeStageSmoothAtlas.argAt] using ThreeStageSmoothAtlas.norm_smul_argAt 0 z.val.1
  have he2 : ‖z.val.2‖ • (Circle.exp β:ℂ)=z.val.2 := by
    simpa only [β,SmoothStageLead.argNear,ThreeStageSmoothAtlas.argAt] using ThreeStageSmoothAtlas.norm_smul_argAt 0 z.val.2
  have hs1 : z.val.1*(Circle.exp (-α):ℂ)∈Complex.slitPlane := by
    have h := polar_slit (a := α) (c := α) hp1 (by simpa using Real.pi_pos)
    simpa only [he1] using h
  have hs2 : z.val.2*(Circle.exp (-β):ℂ)∈Complex.slitPlane := by
    have h := polar_slit (a := β) (c := β) hp2 (by simpa using Real.pi_pos)
    simpa only [he2] using h
  let Z : plumbingImage σ η α β := ⟨z,hp1,hR1',hp2,hR2',hs1,hs2,by rw [hD0];exact hη,
    by change |σ-σ|<η;simpa using hη⟩
  let u := (plumbingHomeo σ η α β).symm Z
  have hu : plumbingCross σ η α β u=z := congrArg Subtype.val ((plumbingHomeo σ η α β).apply_symm_apply Z)
  refine ⟨σ,η,α,β,hσ,hη,?_⟩
  rw [plumbingChart_source]
  refine ⟨u,?_⟩
  change FiniteKinkPlumbing.localInclusion sign k ((ThreeStageSmoothAtlas.homeo sign k).symm (plumbingCross σ η α β u))=_
  rw [hu]
  exact congrArg (FiniteKinkPlumbing.localInclusion sign k) ((ThreeStageSmoothAtlas.homeo sign k).symm_apply_apply q)

end Poincare4D.SBase

