import IdealHandleModel

/-! Small non-vacuity and coordinate proofs only. No alpha shrinking statement is proved. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealHandleModel
open Set Metric Topology
open Poincare4D.BingShrinking.Whitehead (Ambient)
open Poincare4D.ActualDesignOpenCharts (angleH)

/-- A total normalization; its value at zero is irrelevant to the chart. -/
def unitCircle (z : ℂ) : Circle := if hz : z=0 then 1 else
  ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.2 hz)])⟩

theorem unitCircle_coe {z : ℂ} (hz : z≠0) : (unitCircle z : ℂ)=z/(‖z‖ : ℂ) := by
  simp only [unitCircle,hz,↓reduceDIte]

theorem norm_rawChart {X : Ambient} (h : 0 < radial X.2.1) : ‖(rawChart X).2‖=radial X.2.1 := by
  simp only [rawChart,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]

theorem unitCircle_mul {r : ℝ} (hr : 0<r) (u : Circle) : unitCircle ((r : ℂ)*(u : ℂ))=u := by
  have hn : ‖(r : ℂ)*(u : ℂ)‖=r := by simp [norm_mul,Complex.norm_real,abs_of_pos hr]
  have hne : (r : ℂ)*(u : ℂ)≠0 := norm_pos_iff.1 (hn.symm ▸ hr)
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hr)
  apply Subtype.ext
  rw [unitCircle_coe hne,hn]
  field_simp [hrC]

def rawInv (z : ℂ × ℂ) : Ambient := (angleH.symm (unitCircle z.2), (‖z.2‖-1)/3,z.1)

theorem raw_left_inv {X : Ambient} (hX : 0 < radial X.2.1) : rawInv (rawChart X)=X := by
  obtain ⟨a,t,w⟩ := X
  unfold rawInv
  rw [show (rawChart (a,t,w)).2=(radial t : ℂ)*(angleH a : ℂ) from rfl,
    unitCircle_mul hX,Homeomorph.symm_apply_apply]
  have hn := norm_rawChart hX
  change ((a, ((‖(rawChart (a,t,w)).2‖-1)/3),w) : Ambient)=(a,t,w)
  rw [hn]
  dsimp [radial]
  congr 1
  ring

theorem raw_right_inv {z : ℂ × ℂ} (hz : z.2≠0) : rawChart (rawInv z)=z := by
  apply Prod.ext
  · rfl
  · change (((1+3*((‖z.2‖-1)/3) : ℝ) : ℂ) * (angleH (angleH.symm (unitCircle z.2)) : ℂ))=z.2
    rw [Homeomorph.apply_symm_apply,unitCircle_coe hz]
    have he : (1+3*((‖z.2‖-1)/3) : ℝ)=‖z.2‖ := by ring
    rw [he]
    have hn : (‖z.2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
    field_simp [hn]

theorem continuousOn_unitCircle : ContinuousOn unitCircle {z : ℂ | z≠0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply (continuous_induced_rng).2
  have heq : (fun x : ↥{z : ℂ | z≠0} => (unitCircle x : ℂ)) =
      fun x : ↥{z : ℂ | z≠0} => (x : ℂ)/(‖(x : ℂ)‖ : ℂ) := by
    funext x
    exact unitCircle_coe x.2
  change Continuous (fun x : ↥{z : ℂ | z≠0} => (unitCircle x : ℂ))
  rw [heq]
  exact continuous_subtype_val.div (Complex.continuous_ofReal.comp continuous_subtype_val.norm)
    (fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 x.2))

theorem continuous_rawChart : Continuous rawChart := by
  have ha : Continuous (fun X : Ambient => (angleH X.1 : ℂ)) :=
    continuous_subtype_val.comp (angleH.continuous.comp continuous_fst)
  exact (continuous_snd.comp continuous_snd).prodMk
    ((Complex.continuous_ofReal.comp (continuous_const.add
      (continuous_const.mul (continuous_fst.comp continuous_snd)))).mul ha)

/-- Explicit polar partial homeomorphism on positive radii, with no branch cut. -/
def polarChart : OpenPartialHomeomorph Ambient (ℂ × ℂ) where
  toFun := rawChart
  invFun := rawInv
  source := {X | 0 < radial X.2.1}
  target := {z | z.2≠0}
  map_source' := fun X hX => norm_pos_iff.1 ((norm_rawChart hX).symm ▸ hX)
  map_target' := by
    intro z hz
    change 0 < 1+3*((‖z.2‖-1)/3)
    nlinarith [norm_pos_iff.2 hz]
  left_inv' := fun _ h => raw_left_inv h
  right_inv' := fun _ h => raw_right_inv h
  open_source := isOpen_lt continuous_const (continuous_const.add
    (continuous_const.mul (continuous_fst.comp continuous_snd)))
  open_target := isOpen_ne.preimage continuous_snd
  continuousOn_toFun := continuous_rawChart.continuousOn
  continuousOn_invFun := by
    have hu : ContinuousOn (fun z : ℂ × ℂ => unitCircle z.2) {z | z.2≠0} :=
      continuousOn_unitCircle.comp continuous_snd.continuousOn (fun z hz => hz)
    exact (angleH.symm.continuous.comp_continuousOn hu).prodMk
      (((continuous_snd.norm.sub continuous_const).div_const 3).continuousOn.prodMk continuous_fst.continuousOn)

theorem isOpen_annularDomain : IsOpen annularDomain :=
  (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
    ((isOpen_lt (continuous_fst.comp continuous_snd) continuous_const).inter
      (isOpen_lt ((continuous_snd.comp continuous_snd).norm) continuous_const))

theorem annularDomain_subset_polar : annularDomain ⊆ polarChart.source := by
  intro X hX
  change 0 < 1+3*X.2.1
  linarith [hX.1]

theorem chart_injective : Function.Injective chart := by
  intro x y hxy
  apply Subtype.ext
  exact polarChart.injOn (annularDomain_subset_polar x.2) (annularDomain_subset_polar y.2)
    (congrArg Subtype.val hxy)

theorem continuous_chart : Continuous chart :=
  (continuous_rawChart.comp continuous_subtype_val).subtype_mk _

theorem isOpenMap_chart : IsOpenMap chart := by
  have hraw : IsOpenMap (annularDomain.domRestrict rawChart) := by
    intro O hO
    obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.1 hO
    have he : annularDomain.domRestrict rawChart '' (Subtype.val ⁻¹' V) = rawChart '' (V ∩ annularDomain) := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩; exact ⟨x,⟨hx,x.2⟩,rfl⟩
      · rintro ⟨x,⟨hx,hxD⟩,rfl⟩; exact ⟨⟨x,hxD⟩,hx,rfl⟩
    rw [he]
    exact polarChart.isOpen_image_of_subset_source (hV.inter isOpen_annularDomain)
      (fun x hx => annularDomain_subset_polar hx.2)
  exact hraw.subtype_mk (fun x => (chart x).2)

theorem chart_range : range chart = annularImage := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨x.2.2.2,?_⟩
    change 1 < ‖(rawChart x).2‖
    rw [norm_rawChart (by dsimp [radial]; have := x.2.1; linarith)]
    dsimp [radial]; linarith [x.2.1]
  · intro hz
    have hn : (z : ℂ × ℂ).2≠0 := norm_pos_iff.1 (by linarith [hz.2])
    have hInv : rawInv z ∈ annularDomain := by
      refine ⟨?_,?_,hz.1⟩
      · change 0 < (‖(z : ℂ × ℂ).2‖-1)/3; linarith [hz.2]
      · change (‖(z : ℂ × ℂ).2‖-1)/3 < 1; linarith [z.2.2]
    refine ⟨⟨rawInv z,hInv⟩,?_⟩
    exact Subtype.ext (raw_right_inv hn)

theorem typeIII_nonempty : typeIII.Nonempty :=
  ⟨⟨(0,0), by constructor <;> norm_num⟩, by constructor <;> norm_num⟩

theorem typeIII_disjoint_chart : Disjoint typeIII (range chart) := by
  rw [chart_range,Set.disjoint_left]
  intro z hIII hAnn
  exact not_lt_of_ge hIII.2 hAnn.2

theorem typeIII_disjoint_tube (e : List Bool) (p : List Poincare4D.IdealDesign.Step) :
    Disjoint typeIII (handleTube e p) :=
  typeIII_disjoint_chart.mono_right (image_subset_range _ _)

theorem collar_open : IsOpen attachingCollar :=
  isOpen_lt continuous_const ((continuous_fst.comp continuous_subtype_val).norm)

theorem attaching_subset_collar : attachingRegion ⊆ attachingCollar := by
  intro z hz
  change 7/2 < ‖(z : ℂ × ℂ).1‖
  rw [hz]; norm_num

theorem typeIII_disjoint_collar : Disjoint typeIII attachingCollar := by
  rw [Set.disjoint_left]
  intro z hIII hc
  change 7/2 < ‖(z : ℂ × ℂ).1‖ at hc
  linarith [hIII.1]

theorem protectedCollar_closed : IsClosed protectedCollar :=
  isClosed_le continuous_const ((continuous_fst.comp continuous_subtype_val).norm)

theorem typeIII_disjoint_protectedCollar : Disjoint typeIII protectedCollar := by
  rw [Set.disjoint_left]
  intro z hIII hc
  change 7/2 ≤ ‖(z : ℂ × ℂ).1‖ at hc
  linarith [hIII.1]

/-- No unmentioned region of the handle needs to be supplied by a structure field. -/
theorem handle_cover (z : Handle) : z ∈ range chart ∪ typeIII ∪ collarRegion := by
  by_cases hb : 3 < ‖(z : ℂ × ℂ).1‖
  · exact Or.inr hb
  · by_cases hn : 1 < ‖(z : ℂ × ℂ).2‖
    · left; left; rw [chart_range]; exact ⟨(le_of_not_gt hb).trans_lt (by norm_num),hn⟩
    · exact Or.inl (Or.inr ⟨le_of_not_gt hb,le_of_not_gt hn⟩)
end Poincare4D.IdealHandleModel
