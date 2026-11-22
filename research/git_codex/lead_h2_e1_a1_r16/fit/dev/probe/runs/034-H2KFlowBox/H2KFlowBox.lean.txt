import H2JNativeFlow

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2J NativeComparisonTransport

def depthBox (a : ℝ) : Set (ℝ × ℝ) := Ioo (-a) a ×ˢ Ioo (-a) a

theorem depthBox_open (a : ℝ) : IsOpen (depthBox a) :=
  isOpen_Ioo.prod isOpen_Ioo

section Product
variable {A : Type} [TopologicalSpace A]

def flowWord (F H : ℝ × A → A) (p : A × (ℝ × ℝ)) : A :=
  H (p.2.2,F (p.2.1,p.1))

def reverseWord (F H : ℝ × A → A) (p : A × (ℝ × ℝ)) : A :=
  F (-p.2.1,H (-p.2.2,p.1))

/-- Depth-normal coordinates obtained from two flows. The datum retains
the precise local domains for continuity, and uses no commutation of flows. -/
structure ProductFlowData (d : A → ℝ × ℝ) (K C : Set A) (a : ℝ) where
  F : ℝ × A → A
  H : ℝ × A → A
  F_zero : ∀ x, F (0,x) = x
  H_zero : ∀ x, H (0,x) = x
  F_add : ∀ s t x, F (s+t,x) = F (s,F (t,x))
  H_add : ∀ s t x, H (s+t,x) = H (s,H (t,x))
  K_nonempty : K.Nonempty
  region : Set A
  region_open : IsOpen region
  K_in : K ⊆ region
  region_eq : region = interior C ∩ d ⁻¹' depthBox a
  reads_continuous : ContinuousOn d region
  toCore : ∀ x ∈ region, reverseWord F H (x,d x) ∈ K
  fromCore : ∀ x ∈ K, ∀ z ∈ depthBox a,
    flowWord F H (x,z) ∈ region ∧ d (flowWord F H (x,z)) = z
  toCore_continuous : ContinuousOn (fun x => reverseWord F H (x,d x)) region
  fromCore_continuous : ContinuousOn (flowWord F H) (K ×ˢ depthBox a)

namespace ProductFlowData

variable {d : A → ℝ × ℝ} {K C : Set A} {a : ℝ} (J : ProductFlowData d K C a)

theorem retract_after (x : A) (p : ℝ × ℝ) :
    reverseWord J.F J.H (flowWord J.F J.H (x,p),p) = x := by
  simp [flowWord,reverseWord,← J.H_add,← J.F_add,J.F_zero,J.H_zero]

theorem restore_after (x : A) (p : ℝ × ℝ) :
    flowWord J.F J.H (reverseWord J.F J.H (x,p),p) = x := by
  simp [flowWord,reverseWord,← J.F_add,← J.H_add,J.F_zero,J.H_zero]

def prodChartTo (x : A) : K × (ℝ × ℝ) := by
  classical
  exact (if h : x ∈ J.region then ⟨reverseWord J.F J.H (x,d x),J.toCore x h⟩
    else ⟨Classical.choose J.K_nonempty,Classical.choose_spec J.K_nonempty⟩,d x)

def prodChartInv (q : K × (ℝ × ℝ)) : A := flowWord J.F J.H (q.1.val,q.2)

@[simp] theorem prodChartTo_val {x : A} (hx : x ∈ J.region) :
    (J.prodChartTo x).1.val = reverseWord J.F J.H (x,d x) := by
  simp [prodChartTo,hx]

@[simp] theorem prodChartTo_read (x : A) : (J.prodChartTo x).2 = d x := rfl

def prodChart : OpenPartialHomeomorph A (K × (ℝ × ℝ)) where
  toFun := J.prodChartTo
  invFun := J.prodChartInv
  source := J.region
  target := Prod.snd ⁻¹' depthBox a
  map_source' x hx := by
    change (J.prodChartTo x).2 ∈ depthBox a
    rw [prodChartTo_read]
    exact (show x ∈ interior C ∩ d ⁻¹' depthBox a from J.region_eq ▸ hx).2
  map_target' q hq := (J.fromCore q.1.val q.1.property q.2 hq).1
  left_inv' x hx := by
    change flowWord J.F J.H ((J.prodChartTo x).1.val,(J.prodChartTo x).2) = x
    rw [J.prodChartTo_val hx,J.prodChartTo_read,J.restore_after]
  right_inv' q hq := by
    obtain ⟨h₁,h₂⟩ := J.fromCore q.1.val q.1.property q.2 hq
    apply Prod.ext
    · apply Subtype.ext
      change (J.prodChartTo (flowWord J.F J.H (q.1.val,q.2))).1.val = q.1.val
      rw [J.prodChartTo_val h₁]
      rw [h₂,J.retract_after]
    · exact h₂
  open_source := J.region_open
  open_target := (depthBox_open a).preimage continuous_snd
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      have h := continuousOn_iff_continuous_domRestrict.mp J.toCore_continuous
      exact h.congr (fun x => (J.prodChartTo_val x.property).symm)
    · exact continuousOn_iff_continuous_domRestrict.mp J.reads_continuous
  continuousOn_invFun := by
    apply J.fromCore_continuous.comp
    · exact (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd |>.continuousOn
    · exact fun q hq => ⟨q.1.property,hq⟩

@[simp] theorem prodChart_read (x : A) : (J.prodChart x).2 = d x := rfl

end ProductFlowData
end Product
end Poincare4D.H2K
