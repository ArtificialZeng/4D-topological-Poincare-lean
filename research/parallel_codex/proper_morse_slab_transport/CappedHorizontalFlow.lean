import CappedBoundary
import Poincare4D.BasicTopology
import DifferentialGeometry.Topology.Morse.RegularLevel.NoCriticalValues
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-! A genuine horizontal flow on the literal capped cobordism. The end flow
is constructed from a compact regular band. Height is exactly preserved, so
both native faces are invariant and the whole top is fixed. -/
noncomputable section
set_option autoImplicit false
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ProperMorseSlabTransport
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse DifferentialGeometry.Analysis.ODE ProperCobordism

variable {P : Type*} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped

private def cutoff (d : ℝ) (t : unitInterval) : ℝ :=
  1-Real.smoothTransition (((t:ℝ)-d)/d)
private theorem cutoff_one {d : ℝ} (hd : 0<d) {t : unitInterval} (ht : (t:ℝ)≤d) :
    cutoff d t=1 := by
  rw [cutoff,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hd.le)]
  ring
private theorem cutoff_zero {d : ℝ} (hd : 0<d) {t : unitInterval} (ht : 2*d≤(t:ℝ)) :
    cutoff d t=0 := by
  have h : 1≤((t:ℝ)-d)/d := (le_div_iff₀ hd).mpr (by linarith)
  rw [cutoff,Real.smoothTransition.one_of_one_le h,sub_self]
private theorem smooth_cutoff (d : ℝ) :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ,ℝ) ∞ (cutoff d) := by
  exact contMDiff_const.sub ((Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).contMDiff.comp
    ((contMDiff_subtypeVal_Icc.sub contMDiff_const).div_const d))

omit [ChartedSpace Euclidean4 P] [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] [T2Space P] in
private def horizontal (U : Opens P) (d : ℝ) (hd : 0<d) (hd1 : 2*d≤1)
    (ψ : ℝ→P→P) (hzero : ∀x,ψ 0 x=x) (s : ℝ)
    (z : CappedCylinder (U:Set P)) : CappedCylinder (U:Set P) :=
  ⟨(ψ (s*cutoff d z.val.2) z.val.1,z.val.2),by
    by_cases ht : (z.val.2:ℝ)<1
    · exact Or.inl ht
    · have he : z.val.2=1 := Subtype.ext (le_antisymm z.val.2.property.2 (not_lt.mp ht))
      have hc : cutoff d z.val.2=0 := cutoff_zero hd (by rw [he];exact hd1)
      simp only [hc,mul_zero,hzero]
      exact z.property⟩

omit [ChartedSpace Euclidean4 P] [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] [T2Space P] in
private theorem horizontal_add (U : Opens P) (d : ℝ) (hd : 0<d) (hd1 : 2*d≤1)
    (ψ : ℝ→P→P) (hzero : ∀x,ψ 0 x=x)
    (hadd : ∀s t x,ψ (s+t) x=ψ t (ψ s x)) (s t : ℝ)
    (z : CappedCylinder (U:Set P)) :
    horizontal U d hd hd1 ψ hzero (s+t) z=
      horizontal U d hd hd1 ψ hzero t (horizontal U d hd hd1 ψ hzero s z) := by
  apply Subtype.ext
  apply Prod.ext
  · change ψ ((s+t)*cutoff d z.val.2) z.val.1=
      ψ (t*cutoff d z.val.2) (ψ (s*cutoff d z.val.2) z.val.1)
    rw [add_mul,hadd]
  · rfl
omit [ChartedSpace Euclidean4 P] [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] [T2Space P] in
private theorem horizontal_zero (U : Opens P) (d : ℝ) (hd : 0<d) (hd1 : 2*d≤1)
    (ψ : ℝ→P→P) (hzero : ∀x,ψ 0 x=x) (z : CappedCylinder (U:Set P)) :
    horizontal U d hd hd1 ψ hzero 0 z=z := by
  apply Subtype.ext
  simp [horizontal,hzero]
omit [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] [T2Space P] in
private theorem smooth_horizontal (U : Opens P) (d : ℝ) (hd : 0<d) (hd1 : 2*d≤1)
    (ψ : ℝ→P→P) (hzero : ∀x,ψ 0 x=x)
    (hψ : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Euclidean4)) 𝓘(ℝ,Euclidean4) ∞
      (fun q : ℝ×P=>ψ q.1 q.2)) (s : ℝ) :
    ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) ∞ (horizontal U d hd hd1 ψ hzero s) := by
  apply (ContMDiff.subtypeVal_comp_iff (CappedBoundary.cappedOpen U) _).mp
  have hv : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) ∞
      (Subtype.val : CappedCylinder (U:Set P)→P×unitInterval) := contMDiff_subtype_val (U:=CappedBoundary.cappedOpen U)
  exact (hψ.comp ((contMDiff_const.mul ((smooth_cutoff d).comp (contMDiff_snd.comp hv))).prodMk
    (contMDiff_fst.comp hv))).prodMk (contMDiff_snd.comp hv)

private def horizontalDiffeomorph (U : Opens P) (d : ℝ) (hd : 0<d) (hd1 : 2*d≤1)
    (ψ : ℝ→P→P) (hzero : ∀x,ψ 0 x=x)
    (hadd : ∀s t x,ψ (s+t) x=ψ t (ψ s x))
    (hψ : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Euclidean4)) 𝓘(ℝ,Euclidean4) ∞
      (fun q : ℝ×P=>ψ q.1 q.2)) (s : ℝ) :
    Diffeomorph ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (CappedCylinder (U:Set P)) (CappedCylinder (U:Set P)) ∞ where
  toEquiv :=
    { toFun := horizontal U d hd hd1 ψ hzero s
      invFun := horizontal U d hd hd1 ψ hzero (-s)
      left_inv := by intro z;rw [←horizontal_add U d hd hd1 ψ hzero hadd,add_neg_cancel,horizontal_zero]
      right_inv := by intro z;rw [←horizontal_add U d hd hd1 ψ hzero hadd,neg_add_cancel,horizontal_zero] }
  contMDiff_toFun := smooth_horizontal U d hd hd1 ψ hzero hψ s
  contMDiff_invFun := smooth_horizontal U d hd hd1 ψ hzero hψ (-s)

/-- From an actual compact regular end band, construct a smooth horizontal
ambient family on the SAME capped W. No flow or boundary-invariance premise is
supplied. Every height is preserved, the whole top is fixed, and on t≤d the
bottom flow transports EVERY shifted end sublevel from a-t to b-t. -/
theorem exists_capped_horizontal_transport [SigmaCompactSpace P]
    (U : Opens P) (f : P→ℝ) (hf : ContMDiff 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) ∞ f)
    (a b e : ℝ) (hab : a≤b) (hcompact : IsCompact (f ⁻¹' Icc (a-e) b))
    (hregular : ∀x∈f ⁻¹' Icc (a-e) b,¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f x)
    (d : ℝ) (hd : 0<d) (hd1 : d≤1/2) (hde : d≤e) :
    ∃ (K : Set P), IsCompact K ∧ f ⁻¹' Icc (a-e) b⊆K ∧
    ∃Φ : ℝ→Diffeomorph ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (CappedCylinder (U:Set P)) (CappedCylinder (U:Set P)) ∞,
      (∀z,Φ 0 z=z) ∧
      (∀s t z,Φ (s+t) z=Φ t (Φ s z)) ∧
      (∀s z,(Φ s z).val.2=z.val.2) ∧
      (∀(s:ℝ) (p:U),Φ s (top (U:Set P) p)=top (U:Set P) p) ∧
      (∀s z,z.val.1∉K ∨ 2*d≤(z.val.2:ℝ)→Φ s z=z) ∧
      (∀t:unitInterval,(t:ℝ)≤d→
        (fun z:CappedCylinder (U:Set P)=>Φ (a-b) z) ''
          {z | z.val.2=t ∧ f z.val.1+(t:ℝ)≤a}=
          {z | z.val.2=t ∧ f z.val.1+(t:ℝ)≤b}) := by
  let I := 𝓘(ℝ,Euclidean4)
  obtain ⟨v,hv,hK,hdf,hrate⟩ := exists_unitSpeedVectorField_on_strip I f hf (a-e) b hcompact hregular
  let hc := exists_globalIntegralCurve_of_compactSupport v hv hK
  let ψ : ℝ→P→P := fun s x=>curveAt v hc x s
  have hzero : ∀x,ψ 0 x=x := fun x=>curveAt_zero v hc x
  have hv1 := hv.of_le (by norm_num : (1:WithTop ℕ∞)≤∞)
  have hadd : ∀s t x,ψ (s+t) x=ψ t (ψ s x) := fun s t x=>curveAt_add v hv1 hc x s t
  have hψ : ContMDiff (𝓘(ℝ,ℝ).prod I) I ∞ (fun q:ℝ×P=>ψ q.1 q.2) :=
    contMDiff_curveAt v hv hc
  let Φ := horizontalDiffeomorph U d hd (by linarith) ψ hzero hadd hψ
  refine ⟨tsupport v,hK,?_,Φ,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    apply subset_closure
    intro hz
    have hh := hdf x hx
    have hzD : (mfderiv I 𝓘(ℝ,ℝ) f x) (v x)=0 := by
      rw [hz]
      exact (mfderiv I 𝓘(ℝ,ℝ) f x).map_zero
    rw [hzD] at hh
    change (0:ℝ) = -1 at hh
    norm_num at hh
  · exact horizontal_zero U d hd (by linarith) ψ hzero
  · exact horizontal_add U d hd (by linarith) ψ hzero hadd
  · intro s z;rfl
  · intro s p
    apply Subtype.ext
    change (ψ (s*cutoff d 1) p.val,(1:unitInterval))=(p.val,1)
    rw [cutoff_zero hd (by change 2*d≤1;linarith),mul_zero,hzero]
  · intro s z hz
    apply Subtype.ext
    apply Prod.ext
    · change ψ (s*cutoff d z.val.2) z.val.1=z.val.1
      rcases hz with hx|ht
      · exact curveAt_eq_self_of_not_mem_tsupport v hv hc hx _
      · rw [cutoff_zero hd ht,mul_zero,hzero]
    · rfl
  · intro t ht
    have htransport := sublevel_transport_of_stripUnitSpeedVectorField (I:=I) f hf
      (a:=a-(t:ℝ)) (b:=b-(t:ℝ)) (by linarith) v hv1
      (fun x hx=>hdf x ⟨by linarith [hx.1,ht,hde],by linarith [hx.2,t.property.1]⟩) hrate hc
    have heq (z:CappedCylinder (U:Set P)) (hz:z.val.2=t) :
        (Φ (a-b) z).val.1=ψ (a-b) z.val.1 := by
      change ψ ((a-b)*cutoff d z.val.2) z.val.1=ψ (a-b) z.val.1
      rw [hz,cutoff_one hd ht,mul_one]
    ext z
    constructor
    · rintro ⟨x,⟨hxt,hxa⟩,rfl⟩
      refine ⟨hxt,?_⟩
      have hh : ψ (a-b) x.val.1∈sublevel f (b-(t:ℝ)) := by
        rw [←htransport]
        refine ⟨x.val.1,?_,?_⟩
        · change f x.val.1≤a-(t:ℝ);linarith
        · dsimp [ψ];congr 1;ring
      change f _≤b-(t:ℝ) at hh
      rw [heq x hxt]
      linarith
    · intro hz
      have hx : z.val.1∈sublevel f (b-(t:ℝ)) := by change f z.val.1≤b-(t:ℝ);linarith [hz.2]
      rw [←htransport] at hx
      obtain ⟨p,hp,hpz⟩ := hx
      have hpz' : ψ (a-b) p=z.val.1 := by
        simpa only [show a-(t:ℝ)-(b-(t:ℝ))=a-b by ring] using hpz
      let x := (Φ (a-b)).symm z
      have hxt : x.val.2=t := hz.1
      have hxx : ψ (a-b) x.val.1=z.val.1 := by
        rw [←heq x hxt]
        exact congrArg (fun y:CappedCylinder (U:Set P)=>y.val.1) ((Φ (a-b)).apply_symm_apply z)
      have hxp : x.val.1=p := (curveAt_injective v hv1 hc (a-b)) (hxx.trans hpz'.symm)
      refine ⟨x,⟨hxt,?_⟩,(Φ (a-b)).apply_symm_apply z⟩
      change f p≤a-(t:ℝ) at hp
      rw [hxp];linarith
end Poincare4D.ProperMorseSlabTransport
