import Poincare4D.FiniteKinkQuotient
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! An actual closed product collar of the entire retained outer marking
in every finite-kink child. Its initial strip is exactly the existing actual
open outer band of the quotient; no manifold or collar field is supplied. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteChildOuterCollar
open Set Metric Topology Function
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteKinkPorts (outerRadius bandRadius OuterTorus)
variable {n:ℕ}

theorem radius_ge_four (n:ℕ):4≤outerRadius n:=by
  dsimp [outerRadius]
  linarith [show (0:ℝ)≤n by positivity]

def collarBase (z:sphere (0:Plane) (outerRadius n)) (t:unitInterval):Plane:=
  (1-(t:ℝ)/outerRadius n) • (z:Plane)

theorem norm_collarBase (z:sphere (0:Plane) (outerRadius n)) (t:unitInterval):
    ‖collarBase z t‖=outerRadius n-(t:ℝ):=by
  have hR:=FiniteKinkPorts.outerRadius_pos n
  have hcoef:0≤1-(t:ℝ)/outerRadius n:=by
    have ht:(t:ℝ)≤outerRadius n:=t.2.2.trans (by linarith [radius_ge_four n])
    have hd: (t:ℝ)/outerRadius n≤1:=(div_le_one hR).mpr ht
    linarith
  rw [collarBase,norm_smul,Real.norm_eq_abs,abs_of_nonneg hcoef,
    mem_sphere_zero_iff_norm.mp z.2,sub_mul,one_mul,div_mul_cancel₀ _ hR.ne']

theorem collarBase_mem_outsideBase (z:sphere (0:Plane) (outerRadius n)) (t:unitInterval):
    collarBase z t∈FiniteKinkPorts.outsideBase n:=by
  apply FiniteKinkPorts.outer_band_mem_base
  · rw [norm_collarBase]
    linarith [t.2.1]
  · rw [norm_collarBase]
    dsimp [bandRadius]
    linarith [t.2.2]

def collarOutside (n:ℕ):OuterTorus n×unitInterval→FiniteKinkPorts.Outside n:=
  fun p=>(⟨collarBase p.1.1 p.2,collarBase_mem_outsideBase p.1.1 p.2⟩,p.1.2)

theorem continuous_collarOutside (n:ℕ):Continuous (collarOutside n):=by
  exact (((continuous_const.sub
    ((continuous_subtype_val.comp continuous_snd).div_const (outerRadius n))).smul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).subtype_mk _).prodMk
    (continuous_snd.comp continuous_fst)

theorem injective_collarOutside (n:ℕ):Injective (collarOutside n):=by
  rintro ⟨⟨z,v⟩,s⟩ ⟨⟨w,u⟩,t⟩ h
  have hb:collarBase z s=collarBase w t:=congrArg (fun p:FiniteKinkPorts.Outside n=>(p.1:Plane)) h
  have hn:=congrArg norm hb
  rw [norm_collarBase,norm_collarBase] at hn
  have hst:s=t:=Subtype.ext (by linarith)
  subst t
  have hcoef:0<1-(s:ℝ)/outerRadius n:=by
    apply sub_pos.mpr
    apply (div_lt_one (FiniteKinkPorts.outerRadius_pos n)).mpr
    exact s.2.2.trans_lt (by linarith [radius_ge_four n])
  have hz:z=w:=Subtype.ext ((smul_right_injective Plane hcoef.ne') hb)
  have hv:v=u:=congrArg (fun p:FiniteKinkPorts.Outside n=>p.2) h
  subst w
  subst u
  rfl

theorem isClosedEmbedding_collarOutside (n:ℕ):IsClosedEmbedding (collarOutside n):=
  (continuous_collarOutside n).isClosedEmbedding (injective_collarOutside n)

def collar (sign:Fin n→Bool):OuterTorus n×unitInterval→FiniteKinkPlumbing.Space sign:=
  FiniteKinkPlumbing.outsideInclusion sign ∘ collarOutside n

theorem isClosedEmbedding_collar (sign:Fin n→Bool):IsClosedEmbedding (collar sign):=
  (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).comp (isClosedEmbedding_collarOutside n)

@[simp] theorem collar_zero (sign:Fin n→Bool) (p:OuterTorus n):
    collar sign (p,0)=FiniteKinkPlumbing.outerMark sign p:=by
  simp [collar,collarOutside,collarBase,FiniteKinkPlumbing.outerMark,FiniteKinkPorts.outerMark]

/-- Inverse coordinates for every point of the actual open outer band. -/
theorem outerOpen_subset_range_collarOutside:
    FiniteKinkPlumbing.outerOpen n⊆range (collarOutside n):=by
  intro x hx
  let m:ℝ:=‖(x.1:Plane)‖
  have hlo:outerRadius n-1<m:=hx
  have hhi:m≤outerRadius n:=mem_closedBall_zero_iff.mp x.1.2.1
  have hm:0<m:=by linarith [radius_ge_four n]
  let z:sphere (0:Plane) (outerRadius n):=⟨(outerRadius n/m) • (x.1:Plane),by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (FiniteKinkPorts.outerRadius_pos n) hm)]
    exact div_mul_cancel₀ (outerRadius n) hm.ne'⟩
  let t:unitInterval:=⟨outerRadius n-m,by constructor <;> linarith⟩
  refine ⟨((z,x.2),t),?_⟩
  apply Prod.ext
  · apply Subtype.ext
    change (1-(outerRadius n-m)/outerRadius n) • ((outerRadius n/m) • (x.1:Plane))=(x.1:Plane)
    rw [smul_smul]
    have hscalar:(1-(outerRadius n-m)/outerRadius n)*(outerRadius n/m)=1:=by
      field_simp [hm.ne',(FiniteKinkPorts.outerRadius_pos n).ne']
      ring
    rw [hscalar,one_smul]
  · rfl

def productCollar (sign:Fin n→Bool):C(OuterTorus n×Icc (0:ℝ) 1,FiniteKinkPlumbing.Space sign):=
  ⟨collar sign,(isClosedEmbedding_collar sign).continuous⟩

theorem image_initial_strip (sign:Fin n→Bool):
    productCollar sign '' {p|(p.2:ℝ)<1}=range (FiniteKinkPlumbing.outerOpenMap sign):=by
  ext x
  constructor
  · rintro ⟨⟨p,t⟩,ht,rfl⟩
    refine ⟨⟨collarOutside n (p,t),?_⟩,rfl⟩
    change bandRadius n<‖collarBase p.1 t‖
    rw [norm_collarBase]
    dsimp [bandRadius]
    change (t:ℝ)<1 at ht
    linarith
  · rintro ⟨q,rfl⟩
    obtain ⟨p,hp⟩:=outerOpen_subset_range_collarOutside q.2
    refine ⟨p,?_,congrArg (FiniteKinkPlumbing.outsideInclusion sign) hp⟩
    have hn:=congrArg (fun q:FiniteKinkPorts.Outside n=>‖(q.1:Plane)‖) hp
    change ‖collarBase p.1.1 p.2‖=‖(q.1.1:Plane)‖ at hn
    rw [norm_collarBase] at hn
    have hq:outerRadius n-1<‖(q.1.1:Plane)‖:=q.2
    change (p.2:ℝ)<1
    linarith

theorem isOpen_image_initial_strip (sign:Fin n→Bool):
    IsOpen (productCollar sign '' {p|(p.2:ℝ)<1}):=by
  rw [image_initial_strip]
  exact (FiniteKinkPlumbing.isOpenEmbedding_outerOpenMap sign).isOpen_range

theorem outerMark_subset_interior_range_collar (sign:Fin n→Bool):
    range (FiniteKinkPlumbing.outerMark sign)⊆interior (range (collar sign)):=by
  rintro _ ⟨p,rfl⟩
  apply (isOpen_image_initial_strip sign).subset_interior_iff.mpr
  · rintro _ ⟨q,_,rfl⟩
    exact ⟨q,rfl⟩
  · exact ⟨(p,0),by norm_num,collar_zero sign p⟩

def collarHomeomorph (sign:Fin n→Bool):
    OuterTorus n×unitInterval≃ₜrange (collar sign):=
  (isClosedEmbedding_collar sign).isEmbedding.toHomeomorph
end Poincare4D.FiniteChildOuterCollar
