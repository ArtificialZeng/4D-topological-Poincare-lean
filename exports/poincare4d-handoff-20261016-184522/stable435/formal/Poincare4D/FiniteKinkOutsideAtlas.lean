import Poincare4D.FiniteKinkLocalAtlas
import Poincare4D.TwoKinkOutsideAtlas

/-! Outside charts for arbitrary finite kink count. Actual free windows
and a scaled protected outer annulus give complete off-trace coverage. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteKinkAtlas
open Set Metric Topology Function DifferentialGeometry.Topology GlobalSelfPlumbing
open TwoKinkAtlas (NormalDisk isOpenEmbedding_intoSubset lowerWindow isOpenEmbedding_lowerWindow smallBase_mem)
variable {n:ℕ}

def freeBase (n:ℕ):Set Plane:={z | ‖z‖< FiniteKinkPorts.outerRadius n ∧ ∀a:FiniteKinkPorts.Label n,portRadius< dist z (FiniteKinkPorts.center a)}

theorem isOpen_freeBase (n:ℕ):IsOpen (freeBase n) := by
  apply (isOpen_lt continuous_norm continuous_const).inter
  have h:=isOpen_iInter_of_finite (fun a:FiniteKinkPorts.Label n=>
    isOpen_lt (continuous_const (y:=portRadius))
      ((continuous_id:Continuous (fun z:Plane=> z)).dist (continuous_const (y:=FiniteKinkPorts.center a))))
  have he: {z:Plane | ∀a:FiniteKinkPorts.Label n,portRadius< dist z (FiniteKinkPorts.center a)}=
      ⋂a:FiniteKinkPorts.Label n,{z:Plane|portRadius< dist z (FiniteKinkPorts.center a)}:=by
    ext z
    simp
  change IsOpen ({z:Plane | ∀a:FiniteKinkPorts.Label n,portRadius< dist z (FiniteKinkPorts.center a)}:Set Plane)
  rw [he]
  exact h

theorem freeBase_subset (n:ℕ):freeBase n⊆FiniteKinkPorts.outsideBase n := by
  rintro z ⟨hz,ha⟩
  refine ⟨mem_closedBall_zero_iff.mpr hz.le,?_⟩
  intro h
  obtain ⟨a,ha'⟩:=mem_iUnion.mp h
  exact (not_lt_of_ge (ha a).le) (mem_ball.mp ha')

def innerWindow (n:ℕ) (q:Plane) :Set Plane:=freeBase n ∩ ball q (1/2)
abbrev InnerWindow (n:ℕ) (q:Plane):=innerWindow n q × NormalDisk

theorem isOpen_innerWindow (q:Plane):IsOpen (innerWindow n q):=(isOpen_freeBase n).inter isOpen_ball

def innerNew (q:Plane):InnerWindow n q→FiniteKinkPorts.Outside n:=
  Prod.map (fun z=>⟨z.1,freeBase_subset n z.2.1⟩) id

theorem isOpenEmbedding_innerNew (q:Plane):IsOpenEmbedding (innerNew (n:=n) q):=by
  apply IsOpenEmbedding.prodMap _ IsOpenEmbedding.id
  exact isOpenEmbedding_intoSubset Subtype.val (isOpen_innerWindow (n:=n) q).isOpenEmbedding_subtypeVal
    (FiniteKinkPorts.outsideBase n) (fun z=> freeBase_subset n z.2.1)

def innerOld (q:Plane):InnerWindow n q→Outside:=
  Prod.map (fun z=>⟨z.1-q,smallBase_mem _ (by simpa [mem_ball,dist_eq_norm] using z.2.2)⟩) id

theorem isOpenEmbedding_innerOld (q:Plane):IsOpenEmbedding (innerOld (n:=n) q):=by
  apply IsOpenEmbedding.prodMap _ IsOpenEmbedding.id
  have he:IsOpenEmbedding (fun z:innerWindow n q=>(z:Plane)-q):=
    (Homeomorph.subRight q).isOpenEmbedding.comp (isOpen_innerWindow (n:=n) q).isOpenEmbedding_subtypeVal
  exact isOpenEmbedding_intoSubset _ he outsideBase _

theorem innerNew_misses (q:Plane) (z:InnerWindow n q):innerNew q z∉range FiniteKinkPorts.outsidePort:=by
  rintro ⟨a,ha⟩
  have he:FiniteKinkPorts.center a.1+(a.2.1:Plane)=(z.1:Plane):=
    congrArg (fun p:FiniteKinkPorts.Outside n=>(p.1:Plane)) ha
  have hgt:=z.1.2.1.2 a.1
  rw [←he,dist_eq_norm,add_sub_cancel_left,mem_sphere_zero_iff_norm.mp a.2.1.2] at hgt
  exact lt_irrefl _ hgt

theorem innerOld_misses (q:Plane) (z:InnerWindow n q):innerOld q z∉range outsidePorts:=by
  rintro ⟨a,ha⟩
  have he:center a.1+(a.2.1:Plane)=(z.1:Plane)-q:=
    congrArg (fun p:Outside=>(p.1:Plane)) ha
  have hs:‖(z.1:Plane)-q‖<1/2:=by simpa [mem_ball,dist_eq_norm] using z.1.2.2
  have ht:=norm_sub_le (center a.1+(a.2.1:Plane)) (a.2.1:Plane)
  rw [add_sub_cancel_right,norm_center,he,mem_sphere_zero_iff_norm.mp a.2.1.2] at ht
  norm_num [portRadius] at ht
  linarith

theorem freeBase_of_away (p:FiniteKinkPorts.Outside n) (hn:‖(p.1:Plane)‖< FiniteKinkPorts.outerRadius n)
    (hp:p∉range FiniteKinkPorts.outsidePort):(p.1:Plane)∈freeBase n:=by
  refine ⟨hn,fun a=>?_⟩
  have hle:=outside_lower a p.1 p.1.2
  apply lt_of_le_of_ne hle
  intro he
  apply hp
  let z:sphere (0:Plane) portRadius:=⟨(p.1:Plane)-FiniteKinkPorts.center a,
    mem_sphere_zero_iff_norm.mpr (by simpa [dist_eq_norm] using he.symm)⟩
  refine ⟨⟨a,(z,p.2)⟩,Prod.ext (Subtype.ext ?_) rfl⟩
  change FiniteKinkPorts.center a+((p.1:Plane)-FiniteKinkPorts.center a)=(p.1:Plane)
  abel

theorem exists_chart_outside_inner (sign:Fin n→Bool) (p:FiniteKinkPorts.Outside n)
    (hn:‖(p.1:Plane)‖< FiniteKinkPorts.outerRadius n) (hp:p∉range FiniteKinkPorts.outsidePort):
    ∃e:OpenPartialHomeomorph (FiniteKinkPlumbing.Space sign) Model,
      FiniteKinkPlumbing.outsideInclusion sign p∈e.source:=by
  let q:Plane:=p.1
  let z:InnerWindow n q:=(⟨p.1,freeBase_of_away p hn hp,by simp [q]⟩,p.2)
  let :Nonempty (InnerWindow n q):=⟨z⟩
  have ho:=isOpenEmbedding_lowerWindow (localPorts false) outsidePorts (injective_localPorts false)
    isClosedEmbedding_outsidePorts.isClosed_range (innerOld q) (isOpenEmbedding_innerOld (n:=n) q) (innerOld_misses q)
  have ht:=isOpenEmbedding_lowerWindow (FiniteKinkPlumbing.localPorts sign) FiniteKinkPorts.outsidePort
    (FiniteKinkPlumbing.injective_localPorts sign) (FiniteKinkPorts.isClosedEmbedding_outsidePort n).isClosed_range
    (innerNew q) (isOpenEmbedding_innerNew (n:=n) q) (innerNew_misses q)
  obtain ⟨e,he⟩:=CompactPlumbingManifold.exists_chart false (lowerWindow _ _ (innerOld q) z)
  exact ⟨ActualAttachmentAtlas.transportChart _ ho _ ht e,
    ActualAttachmentAtlas.transportChart_mem _ ho _ ht e z he⟩


def scale (n:ℕ):ℝ:=3/FiniteKinkPorts.outerRadius n
def inverseScale (n:ℕ):ℝ:=FiniteKinkPorts.outerRadius n/3

theorem scale_pos (n:ℕ):0< scale n:=div_pos (by norm_num) (FiniteKinkPorts.outerRadius_pos n)
theorem inverseScale_pos (n:ℕ): 0 < inverseScale n:=div_pos (FiniteKinkPorts.outerRadius_pos n) (by norm_num)

theorem scale_mul_radius (n:ℕ):scale n*FiniteKinkPorts.outerRadius n=3:=
  div_mul_cancel₀ _ (FiniteKinkPorts.outerRadius_pos n).ne'

theorem inverseScale_mul_three (n:ℕ):inverseScale n*3=FiniteKinkPorts.outerRadius n:=by
  dsimp [inverseScale]
  ring

theorem inverseScale_mul_scale (n:ℕ):inverseScale n*scale n=1:=by
  dsimp [scale,inverseScale]
  field_simp [(FiniteKinkPorts.outerRadius_pos n).ne']

theorem scale_le (n:ℕ):scale n≤3/4:=by
  apply (div_le_iff₀ (FiniteKinkPorts.outerRadius_pos n)).mpr
  have hn:0≤(n:ℝ):=Nat.cast_nonneg n
  dsimp [FiniteKinkPorts.outerRadius]
  linarith

def scaleHomeomorph (n:ℕ):Plane≃ₜPlane where
  toFun z:=scale n • z
  invFun z:=inverseScale n • z
  left_inv z:=by
    change inverseScale n • (scale n • z)=z
    rw [smul_smul,inverseScale_mul_scale,one_smul]
  right_inv z:=by
    change scale n • (inverseScale n • z)=z
    rw [smul_smul,mul_comm, inverseScale_mul_scale,one_smul]
  continuous_toFun:=(continuous_const (y:=scale n)).smul (continuous_id:Continuous (fun z:Plane=>z))
  continuous_invFun:=(continuous_const (y:=inverseScale n)).smul (continuous_id:Continuous (fun z:Plane=>z))

theorem norm_scale (n:ℕ) (z:Plane):‖scale n • z‖=scale n*‖z‖:=by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (scale_pos n)]

theorem norm_inverseScale (n:ℕ) (z:Plane):‖inverseScale n • z‖=inverseScale n*‖z‖:=by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inverseScale_pos n)]

def outerWindow (n:ℕ):Set Plane:=
  {z | ‖z‖≤ FiniteKinkPorts.outerRadius n ∧ FiniteKinkPorts.bandRadius n<‖z‖}
abbrev OuterWindow (n:ℕ):=outerWindow n × NormalDisk

theorem scaled_outer_bounds (z:outerWindow n):
    ‖scale n • (z:Plane)‖≤3 ∧ 3-scale n<‖scale n • (z:Plane)‖:=by
  rw [norm_scale]
  constructor
  · calc scale n*‖(z:Plane)‖≤ scale n*FiniteKinkPorts.outerRadius n:=
          mul_le_mul_of_nonneg_left z.2.1 (scale_pos n).le
      _=3:=scale_mul_radius n
  · calc 3-scale n=scale n*(FiniteKinkPorts.outerRadius n-1):=by
          rw [mul_sub,scale_mul_radius,mul_one]
      _< scale n*‖(z:Plane)‖:=mul_lt_mul_of_pos_left z.2.2 (scale_pos n)

theorem scaled_outer_mem (z:outerWindow n):scale n • (z:Plane)∈outsideBase:=by
  have hz:=scaled_outer_bounds z
  have hs:=scale_le n
  exact TwoKinkAtlas.outerWindow_old ⟨hz.1,by linarith⟩

def outerOldBase:outerWindow n→ outsideBase:=fun z=>⟨scale n • (z:Plane),scaled_outer_mem z⟩

theorem isOpenEmbedding_outerOldBase:IsOpenEmbedding (outerOldBase (n:=n)):=by
  refine ⟨((scaleHomeomorph n).isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _ _,?_⟩
  have he:range (outerOldBase (n:=n))={z:outsideBase | 3-scale n<‖(z:Plane)‖}:=by
    ext z
    constructor
    · rintro ⟨a,rfl⟩
      exact (scaled_outer_bounds a).2
    · intro hz
      have hle:‖inverseScale n • (z:Plane)‖≤ FiniteKinkPorts.outerRadius n:=by
        rw [norm_inverseScale]
        calc inverseScale n*‖(z:Plane)‖≤ inverseScale n*3:=
              mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp z.2.1) (inverseScale_pos n).le
          _=FiniteKinkPorts.outerRadius n:=inverseScale_mul_three n
      have hgt:FiniteKinkPorts.bandRadius n<‖inverseScale n • (z:Plane)‖:=by
        rw [norm_inverseScale]
        calc FiniteKinkPorts.bandRadius n=inverseScale n*(3-scale n):=by
              rw [mul_sub,inverseScale_mul_three,inverseScale_mul_scale]
              rfl
          _< inverseScale n*‖(z:Plane)‖:=mul_lt_mul_of_pos_left hz (inverseScale_pos n)
      refine ⟨⟨inverseScale n • (z:Plane),hle,hgt⟩,Subtype.ext ?_⟩
      change scale n • (inverseScale n • (z:Plane))=(z:Plane)
      rw [smul_smul,mul_comm,inverseScale_mul_scale,one_smul]
  rw [he]
  exact isOpen_lt continuous_const continuous_subtype_val.norm

def outerNewBase:outerWindow n→FiniteKinkPorts.Base n:=fun z=>
  ⟨z,FiniteKinkPorts.outer_band_mem_base z.2.1 z.2.2.le⟩

theorem isOpenEmbedding_outerNewBase:IsOpenEmbedding (outerNewBase (n:=n)):=by
  refine ⟨IsEmbedding.subtypeVal.codRestrict _ _,?_⟩
  have he:range (outerNewBase (n:=n))={z:FiniteKinkPorts.Base n | FiniteKinkPorts.bandRadius n<‖(z:Plane)‖}:=by
    ext z
    constructor
    · rintro ⟨a,rfl⟩; exact a.2.2
    · intro hz
      exact ⟨⟨z,mem_closedBall_zero_iff.mp z.2.1,hz⟩,rfl⟩
  rw [he]
  exact isOpen_lt continuous_const continuous_subtype_val.norm

def outerOld:OuterWindow n→Outside:=Prod.map outerOldBase id
def outerNew:OuterWindow n→FiniteKinkPorts.Outside n:=Prod.map outerNewBase id

theorem isOpenEmbedding_outerOld:IsOpenEmbedding (outerOld (n:=n)):=
  isOpenEmbedding_outerOldBase.prodMap IsOpenEmbedding.id

theorem isOpenEmbedding_outerNew:IsOpenEmbedding (outerNew (n:=n)):=
  isOpenEmbedding_outerNewBase.prodMap IsOpenEmbedding.id

theorem outerOld_misses (z:OuterWindow n):outerOld z∉range outsidePorts:=by
  rintro ⟨a,ha⟩
  have he:center a.1+(a.2.1:Plane)=scale n • (z.1:Plane):=
    congrArg (fun p:Outside=>(p.1:Plane)) ha
  have ht:=norm_add_le (center a.1) (a.2.1:Plane)
  rw [he,norm_center,mem_sphere_zero_iff_norm.mp a.2.1.2] at ht
  have hg:3-scale n<‖scale n • (z.1:Plane)‖:=(scaled_outer_bounds z.1).2
  have hs:=scale_le n
  rw [norm_scale] at ht hg
  norm_num [portRadius] at ht
  linarith

theorem outerNew_misses (z:OuterWindow n):outerNew z∉range FiniteKinkPorts.outsidePort:=by
  rintro ⟨a,ha⟩
  have hn:=FiniteKinkPorts.port_base_norm_le a.1 a.2.1
  have he:FiniteKinkPorts.center a.1+(a.2.1:Plane)=(z.1:Plane):=
    congrArg (fun p:FiniteKinkPorts.Outside n=>(p.1:Plane)) ha
  rw [he] at hn
  have hg:=z.1.2.2
  dsimp [FiniteKinkPorts.bandRadius,FiniteKinkPorts.outerRadius] at hg
  linarith

theorem exists_chart_outside_outer (sign:Fin n→Bool) (p:FiniteKinkPorts.Outside n)
    (hn:FiniteKinkPorts.bandRadius n<‖(p.1:Plane)‖):
    ∃e:OpenPartialHomeomorph (FiniteKinkPlumbing.Space sign) Model,
      FiniteKinkPlumbing.outsideInclusion sign p∈e.source:=by
  let z:OuterWindow n:=(⟨p.1,mem_closedBall_zero_iff.mp p.1.2.1,hn⟩,p.2)
  let :Nonempty (OuterWindow n):=⟨z⟩
  have ho:=isOpenEmbedding_lowerWindow (localPorts false) outsidePorts (injective_localPorts false)
    isClosedEmbedding_outsidePorts.isClosed_range (outerOld (n:=n))
    (isOpenEmbedding_outerOld (n:=n)) (outerOld_misses (n:=n))
  have ht:=isOpenEmbedding_lowerWindow (FiniteKinkPlumbing.localPorts sign) FiniteKinkPorts.outsidePort
    (FiniteKinkPlumbing.injective_localPorts sign) (FiniteKinkPorts.isClosedEmbedding_outsidePort n).isClosed_range
    (outerNew (n:=n)) (isOpenEmbedding_outerNew (n:=n)) (outerNew_misses (n:=n))
  obtain ⟨e,he⟩:=CompactPlumbingManifold.exists_chart false (lowerWindow _ _ (outerOld (n:=n)) z)
  exact ⟨ActualAttachmentAtlas.transportChart _ ho _ ht e,
    ActualAttachmentAtlas.transportChart_mem _ ho _ ht e z he⟩
end Poincare4D.FiniteKinkAtlas
