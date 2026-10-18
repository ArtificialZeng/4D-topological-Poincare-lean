import ReverseClaspLocalHomology

/-! Normalize the actual disk relative class at each actual puncture by an
explicit boundary homotopy in the punctured complex plane. This removes a
local fundamental-class value premise without choosing an integer generator. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ReverseClasp
open Set Metric Topology ContinuousMap
open IndependentSignedClasp ClaspSpanning ClaspHomology DifferentialGeometry.Topology

def puncturedPlane : Set ℂ := {0}ᶜ

def planeCircle : C(Circle,puncturedPlane) :=
  ⟨fun q => ⟨q,Circle.coe_ne_zero q⟩,continuous_subtype_val.subtype_mk _⟩

theorem translated_boundary_ne_zero (k : Fin 4) (t : unitInterval) (q : Circle) :
    (q:ℂ)-((t:ℝ)*root k:ℝ)≠0 := by
  have hr : |root k|<1 := abs_lt.mpr (root_interior k)
  have hb : |(t:ℝ)*root k|<1 := by
    rw [abs_mul,abs_of_nonneg t.property.1]
    exact (mul_le_mul_of_nonneg_right t.property.2 (abs_nonneg _)).trans_lt (by simpa using hr)
  intro he
  have hn := congrArg norm (sub_eq_zero.mp he)
  rw [Circle.norm_coe,Complex.norm_real,Real.norm_eq_abs] at hn
  linarith

def shiftedCircle (k : Fin 4) : C(Circle,puncturedPlane) :=
  ⟨fun q => ⟨(q:ℂ)-(root k:ℂ),by simpa [puncturedPlane] using translated_boundary_ne_zero k 1 q⟩,
    (continuous_subtype_val.sub continuous_const).subtype_mk _⟩

/-- Move the omitted interior point to the origin while the boundary stays
nonzero throughout; this is an actual homotopy, not an assigned local degree. -/
def boundaryTranslationHomotopy (k : Fin 4) : planeCircle.Homotopy (shiftedCircle k) where
  toFun p := ⟨(p.2:ℂ)-((p.1:ℝ)*root k:ℝ),translated_boundary_ne_zero k p.1 p.2⟩
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  map_zero_left q := by apply Subtype.ext; simp [planeCircle]
  map_one_left q := by apply Subtype.ext; simp [shiftedCircle]

def translateDisk (k : Fin 4) : C(UnitDisk,ℂ) :=
  ⟨fun p => (p:ℂ)-(root k:ℂ),continuous_subtype_val.sub continuous_const⟩

theorem translateDisk_mapsTo (k : Fin 4) : MapsTo (translateDisk k) puncturedDisk puncturedPlane := by
  intro p hp he
  have hval : (p:ℂ)=(root k:ℂ) := sub_eq_zero.mp he
  exact hp ⟨k,Subtype.ext hval.symm⟩

theorem translated_boundary_factorization (k : Fin 4) :
    (singularPairRestriction (translateDisk k) (translateDisk_mapsTo k)).comp puncturedBoundary=
      shiftedCircle k := by
  apply ContinuousMap.ext
  intro q
  rfl

/-- The actual class of our punctured reverse disk, mapped to local homology
at the k-th puncture and translated to zero. -/
def localizedDiskClass (k : Fin 4) (c : H1 Circle) : integralRelativeHomology 2 puncturedPlane :=
  integralRelativeHomologyMap 2 (translateDisk k) (translateDisk_mapsTo k) (diskRelativeClass c)

/-- A common normalization in actual local H2(C,C-minus-zero;Z), specified by
the actual connecting isomorphism and the positive original circle inclusion. -/
def originDiskClass (c : H1 Circle) : integralRelativeHomology 2 puncturedPlane :=
  (integralRelativeConnectingEquivOfContractible 1 (by decide) puncturedPlane).symm (Hmap planeCircle c)

theorem originDiskClass_boundary (c : H1 Circle) :
    integralRelativeConnecting 1 puncturedPlane (originDiskClass c)=Hmap planeCircle c :=
  (integralRelativeConnectingEquivOfContractible 1 (by decide) puncturedPlane).apply_symm_apply _

/-- Every ACTUAL puncture localization of the original reverse-disk class
has the SAME normalization, proved using the explicit homotopy above.
Only k and c are inputs; a fundamental-class value is not assumed. -/
theorem localizedDiskClass_eq_origin (k : Fin 4) (c : H1 Circle) :
    localizedDiskClass k c=originDiskClass c := by
  apply (integralRelativeConnectingEquivOfContractible 1 (by decide) puncturedPlane).injective
  change integralRelativeConnecting 1 puncturedPlane (localizedDiskClass k c)=
    integralRelativeConnecting 1 puncturedPlane (originDiskClass c)
  rw [originDiskClass_boundary]
  have hn := LinearMap.congr_fun
    (integralRelativeConnecting_natural 1 (translateDisk k) (translateDisk_mapsTo k)) (diskRelativeClass c)
  change Hmap (singularPairRestriction (translateDisk k) (translateDisk_mapsTo k))
    (integralRelativeConnecting 1 puncturedDisk (diskRelativeClass c))=
      integralRelativeConnecting 1 puncturedPlane (localizedDiskClass k c) at hn
  rw [diskRelativeClass_boundary,←Hmap_comp,translated_boundary_factorization] at hn
  rw [←hn]
  exact (LinearMap.congr_fun (integralSingularHomologyMap_homotopic 1
    ⟨boundaryTranslationHomotopy k⟩) c).symm

end Poincare4D.ReverseClasp
