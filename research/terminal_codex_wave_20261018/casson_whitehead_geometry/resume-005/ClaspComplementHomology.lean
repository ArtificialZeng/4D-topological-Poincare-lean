import ClaspHomologyProduct

/-! The normal correction is evaluated in the original knot-complement
integral H1, for the frozen geometric tube and parallel. No homological
longitude value or linking theorem is an input. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.ClaspHomology
open Set Metric Topology ContinuousMap
open IndependentSignedClasp ClaspSpanning DifferentialGeometry.Topology

/-- Nonzero radius 1/200 in the unchanged original reflected normal disk. -/
def normalCircle (u : Circle) : Disk :=
  ⟨(u:ℂ)*(1/200:ℂ),by
    rw [mem_closedBall_zero_iff,norm_mul,Circle.norm_coe,one_mul]
    norm_num⟩

theorem normalCircle_norm (u : Circle) : ‖(normalCircle u:ℂ)‖=1/200 := by
  change ‖(u:ℂ)*(1/200:ℂ)‖=1/200
  rw [norm_mul,Circle.norm_coe,one_mul]
  norm_num

theorem normalCircle_continuous : Continuous normalCircle := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.mul continuous_const

def sphereTorus (negative : Bool) : C(Circle×Circle,ClaspSpanning.SphereThree) :=
  ⟨fun p => ⟨(orientedTube negative (p.1,normalCircle p.2)).val,
      tubeValue_sphere negative (orientedParameters (p.1,normalCircle p.2))⟩,
    ((continuous_subtype_val.comp (orientedTube negative).continuous).comp
      (continuous_fst.prodMk (normalCircle_continuous.comp continuous_snd))).subtype_mk _⟩

theorem sphereTorus_avoids_core (negative : Bool) (p : Circle×Circle) :
    sphereTorus negative p∉range (sphereCurve negative) := by
  rintro ⟨q,he⟩
  have he' : orientedTube negative (q,normalZero)=
      orientedTube negative (p.1,normalCircle p.2) := by
    rw [orientedTube_center]
    apply Subtype.ext
    exact congrArg (fun s : ClaspSpanning.SphereThree => s.val) he
  have hh := congrArg (fun p : Torus => ‖(p.2:ℂ)‖)
    ((isClosedEmbedding_orientedTube negative).injective he')
  rw [normalCircle_norm] at hh
  norm_num [normalZero] at hh

/-- An ACTUAL torus in the complement of the unchanged core in original S3.
Its meridian has the disk reflection from orientedTube, with no new choice. -/
def torusInComplement (negative : Bool) : C(Circle×Circle,CurveComplement negative) :=
  ⟨fun p => ⟨sphereTorus negative p,sphereTorus_avoids_core negative p⟩,
    (sphereTorus negative).continuous.subtype_mk _⟩

def fixedLongitude (negative : Bool) : C(Circle,CurveComplement negative) :=
  (torusInComplement negative).comp (leftAxis (1:Circle))

def normalMeridian (negative : Bool) : C(Circle,CurveComplement negative) :=
  (torusInComplement negative).comp (rightAxis (1:Circle))

theorem fixedLongitude_value (negative : Bool) (q : Circle) :
    (fixedLongitude negative q).val.val=
      (orientedTube negative (q,halfNormal)).val := by
  change (orientedTube negative (q,normalCircle 1)).val=_
  have hn : normalCircle 1=halfNormal := by apply Subtype.ext; simp [normalCircle,halfNormal]
  rw [hn]

theorem normalMeridian_value (negative : Bool) (u : Circle) :
    (normalMeridian negative u).val.val=
      (orientedTube negative (1,normalCircle u)).val := rfl

/-- Literal factorization of the FROZEN parallel, not a new definition of it. -/
theorem frozen_parallel_factorization (negative : Bool) :
    parallelInComplement negative=(torusInComplement negative).comp
      (pair (ContinuousMap.id Circle) (signedPower negative)) := by
  apply ContinuousMap.ext
  intro q
  rfl

/-- The full integral H1 correction law in the actual knot complement.
The only inputs are the sign and an actual source homology class. -/
theorem frozen_parallel_homology (negative : Bool) (c : H1 Circle) :
    Hmap (parallelInComplement negative) c=
      Hmap (fixedLongitude negative) c+
        (if negative then (2:ℤ) else -2) • Hmap (normalMeridian negative) c := by
  rw [frozen_parallel_factorization,Hmap_comp,
    pair_homology (1:Circle) (1:Circle),map_add,Hmap_id,signedPower_homology,
    map_zsmul,map_zsmul,←Hmap_comp,←Hmap_comp]
  rfl

/-- Exact remaining geometric relation. This is an equivalence justified by
the proved H1 identity, not a proof or an assumption of the framing target. -/
theorem zeroFraming_iff_longitude_relation (negative : Bool) :
    ZeroFraming negative ↔ ∀ c : H1 Circle,
      Hmap (fixedLongitude negative) c=
        (-(if negative then (2:ℤ) else -2)) • Hmap (normalMeridian negative) c := by
  unfold ZeroFraming
  constructor
  · intro hz c
    have he := frozen_parallel_homology negative c
    have hz' := hz c
    change Hmap (parallelInComplement negative) c=0 at hz'
    rw [hz'] at he
    rw [neg_zsmul]
    exact eq_neg_of_add_eq_zero_left he.symm
  · intro hr c
    change Hmap (parallelInComplement negative) c=0
    rw [frozen_parallel_homology,hr,neg_zsmul,neg_add_cancel]

end Poincare4D.ClaspHomology
