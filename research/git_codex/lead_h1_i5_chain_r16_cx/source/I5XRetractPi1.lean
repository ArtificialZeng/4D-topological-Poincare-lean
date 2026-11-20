import I5XStatements

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {Z : Type} [TopologicalSpace Z]

/-- Strong deformation retraction of actual subspaces, retaining their inclusion. -/
def SetRetract (T K : Set Z) : Prop :=
  K ⊆ T ∧ ∃ H : C(unitInterval × T, T),
    (∀ x : T, H (0, x) = x) ∧ (∀ x : T, (H (1, x)).val ∈ K) ∧
    (∀ t (x : T), x.val ∈ K → H (t, x) = x)

theorem setRetract_of_stratRetract {P : Type} [TopologicalSpace P] {U : Opens P}
    {T K : Set (W U)} (h : StratRetract U T K) : SetRetract T K := by
  obtain ⟨hK, H, hzero, hstay, hone, hfix, _, _⟩ := h
  refine ⟨hK, ⟨fun z => ⟨H z, hstay z.1 z.2⟩, H.continuous.subtype_mk _⟩, ?_, hone, ?_⟩
  · intro x
    exact Subtype.ext (hzero x)
  · intro t x hx
    exact Subtype.ext (hfix t x hx)

theorem pi1Iso_of_setRetract {T K : Set Z} (h : SetRetract T K) :
    Pi1Iso K T h.1 := by
  obtain ⟨hK, H, h0, h1, hfix⟩ := h
  let f := inc K T hK
  let r : C(T, K) := ⟨fun t => ⟨(H (1, t)).val, h1 t⟩,
    (continuous_subtype_val.comp (H.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have hr (x : K) : r (f x) = x :=
    Subtype.ext (congrArg (fun w : T => w.val) (hfix 1 (f x) x.property))
  let rpath {a b : K} (p : Path (f a) (f b)) : Path a b :=
    (p.map r.continuous).cast (hr a).symm (hr b).symm
  refine ⟨?_, ?_, fun x => ⟨?_, ?_⟩⟩
  · intro y
    refine ⟨r y, ⟨?_⟩⟩
    exact (⟨⟨fun t => H (t, y), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      h0 y, rfl⟩ : Path y (f (r y))).symm
  · rintro x y ⟨p⟩
    exact ⟨rpath p⟩
  · intro a b hab
    obtain ⟨p, hp⟩ := Quotient.exists_rep a.toPath
    obtain ⟨q, hq⟩ := Quotient.exists_rep b.toPath
    have he : (Path.Homotopic.Quotient.mk (p.map f.continuous)) =
        Path.Homotopic.Quotient.mk (q.map f.continuous) := by
      change (Path.Homotopic.Quotient.mk p).map f = (Path.Homotopic.Quotient.mk q).map f
      rw [show Path.Homotopic.Quotient.mk p = a.toPath from hp,
        show Path.Homotopic.Quotient.mk q = b.toPath from hq]
      exact congrArg FundamentalGroup.toPath hab
    obtain ⟨F⟩ := Path.Homotopic.Quotient.eq.mp he
    have hrep (ζ : Path x x) : rpath (ζ.map f.continuous) = ζ := by
      apply Path.ext
      funext t
      exact hr (ζ t)
    have hpq : p.Homotopic q := by
      have F' := ((F.map r).pathCast (hr x).symm (hr x).symm)
      exact ⟨F'.cast (hrep p) (hrep q)⟩
    have hpq' : a.toPath = b.toPath := hp.symm.trans ((Path.Homotopic.Quotient.eq.mpr hpq).trans hq)
    exact congrArg FundamentalGroup.fromPath hpq'
  · intro a
    obtain ⟨p, hp⟩ := Quotient.exists_rep a.toPath
    let q := rpath p
    refine ⟨.fromPath (.mk q), ?_⟩
    have hh : p.Homotopic (q.map f.continuous) := by
      refine ⟨{ toFun := fun z => H (z.1, p z.2)
                continuous_toFun := H.continuous.comp (continuous_fst.prodMk (p.continuous.comp continuous_snd))
                map_zero_left := fun t => h0 (p t)
                map_one_left := fun _ => rfl
                prop' := ?_ }⟩
      intro t z hz
      rcases (show z = 0 ∨ z = 1 from hz) with rfl | rfl
      · change H (t, p 0) = p 0
        rw [show p 0 = f x from p.source]
        exact hfix t (f x) x.property
      · change H (t, p 1) = p 1
        rw [show p 1 = f x from p.target]
        exact hfix t (f x) x.property
    have hq : Path.Homotopic.Quotient.mk (q.map f.continuous) = a.toPath :=
      (Path.Homotopic.Quotient.eq.mpr hh.symm).trans hp
    exact congrArg FundamentalGroup.fromPath hq

end Poincare4D.H1.Handle.I5X
