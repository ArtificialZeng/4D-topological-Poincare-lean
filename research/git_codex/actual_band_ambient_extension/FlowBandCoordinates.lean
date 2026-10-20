import ActualBandAmbientEnds

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Classical Manifold ContDiff

namespace Poincare4D.ActualBandAmbientExtension

variable {X : Type} [TopologicalSpace X]

/-- The elementary flow-coordinate helper.  Its actual native instance below
comes from the already constructed original regular-band flow. -/
structure HeightFlow (g : X → ℝ) (a b : ℝ) where
  flow : X → ℝ → X
  continuous : Continuous (fun p : X × ℝ => flow p.1 p.2)
  zero : ∀ x, flow x 0 = x
  add : ∀ x s t, flow x (t+s) = flow (flow x s) t
  value : ∀ x τ, g x ∈ Icc a b → g x-τ ∈ Icc a b → g (flow x τ) = g x-τ

def bandOpen (g : X → ℝ) (hg : Continuous g) (a b : ℝ) : Opens X :=
  ⟨g ⁻¹' Ioo a b, isOpen_Ioo.preimage hg⟩

abbrev HeightLevel (g : X → ℝ) (c : ℝ) := {x : X // g x = c}

variable {g : X → ℝ} {a b c : ℝ} (F : HeightFlow g a b)

theorem flow_from_level_value (hc : c ∈ Icc a b)
    (x : HeightLevel g c) (s : ℝ) (hs : s ∈ Icc a b) :
    g (F.flow x.val (c-s)) = s := by
  have hx : g x.val ∈ Icc a b := by rw [x.property]; exact hc
  have hxs : g x.val - (c-s) = s := by rw [x.property]; ring
  simpa only [hxs] using F.value x.val (c-s) hx (by rw [hxs]; exact hs)

theorem flow_to_level_value (hc : c ∈ Icc a b) (x : X)
    (hx : g x ∈ Icc a b) : g (F.flow x (g x-c)) = c := by
  have hxc : g x-(g x-c)=c := by ring
  simpa only [hxc] using F.value x (g x-c) hx (by rw [hxc]; exact hc)

/-- Coordinates on the SAME open regular band, from one fixed actual level.
All inverse and continuity laws are proved from the same original flow. -/
def flowBandHomeomorph (hg : Continuous g) (hc : c ∈ Icc a b) :
    (HeightLevel g c × Ioo a b) ≃ₜ bandOpen g hg a b where
  toFun p := ⟨F.flow p.1.val (c-p.2.val), by
    change g (F.flow p.1.val (c-p.2.val)) ∈ Ioo a b
    rw [(flow_from_level_value F) hc p.1 p.2.val ⟨p.2.property.1.le,p.2.property.2.le⟩]
    exact p.2.property⟩
  invFun x := (⟨F.flow x.val (g x.val-c),
    (flow_to_level_value F) hc x.val ⟨x.property.1.le,x.property.2.le⟩⟩,
    ⟨g x.val,x.property⟩)
  left_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      change F.flow (F.flow p.1.val (c-p.2.val))
        (g (F.flow p.1.val (c-p.2.val))-c)=p.1.val
      rw [(flow_from_level_value F) hc p.1 p.2.val ⟨p.2.property.1.le,p.2.property.2.le⟩,
        ←F.add,show (p.2.val-c)+(c-p.2.val)=0 by ring,F.zero]
    · apply Subtype.ext
      exact (flow_from_level_value F) hc p.1 p.2.val ⟨p.2.property.1.le,p.2.property.2.le⟩
  right_inv x := by
    apply Subtype.ext
    change F.flow (F.flow x.val (g x.val-c)) (c-g x.val)=x.val
    rw [←F.add,show (c-g x.val)+(g x.val-c)=0 by ring,F.zero]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact F.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_const.sub (continuous_subtype_val.comp continuous_snd)))
  continuous_invFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact F.continuous.comp (continuous_subtype_val.prodMk
        ((hg.comp continuous_subtype_val).sub continuous_const))
    · exact (hg.comp continuous_subtype_val).subtype_mk _

theorem flowBandHomeomorph_value (hg : Continuous g) (hc : c ∈ Icc a b)
    (p : HeightLevel g c × Ioo a b) :
    g (((flowBandHomeomorph F) hg hc p).val)=p.2.val :=
  (flow_from_level_value F) hc p.1 p.2.val ⟨p.2.property.1.le,p.2.property.2.le⟩

@[simp] theorem flowBandHomeomorph_at_level (hg : Continuous g)
    (hc : c ∈ Ioo a b) (x : HeightLevel g c) :
    ((flowBandHomeomorph F) hg ⟨hc.1.le,hc.2.le⟩ (x,⟨c,hc⟩)).val=x.val := by
  change F.flow x.val (c-c)=x.val
  rw [sub_self,F.zero]

section ActualNative

open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {f : CappedCylinder (U:Set P) → ℝ}
  {l u : ℝ}

/-- No new flow is assumed: forget only the smoothness of the SAME actual
original producer's complete flow. -/
def actualHeightFlow (B : SmoothRegularFlow U f l u) : HeightFlow f l u where
  flow := B.flow
  continuous := B.smooth.continuous.comp (continuous_snd.prodMk continuous_fst)
  zero := B.zero
  add := B.add
  value := B.value

end ActualNative
end Poincare4D.ActualBandAmbientExtension
