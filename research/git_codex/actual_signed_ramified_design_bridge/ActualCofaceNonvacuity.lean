import ActualSignedCofaceContract

/-! Constructed nonvacuity checks for the ORIGINAL signed cap parameters.
These certify real full torus/core parameters and injectivity, not the pending
ambient Whitehead normal form or the coface's global-boundary location. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualSignedRamifiedDesignBridge

open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open CassonDesignRealization.ArbitraryFinite (CompactHandle)
open CassonDesignRealization.ArbitraryTree (cap isClosedEmbedding_cap)
open FiniteKinkPorts (outerRadius outerRadius_pos)

/-- Distinct original closed coface parameters remain distinct. -/
theorem cofaceParam_injective (q : ℕ) : Function.Injective (cofaceParam q) := by
  intro a b h
  apply Prod.ext
  · have hw := congrArg (fun x : CompactHandle q => (x.2 : ℂ)) h
    change normalRadius • (a.1.toCircle : ℂ) = normalRadius • (b.1.toCircle : ℂ) at hw
    have hphase : a.1.toCircle = b.1.toCircle := Subtype.ext
      (smul_right_injective ℂ (by norm_num [normalRadius] : normalRadius ≠ 0) hw)
    have harg := congrArg (fun x : Circle => (Complex.arg (x : ℂ) : Real.Angle)) hphase
    simpa only [Real.Angle.arg_toCircle] using harg
  · apply Subtype.ext
    have hz := congrArg (fun x : CompactHandle q => (x.1 : ℂ)) h
    change (outerRadius q / 2) • (a.2 : ℂ) = (outerRadius q / 2) • (b.2 : ℂ) at hz
    exact smul_right_injective ℂ (div_pos (outerRadius_pos q) (by norm_num)).ne' hz

theorem continuous_cofaceParam (q : ℕ) : Continuous (cofaceParam q) := by
  have hc : Continuous (fun u : Real.Angle => u.toCircle) :=
    AddCircle.homeomorphCircle'.continuous
  exact (((continuous_subtype_val.comp continuous_snd).const_smul (outerRadius q / 2)).subtype_mk _).prodMk
    (((continuous_subtype_val.comp (hc.comp continuous_fst)).const_smul normalRadius).subtype_mk _)

/-- No whole-torus injectivity certificate is supplied: it follows from the
actual cap embedding and the literal original coface parametrization. -/
theorem actualCoface_injective (s : Bool) : Function.Injective (actualCoface s) :=
  (isClosedEmbedding_cap (fun _ : Fin 1 => s) 0 0).injective.comp (cofaceParam_injective 0)

theorem continuous_actualCoface (s : Bool) : Continuous (actualCoface s) :=
  (cap (fun _ : Fin 1 => s) 0 0).continuous.comp (continuous_cofaceParam 0)

theorem isClosedEmbedding_actualCoface (s : Bool) : IsClosedEmbedding (actualCoface s) :=
  (continuous_actualCoface s).isClosedEmbedding (actualCoface_injective s)

/-- The actual child's core, retaining its original normal-circle parameter. -/
def actualCore (s : Bool) (u : Real.Angle) : CompactHandle 1 :=
  actualCoface s (u, ⟨0, by simp⟩)

theorem actualCore_injective (s : Bool) : Function.Injective (actualCore s) := by
  intro u v h
  exact congrArg Prod.fst (actualCoface_injective s h)

theorem isClosedEmbedding_actualCore (s : Bool) : IsClosedEmbedding (actualCore s) :=
  ((continuous_actualCoface s).comp (continuous_id.prodMk continuous_const)).isClosedEmbedding
    (actualCore_injective s)

theorem actual_graph_core_nonempty (s : Bool) : (Set.range (actualCore s)).Nonempty :=
  ⟨actualCore s 0, ⟨0, rfl⟩⟩

end Poincare4D.ActualSignedRamifiedDesignBridge

#print axioms Poincare4D.ActualSignedRamifiedDesignBridge.actualCoface_injective
#print axioms Poincare4D.ActualSignedRamifiedDesignBridge.actualCore_injective
#print axioms Poincare4D.ActualSignedRamifiedDesignBridge.isClosedEmbedding_actualCore
#print axioms Poincare4D.ActualSignedRamifiedDesignBridge.actual_graph_core_nonempty
