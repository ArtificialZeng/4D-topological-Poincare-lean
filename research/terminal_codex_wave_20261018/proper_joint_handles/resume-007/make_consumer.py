# -*- coding: utf-8 -*-
from pathlib import Path
r=Path(__file__).resolve().parent
s=(r.parent/'resume-006/ActualNativeSlabProducts.lean').read_text()
s=s.replace('import NativeRegularSlabProducts','import ActualNativeSlabProducts\nimport JointRoundedAttachments')
start=s.index('/-!');end=s.index('noncomputable section',start)
s=s[:start]+'''/-! Type-0 native critical attachment input, preserving the original all-witness
supplier. The native reference rounding homeomorphism is Type-0; no claim of
universe-polymorphic crossing or original upper-sublevel comparison is made.
The original compatible puncture smoothing c/hc stays explicit. -/
'''+s[end:]
s=s.replace('namespace Poincare4D.NativeRegularSlabProduct','namespace Poincare4D.NativeCriticalAttachment')
s=s.replace('end Poincare4D.NativeRegularSlabProduct','end Poincare4D.NativeCriticalAttachment')
s=s.replace('open GlobalProperMorse','open NativeRegularSlabProduct\nopen GlobalProperMorse')
s=s.replace('universe u\n','').replace('{M : Type u}','{M : Type}')
s=s.replace('theorem exists_actual_joint_handles_and_native_regular_slab_products','theorem exists_actual_joint_handles_and_native_rounded_attachments')
s=s.replace('HasAllNativeRegularSlabProducts U g f₀ f₁) := by','HasAllNativeRegularSlabProducts U g f₀ f₁ ∧\n                    HasJointRoundedAttachments U g f₀ f₁ ℓ) := by')
s=s.replace('NativeBoundaryFlow.exists_actual_joint_handles_and_native_complete_dynamics h p c hc','NativeRegularSlabProduct.exists_actual_joint_handles_and_native_regular_slab_products h p c hc')
s=s.replace('hjoint,hfields,hdynamics,hcomplete⟩ := hd','hjoint,hfields,hdynamics,hcomplete,hproducts⟩ := hd')
a=s.index('  have hproducts :');b=s.index('  exact ⟨g',a)
s=s[:a]+'''  have hroundings : HasJointRoundedAttachments U g f₀ f₁ ℓ := by
    intro N j F z ρ hρ
    exact exists_joint_interior_rounding U g f₀ f₁ hg hpg hsub hf₀ hf₁ hg₀ hg₁ hforms F z ρ hρ
'''+s[b:]
s=s.replace('hjoint,hfields,hdynamics,hcomplete,hproducts⟩','hjoint,hfields,hdynamics,hcomplete,hproducts,hroundings⟩')
s=s.replace('hcomplete,hproducts,hroundings⟩ := hd','hcomplete,hproducts⟩ := hd')
(r/'ActualNativeRoundedAttachments.lean').write_text(s)
