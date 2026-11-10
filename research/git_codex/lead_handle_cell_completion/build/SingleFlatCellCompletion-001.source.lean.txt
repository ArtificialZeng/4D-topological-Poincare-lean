import CompletionLocalShrinking

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealHandleModel
open Set Metric Topology Function
open Poincare4D.BingShrinking
open Poincare4D.IdealWholeModel

/-- Completion across one flat cell, with the exact frozen generic type. -/
theorem singleFlatCellCompletion_holds : singleFlatCellCompletionTarget := by
  intro X Y _ _ _ q hq hquot C A y₀ hf hflat hA hCA happ
  intro η hη hp
  have hCN : C.Nonempty := by
    obtain ⟨φ,hφ,he⟩ := hflat
    rw [← he]
    exact ⟨φ 0,0,by simp,rfl⟩
  obtain ⟨F,hF,hFquot,hFC,hFsing,herr,hfix⟩ :=
    exists_controlled_completion q hq hquot.surjective C A y₀ hf hCN hCA happ η hη hp
  have hFflat : IsFlatFourCell (F ⁻¹' {y₀}) := hFC.symm ▸ hflat
  have hFdisj : Disjoint (F ⁻¹' {y₀}) A := hFC.symm ▸ hCA
  have happrox := majorant_of_single_flatFourCell F hF hFquot.surjective y₀
    hFflat hFsing A hA hFdisj
  obtain ⟨e,he,heA⟩ := happrox (fun x => η x / 2) (hη.div_const 2)
    (fun x => div_pos (hp x) (by norm_num))
  refine ⟨e,fun x => ?_,fun x hx => (heA x hx).trans (hfix x hx)⟩
  have ht := dist_triangle (q x) (F x) (e x)
  have h₁ := herr x
  have h₂ := he x
  linarith

end Poincare4D.IdealHandleModel
