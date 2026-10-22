import WholeCollarTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.WholeWhitneyCollar
open PrescribedLocalCornerPatch

def sourceScale (x : ℝ) : ℝ := max (1/2:ℝ) (1-x)
theorem sourceScale_pos (x : ℝ) : 0<sourceScale x :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)
theorem continuous_sourceScale : Continuous sourceScale :=
  continuous_const.max (continuous_const.sub continuous_id)

/-- A global topological chart agreeing with the ACTUAL polynomial source
corner near zero. The max is only a global extension, not a smoothness claim. -/
def sourceCornerHomeoZero : Plane ≃ₜ Plane where
  toFun := fun z=>(z.1+z.2,z.2*sourceScale (z.1+z.2))
  invFun := fun z=>(z.1-z.2/sourceScale z.1,z.2/sourceScale z.1)
  left_inv := by
    rintro ⟨s,t⟩
    have hn := (sourceScale_pos (s+t)).ne'
    apply Prod.ext
    · change s+t-(t*sourceScale (s+t))/sourceScale (s+t)=s
      rw [mul_div_cancel_right₀ _ hn]
      ring
    · change (t*sourceScale (s+t))/sourceScale (s+t)=t
      rw [mul_div_cancel_right₀ _ hn]
  right_inv := by
    rintro ⟨x,y⟩
    have hn := (sourceScale_pos x).ne'
    apply Prod.ext
    · change x-y/sourceScale x+y/sourceScale x=x
      ring
    · change (y/sourceScale x)*sourceScale (x-y/sourceScale x+y/sourceScale x)=y
      rw [sub_add_cancel,div_mul_cancel₀ _ hn]
  continuous_toFun := (continuous_fst.add continuous_snd).prodMk
    (continuous_snd.mul (continuous_sourceScale.comp (continuous_fst.add continuous_snd)))
  continuous_invFun := by
    have hc : Continuous (fun z : Plane=>z.2/sourceScale z.1) :=
      continuous_snd.div (continuous_sourceScale.comp continuous_fst) (fun z=>(sourceScale_pos z.1).ne')
    exact (continuous_fst.sub hc).prodMk hc

def sourceHorizontalFlip : Plane ≃ₜ Plane where
  toFun := fun z=>(1-z.1,z.2)
  invFun := fun z=>(1-z.1,z.2)
  left_inv := by intro z; exact Prod.ext (by dsimp; ring) rfl
  right_inv := by intro z; exact Prod.ext (by dsimp; ring) rfl
  continuous_toFun := (continuous_const.sub continuous_fst).prodMk continuous_snd
  continuous_invFun := (continuous_const.sub continuous_fst).prodMk continuous_snd

def sourceCornerHomeoOne : Plane ≃ₜ Plane := sourceCornerHomeoZero.trans sourceHorizontalFlip

theorem sourceCornerHomeoZero_eq {δ : ℝ} (hδ : δ≤1/8) {z : Plane} (hz : z∈openSquare δ) :
    sourceCornerHomeoZero z=cornerSourceZero z := by
  have hh : (1/2:ℝ)≤1-(z.1+z.2) := by linarith [hz.1.2,hz.2.2]
  apply Prod.ext
  · rfl
  · change z.2*max (1/2:ℝ) (1-(z.1+z.2))=z.2*(1-z.1-z.2)
    rw [max_eq_right hh]
    ring

theorem sourceCornerHomeoOne_eq {δ : ℝ} (hδ : δ≤1/8) {z : Plane} (hz : z∈openSquare δ) :
    sourceCornerHomeoOne z=cornerSourceOne z := by
  change sourceHorizontalFlip (sourceCornerHomeoZero z)=cornerSourceOne z
  rw [sourceCornerHomeoZero_eq hδ hz]
  apply Prod.ext
  · change 1-(z.1+z.2)=1-z.1-z.2
    ring
  · rfl

theorem source_corner_images_open {δ : ℝ} (hδ : δ≤1/8) :
    IsOpen (cornerSourceZero '' openSquare δ) ∧ IsOpen (cornerSourceOne '' openSquare δ) := by
  have hW : IsOpen (openSquare δ) := isOpen_Ioo.prod isOpen_Ioo
  have hzero : sourceCornerHomeoZero '' openSquare δ=cornerSourceZero '' openSquare δ := by
    apply subset_antisymm
    · rintro w ⟨z,hz,he⟩
      exact ⟨z,hz,(sourceCornerHomeoZero_eq hδ hz).symm.trans he⟩
    · rintro w ⟨z,hz,he⟩
      exact ⟨z,hz,(sourceCornerHomeoZero_eq hδ hz).trans he⟩
  have hone : sourceCornerHomeoOne '' openSquare δ=cornerSourceOne '' openSquare δ := by
    apply subset_antisymm
    · rintro w ⟨z,hz,he⟩
      exact ⟨z,hz,(sourceCornerHomeoOne_eq hδ hz).symm.trans he⟩
    · rintro w ⟨z,hz,he⟩
      exact ⟨z,hz,(sourceCornerHomeoOne_eq hδ hz).trans he⟩
  rw [←hzero,←hone]
  exact ⟨sourceCornerHomeoZero.isOpenMap _ hW,sourceCornerHomeoOne.isOpenMap _ hW⟩

theorem source_corner_edges (t : ℝ) :
    cornerSourceZero (t,0)=diam t ∧ cornerSourceZero (0,t)=upper t ∧
    cornerSourceOne (t,0)=diam (1-t) ∧ cornerSourceOne (0,t)=upper (1-t) := by
  refine ⟨by simp [cornerSourceZero,diam],by simp [cornerSourceZero,upper],
    by simp [cornerSourceOne,diam],?_⟩
  apply Prod.ext
  · simp [cornerSourceOne,upper]
  · dsimp [cornerSourceOne,upper]
    ring

/-- The two actual lens edges have regular real parametrizations at BOTH
vertices. No circleTime parametrization is used as a smooth source chart. -/
theorem lens_edges_derivatives (t : ℝ) :
    HasDerivAt diam (1,0) t ∧ HasDerivAt upper (1,1-2*t) t := by
  have hv : HasDerivAt (fun x : ℝ=>x*(1-x)) (1-2*t) t := by
    have he : 1-2*t=1*(1-t)+t*(0-1) := by ring
    rw [he]
    exact (hasDerivAt_id t).mul ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t))
  exact ⟨(hasDerivAt_id t).prodMk (hasDerivAt_const t (0:ℝ)),(hasDerivAt_id t).prodMk hv⟩

theorem lens_edge_velocities_ne_zero (t : ℝ) :
    deriv diam t≠0 ∧ deriv upper t≠0 := by
  rw [(lens_edges_derivatives t).1.deriv,(lens_edges_derivatives t).2.deriv]
  constructor <;> intro h <;> have hh := congrArg Prod.fst h <;> norm_num at hh

end Poincare4D.WholeWhitneyCollar
