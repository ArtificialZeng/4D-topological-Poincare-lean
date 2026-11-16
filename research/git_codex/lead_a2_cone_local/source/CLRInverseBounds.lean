import CLRPolarInverse

noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.ParentCollarLead.CLR
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (gap)

theorem graph_t_lip_three (d t t' : ℝ) :
    |smoothGraph d t-smoothGraph d t'| ≤ 3*|t-t'| := by
  have h1 := sq_lip_abs (t-Real.pi/2) (t'-Real.pi/2) d
  have h2 := sq_lip_abs (t-3*Real.pi/2) (t'-3*Real.pi/2) d
  have e1 : t-Real.pi/2-(t'-Real.pi/2) = t-t' := by ring
  have e2 : t-3*Real.pi/2-(t'-3*Real.pi/2) = t-t' := by ring
  rw [e1] at h1
  rw [e2] at h2
  obtain ⟨h1l,h1u⟩ := abs_le.mp h1
  obtain ⟨h2l,h2u⟩ := abs_le.mp h2
  rw [abs_le]
  dsimp [smoothGraph,smoothMax]
  constructor <;> linarith [le_abs_self (t-t'),neg_le_abs (t-t')]

theorem graph_joint_lip {d d' : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d') (t t' : ℝ) :
    |smoothGraph d t-smoothGraph d' t'| ≤ |d-d'|+3*|t-t'| := by
  exact (abs_sub_le _ _ _).trans (add_le_add (graph_lip hd hd' t) (graph_t_lip_three d' t t'))

theorem weight_sigma_lip (d σ σ' : ℝ) :
    |smoothWeight d σ-smoothWeight d σ'| ≤ 8*|σ-σ'| := by
  have h1 := sq_lip_abs (σ-gap/2) (σ'-gap/2) d
  have h2 := sq_lip_abs (σ+gap/2) (σ'+gap/2) d
  have e1 : σ-gap/2-(σ'-gap/2) = σ-σ' := by ring
  have e2 : σ+gap/2-(σ'+gap/2) = σ-σ' := by ring
  rw [e1] at h1
  rw [e2] at h2
  obtain ⟨h1l,h1u⟩ := abs_le.mp h1
  obtain ⟨h2l,h2u⟩ := abs_le.mp h2
  rw [abs_le]
  dsimp [smoothWeight]
  norm_num [gap,normalRadius,portRadius] at *
  constructor <;> linarith

theorem weight_joint_lip {d d' : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d') (σ σ' : ℝ) :
    |smoothWeight d σ-smoothWeight d' σ'| ≤ 8*|σ-σ'|+4*|d-d'| := by
  exact (abs_sub_le _ _ _).trans (add_le_add (weight_sigma_lip d σ σ') (weight_lip hd hd' σ'))

theorem depth_joint_lip {lam : ℝ → ℝ} {δ κ : ℝ} (hp : IsProfile lam δ (1/4) κ)
    (D D' : ℝ) (ζ ζ' : ℂ) (hv : ζ.im = ζ'.im) :
    |regDepth lam D ζ-regDepth lam D' ζ'| ≤ |D-D'|+|ζ.re-ζ'.re|/4 := by
  have hD : |regDepth lam D ζ-regDepth lam D' ζ| ≤ |D-D'| :=
    sq_lip_abs D D' (lam ‖ζ‖)
  have hζ := (regDepth_lip lam (1/4) hp.2.2.2.1 D' ζ ζ').trans
    (mul_le_mul_of_nonneg_left (norm_sub_of_im_eq hv) (by norm_num : (0:ℝ) ≤ 1/4))
  have hh := (abs_sub_le (regDepth lam D ζ) (regDepth lam D' ζ) (regDepth lam D' ζ')).trans (add_le_add hD hζ)
  linarith

def radialVector (b n : ℝ) : ℂ := ⟨b+n-2*normalRadius,Real.sqrt 3*(b-n)⟩

theorem radialVector_norm (b n : ℝ) :
    ‖radialVector b n‖ = Real.sqrt ((b+n-2*normalRadius)^2+3*(b-n)^2) := by
  rw [Complex.norm_def]
  congr 1
  dsimp [Complex.normSq,radialVector]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem radial_depth_lowering (b n A : ℝ) (hA : 0 ≤ A) :
    |(collarRadialInv (b-A) n).2-(collarRadialInv b n).2| ≤ 4*A/3 := by
  have he : radialVector (b-A) n-radialVector b n = (⟨-A,-Real.sqrt 3*A⟩ : ℂ) := by
    apply Complex.ext <;> simp [radialVector] <;> ring
  have hn : ‖radialVector (b-A) n-radialVector b n‖ = 2*A := by
    rw [he,Complex.norm_def]
    dsimp [Complex.normSq]
    have hs : -A * -A + (-Real.sqrt 3*A)*(-Real.sqrt 3*A) = (2*A)^2 := by
      calc
        _ = A^2+(Real.sqrt 3)^2*A^2 := by ring
        _ = _ := by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]; ring
    rw [hs,Real.sqrt_sq (by positivity : 0 ≤ 2*A)]
  have hr := abs_norm_sub_norm_le (radialVector (b-A) n) (radialVector b n)
  rw [hn] at hr
  obtain ⟨hrl,hru⟩ := abs_le.mp hr
  rw [abs_le]
  dsimp [collarRadialInv]
  rw [←radialVector_norm,←radialVector_norm]
  constructor <;> linarith

theorem port_depth (negative j : Bool) (lam : ℝ → ℝ) (q : ℂ × ℂ) :
    (collarRadialInv (jLocalR negative j lam q).1.re (jLocalR negative j lam q).1.im).2 = -q.1.im := by
  let σ := (PCA2.regBase negative lam q).1
  let D := -q.1.im
  have h12 : collarRadius1 D (-σ) = collarRadius2 D σ := by simp [collarRadius1,collarRadius2]
  have h21 : collarRadius2 D (-σ) = collarRadius1 D σ := by simp [collarRadius1,collarRadius2]
  cases j
  · exact congrArg Prod.snd (collarRadialInv_radius σ D)
  · change (collarRadialInv (collarRadius2 D σ) (collarRadius1 D σ)).2 = D
    rw [←h12,←h21]
    exact congrArg Prod.snd (collarRadialInv_radius (-σ) D)

theorem inverse_budget {A dD dS dB dZ dW dU : ℝ}
    (hA : 0 ≤ A) (hD : dD ≤ 4*A/3) (hS : dS ≤ A)
    (hB : dB ≤ dS/2+dW/4) (hZ : dZ ≤ 4*dB+4*dS+dW)
    (hW : dW ≤ dD+dZ/4) (hU : dU ≤ dB+dS+dZ/2) :
    dU ≤ 12*A := by linarith

end Poincare4D.ParentCollarLead.CLR
