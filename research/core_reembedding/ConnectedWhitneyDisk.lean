import ConnectedFingerModel
import FingerWhitneyDisk

/-! The embedded Whitney disk for the self-intersection pair of the single
connected-source immersion. Its interior misses the ENTIRE immersion image.
No Whitney boundary framing or arbitrary-disk existence is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.ConnectedWhitneyDisk
open Set Metric Topology KinkyPlumbing
open FingerWhitneyDisk (lens)

private def forward (s : ℝ) (p : Ambient) : Ambient :=
  (⟨1 + p.2.re, p.1.re⟩, ⟨p.2.im, 2 * p.1.im - p.1.re ^ 2 + s ^ 2⟩)

private def backward (s : ℝ) (p : Ambient) : Ambient :=
  (⟨p.1.im, (p.2.im + p.1.im ^ 2 - s ^ 2) / 2⟩, ⟨p.1.re - 1, p.2.re⟩)

private theorem continuous_forward (s : ℝ) : Continuous (forward s) := by
  apply Continuous.prodMk
  · exact Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_const.add (Complex.continuous_re.comp continuous_snd)).prodMk
        (Complex.continuous_re.comp continuous_fst))
  · exact Complex.equivRealProdCLM.symm.continuous.comp
      ((Complex.continuous_im.comp continuous_snd).prodMk
        (((continuous_const.mul (Complex.continuous_im.comp continuous_fst)).sub
          ((Complex.continuous_re.comp continuous_fst).pow 2)).add continuous_const))

private theorem continuous_backward (s : ℝ) : Continuous (backward s) := by
  apply Continuous.prodMk
  · exact Complex.equivRealProdCLM.symm.continuous.comp
      ((Complex.continuous_im.comp continuous_fst).prodMk
        ((((Complex.continuous_im.comp continuous_snd).add
          ((Complex.continuous_im.comp continuous_fst).pow 2)).sub continuous_const).div_const 2))
  · exact Complex.equivRealProdCLM.symm.continuous.comp
      (((Complex.continuous_re.comp continuous_fst).sub continuous_const).prodMk
        (Complex.continuous_re.comp continuous_snd))

/-- All normal parameters are retained in the same ambient four-space. -/
def neighborhood (s : ℝ) : Ambient ≃ₜ Ambient where
  toFun := forward s
  invFun := backward s
  left_inv p := by apply Prod.ext <;> apply Complex.ext <;> dsimp [forward, backward] <;> ring
  right_inv p := by apply Prod.ext <;> apply Complex.ext <;> dsimp [forward, backward] <;> ring
  continuous_toFun := continuous_forward s
  continuous_invFun := continuous_backward s

def diskPoint (s : ℝ) (z : Plane) : Ambient := (⟨1, z.re⟩, ⟨0, 2 * z.im - z.re ^ 2 + s ^ 2⟩)

theorem neighborhood_zero (s : ℝ) (z : Plane) : neighborhood s (z, 0) = diskPoint s z := by
  apply Prod.ext <;> apply Complex.ext <;> simp [neighborhood, forward, diskPoint]

theorem continuous_diskPoint (s : ℝ) : Continuous (diskPoint s) := by
  exact ((neighborhood s).continuous.comp (continuous_id.prodMk continuous_const)).congr
    (fun z => neighborhood_zero s z)

theorem isClosedEmbedding_diskPoint (s : ℝ) : IsClosedEmbedding (diskPoint s) := by
  have hL : Function.LeftInverse Prod.fst (fun z : Plane => (z, (0 : Plane))) := fun _ => rfl
  have hE := (neighborhood s).isClosedEmbedding.comp
    (hL.isClosedEmbedding continuous_fst (continuous_id.prodMk continuous_const))
  have he : (neighborhood s) ∘ (fun z : Plane => (z, (0 : Plane))) = diskPoint s :=
    funext (neighborhood_zero s)
  rw [he] at hE
  exact hE

def disk (s : ℝ) : lens s → Ambient := fun z => diskPoint s z

theorem isClosedEmbedding_disk (s : ℝ) : IsClosedEmbedding (disk s) :=
  (isClosedEmbedding_diskPoint s).comp (FingerWhitneyDisk.isClosed_lens s).isClosedEmbedding_subtypeVal

def fromUnitDisk {s : ℝ} (hs : 0 < s) : closedBall (0 : Plane) 1 → Ambient :=
  disk s ∘ (FingerWhitneyDisk.diskCoordinates hs).symm

theorem isClosedEmbedding_fromUnitDisk {s : ℝ} (hs : 0 < s) :
    IsClosedEmbedding (fromUnitDisk hs) :=
  (isClosedEmbedding_disk s).comp (FingerWhitneyDisk.diskCoordinates hs).symm.isClosedEmbedding

theorem upper_arc (s x : ℝ) : diskPoint s (x : Plane) =
    ConnectedFinger.map (s ^ 2) (ConnectedFinger.negativeSource x) := by
  apply Prod.ext <;> apply Complex.ext <;>
    simp only [diskPoint, Complex.ofReal_re, Complex.ofReal_im,
      ConnectedFinger.map_fst_re, ConnectedFinger.map_fst_im,
      ConnectedFinger.map_snd_re, ConnectedFinger.map_snd_im,
      ConnectedFinger.negativeSource_re, ConnectedFinger.negativeSource_im] <;> ring

theorem lower_arc (s x : ℝ) :
    diskPoint s (⟨x, x ^ 2 - s ^ 2⟩ : Plane) =
      ConnectedFinger.map (s ^ 2) (ConnectedFinger.positiveSource x) := by
  apply Prod.ext <;> apply Complex.ext <;>
    simp only [diskPoint, ConnectedFinger.map_fst_re, ConnectedFinger.map_fst_im,
      ConnectedFinger.map_snd_re, ConnectedFinger.map_snd_im,
      ConnectedFinger.positiveSource_re, ConnectedFinger.positiveSource_im] <;> ring

/-- No other part of the connected source can meet this Whitney disk. -/
theorem mem_immersion_iff (s : ℝ) (z : Plane) :
    diskPoint s z ∈ range (ConnectedFinger.map (s ^ 2)) ↔
      z.im = 0 ∨ z.im = z.re ^ 2 - s ^ 2 := by
  constructor
  · rintro ⟨v, hv⟩
    have hx : v.re ^ 2 = 1 := by
      simpa only [ConnectedFinger.map_fst_re, diskPoint] using
        congrArg (fun p : Ambient => p.1.re) hv
    have hy : v.im = z.re := by
      simpa only [ConnectedFinger.map_fst_im, diskPoint] using
        congrArg (fun p : Ambient => p.1.im) hv
    have hw : v.re * (v.im ^ 2 - s ^ 2) = 2 * z.im - z.re ^ 2 + s ^ 2 :=
      by simpa only [ConnectedFinger.map_snd_im, diskPoint] using
        congrArg (fun p : Ambient => p.2.im) hv
    have hx' : v.re = 1 ∨ v.re = -1 :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using hx)
    rcases hx' with h | h
    · right; rw [h, hy] at hw; linarith
    · left; rw [h, hy] at hw; linarith
  · rintro (hz | hz)
    · refine ⟨ConnectedFinger.negativeSource z.re, ?_⟩
      have he : z = (z.re : Plane) := Complex.ext rfl (by simpa using hz)
      rw [he]
      exact (upper_arc s z.re).symm
    · refine ⟨ConnectedFinger.positiveSource z.re, ?_⟩
      have he : z = (⟨z.re, z.re ^ 2 - s ^ 2⟩ : Plane) := Complex.ext rfl hz
      exact (lower_arc s z.re).symm.trans (congrArg (diskPoint s) he.symm)

theorem disk_meets_immersion_iff_frontier (s : ℝ) (z : lens s) :
    disk s z ∈ range (ConnectedFinger.map (s ^ 2)) ↔
      (z : Plane) ∈ frontier (lens s) := by
  change diskPoint s z ∈ _ ↔ _
  rw [mem_immersion_iff, FingerWhitneyDisk.frontier_lens]
  exact ⟨fun h => ⟨z.2, h⟩, fun h => h.2⟩

theorem interior_disjoint_immersion {s : ℝ} {z : Plane} (hz : z ∈ interior (lens s)) :
    diskPoint s z ∉ range (ConnectedFinger.map (s ^ 2)) := by
  rw [FingerWhitneyDisk.interior_lens] at hz
  rw [mem_immersion_iff]
  exact fun h => h.elim (fun he => hz.2.ne he) (fun he => hz.1.ne' he)

end Poincare4D.CoreReembedding.ConnectedWhitneyDisk
