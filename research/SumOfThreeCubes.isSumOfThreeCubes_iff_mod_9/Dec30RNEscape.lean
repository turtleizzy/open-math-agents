import Dec30RNProbability
import Dec29FXMeshPlane
import Dec29FXAllScalar

/-! Escape from an arbitrary plane gives a lower bound on the modular normal line. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

open QC.Draw Stride FX.Mesh
variable {m a b c : ℤ} {A : Anchor m} {K : Pack A} {p q d L g : ℕ}


variable {U k : ℕ} {r t Q : ℤ}

theorem room (u : 16 ≤ r) (p : 0 < t) (_f : 0 < Q) (q : Q ≤ 32*r*t^3) :
    Q*slice (r*t) (16*t)*slice (r*t) (16*t) < (r*t+1)^3 := by
  have a : 0 < r := by omega
  have j := slice_le (H:=r*t) (by positivity : 0 < 16*t)
  have e : 8 * slice (r*t) (16*t) ≤ r := by
    apply le_of_mul_le_mul_right _ p
    linarith [mul_le_mul_of_nonneg_right u p.le]
  have s : 0 < slice (r*t) (16*t) := slice_pos (by positivity) (by positivity)
  have h := mul_le_mul q (pow_le_pow_left₀ (by positivity) e 2) (by positivity) (by positivity)
  have m : (r*t)^3 < (r*t+1)^3 :=
    pow_lt_pow_left₀ (by omega) (by positivity) (by decide : (3:ℕ) ≠ 0)
  linarith [show 0 ≤ r^3*t^3 by positivity]

theorem escape_line (u : 16 ≤ U) (kp : 0 < k) (p : 0 < q) (z : q ≤ 32*U*k^3)
    (h : free q (32*k) a b) {n : Vec} (ne : n ≠ 0) :
    ∃ w : Vec, ortho q a b w ∧ sz w ≤ (U:ℤ)*k ∧ dot n w ≠ 0 := by
  let H : ℤ := (U:ℤ)*k
  let l : ℤ := 16*k
  have e : 0 < l := by unfold l; positivity
  have d : 0 ≤ H := by unfold H; positivity
  obtain ⟨i,hi⟩ := max_coord n
  let T := fun x : Grid H => slot (point x (i+2)) e (box x _).1 (box x _).2
  have m := room (r:=U) (t:=k) (Q:=q) (by omega) (by omega) (by omega) (by exact_mod_cast z)
  obtain ⟨x,y,bw,o,szw,lo,same⟩ := collide p a b d e (i+1) T (by
    rw [Fintype.card_fin,Int.toNat_of_nonneg (slice_pos d e).le];exact m)
  let w := point x - point y
  refine ⟨w,o,szw,fun no => ?_⟩
  have l1 : |w (i+1)| < 16*(k:ℤ) := lo
  have l2 : |w (i+2)| < 16*(k:ℤ) := nearby e (box x (i+2)).1
    (box x _).2 (box y _).1 (box y _).2 same
  have g := proj_small (D:=8*k) (L:=32*k) ne (by positivity) hi no
    (by linarith [mul_lt_mul_of_pos_left l1 (by positivity : 0 < (k:ℤ))])
    (by linarith [mul_lt_mul_of_pos_left l2 (by positivity : 0 < (k:ℤ))])
  have big := h w o bw
  push_cast at big
  linarith [mul_lt_mul_of_pos_left big (by positivity : 0 < (k:ℤ))]

#print axioms escape_line

theorem pairing_dvd {v w : Vec} (u : line q a b v) (h : ortho q a b w) :
    (q:ℤ) ∣ dot v w := by
  obtain ⟨s,t⟩ := line_iff.mp u
  have j := dvd_add (dvd_add (dvd_mul_of_dvd_left s (w 0))
    (dvd_mul_of_dvd_left t (w 1)))
    (dvd_mul_of_dvd_left (show (q:ℤ) ∣ dot w (dir a b) from h) (v 2))
  rw [show dot v w = (v 0 - a*v 2)*w 0 + (v 1 - b*v 2)*w 1 +
    dot w (dir a b)*v 2 by simp [dot,dir];ring]
  exact j

theorem widen (u : 16 ≤ U) (kp : 0 < k) (p : 0 < q) (s : 4*U*k^3 ≤ q)
    (z : q ≤ 32*U*k^3) (h : free q (32*k) a b) : Wide q a b ((k:ℤ)^2) := by
  intro v t nv
  obtain ⟨w,o,f,j⟩ := escape_line u kp p z h nv
  have e := Int.le_of_dvd (abs_pos.mpr j) ((dvd_abs ..).mpr (pairing_dvd t o))
  have i : 4*(U:ℤ)*k^3 ≤ q := by exact_mod_cast s
  have m := (i.trans e).trans ((FX.AllMetric.dot_size v w).trans
    (mul_le_mul_of_nonneg_left f (mul_nonneg (by norm_num) (sz_nonneg _))))
  have r : 0 < (U:ℤ) := by omega
  apply le_of_mul_le_mul_right _ (show 0 < 3*(U:ℤ)*k by positivity)
  linarith [show 0 ≤ (U:ℤ)*k^3 by positivity]

#print axioms widen

end
end ThreeCubesResearch.RN
