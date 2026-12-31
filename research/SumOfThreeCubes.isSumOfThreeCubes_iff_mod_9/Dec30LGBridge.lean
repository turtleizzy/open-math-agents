import Dec30LGChain

/-! Doubling two starting moduli amplifies the precision of the comparison between their charges. -/
namespace ThreeCubesResearch.LG

open Stride FX.Mesh DyadicCount
open scoped Classical
set_option maxHeartbeats 900000

noncomputable section

variable {n C K r : ℤ} {b q d t m s j k h Y L : ℕ}
  {U V W X Z : Vec} {T : ℕ → Vec}


theorem On.accuracy (a : On T b V) (w : Row n T) (p : 0 < b) (e : 0 < t)
    (z : 0 < h) : (b:ℤ)^2*t ∣ 3*(dot V (T (b*t))-dot V (T (b*(h*t)))) := by
  have d : b*t ∣ b*(h*t) := Nat.mul_dvd_mul_left _ (dvd_mul_left _ _)
  have i := w.compatible _ _ (by positivity) (by positivity) d
  have k := Seven.dot_diff (a.up w p e).2 i (w.precise _ (by positivity))
    ((pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr d) 2).trans (w.precise _ (by positivity)))
  rw [Nat.cast_mul,SCrit.dot_sc,SCrit.dot_sc] at k
  apply (mul_dvd_mul_iff_left (by positivity : (t:ℤ) ≠ 0)).mp
  rw [show (t:ℤ)*(b^2*(t:ℤ))=((b:ℤ)*t)^2 by ring,show
    (t:ℤ)*(3*(dot V (T (b*t))-dot V (T (b*(h*t)))))=
    3*((t:ℤ)*dot V (T (b*t))-t*dot V (T (b*(h*t)))) by ring]
  exact k

theorem enough (p : 0 < b) (ne : 0 < t) (s : h^2 ≤ 2*t)
    (u : 72*sz V*sz X < (b:ℤ)^2) (l : 72*sz V*sz Z < (↑(b*h:ℕ):ℤ)^2)
    (c : (b:ℤ)^2*t ∣ 3*(dot V X-dot V Z)) : dot V X=dot V Z := by
  by_contra w
  have d : (b:ℤ)^2*t ≤ |3*(dot V X-dot V Z)| :=
    Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (by decide) (sub_ne_zero.mpr w))) ((dvd_abs _ _).mpr c)
  rw [abs_mul,abs_of_pos (by decide : (0:ℤ) < 3)] at d
  have e : (b:ℤ)^2 ≤ (b:ℤ)^2*t := le_mul_of_one_le_right (by positivity)
    (by exact_mod_cast ne : (1:ℤ) ≤ t)
  have k : (b:ℤ)^2*(h:ℤ)^2 ≤ (b:ℤ)^2*(2*t) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast s) (by positivity)
  rw [Nat.cast_mul] at l
  linarith only [Seven.dot_le V X,Seven.dot_le V Z,abs_sub (dot V X) (dot V Z),u,l,d,e,k,
    show (0:ℤ) ≤ (b:ℤ)^2*t by positivity]

theorem Alone.bridge (a : Alone T b V L) (v : Least T b V) (w : Row n T) (p : 0 < b)
    (f : Window T b L) (g : 0 < h) (u : h*2^j ≤ L) (s : h^2 ≤ 2*2^j) :
    dot V (T b)=dot V (T (b*h)) := by
  have y : 2^j ≤ L := (Nat.le_mul_of_pos_left _ g).trans u
  have z : h ≤ L := (Nat.le_mul_of_pos_right _ (by positivity)).trans u
  have x := v.onLine.accuracy w p (by positivity : 0 < (2:ℕ)^j) g
  have o := a.chain v.onLine w p f (by decide : 0 < (1:ℕ))
    (by simpa only [one_mul] using y : 1*2^j ≤ L)
  simp only [one_mul,mul_one] at o
  rw [o,a.chain v.onLine w p f g u] at x
  have b0 : Gain T b := by simpa using f 1 (by omega) (by omega)
  exact enough p (by positivity) s (v.gain b0)
    (v.down w (by positivity) (dvd_mul_right _ _) (f h g z)) x

#print axioms Alone.bridge

end
end ThreeCubesResearch.LG
