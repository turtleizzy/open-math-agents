import Dec29SwitchPair
import Dec29SwitchAvoid

/-! A short scalar return rules out two independent lattice directions of square-root size. -/
namespace ThreeCubesResearch.Switch

open Stride RootBarrier Block

variable {A W : Vec} {X E Y : ℕ} {S T K C L m j r s : ℤ}

theorem exclude (f : Avoid A W E X K) (x : 0< X) (kp : 1≤ K) (b : 2*L≤ K)
    (nz : m*s≠j*r) (a : Mark A W (X^592510) m j S) (d : Mark A W (X^592510) r s T)
    (l : |m|≤ L*(X:ℤ)^296255) (u : |j|≤ L*(X:ℤ)^296255)
    (o : |r|≤ L*(X:ℤ)^296255) (v : |s|≤ L*(X:ℤ)^296255)
    (ret : Return (X:ℤ) S T) : False := by
  obtain ⟨i,w,k,h,y,z,modulus,bound⟩ := ret
  have g (a b : ℤ) (c : |a|≤ L*(X:ℤ)^296255) (d : |b|≤ L*(X:ℤ)^296255) :
      1*|a*i+b*w|≤ K*(X:ℤ)^363801 := by
    rw [one_mul]
    apply (lin_abs c d y z).trans
    rw [←mul_assoc,mul_assoc (2*L),←pow_add]
    exact mul_le_mul_of_nonneg_right ‹2*L≤ K› (by positivity)
  exact f (free nz h) (a.plus d i w) (u:=363801) (d:=0) (by decide) (by decide)
    (Nat.coprime_one_right E) (by simp) (by simp) (by decide : (0:ℤ)<1)
    (k:=k) (by rw [one_mul];exact modulus) (g _ _ l o) (g _ _ u v)
    (bound.le.trans (le_mul_of_one_le_left (by positivity) kp))

theorem parallel_mark (f : Avoid A W E X K) (t : Enough E K C) (e : 0< E) (x : E≤ X)
    (y : 1< Y) (q : X=Y^E) (lo : 6≤ X) (hi : count E≤ X) (h : (count E).factorial≤ X)
    (b : 2*L≤ K) (g : 2*L*(count E:ℤ)≤ C)
    (a : Mark A W (X^592510) m j S) (d : Mark A W (X^592510) r s T)
    (l : |m|≤ L*(X:ℤ)^296255) (u : |j|≤ L*(X:ℤ)^296255)
    (o : |r|≤ L*(X:ℤ)^296255) (v : |s|≤ L*(X:ℤ)^296255) :
    m*s=j*r := by
  by_contra ne
  have kp := t.lo
  apply exclude f (e.trans_le x) (by omega) b ne a d l u o v
  apply combine e y q lo hi h
  intro i p
  have h1 : |(1:ℤ)|≤(count E:ℤ) := by rw [abs_one];omega
  have h2 : |(i:ℤ)|≤(count E:ℤ) := by rw [abs_of_nonneg (by positivity)];omega
  have z (a b : ℤ) (c : |a|≤ L*(X:ℤ)^296255) (d : |b|≤ L*(X:ℤ)^296255) :
      |a*1+b*i|≤ C*(X:ℤ)^296255 := by
    apply (lin_abs c d h1 h2).trans
    rw [←mul_assoc,mul_right_comm (2*L)]
    exact mul_le_mul_of_nonneg_right g (by positivity)
  have nz := free ne (Or.inl (by decide : (1:ℤ)≠0) : (1:ℤ)≠0 ∨ (i:ℤ)≠0)
  simpa only [mul_one S] using label f t e x nz (a.plus d 1 i) (z _ _ l o) (z _ _ u v)

#print axioms exclude
#print axioms parallel_mark

end ThreeCubesResearch.Switch
