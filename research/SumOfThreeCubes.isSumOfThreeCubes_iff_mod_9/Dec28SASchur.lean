import Dec28SAFactors

/-! Unbounded prime divisors of the norm of the second sextic evaluated at t+√(-3). -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra.Supply

section
variable {R : Type*} [CommRing R]

def a (t : R) := t^3-9*t
def b (t : R) := 3*t^2-3
def re (n t : R) := a t ^ 2-3*b t ^ 2+88*n*a t-8*n^2
def im (n t : R) := 2*b t*(a t+44*n)
def norm (n t : R) := re n t ^ 2+3*im n t ^ 2

theorem evaluate (n t j : R) (hj : j^2 = -3) :
    (t+j)^6+88*(t+j)^3*n-8*n^2 = re n t+j*im n t := by
  have h : (t+j)^3 = a t+j*b t := by
    unfold a b
    linear_combination (3*t+j)*hj
  rw [show (t+j)^6=((t+j)^3)^2 by ring,h]
  unfold re im
  linear_combination b t ^ 2*hj

end

variable {n t : ℤ}

theorem base_pos (n : ℤ) : 0 < norm n 0 := by
  have he : re n 0 = -27-8*n^2 := by unfold re a b; ring
  have hn : re n 0 ≠ 0 := by rw [he]; nlinarith [sq_nonneg n]
  unfold norm
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hn) (by positivity)

theorem norm_gt (h : 100*(|n|+1)+norm n 0 ≤ t) : norm n 0 < norm n t := by
  have ht : 100*(|n|+1) < t := by linarith [base_pos n]
  have ht' : 100 < t := by linarith [abs_nonneg n]
  have hl : t < t^2 := by nlinarith
  have h₁ : 1 ≤ 2*b t := by unfold b; linarith
  have h₂ : t ≤ a t+44*n := by
    unfold a
    have hx := mul_le_mul_of_nonneg_left (show 11 ≤ t^2 by linarith) (show 0 ≤ t by linarith)
    linarith only [hx,ht,neg_le_abs n,abs_nonneg n]
  have hi : t ≤ im n t := h₂.trans
    (le_mul_of_one_le_left (show 0 ≤ a t+44*n by linarith) h₁)
  have hs := pow_le_pow_left₀ (show 0 ≤ t by linarith) hi 2
  change norm n 0 < re n t ^ 2 + 3*im n t ^ 2
  linarith only [sq_nonneg (re n t),hs,hl,h,abs_nonneg n,ht']

theorem norm_mod {m : ℤ} (n : ℤ) (hd : m ∣ t) : norm n 0 ≡ norm n t [ZMOD m] := by
  have he : 0 ≡ t [ZMOD m] := Int.modEq_iff_dvd.mpr (by simpa using hd)
  have ha : a 0 ≡ a t [ZMOD m] := (he.pow 3).sub (he.mul_left 9)
  have hb : b 0 ≡ b t [ZMOD m] := ((he.pow 2).mul_left 3).sub_right 3
  have hr : re n 0 ≡ re n t [ZMOD m] :=
    (((ha.pow 2).sub ((hb.pow 2).mul_left 3)).add (ha.mul_left (88*n))).sub_right (8*n^2)
  have hi : im n 0 ≡ im n t [ZMOD m] := (hb.mul_left 2).mul (ha.add_right (44*n))
  exact (hr.pow 2).add ((hi.pow 2).mul_left 3)

theorem new_prime {D V : ℤ} {N : ℕ} (hp : 0 < D) (hl : D < V)
    (hd : D*(N.factorial:ℤ) ∣ V-D) : ∃ p : ℕ, p.Prime ∧ N<p ∧ (p:ℤ) ∣ V := by
  obtain ⟨j,hj⟩ := hd
  let s : ℤ := 1+N.factorial*j
  have e : V = D*s := by unfold s; linear_combination hj
  have hs : 1 < s := by
    apply lt_of_mul_lt_mul_left _ hp.le
    rw [mul_one,← e]
    exact hl
  obtain ⟨p,pp,hp⟩ := Nat.exists_prime_and_dvd (show s.natAbs≠1 by omega)
  have hd : (p:ℤ) ∣ s := Int.natCast_dvd.mpr hp
  refine ⟨p,pp,?_,by rw [e]; exact dvd_mul_of_dvd_right hd _⟩
  by_contra! h
  have dv : (p:ℤ) ∣ (N.factorial:ℤ) := by exact_mod_cast Nat.dvd_factorial pp.pos h
  have h₁ : (p:ℤ) ∣ 1 := by
    rw [show (1:ℤ)=s-(N.factorial:ℤ)*j by unfold s; ring]
    exact dvd_sub hd (dvd_mul_of_dvd_left dv _)
  exact pp.not_dvd_one (by exact_mod_cast h₁)

theorem norm_prime (n : ℤ) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N<p ∧ ∃ t : ℤ, (p:ℤ) ∣ norm n t := by
  let s := 100*(|n|+1)+norm n 0
  let t := norm n 0*(N.factorial:ℤ)*s
  have hd := base_pos n
  have he : 1 ≤ norm n 0*(N.factorial:ℤ) := by
    have := Nat.factorial_pos N
    have h : 0 < norm n 0*(N.factorial:ℤ) := by positivity
    omega
  have hh : s ≤ t := le_mul_of_one_le_left (by unfold s; positivity) he
  have hm := norm_mod n (show norm n 0*(N.factorial:ℤ) ∣ t from dvd_mul_right ..)
  obtain ⟨p,pp,hp,hv⟩ := new_prime hd (norm_gt hh) hm.dvd
  exact ⟨p,pp,hp,t,hv⟩

#print axioms evaluate
#print axioms norm_mod
#print axioms new_prime
#print axioms norm_prime

end ThreeCubesResearch.CubicBalance.SkewAlgebra.Supply
