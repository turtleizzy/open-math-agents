import Dec30QCBall
import Dec30QCSymbol

/-! A forced denominator prime in the quintic chart at level 3. In particular
no rational choice of either parameter makes all three coordinates integral. -/
namespace ThreeCubesResearch.QC

open AGI.Quintic

variable {a b c i j l r s : ℤ}

theorem bad_mark (hb : ¬3∣b) (hs : ¬3∣s)
    (h : 81 ∣ a^3*s^3-5*(3*r^3+4*s^3)*b^3) :
    ¬9∣a+b := by
  rintro ⟨t,ht⟩
  have hf : 27 ∣ a^3+b^3 := by
    refine ⟨27*t^3-9*t^2*b+t*b^2,?_⟩
    rw [show a=9*t-b by omega]
    ring
  have hv : 3^3 ∣ b^3*(15*r^3+21*s^3) := by
    rw [show b^3*(15*r^3+21*s^3) =
      (a^3+b^3)*s^3-(a^3*s^3-5*(3*r^3+4*s^3)*b^3) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left hf _) (dvd_trans (by decide : (3:ℤ)^3∣81) h)
  have := cancel_unit (unit_pow 3 hb) hv
  have := DyadicNorm.cubic r
  have := DyadicNorm.cubic s
  omega

theorem forced (hab : IsCoprime a b) (hc : ¬3∣c)
    (hb : b≠0) (hr : r≠0) (hs : s≠0) (hrs : IsCoprime r s)
    (h : Image a b r s c 1 i j l) :
    ∃ p : ℕ, p.Prime ∧ p%3=1 ∧ (p:ℤ) ∣ a^2+a*b+b^2 ∧
      (p:ℤ) ∣ c ∧ ¬ ∃ w : ZMod p, w^3=3 := by
  obtain ⟨us,ub,ha,hp⟩ := mark_ball hab (by decide) hc hb hr hs hrs h
  obtain ⟨_,he,_⟩ := image_eq hb hr hs h
  rw [mul_one] at hp he
  exact split_factor_forced hab hrs hs he ub ha (bad_mark ub us hp)

def IntegralValue (n : ℤ) (y α : ℚ) : Prop :=
  let t := (n:ℚ)*α^3
  α ≠ 0 ∧ Q y t ≠ 0 ∧ ∃ i j l : ℤ,
    (i:ℚ) = X y t / (α * Q y t) ∧
    (j:ℚ) = Y y t / (α * Q y t) ∧
    (l:ℚ) = Z y t / (α * Q y t)

theorem unavoidable {y α : ℚ} (hc : ¬3∣c) (h : IntegralValue (3*c^3) y α) :
    ∃ p : ℕ, p.Prime ∧ p%3=1 ∧ (p:ℤ) ∣ c ∧ ¬ ∃ w : ZMod p, w^3=3 := by
  obtain ⟨hα,hq,i,j,l,hi,hj,hl⟩ := h
  let d := (c:ℚ)*α
  have cn : c≠0 := fun he => hc (he.symm ▸ dvd_zero _)
  have cd : (c:ℚ)≠0 := by exact_mod_cast cn
  have dn : d≠0 := mul_ne_zero cd hα
  have hd : (d.den:ℚ)≠0 := by positivity
  have he := (div_eq_iff hd).mp d.num_div_den
  have hn : d.num≠0 := by
    have hm : (d.num:ℚ)≠0 := he.symm ▸ mul_ne_zero dn hd
    exact_mod_cast hm
  have him : Image y.num y.den d.num d.den c 1 i j l := by
    unfold Image
    push_cast
    rw [Rat.num_div_den,Rat.num_div_den]
    have et : 3*(1:ℚ)*d^3 = ((3*c^3:ℤ):ℚ)*α^3 := by
      push_cast
      unfold d
      ring
    rw [et]
    have es : (c:ℚ)*d.den/d.num = 1/α := by
      rw [he]
      unfold d
      field_simp
    rw [es]
    exact ⟨hq,by rw [hi];field_simp,by rw [hj];field_simp,by rw [hl];field_simp⟩
  obtain ⟨p,hp,sp,_,pc,nt⟩ := forced y.isCoprime_num_den hc (by positivity)
    hn (by positivity) d.isCoprime_num_den him
  exact ⟨p,hp,sp,pc,nt⟩

theorem no_three (y α : ℚ) : ¬IntegralValue 3 y α := by
  intro h
  obtain ⟨p,hp,_,hd,_⟩ := unavoidable (c:=1) (by decide)
    (y:=y) (α:=α) (by simpa using h)
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one hd)

theorem dyadic (d : ℕ) (y α : ℚ) : ¬IntegralValue (3*(2^d)^3) y α := by
  intro h
  obtain ⟨p,hp,sp,hd,_⟩ := unavoidable (unit_pow d (by decide : ¬(3:ℤ)∣2)) h
  have ht : p ∣ 2 := by
    exact_mod_cast (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hd
  have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ht
  omega

#print axioms dyadic
#print axioms forced
#print axioms unavoidable
#print axioms no_three

end ThreeCubesResearch.QC
