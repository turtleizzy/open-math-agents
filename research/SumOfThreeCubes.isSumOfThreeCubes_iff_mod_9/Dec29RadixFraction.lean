import Dec29RadixRigidity
import Dec28XSPlane

/-! A rational square with integral images at every prime and the rationality of the dyadic coordinates. -/
namespace ThreeCubesResearch.Radix

open XS

theorem good_den {p : ℕ} [hp : Fact p.Prime] {s : ℚ} (h : ∃ x : ℤ_[p], (s:ℚ_[p])=x) :
    ¬ p ∣ s.den := by
  rintro hd
  obtain ⟨x,hx⟩ := h
  have eq : x*(s.den:ℤ_[p]) = (s.num:ℤ_[p]) := by
    apply PadicInt.ext
    push_cast
    rw [←hx]
    exact_mod_cast s.mul_den_eq_num
  have hnum : (p:ℤ) ∣ s.num := by
    have hp' := PadicInt.pow_p_dvd_int_iff (p:=p) 1 s.num
    rw [pow_one,pow_one] at hp'
    apply hp'.mp
    rw [←eq]
    exact dvd_mul_of_dvd_right (Nat.cast_dvd_cast hd) _
  have cop := Nat.Coprime.coprime_dvd_left (Int.natCast_dvd.mp hnum) s.reduced
  exact hp.out.ne_one (by simpa [Nat.Coprime, Nat.gcd_eq_left hd] using cop)

theorem recover_square {x : ℚ_[2]} (hx : RatValue x) (s : ℚ) (hs : (s:ℚ_[2])=x^2)
    (good : ∀ p : ℕ, p.Prime → ¬p ∣ s.den) : ZInt x := by
  obtain ⟨t,rfl⟩ := hx
  have eq : s=t^2 := Rat.cast_injective (α:=ℚ_[2]) (by rw [Rat.cast_pow,hs])
  subst s
  have h : t.den=1 := by
    by_contra h
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
    exact good p hp (by rw [Rat.den_pow]; exact hd.trans (dvd_pow_self _ (by decide)))
  refine ⟨t.num,?_⟩
  exact_mod_cast ((Rat.den_eq_one_iff t).mp h)

variable {x y z : Digits 2} {n : ℤ}

theorem first_rational (hn : ¬ Represented n) (acc : Accurate x y z n) :
    RatValue (x.point (dvd_refl 2)) := by
  let h : 2 ∣ (2:ℕ) := dvd_refl _
  have aux {a b c : Digits 2} (ha : Accurate a b c n) : RatValue ((a.point h)^2) := by
    obtain ⟨s,hs,_⟩ := common_square a b c hn (by decide) ha h h
    exact ⟨s,hs⟩
  have nv : n≠0 := fun e => hn ⟨0,0,0,by simp [e]⟩
  have val : (x.point h)^3+(y.point h)^3+(z.point h)^3=n := by
    have eq := congrArg (fun t : ℤ_[2] => (t:ℚ_[2])) (value x y z h acc)
    dsimp [Digits.point]
    push_cast at eq
    exact eq
  refine root_radical nv (aux acc) (aux acc.rotate) (aux acc.rotate.rotate) ?_ ?_ val
  · intro e
    exact hn (single (x:=z.point h) ⟨z.lim h,rfl⟩ (aux acc.rotate.rotate) (by linear_combination val-e))
  · intro e
    exact hn (single (x:=y.point h) ⟨y.lim h,rfl⟩ (aux acc.rotate) (by linear_combination val-e))

#print axioms good_den
#print axioms recover_square
#print axioms first_rational

end ThreeCubesResearch.Radix
