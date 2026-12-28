import Dec27GESeparated
import Dec27GEColours
import PairSumFibers

/-! Local lifting of the separated norm at primes other than two and three. -/

namespace ThreeCubesResearch.Dec27GE.Separated
open Polynomial PairSumFibers

variable {p : ℕ} [Fact p.Prime]

def Near (p : ℕ) [Fact p.Prime] (m : ℤ) : Prop :=
  ∃ S d u v : ℤ_[p], F S d u v=m

theorem power_lift (a b : ℤ) (r : ℕ) (x : ZMod p)
    (h : (a:ZMod p)*x^r=b) (ha : (a:ZMod p)≠0) (hr : (r:ZMod p)≠0) (hx : x≠0) :
    ∃ y : ℤ_[p], (a:ℤ_[p])*y^r=b := by
  let f : ℤ[X] := C a*X^r-C b
  have de : f.derivative.eval (x.val:ℤ)=a*(r*(x.val:ℤ)^(r-1)) := by
    simp [f,derivative_mul,derivative_X_pow]
  obtain ⟨y,he,_⟩ := hensel_simple (p:=p) f x.val
    (by simp [f,h]) (by
      rw [de]
      simpa using mul_ne_zero ha (mul_ne_zero hr (pow_ne_zero (r-1) hx)))
  exact ⟨y,sub_eq_zero.mp (by simpa [f] using he)⟩

theorem reduce (k : ℕ) {m : ℤ} (h : Near p m) :
    ∃ S d u v : ℤ, (p:ℤ)^k ∣ F S d u v-m := by
  obtain ⟨S,d,u,v,e⟩ := h
  let f : ℤ_[p] →+* ZMod (p^k) := PadicInt.toZModPow k
  refine ⟨(f S).val,(f d).val,(f u).val,(f v).val,?_⟩
  rw [← Nat.cast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold F at *
  push_cast
  simp only [ZMod.natCast_zmod_val]
  exact sub_eq_zero.mpr (by simpa [map_ofNat] using congrArg f e)

private theorem noncube (h : ¬ ∃ z : ZMod p, z^3=2)
    (hp : 5≤p) (h2 : (2:ZMod p)≠0) (h3 : (3:ZMod p)≠0) :
    ∃ z : ZMod p, z≠0 ∧ z^2= -3 := by
  have pp : p.Prime := Fact.out
  have mod3 : p%3≠0 := by
    intro hd
    exact (show p≠3 by omega)
      ((pp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero hd)).resolve_left (by decide)).symm
  have hm : p%3=1 := by
    by_contra ne
    apply h
    refine ⟨2^((2*p-1)/3),?_⟩
    rw [←pow_mul,show (2*p-1)/3*3=(p-1)*2+1 by omega,pow_add,pow_mul,
      ZMod.pow_card_sub_one_eq_one h2]
    simp
  let w : ZMod p := 2^(p/3)
  have n1 : w≠1 := fun he => h (MAHall.cube_of_pow (m:=p/3) (by omega) (by omega) he)
  have e : w^3=1 := by
    unfold w
    rw [←pow_mul,show p/3*3=p-1 by omega,ZMod.pow_card_sub_one_eq_one h2]
  have e' := (mul_eq_zero.mp (show (w-1)*(w^2+w+1)=0 by
    linear_combination e)).resolve_left (sub_ne_zero.mpr n1)
  have he : (2*w+1)^2= -3 := by linear_combination 4*e'
  refine ⟨2*w+1,?_,he⟩
  intro h0
  rw [h0] at he
  exact h3 (by linear_combination he)

private theorem near_repeated {m : ℤ} {x y : ZMod p}
    (h : 9*(x^3+2*y^3)=m) (nz : x≠0 ∨ y≠0) (h2 : (2:ZMod p)≠0) (h3 : (3:ZMod p)≠0) :
    Near p m := by
  have h9 : (9:ZMod p)≠0 := by rw [show (9:ZMod p)=3^2 by ring];exact pow_ne_zero _ h3
  rcases nz with hx|hy
  · obtain ⟨a,ha⟩ := power_lift 9 (m-18*(y.val:ℤ)^3) 3 x
      (by push_cast;rw [ZMod.natCast_zmod_val];linear_combination h)
      (by simpa using h9) (by simpa using h3) hx
    refine ⟨a+2*(y.val:ℤ_[p]),4*a+5*(y.val:ℤ_[p]),1,0,?_⟩
    rw [repeated]
    push_cast at ha
    linear_combination ha
  · have h18 : (18:ZMod p)≠0 := by
      rw [show (18:ZMod p)=2*9 by ring]
      exact mul_ne_zero h2 h9
    obtain ⟨b,hb⟩ := power_lift 18 (m-9*(x.val:ℤ)^3) 3 y
      (by push_cast;rw [ZMod.natCast_zmod_val];linear_combination h)
      (by simpa using h18) (by simpa using h3) hy
    refine ⟨(x.val:ℤ_[p])+2*b,4*(x.val:ℤ_[p])+5*b,1,0,?_⟩
    rw [repeated]
    push_cast at hb
    linear_combination hb

theorem near_good (hp : 5≤p) (m : ℤ) : Near p m := by
  have nz (a : ℕ) (ha : 0<a) (lt : a<p) : (a:ZMod p)≠0 :=
    fun e => Nat.not_dvd_of_pos_of_lt ha lt ((CharP.cast_eq_zero_iff (ZMod p) p a).mp e)
  have h2 : (2:ZMod p)≠0 := nz 2 (by decide) (by omega)
  have h3 : (3:ZMod p)≠0 := nz 3 (by decide) (by omega)
  by_cases hm : (m:ZMod p)=0
  · by_cases c : ∃ z : ZMod p, z^3=2
    · obtain ⟨z,hz⟩ := c
      exact near_repeated (x:=-z) (y:=1) (by rw [hm]; linear_combination -9*hz)
        (Or.inr one_ne_zero) h2 h3
    obtain ⟨z,hz,e⟩ := noncube c hp h2 h3
    have h6 : (6:ZMod p)≠0 := by rw [show (6:ZMod p)=2*3 by ring];exact mul_ne_zero h2 h3
    obtain ⟨a,ha⟩ := power_lift 2 (m-54) 6 z
      (by push_cast;rw [hm,show z^6=(z^2)^3 by ring,e];ring)
      (by simpa using h2) (by simpa using h6) hz
    refine ⟨0,1,a,1,?_⟩
    unfold F
    push_cast at ha
    linear_combination ha
  have h9 : (9:ZMod p)≠0 := by rw [show (9:ZMod p)=3^2 by ring];exact pow_ne_zero _ h3
  obtain ⟨x,y,e⟩ := Colours.all_two_plus ((m:ZMod p)/9)
  have he : 9*(x^3+2*y^3)=m := by rw [e];field_simp
  apply near_repeated he _ h2 h3
  by_contra! h
  apply hm
  rw [←he,h.1,h.2]
  ring

#print axioms power_lift
#print axioms reduce
#print axioms near_good

end ThreeCubesResearch.Dec27GE.Separated
