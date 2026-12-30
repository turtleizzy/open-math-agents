import Dec30PellGridLong

/-! Any fixed stride still attains all needed powers at a prime with a long orbit. -/
namespace ThreeCubesResearch.PellGrid

open NX.Toric

set_option maxHeartbeats 1600000

variable {n : ℤ} {P : Test}

theorem short_exponent {p j d M : ℕ} (k : 0< M) (h : 1< p) (v : j*d=p-1)
    (b : (3000*M)^2*p< j^2) :
    0<3*M*d ∧ 1000000*(3*M*d)^2< p := by
  have z : 0< j*d := by omega
  have dp := Nat.pos_of_mul_pos_left z
  have jp := Nat.pos_of_mul_pos_right z
  have i : (j*d)^2< p^2 := (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mpr (by omega)
  have t := Nat.mul_lt_mul_of_pos_right b (pow_pos dp 2)
  refine ⟨by positivity,?_⟩
  have w : 1000000*(3*M*d)^2*p < p*p := by
    nlinarith only [i,t]
  exact Nat.lt_of_mul_lt_mul_right w

namespace Seed.Split
variable {p M : ℕ} [hp : Fact p.Prime] {s : Seed n P} {r : ZMod p} (g : s.Split p r)

include g in
theorem stride (k : 0< M)
    (w : ∀ j : ℕ, j ∣ p-1 → s.lambda r ^ j=1 → (3000*M)^2*p< j^2) :
    ∃ e : ℕ, 3 ∣ e ∧ 0< e ∧ 1000000*e^2< p ∧
      ∀ x : ZMod p, x≠0 → ∃ j : ℕ, x^e=s.lambda r^(M*j) := by
  let y := s.lambda r
  have n : y≠0 := left_ne_zero_of_mul ((s.inverse _ g.rr).symm ▸ one_ne_zero)
  have a := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one n)
  have i := w _ a (pow_orderOf_eq_one y)
  have z := hp.out.one_lt
  obtain ⟨d,t⟩ := a
  have m : 0< orderOf y := Nat.pos_of_dvd_of_pos ⟨d,t⟩ (by omega : 0< p-1)
  let : NeZero (orderOf y) := ⟨m.ne'⟩
  obtain ⟨u,v⟩ := short_exponent k z t.symm i
  refine ⟨3*M*d,⟨M*d,by ring⟩,u,v,?_⟩
  intro x hx
  have j : (x^d)^(orderOf y)=1 := by
    rw [←pow_mul,mul_comm,←t,ZMod.pow_card_sub_one_eq_one hx]
  obtain ⟨b,_,l⟩ := (IsPrimitiveRoot.orderOf y).eq_pow_of_pow_eq_one j
  refine ⟨3*b,?_⟩
  rw [show 3*M*d=d*(3*M) by ring,pow_mul,←l,←pow_mul,
    show b*(3*M)=M*(3*b) by ring]

#print axioms stride
end Seed.Split

end ThreeCubesResearch.PellGrid
