import Dec26GUShanksGlobal

/-! The exponents at a depth divisible by three have the required parity. -/
namespace ThreeCubesResearch.GUShanks
open GURec

section
variable {K : Type*} [CommRing K]

def init (n d : K) : State K := ⟨n,n*d^3,1,1+n,n*d^3+(1+n)^2⟩

theorem init_valid (n d : K) : (init n d).Valid := by
  dsimp [init, State.Valid]
  ring

theorem coeff_three (p : State K) :
    (p.go 3).a=p.a^5*p.b^8 ∧ (p.go 3).b=p.a^8*p.b^13 := by
  change p.next.next.next.a=_ ∧ p.next.next.next.b=_
  dsimp [State.next]
  constructor <;> ring

end

private theorem powers (k : ℕ) :
    ∃ i j u v : ℕ, Odd i ∧ Even j ∧ Odd u ∧ Odd v ∧ 3≤v ∧ ∀ n d : ℤ,
      ((init n d).go (3*k)).a=n^i*d^j ∧ ((init n d).go (3*k)).b=n^u*d^v := by
  induction k with
  | zero =>
    exact ⟨1,0,1,3,by decide,by decide,by decide,by decide,le_rfl,
      fun n d => by simp [init,State.go]⟩
  | succ k ih =>
    obtain ⟨i,j,u,v,⟨i',hi⟩,⟨j',hj⟩,⟨u',hu⟩,⟨v',hv⟩,h,e⟩ := ih
    refine ⟨i*5+u*8,j*5+v*8,i*8+u*13,j*8+v*13,⟨i'*5+u*4+2,by omega⟩,
      ⟨j'*5+v*4,by omega⟩,⟨i*4+u'*13+6,by omega⟩,⟨j*4+v'*13+6,by omega⟩,
      by omega,?_⟩
    intro n d
    rw [Nat.mul_succ,State.go_add,(coeff_three _).1,(coeff_three _).2,(e n d).1,(e n d).2]
    simp only [pow_add,pow_mul]
    constructor <;> ring

theorem tail_powers (k : ℕ) :
    ∃ a b : ℕ, Odd a ∧ Odd b ∧ ∀ n d : ℤ,
      let p := (init n d).go (3*k+1)
      p.a*p.b=n^a*d^b ∧ (n*d^3∣p.a) ∧ (d^3∣p.b) := by
  obtain ⟨i,j,u,v,⟨i',hi⟩,⟨j',hj⟩,⟨u',hu⟩,⟨v',hv⟩,h,e⟩ := powers k
  refine ⟨i*2+u*3,j*2+v*3,⟨i+u'*3+1,by omega⟩,⟨j+v'*3+1,by omega⟩,?_⟩
  intro n d
  dsimp only [State.go,State.next]
  rw [(e n d).1,(e n d).2]
  have a : n∣n^u := dvd_pow_self _ (by omega)
  have b : d^3∣d^v := pow_dvd_pow _ h
  exact ⟨by simp only [pow_add,pow_mul];ring,
    dvd_mul_of_dvd_right (mul_dvd_mul a b) _,
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_right b _) _⟩

#print axioms init_valid
#print axioms tail_powers
end ThreeCubesResearch.GUShanks
