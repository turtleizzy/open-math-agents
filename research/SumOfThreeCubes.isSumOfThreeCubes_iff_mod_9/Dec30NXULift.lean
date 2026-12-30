import Dec30NXUFinite

/-! Lifting in either direction, with a separate quadratic root at primes of the pair sum. -/

namespace ThreeCubesResearch.NX
open Polynomial

set_option maxHeartbeats 2000000

namespace Tangent

variable {p : ℕ} [Fact p.Prime] {u : ℤ}

def At (p : ℕ) [Fact p.Prime] (u : ℤ) : Prop := ∃ b d : ℤ_[p], F (u:ℤ_[p]) b d=0

theorem lift_b {b d : ZMod p} (e : F (u:ZMod p) b d=0) (i : (u:ZMod p)*(2*b+u)≠0) :
    At p u := by
  let t := (d.val:ℤ)
  let f : ℤ[X] := C u*((X+C u)*X-1)-C (t^3)
  have v : f.eval (b.val:ℤ)=F u b.val t := by simp [f,F]
  have g : f.derivative.eval (b.val:ℤ)=u*(2*(b.val:ℤ)+u) := by
    simp only [f,derivative_sub,derivative_C]
    simp
    left
    ring
  obtain ⟨z,k,_⟩ := PairSumFibers.hensel_simple (p:=p) f b.val
    (by rw [v];unfold F t;push_cast;rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val];exact e)
    (by rw [g];push_cast;rw [ZMod.natCast_zmod_val];exact i)
  exact ⟨z,t,by simpa [F,f] using k⟩

theorem lift_d {b d : ZMod p} (e : F (u:ZMod p) b d=0) (i : -(3*d^2)≠0) :
    At p u := by
  let t := (b.val:ℤ)
  let f : ℤ[X] := C (u*((t+u)*t-1))-X^3
  have v : f.eval (d.val:ℤ)=F u t d.val := by simp [f,F]
  have g : f.derivative.eval (d.val:ℤ)= -(3*(d.val:ℤ)^2) := by
    simp [f,derivative_pow]
  obtain ⟨z,k,_⟩ := PairSumFibers.hensel_simple (p:=p) f d.val
    (by rw [v];unfold F t;push_cast;rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val];exact e)
    (by rw [g];push_cast;rw [ZMod.natCast_zmod_val];exact i)
  exact ⟨t,z,by simpa [F,f] using k⟩

theorem dividing (q : p≠2) (i : (u:ZMod p)=0) : At p u := by
  let f : ℤ[X] := (X+C u)*X-1
  have z : (2:ZMod p)≠0 := by
    suffices ((2:ℕ):ZMod p)≠0 by simpa using this
    rw [Ne,ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq (Fact.out : Nat.Prime p)
      Nat.prime_two]
    exact q
  obtain ⟨a,e,_⟩ := PairSumFibers.hensel_simple (p:=p) f 1
    (by simp [f,i]) (by simpa [f,i,one_add_one_eq_two] using z)
  have t : (a+u)*a-1=0 := by simpa [f] using e
  exact ⟨a,0,by simp [F,t]⟩

#print axioms lift_b
#print axioms lift_d
#print axioms dividing
end Tangent

end ThreeCubesResearch.NX
