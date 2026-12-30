import Dec30QCDnsBad

/-! Extra primes of the reduced numerator and denominator give cube residues automatically. -/
namespace ThreeCubesResearch.QC

namespace Dns

open CubicPath PrimeDenominatorForms CubicValueCRT Spl

variable {n i j h k u v w a b c d s t : ℤ} {p M : ℕ}

theorem regular [Fact p.Prime] (hp : 11 ≤ p) {i j n : ZMod p}
    (hn : n ≠ 0) (hi : i ≠ 0) (hj : j ≠ 0) (h : ZMod p) :
    ∃ s t, F i j h s t=n := by
  have c := pow_ne_zero 6 hj
  obtain ⟨x,y,e⟩ := Sft.ordinary hp (div_ne_zero hi hj) (div_ne_zero hn c)
  refine ⟨j^2*y,x-h*j*y,?_⟩
  exact (transport (div_mul_cancel₀ i hj).symm h y x).trans
    (by rw [e,mul_div_cancel₀ _ c])

theorem Chosen.den_prime [Fact p.Prime] (q : Chosen n i j) (d : j ∣ i*h+3)
    (hj : (j:ZMod p)=0) : Represents (poly i j h) n p := by
  obtain ⟨w,e⟩ := q.den
  obtain ⟨a,b⟩ := d
  have k := congrArg (fun x : ℤ => (x:ZMod p)) e
  have g := congrArg (fun x : ℤ => (x:ZMod p)) b
  push_cast at k g
  rw [hj,zero_mul] at g
  rw [hj,eq_comm,pow_eq_zero_iff (by decide : 3 ≠ 0)] at k
  apply field
  refine ⟨(n:ZMod p)*w,0,?_⟩
  rw [hj,at_den g]
  linear_combination -(n:ZMod p)*k

theorem Chosen.num_prime [Fact p.Prime] (q : Chosen n i j)
    (hn : (n:ZMod p) ≠ 0) (hi : (i:ZMod p)=0) (hj : (j:ZMod p) ≠ 0) (h : ℤ) :
    Represents (poly i j h) n p := by
  obtain ⟨u,v,co,e⟩ := q.num
  have g := congrArg (fun x : ℤ => (x:ZMod p)) e
  push_cast at g
  rw [hi,mul_zero,eq_comm] at g
  have z := (mul_eq_zero.mp g).resolve_left hn
  have hu : (u:ZMod p) ≠ 0 := by
    intro a
    rw [a,zero_pow (by decide : 3 ≠ 0),zero_add] at z
    have b := (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp
      ((mul_eq_zero.mp z).resolve_left (pow_ne_zero _ hn))
    obtain ⟨x,y,f⟩ := co
    have k := congrArg (fun t : ℤ => (t:ZMod p)) f
    push_cast at k
    rw [a,b,mul_zero,mul_zero,zero_add] at k
    exact zero_ne_one k
  let r := -(n:ZMod p)*v/u
  have hr : r^3=(n:ZMod p) := by
    dsimp only [r]
    rw [div_pow,div_eq_iff (pow_ne_zero _ hu)]
    linear_combination -(n:ZMod p)*z
  apply field
  refine ⟨0,r/(j:ZMod p)^2,?_⟩
  have a : (j:ZMod p)*((j:ZMod p)*(r/(j:ZMod p)^2))=r := by
    rw [←mul_assoc,←pow_two,mul_div_cancel₀ _ (pow_ne_zero _ hj)]
  simp only [F,mul_zero,zero_add,sub_zero,add_zero,a,hr]
  ring

#print axioms regular
#print axioms Chosen.den_prime
#print axioms Chosen.num_prime

end Dns

end ThreeCubesResearch.QC
