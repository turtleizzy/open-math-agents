import Dec30VTRiver

/-! Individual support products on a toric row. -/
namespace ThreeCubesResearch.VT.Solo

open Finset CubeDetect WT NX.Toric

set_option maxHeartbeats 2000000

variable {a b c d n m : ℤ} {e p : ℕ}

theorem incr (v : p∈support a) : 0<ordAt p a := by
  have u : ¬3∣ordAt p a := (mem_filter.mp v).2
  omega

theorem divides (w : ∀ p∈support a, e≤ordAt p m) :
    (volume a:ℤ)^e ∣ m := by
  rw [volume,Nat.cast_prod,←prod_pow]
  refine prod_dvd_of_coprime ?_ ?_
  · intro i u j v y
    have x := Nat.prime_of_mem_primeFactors (mem_filter.mp u).1
    have z := Nat.prime_of_mem_primeFactors (mem_filter.mp v).1
    exact ((Nat.coprime_primes x z).mpr y).isCoprime.pow
  intro i u
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_pow,Int.natAbs_natCast]
  exact Nat.pow_dvd_of_le_of_pow_dvd (w _ u) (Nat.ordProj_dvd _ _)

theorem divides_self (a : ℤ) : (volume a:ℤ) ∣ a := by
  simpa only [pow_one] using divides (a:=a) (e:=1) (m:=a) (fun _ v => incr v)

theorem divides_root (q : Row n a b c d) (l : d≠0) : (volume a:ℤ) ∣ d := by
  simpa only [pow_one] using divides (a:=a) (e:=1) (m:=d) (fun i v => by
    have j := incr v
    have u := counts q l i
    omega)

theorem total (q : Row n a b c d) (r : Primitive a b c) (l : d≠0) :
    volume a * volume b * volume c ≤ d.natAbs^2 := by
  obtain ⟨y,s⟩ := Menu.turn q r
  obtain ⟨z,_⟩ := Menu.turn y s
  have v := Menu.product r (divides_self _) (divides_root q l)
    (divides_self _) (divides_root y l) (divides_self _) (divides_root z l)
  have t := Nat.le_of_dvd (Int.natAbs_pos.mpr (pow_ne_zero 2 l)) (Int.natAbs_dvd_natAbs.mpr v)
  simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] using t

theorem min_total (q : Row n a b c d) (r : Primitive a b c) (l : d≠0) :
    (volume a)^3≤d.natAbs^2 ∨ (volume b)^3≤d.natAbs^2 ∨ (volume c)^3≤d.natAbs^2 := by
  let V := min (volume a) (min (volume b) (volume c))
  have t : V^3≤d.natAbs^2 := by
    rw [show V^3=V*V*V by ring]
    apply le_trans _ (total q r l)
    gcongr <;> unfold V <;> omega
  unfold V at t
  rcases min_choice (volume a) (min (volume b) (volume c)) with h|h
  · exact .inl (by rwa [h] at t)
  rw [h] at t
  rcases min_choice (volume b) (volume c) with h|h
  · exact .inr (.inl (by rwa [h] at t))
  exact .inr (.inr (by rwa [h] at t))

theorem cube_valuation (l : a≠0) (g : ¬Noncube a) (p : ℕ) : 3∣ordAt p a := by
  unfold Noncube at g
  push Not at g
  obtain ⟨x,w⟩ := g
  have k : x.num^3=a*(x.den:ℤ)^3 := by
    rw [←x.num_div_den] at w
    have z := x.den_ne_zero
    field_simp at w
    rw [mul_comm a]
    exact_mod_cast w
  have v : (x.den:ℤ)≠0 := by exact_mod_cast x.den_ne_zero
  have u := congrArg (ordAt p) k
  rw [ord_pow,ord_mul p l (pow_ne_zero _ v),ord_pow] at u
  omega

#print axioms total
#print axioms min_total
#print axioms cube_valuation

end ThreeCubesResearch.VT.Solo
