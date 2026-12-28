import Dec28EBGridZeta
import Dec28EBGridCube

namespace ThreeCubesResearch.FixedGrid

open NormGrid QuadraticAlgebra
variable {R : Type*} [CommRing R]

variable {p : ℕ} [hp : Fact p.Prime] {n : ℤ}


private theorem inert_cubes (u : p%3=2) (a : ZMod p) (ha : a≠0) :
    ∃ z : ZMod p, z^3=a := by
  refine ⟨a^((2*p-1)/3),?_⟩
  rw [←pow_mul,show (2*p-1)/3*3=(p-1)*2+1 by omega,pow_succ,pow_mul,
    ZMod.pow_card_sub_one_eq_one ha,one_pow,one_mul]

private theorem noncube_seven : ∀ a : ZMod 7, ¬(∃ t, t^3=a) →
    ∃ x y z : ZMod 7, x≠0 ∧ x^3+y^3+z^3=a := by decide +kernel

private theorem noncube_residue (h : ¬∃ t : ZMod p, t^3=n) :
    ∃ x y z : ZMod p, x≠0 ∧ x^3+y^3+z^3=n := by
  by_cases e : p=7
  · subst p
    exact noncube_seven _ h
  obtain ⟨x,y,g⟩ := MAHall.two_cubes e (n:ZMod p)
  have hx : x≠0 := fun z => h ⟨y,by simpa [z] using g⟩
  exact ⟨x,y,0,hx,by simpa using g⟩

private theorem noncube_witness (np : p≠3) (h : ¬∃ t : ZMod p, t^3=n) (k : ℕ) :
    ∃ x y z : ZMod (p^k), x^3+y^3+z^3=n := by
  obtain ⟨x,y,z,nx,e⟩ := noncube_residue h
  let Y : ℤ := y.val
  let Z : ℤ := z.val
  have j : x^3=((n-Y^3-Z^3:ℤ):ZMod p) := by
    simp only [Y,Z,Int.cast_sub,Int.cast_pow,Int.cast_natCast,ZMod.natCast_zmod_val]
    linear_combination e
  obtain ⟨X,r,_,_⟩ := cube_root_power np nx j k
  push_cast at r
  exact ⟨X,Y,Z,by linear_combination r⟩

theorem noncube_split (np : p≠3) (nc : ¬∃ t : ZMod p, t^3=n) :
    ∃ m : ℕ, p-1=3*m ∧ 0 < m := by
  have a : p%3≠2 := fun u => nc (inert_cubes u n (fun j => nc ⟨0,by simp [j]⟩))
  have b : p%3≠0 := fun h =>
    np ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).mp (Nat.dvd_of_mod_eq_zero h)).symm
  have c := hp.out.two_le
  exact ⟨p/3,by omega,by omega⟩

theorem noncube_pp (np : p≠3) (nc : ¬∃ t : ZMod p, t^3=n)
    {k : ℕ} (hk : k≠0) (x y z : ZMod (p^k)) (e : x^3+y^3+z^3=n) :
    Full (n:ZMod (p^k)) 1 := by
  have h : IsUnit (Q x y) := by
    apply unit_of_reduction hk
    intro u
    have d := congrArg (reduce (p:=p) hk) e
    unfold Q at u
    simp only [map_add,map_sub,map_pow,map_mul,map_intCast] at u d
    exact nc ⟨reduce hk z,by linear_combination d-(reduce hk x+reduce hk y)*u⟩
  obtain ⟨m,a,b⟩ := noncube_split np nc
  obtain ⟨r,s,f,g,h₁,h₂,h₃⟩ := split_pp np a b nc k
  obtain ⟨B,t⟩ := split_norm f g h₁ h₂ h₃ (norm_units np a b nc hk) h
  exact norm_lifts e t h

/-- At primes away from 3, the lift has scalar one. This includes
the primes dividing the level and the case of a split coefficient ring. -/
theorem local_regular (np : p≠3) {k : ℕ} (hk : k≠0) :
    Full (n:ZMod (p^k)) 1 := by
  by_cases hn : (n:ZMod p)=0
  · obtain ⟨z,w,_,_⟩ := cube_root_power (n:=n-1) np
      (show (-1:ZMod p)≠0 by simp) (by simp [hn];ring) k
    push_cast at w
    exact constant (x:=1) (z:=z) (by linear_combination w) (Or.inl rfl)
  by_cases a : ∃ t : ZMod p, t^3=n
  · obtain ⟨t,e⟩ := a
    have nt : t≠0 := fun z => hn (by rw [←e,z];simp)
    obtain ⟨z,g,f,_⟩ := cube_root_power np nt e k
    exact from_cube g f (unit3 np k)
  obtain ⟨x,y,z,e⟩ := noncube_witness np a k
  exact noncube_pp np a hk x y z e

#print axioms local_regular

end ThreeCubesResearch.FixedGrid
