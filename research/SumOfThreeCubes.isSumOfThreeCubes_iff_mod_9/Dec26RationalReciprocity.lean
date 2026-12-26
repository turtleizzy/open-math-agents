import Dec26PairBalance

/-! Cubic reciprocity on rational triples integral at three, expressed
homogeneously. The denominator need not be prime to the level. -/
namespace ThreeCubesResearch.TripleReciprocity
open DyadicNorm CubicLocal

theorem remove_gcd {t : ℤ} (ht : t≠0) (z : ℤ) :
    ∃ g u v : ℤ, t=g*u ∧ z=g*v ∧ IsCoprime u v := by
  let g := t.gcd z
  have hn : g≠0 := Int.gcd_ne_zero_left ht
  obtain ⟨u,hu⟩ := Int.gcd_dvd_left t z
  obtain ⟨v,hv⟩ := Int.gcd_dvd_right t z
  change t=(g:ℤ)*u at hu
  change z=(g:ℤ)*v at hv
  refine ⟨g,u,v,hu,hv,Int.isCoprime_iff_gcd_eq_one.mpr ?_⟩
  have he : g=t.gcd z := rfl
  rw [hu,hv,Int.gcd_mul_left,Int.natAbs_natCast] at he
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn)
  rw [mul_one]
  exact he.symm

theorem coefficient {n u v : ℤ} {l : List ℕ}
    (co : IsCoprime u v) (hn : (l.prod:ℤ)=n ∨ (l.prod:ℤ)= -n) :
    InertSymbol.Cubic l (n*u^3-v^3) := by
  intro p hp _ dv
  let : Fact p.Prime := ⟨hp⟩
  have hu : (u:ZMod p)≠0 := by
    intro hz
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp hz
    have pr := Nat.prime_iff_prime_int.mp hp
    have hv : (p:ℤ)∣v^3 := (dvd_sub_right
      (dvd_mul_of_dvd_right (dvd_pow hd (by decide : (3:ℕ)≠0)) n)).mp dv
    exact pr.coprime_iff_not_dvd.mp (co.of_isCoprime_of_dvd_left hd) (pr.dvd_of_dvd_pow hv)
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr dv
  push_cast at he
  rcases hn with hn|hn
  · refine ⟨(v:ZMod p)/u,?_⟩
    rw [div_pow,div_eq_iff (pow_ne_zero 3 hu),←Int.cast_natCast,hn]
    linear_combination -he
  · refine ⟨-(v:ZMod p)/u,?_⟩
    rw [div_pow,div_eq_iff (pow_ne_zero 3 hu),←Int.cast_natCast,hn,Int.cast_neg]
    linear_combination he

theorem scale {n t : ℤ} (hd : Hard n) (ht : ¬3∣t) : Hard (n*t^3) := by
  have hh := Int.mul_emod n (t^3) 9
  unfold Hard at *
  have hc := cubic t
  rcases hd with h|h <;> rw [h] at hh <;> omega

theorem homogeneous {n t a b z : ℤ} {l : List ℕ}
    (hd : Hard n) (ht : ¬3∣t) (eq : a^3+b^3+z^3=n*t^3)
    (hl : ∀ q∈l, Nat.Prime q) (hn : (l.prod:ℤ)=n ∨ (l.prod:ℤ)= -n)
    (cop : IsCoprime n (a^2-a*b+b^2)) : Balanced l (factor a b) := by
  have nt : t≠0 := fun h => ht (h.symm ▸ dvd_zero _)
  obtain ⟨g,u,v,hu,hv,co⟩ := remove_gcd nt z
  have nd : n*u^3-v^3≠0 := by
    intro hz
    have hu3 : ¬3∣u := fun h => ht (hu.symm ▸ dvd_mul_of_dvd_right h g)
    have hd' := scale hd hu3
    have hc := cubic v
    unfold Hard at hd'
    rw [sub_eq_zero.mp hz] at hd'
    omega
  have he : a^3+b^3=(n*u^3-v^3)*g^3 := by
    rw [hu,hv] at eq
    linear_combination eq
  obtain ⟨hi,hs,_,_⟩ := hard_residues (scale hd ht) eq
  rw [←norm_factor] at cop
  exact pair nd hs hi he (regular hl hn cop) (coefficient co hn)

theorem rational_level {n t a b z : ℤ}
    (hd : Hard n) (ht : ¬3∣t) (eq : a^3+b^3+z^3=n*t^3)
    (cop : IsCoprime n (a^2-a*b+b^2)) :
    Balanced n.natAbs.primeFactorsList (factor a b) := by
  have nz : n.natAbs≠0 := by unfold Hard at hd;omega
  apply homogeneous hd ht eq (fun q hq => Nat.prime_of_mem_primeFactorsList hq) _ cop
  rw [Nat.prod_primeFactorsList nz]
  rcases Int.natAbs_eq n with h|h <;> omega

end ThreeCubesResearch.TripleReciprocity
