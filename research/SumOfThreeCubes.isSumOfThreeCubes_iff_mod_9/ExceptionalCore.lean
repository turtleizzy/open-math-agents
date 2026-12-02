import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! Integral representations of multiples of 27 with exceptional cube-free core. -/

namespace ThreeCubesResearch

open SumOfThreeCubes

private theorem cube_residue (x : ℤ) : x ^ 3 % 27 = (x % 9) ^ 3 % 27 := by
  have hx := Int.emod_add_mul_ediv x 9
  let a := x % 9
  let b := x / 9
  have he : x = a + 9*b := hx.symm
  have h : x^3 = a^3 + 27*(a^2*b + 9*a*b^2 + 27*b^3) := by
    calc
      x^3 = (a + 9*b)^3 := congrArg (· ^ 3) he
      _ = _ := by ring
  change x^3 % 27 = a^3 % 27
  omega

private def digit (x : ℤ) : Fin 9 := ⟨(x % 9).toNat, by omega⟩

private theorem digit_val (x : ℤ) : ((digit x).val : ℤ) = x % 9 := by
  dsimp [digit]
  omega

private theorem classify (x y z : ℤ) (h : (x^3+y^3+z^3) % 27 = 0) :
    (3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z) ∨
    (3 ∣ z ∧ 9 ∣ x+y ∧ ¬3 ∣ x) ∨
    (3 ∣ x ∧ 9 ∣ y+z ∧ ¬3 ∣ y) ∨
    (3 ∣ y ∧ 9 ∣ z+x ∧ ¬3 ∣ z) := by
  have tab : ∀ i j k : Fin 9,
      (((i.val : ℤ)^3 % 27 + (j.val : ℤ)^3 % 27 + (k.val : ℤ)^3 % 27) % 27 = 0) →
      (3 ∣ (i.val : ℤ) ∧ 3 ∣ (j.val : ℤ) ∧ 3 ∣ (k.val : ℤ)) ∨
      (3 ∣ (k.val : ℤ) ∧ 9 ∣ (i.val+j.val : ℤ) ∧ ¬3 ∣ (i.val : ℤ)) ∨
      (3 ∣ (i.val : ℤ) ∧ 9 ∣ (j.val+k.val : ℤ) ∧ ¬3 ∣ (j.val : ℤ)) ∨
      (3 ∣ (j.val : ℤ) ∧ 9 ∣ (k.val+i.val : ℤ) ∧ ¬3 ∣ (k.val : ℤ)) := by decide +kernel
  have ht := tab (digit x) (digit y) (digit z)
  simp only [digit_val, ← cube_residue] at ht
  have hh := ht (by omega)
  omega

/-- The numerator coordinates are u+3d, 6d-u, 3v, with pair sum 9d. -/
theorem norm_identity (u d v : ℤ) :
    (u+3*d)^3 + (6*d-u)^3 + (3*v)^3 =
    27 * (v^3 + d*(u^2 - 3*d*u + 9*d^2)) := by ring

private theorem normalized {c x y z : ℤ} (h : 27*c = x^3+y^3+z^3)
    (hz : 3 ∣ z) (hs : 9 ∣ x+y) (hx : ¬3 ∣ x) :
    ∃ u d v : ℤ, ¬3 ∣ u ∧ c = v^3+d*(u^2-3*d*u+9*d^2) := by
  obtain ⟨v,rfl⟩ := hz
  obtain ⟨d,hd⟩ := hs
  refine ⟨x-3*d,d,v,by omega,?_⟩
  have e := norm_identity (x-3*d) d v
  rw [show x-3*d+3*d = x by ring, show 6*d-(x-3*d) = y by omega] at e
  omega

/-- Exact alternatives for representing a number divisible by 27. -/
theorem mul_twentySeven_iff (c : ℤ) :
    IsSumOfThreeCubes (27*c) ↔ IsSumOfThreeCubes c ∨
      ∃ u d v : ℤ, ¬3 ∣ u ∧ c = v^3+d*(u^2-3*d*u+9*d^2) := by
  constructor
  · rintro ⟨x,y,z,h⟩
    rcases classify x y z (by rw [← h]; omega) with ht | ht | ht | ht
    · obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨e,rfl⟩⟩ := ht
      exact Or.inl ⟨a,b,e,by linarith only [h.trans (show (3*a)^3+(3*b)^3+(3*e)^3 = 27*(a^3+b^3+e^3) by ring)]⟩
    · exact Or.inr (normalized h ht.1 ht.2.1 ht.2.2)
    · exact Or.inr (normalized (x:=y) (y:=z) (z:=x) (by linarith) ht.1 ht.2.1 ht.2.2)
    · exact Or.inr (normalized (x:=z) (y:=x) (z:=y) (by linarith) ht.1 ht.2.1 ht.2.2)
  · rintro (⟨a,b,e,rfl⟩ | ⟨u,d,v,_,rfl⟩)
    · exact ⟨3*a,3*b,3*e,by ring⟩
    · exact ⟨u+3*d,6*d-u,3*v,(norm_identity u d v).symm⟩

theorem exceptional_iff (c : ℤ) (hc : c ≡ 4 [ZMOD 9] ∨ c ≡ 5 [ZMOD 9]) :
    IsSumOfThreeCubes (27*c) ↔
      ∃ u d v : ℤ, ¬3 ∣ u ∧ c = v^3+d*(u^2-3*d*u+9*d^2) := by
  rw [mul_twentySeven_iff, or_iff_right]
  exact fun h => mod_9_of_isSumOfThreeCubes c h hc

/-- Every prime in the primitive quadratic factor splits in the Eisenstein integers. -/
theorem prime_of_primitive_norm {a b : ℤ} (hab : IsCoprime a b) (ha : ¬3 ∣ a)
    (p : ℕ) (hp : p.Prime) (hd : (p : ℤ) ∣ a^2-3*b*a+9*b^2) : p % 3 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have eqn : (a : ZMod p)^2-(3*(b : ZMod p))*(a : ZMod p)+(3*(b : ZMod p))^2 = 0 := by
    have eqn := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd
    push_cast at eqn
    linear_combination eqn
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro e
    rw [e] at eqn
    simp only [zero_mul, zero_pow (by decide : 2 ≠ 0), sub_zero, add_zero, sq_eq_zero_iff] at eqn
    have hd3 := (ZMod.intCast_zmod_eq_zero_iff_dvd (3 : ℤ) p).1 (by simpa using e)
    have hn : p ∣ 3 := by exact_mod_cast hd3
    have hpe : p = 3 := ((Nat.dvd_prime Nat.prime_three).1 hn).resolve_left hp.ne_one
    subst p
    exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a 3).1 eqn)
  have hB : 3*(b : ZMod p) ≠ 0 := by
    intro e
    rw [e] at eqn
    simp only [zero_mul, zero_pow (by decide : 2 ≠ 0), sub_zero, add_zero, sq_eq_zero_iff] at eqn
    have eb := (mul_eq_zero.mp e).resolve_left h3
    obtain ⟨s,t,hst⟩ := hab
    have he := congrArg (fun m : ℤ => (m : ZMod p)) hst
    push_cast at he
    simp [eqn, eb] at he
  let w := -(a : ZMod p)/(3*(b : ZMod p))
  have hw : w^2+w+1 = 0 := by
    dsimp [w]
    have hb : (b : ZMod p) ≠ 0 := right_ne_zero_of_mul hB
    field_simp [hb, h3]
    linear_combination eqn
  have hcube : w^3 = 1 := by linear_combination (w-1)*hw
  have hne : w ≠ 1 := by
    intro e
    rw [e] at hw
    apply h3
    linear_combination hw
  have hnz : w ≠ 0 := by intro e; simp [e] at hcube
  have ho := ZMod.orderOf_dvd_card_sub_one hnz
  rw [orderOf_eq_prime hcube hne] at ho
  have := hp.two_le
  omega

/-- A fixed third numerator 3v forces a prime 1 modulo 3 in the residual.
The hypothesis records the parameter equation for that same v. -/
theorem prime_in_residual {c u d v : ℤ} (hu : ¬3 ∣ u) (hd : d ≠ 0)
    (he : c = v^3+d*(u^2-3*d*u+9*d^2)) :
    ∃ p : ℕ, p.Prime ∧ p % 3 = 1 ∧ (p : ℤ) ∣ c-v^3 := by
  have hg : 0 < Int.gcd u d := by
    by_contra! h
    have hh := Int.gcd_dvd_right u d
    rw [show Int.gcd u d = 0 by omega] at hh
    exact hd (by simpa using hh)
  obtain ⟨g,a,b,hgpos,hab,hu',hd'⟩ := Int.exists_gcd_one' hg
  have ha : ¬3 ∣ a := fun h => hu (hu' ▸ dvd_mul_of_dvd_left h _)
  have hb : b ≠ 0 := by intro h; simp [hd',h] at hd
  let N := a^2-3*b*a+9*b^2
  have hs : 4*N = (2*a-3*b)^2+27*b^2 := by dsimp [N]; ring
  have hb2 : 0 < b^2 := sq_pos_of_ne_zero hb
  have hN : 1 < N := by nlinarith [sq_nonneg (2*a-3*b)]
  let p := N.toNat.minFac
  have hpn : p.Prime := Nat.minFac_prime (by omega)
  have hpd : (p : ℤ) ∣ N := by
    have h := Nat.minFac_dvd N.toNat
    have hh : (p : ℤ) ∣ (N.toNat : ℤ) := by exact_mod_cast h
    rwa [Int.toNat_of_nonneg (by omega)] at hh
  refine ⟨p,hpn,prime_of_primitive_norm (Int.isCoprime_iff_gcd_eq_one.2 hab) ha p hpn hpd,?_⟩
  have hf : c-v^3 = N*(b*(g : ℤ)^3) := by rw [he,hu',hd']; dsimp [N]; ring
  exact hf ▸ dvd_mul_of_dvd_left hpd _


/-- For an exceptional core the parameter v records the actual coordinate 3v. -/
theorem exceptional_fixed_iff (c v : ℤ) (hc : c ≡ 4 [ZMOD 9] ∨ c ≡ 5 [ZMOD 9]) :
    (∃ x y : ℤ, 27*c = x^3+y^3+(3*v)^3) ↔
    ∃ u d : ℤ, ¬3 ∣ u ∧ c = v^3+d*(u^2-3*d*u+9*d^2) := by
  constructor
  · rintro ⟨x,y,h⟩
    rcases classify x y (3*v) (by rw [← h]; omega) with ht | ht | ht | ht
    · obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,_⟩ := ht
      exfalso
      apply mod_9_of_isSumOfThreeCubes c _ hc
      exact ⟨a,b,v,by linarith only [h.trans (show (3*a)^3+(3*b)^3+(3*v)^3 = 27*(a^3+b^3+v^3) by ring)]⟩
    · obtain ⟨d,hd⟩ := ht.2.1
      refine ⟨x-3*d,d,by omega,?_⟩
      have e := norm_identity (x-3*d) d v
      rw [show x-3*d+3*d = x by ring, show 6*d-(x-3*d) = y by omega] at e
      omega
    · omega
    · omega
  · rintro ⟨u,d,_,rfl⟩
    exact ⟨u+3*d,6*d-u,(norm_identity u d v).symm⟩

theorem fixed_coordinate_prime {c v : ℤ} (hc : c ≡ 4 [ZMOD 9] ∨ c ≡ 5 [ZMOD 9])
    (h : ∃ x y : ℤ, 27*c = x^3+y^3+(3*v)^3) :
    ∃ p : ℕ, p.Prime ∧ p % 3 = 1 ∧ (p : ℤ) ∣ c-v^3 := by
  obtain ⟨u,d,hu,he⟩ := (exceptional_fixed_iff c v hc).1 h
  apply prime_in_residual hu _ he
  rintro rfl
  simp only [zero_mul, add_zero] at he
  exact mod_9_of_isSumOfThreeCubes c ⟨v,0,0,by simpa using he⟩ hc

/-- A residual supported on one prime outside 1 mod 3 cannot occur. -/
theorem exclude_prime_power {c v : ℤ} (hc : c ≡ 4 [ZMOD 9] ∨ c ≡ 5 [ZMOD 9])
    (q : ℕ) (hq : q.Prime) (hr : q % 3 ≠ 1) (k : ℕ)
    (h : (c-v^3).natAbs = q^k) :
    ¬ ∃ x y : ℤ, 27*c = x^3+y^3+(3*v)^3 := by
  intro rep
  obtain ⟨p,hp,hp1,hd⟩ := fixed_coordinate_prime hc rep
  have he := Int.natAbs_dvd_natAbs.mpr hd
  simp only [Int.natAbs_natCast,h] at he
  have eq := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow he)
  exact hr (eq ▸ hp1)

end ThreeCubesResearch
