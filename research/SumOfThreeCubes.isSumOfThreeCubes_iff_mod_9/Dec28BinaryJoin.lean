import Dec28BinaryFinite

/-! Choose a unit scale satisfying the required conditions at any finite set of primes. -/
namespace ThreeCubesResearch.BinaryRoot

variable {n m k a t b u : ℤ}

structure Many (n m a t : ℤ) : Prop where
  cop : IsCoprime m a
  at_prime : ∀ p : ℕ, p.Prime → (p:ℤ)∣m → Pair (n:ZMod p) a t

theorem Many.move (v : Many n m a t) (e : a ≡ b [ZMOD m]) (f : t ≡ u [ZMOD m]) :
    Many n m b u := by
  refine ⟨Spin.coprime_transfer e.symm v.cop,?_⟩
  intro p hp d
  rw [←(ZMod.intCast_eq_intCast_iff a b p).mpr (e.of_dvd d),
      ←(ZMod.intCast_eq_intCast_iff t u p).mpr (f.of_dvd d)]
  exact v.at_prime p hp d

theorem Many.join (v : Many n m a t) (v' : Many n k b u) (h : IsCoprime m k) :
    ∃ A T, Many n (m*k) A T := by
  obtain ⟨A,ha,hb⟩ := NormLift.crt h a b
  obtain ⟨T,ht,hu⟩ := NormLift.crt h t u
  have vm := v.move ha ht
  have vk := v'.move hb hu
  refine ⟨A,T,vm.cop.mul_left vk.cop,?_⟩
  intro p hp dv
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd dv with d|d
  · exact vm.at_prime p hp d
  exact vk.at_prime p hp d

theorem many (n : ℤ) (m : ℕ) (hm : ¬(3:ℤ)∣m) :
    ∃ a t, Many n m a t := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp at hm
  | one =>
    refine ⟨1,0,by simpa using (isCoprime_one_left (x:=(1:ℤ))),?_⟩
    intro p hp d
    exact ((Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one (by simpa using d))).elim
  | coprime x y hx hy cp ihx ihy =>
    rw [Nat.cast_mul] at hm ⊢
    obtain ⟨_,_,a⟩ := ihx (fun d => hm (dvd_mul_of_dvd_left d _))
    obtain ⟨_,_,b⟩ := ihy (fun d => hm (dvd_mul_of_dvd_right d _))
    exact a.join b cp.isCoprime
  | prime_pow p k hp hk =>
    rw [Nat.cast_pow] at hm ⊢
    have nt : p≠3 := by
      rintro rfl
      exact hm (by simpa using dvd_pow_self (3:ℤ) hk.ne')
    obtain ⟨a,t,h⟩ := pair_finite p hp nt n
    let _ : Fact p.Prime := ⟨hp⟩
    refine ⟨a.val,t.val,Spin.unit_of_ne k (by simpa using h.1),?_⟩
    intro j hj d
    have dx := (Nat.prime_iff_prime_int.mp hj).dvd_of_dvd_pow d
    have dj : j∣p := by exact_mod_cast dx
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hj hp).mp dj
    simpa using h

theorem Three.move (h : Three n a t) (e : a ≡ b [ZMOD 9]) (f : t ≡ u [ZMOD 9]) :
    Three n b u := by
  refine ⟨?_,?_⟩
  · have h0 := h.1
    unfold Int.ModEq at e
    omega
  rcases h.2 with ⟨v,d⟩|⟨v,d⟩
  · exact Or.inl ⟨v,d.trans ((f.pow 3).add (e.pow 3))⟩
  exact Or.inr ⟨v,d.trans ((f.pow 3).sub ((e.pow 3).mul_left 2))⟩

theorem nine_cop (hm : ¬3 ∣ m) : IsCoprime 9 m := by
  rw [show (9:ℤ)=3*3 by norm_num]
  have h := Int.prime_three.coprime_iff_not_dvd.mpr hm
  exact h.mul_left h

theorem start (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (M : ℕ) (hm : ¬(3:ℤ) ∣ M) :
    ∃ a t, Three n a t ∧ Many n M a t ∧ IsCoprime (9*(M:ℤ)) a := by
  obtain ⟨b,u,hb⟩ := pair_three hn
  obtain ⟨a,t,h⟩ := many n M hm
  obtain ⟨A,hb',ha'⟩ := NormLift.crt (nine_cop hm) b a
  obtain ⟨T,hu',ht'⟩ := NormLift.crt (nine_cop hm) u t
  have x := hb.move hb' hu'
  have y := h.move ha' ht'
  exact ⟨A,T,x,y,(nine_cop x.1).mul_left y.cop⟩

end ThreeCubesResearch.BinaryRoot
