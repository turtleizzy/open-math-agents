import RamifiedResidualCofactors

/-! A denominator can be removed while retaining the third coordinate when
the difference of the two remaining squares has a prescribed factorization.
At ramified targets a necessary condition is an extra power of three in
the sixth power of the denominator minus one. -/

namespace ThreeCubesResearch.FixedThirdCancellation

private theorem pair (x y : ℤ) : 4*(x^3+y^3)=(x+y)^3+3*(x+y)*(x-y)^2 := by ring

theorem normalized {p n d x y w : ℤ} (hp : p≠0) (input : x^3+y^3+(p*w)^3=p^3*n)
    (sum : x+y=p^3*d) : 4*n=4*w^3+p^6*d^3+3*d*(x-y)^2 := by
  apply mul_left_cancel₀ (pow_ne_zero 3 hp)
  calc p^3*(4*n) = 4*(x^3+y^3)+4*(p*w)^3 := by linear_combination -4*input
    _ = _ := by rw [pair,sum];ring

theorem same_third_iff {p n d x y w : ℤ} (hp : p≠0) (hd : d≠0)
    (input : x^3+y^3+(p*w)^3=p^3*n) (sum : x+y=p^3*d) :
    (∃ a b : ℤ, a+b=d ∧ a^3+b^3+w^3=n) ↔
    ∃ r : ℤ, d≡r [ZMOD 2] ∧ 3*(r^2-(x-y)^2)=(p^6-1)*d^2 := by
  have N := normalized hp input sum
  constructor
  · rintro ⟨a,b,ab,rep⟩
    refine ⟨a-b,by change d%2=(a-b)%2;omega,?_⟩
    apply mul_left_cancel₀ hd
    have P := pair a b
    rw [ab] at P
    linear_combination -P+4*rep+N
  · rintro ⟨r,parity,conic⟩
    let a := (d+r)/2
    let b := (d-r)/2
    have ab : a+b=d := by dsimp [a,b];change d%2=r%2 at parity;omega
    have diff : a-b=r := by dsimp [a,b];change d%2=r%2 at parity;omega
    refine ⟨a,b,ab,?_⟩
    have P := pair a b
    rw [ab,diff] at P
    linarith only [show 4*(a^3+b^3+w^3-n)=0 by linear_combination P-N+d*conic]

private theorem ramified_pair {n a b w : ℤ} (hn : n≡3 [ZMOD 9] ∨ n≡6 [ZMOD 9])
    (rep : a^3+b^3+w^3=n) : ¬3∣a+b ∧ 3∣a-b := by
  let down := ZMod.castHom (show 3∣9 by decide) (ZMod 3)
  have H : ∀ a b w : ZMod 9, (a^3+b^3+w^3=3 ∨ a^3+b^3+w^3=6) →
      down (a+b)≠0 ∧ down (a-b)=0 := by decide +kernel
  have E : (a:ZMod 9)^3+b^3+w^3=n := by exact_mod_cast congrArg (fun t : ℤ=>(t:ZMod 9)) rep
  have c : (n:ZMod 9)=3 ∨ (n:ZMod 9)=6 := by
    rcases hn with h|h
    · exact Or.inl (by simpa using (ZMod.intCast_eq_intCast_iff n 3 9).2 h)
    · exact Or.inr (by simpa using (ZMod.intCast_eq_intCast_iff n 6 9).2 h)
  obtain ⟨pos,diff⟩ := H _ _ _ (E ▸ c)
  refine ⟨fun dv => pos ?_,(ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 ?_⟩
  · simpa [down] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 dv
  · simpa [down] using diff

theorem sixth_power {p n d x y w a b : ℤ} (hp : ¬3∣p) (hn : n≡3 [ZMOD 9] ∨ n≡6 [ZMOD 9])
    (input : x^3+y^3+(p*w)^3=p^3*n) (sum : x+y=p^3*d)
    (ab : a+b=d) (out : a^3+b^3+w^3=n) : 27∣p^6-1 := by
  have nz : p≠0 := fun h => hp (h ▸ dvd_zero _)
  obtain ⟨sum3,r3⟩ := ramified_pair hn out
  rw [ab] at sum3
  have d0 : d≠0 := fun h => sum3 (h ▸ dvd_zero _)
  have pin : p^3*n≡3 [ZMOD 9] ∨ p^3*n≡6 [ZMOD 9] := by
    let down := ZMod.castHom (show 3∣9 by decide) (ZMod 3)
    have ipc : down (p:ZMod 9)≠0 := by simpa [down] using mt ((ZMod.intCast_zmod_eq_zero_iff_dvd p 3).1) hp
    have tbl : ∀ p n : ZMod 9, down p≠0 → (n=3 ∨ n=6) → p^3*n=3 ∨ p^3*n=6 := by decide +kernel
    have nc : (n:ZMod 9)=3 ∨ (n:ZMod 9)=6 := by
      rcases hn with h|h
      · exact Or.inl (by simpa using (ZMod.intCast_eq_intCast_iff n 3 9).2 h)
      · exact Or.inr (by simpa using (ZMod.intCast_eq_intCast_iff n 6 9).2 h)
    rcases tbl _ _ ipc nc with h|h
    · exact Or.inl ((ZMod.intCast_eq_intCast_iff _ _ 9).1 (by simpa using h))
    · exact Or.inr ((ZMod.intCast_eq_intCast_iff _ _ 9).1 (by simpa using h))
  obtain ⟨_,t3⟩ := ramified_pair pin input
  have P := pair a b
  rw [ab] at P
  have conic : 3*((a-b)^2-(x-y)^2)=(p^6-1)*d^2 := by
    apply mul_left_cancel₀ d0
    linear_combination -P+4*out+normalized nz input sum
  obtain ⟨r,R⟩ := r3
  obtain ⟨t,T⟩ := t3
  rw [R,T] at conic
  have div : (3:ℤ)^3∣(p^6-1)*d^2 := ⟨r^2-t^2,by linear_combination -conic⟩
  exact ((Int.prime_three.coprime_iff_not_dvd.2 sum3).pow_left (m:=3)).pow_right.dvd_of_dvd_mul_right div

theorem mod_nine {p : ℤ} (h : 27∣p^6-1) : p%9=1 ∨ p%9=8 := by
  let red := ZMod.castHom (show 9∣27 by decide) (ZMod 9)
  have tbl : ∀ p : ZMod 27, p^6=1 → red p=1 ∨ red p=8 := by decide +kernel
  have E := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 27).2 h
  have eq : (p:ZMod 27)^6=1 := by simpa [sub_eq_zero] using E
  rcases tbl _ eq with a|a
  · exact Or.inl ((ZMod.intCast_eq_intCast_iff p 1 9).1 (by simpa [red] using a))
  · exact Or.inr ((ZMod.intCast_eq_intCast_iff p 8 9).1 (by simpa [red] using a))

end ThreeCubesResearch.FixedThirdCancellation
