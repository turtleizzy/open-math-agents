import Dec28EBVariable

namespace ThreeCubesResearch.QuadraticContact

set_option synthInstance.maxSize 2048 in
private theorem mod3 : ∀ p q x z : ZMod 3, ¬(p=0 ∧ q=0) → x≠0 → z≠0 → x+z≠0 →
    (p*x-q*z)*(p^3-q^3)=0 →
      p*x-q*z=0 ∧ p^3-q^3=0 ∧ p*q*(q^2*x+p^2*z)≠0 ∧ p^3+q^3≠0 := by decide +kernel

private theorem mod3_eq (a : ℤ) : (a:ZMod 3)=0 ↔ 3∣a :=
  ZMod.intCast_zmod_eq_zero_iff_dvd ..

private theorem pairing {n B D A K : ℤ} (h : 3∣n)
    (e : B*D*(n*K^2-B^3*D)*(2*n*K^2-B^3*D)=3*A*n^2*K^4) :
    3∣B*D := by
  rw [←mod3_eq] at h ⊢
  have u := congrArg (fun i : ℤ => (i:ZMod 3)) e
  push_cast at u
  rw [h] at u
  have m : (3:ZMod 3)=0 := by decide
  rw [Int.cast_mul]
  by_contra k
  have nz : ∀ b d : ZMod 3, b*d≠0 → b*d*(b^3*d)*(b^3*d) ≠ 0 := by decide +kernel
  exact nz _ _ k (by simpa [m] using u)

private theorem gap {n B D A K : ℤ} (h : 3∣n) (j : ¬9∣n) (b : 3∣B) (r : 3∣D)
    (w : ¬3∣A) (k : ¬3∣K)
    (e : B*D*(n*K^2-B^3*D)*(2*n*K^2-B^3*D)=3*A*n^2*K^4) : False := by
  have q := congrArg (fun i : ℤ => (i:ℚ)) e
  push_cast at q
  have nn := level h j
  have kk := integer k
  have t := (H.intThree b).mul (H.intThree r)
  have l := ((H.intThree b).pow 3).mul (H.intThree r)
  have u := (nn.mul (kk.pow 2)).high.sub (l.lower (by decide))
  have v₁ := ((e2.mul nn).mul (kk.pow 2)).high.sub (l.lower (by decide))
  have m := (((e3.mul (integer w)).mul (nn.pow 2)).mul (kk.pow 4)).full
    (((t.mul u).mul v₁).ofEq q)
  omega

theorem tangent_excluded {n P Q x z : ℤ} (h : 3∣n) (j : ¬9∣n)
    (u : ¬3∣x ∧ ¬3∣z ∧ ¬3∣x+z) (cp : IsCoprime P Q)
    (e : let B := P*x-Q*z
         let D := P^3-Q^3
         let K := P^3+Q^3
         B*D*(n*K^2-B^3*D)*(2*n*K^2-B^3*D)=3*(P*Q*(Q^2*x+P^2*z))*n^2*K^4) : False := by
  have g := pairing h e
  have r : ¬ ((P:ZMod 3)=0 ∧ (Q:ZMod 3)=0) := by
    rintro ⟨a,b⟩
    obtain ⟨f,i,t⟩ := cp
    have w := congrArg (fun k : ℤ => (k:ZMod 3)) t
    simp [a,b] at w
  rw [←mod3_eq] at g
  rw [←mod3_eq,←mod3_eq,←mod3_eq] at u
  push_cast at g u
  obtain ⟨a,b,c,d⟩ := mod3 P Q x z r u.1 u.2.1 u.2.2 g
  refine gap h j ?_ ?_ ?_ ?_ e <;> rw [←mod3_eq] <;> push_cast <;> assumption

#print axioms tangent_excluded

end ThreeCubesResearch.QuadraticContact
