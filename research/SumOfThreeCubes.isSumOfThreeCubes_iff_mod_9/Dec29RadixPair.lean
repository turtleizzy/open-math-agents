import Dec29RadixMark

/-! Detection of a denominator and two independent comparisons with auxiliary rows. -/
namespace ThreeCubesResearch.Radix

open XS

variable {x y z : Digits 2} {n : ℤ}

theorem pair_obstruction (hn : ¬ Represented n) (acc : Accurate x y z n) :
    ∃ (a b : ℚ) (p : ℕ), p.Prime ∧ p≠2 ∧
      (a:ℚ_[2])=x.point (dvd_refl 2) ∧ (b:ℚ_[2])=y.point (dvd_refl 2) ∧
      (p ∣ a.den ∨ p ∣ b.den) := by
  obtain ⟨a,ha⟩ := first_rational hn acc
  obtain ⟨b,hb⟩ := first_rational hn acc.rotate
  obtain ⟨c,hc⟩ := first_rational hn acc.rotate.rotate
  have h : a^3+b^3+c^3=n := by
    apply Rat.cast_injective (α:=ℚ_[2])
    push_cast
    rw [ha,hb,hc]
    have eq := congrArg (fun t : ℤ_[2] => (t:ℚ_[2])) (value x y z (dvd_refl 2) acc)
    push_cast at eq
    exact eq
  have all : ∃ p, Nat.Prime p ∧ (p ∣ a.den ∨ p ∣ b.den) := by
    by_contra hnone
    have ab (p : ℕ) (hp : p.Prime) : ¬ p ∣ a.den ∧ ¬ p ∣ b.den :=
      not_or.mp (fun g => hnone ⟨p,hp,g⟩)
    have one (u : ℚ) (hh : ∀ p : ℕ, p.Prime → ¬ p ∣ u.den) : (u.num:ℚ)=u := by
      apply (Rat.den_eq_one_iff u).mp
      by_contra hh'
      obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hh'
      exact hh p hp hpd
    apply hn
    refine ⟨a.num,b.num,c.num,?_⟩
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [one a (fun p hp => (ab p hp).1),one b (fun p hp => (ab p hp).2),
      one c (fun p hp => last_den hp (ab p hp).1 (ab p hp).2 h),h]
  obtain ⟨p,hp,d⟩ := all
  refine ⟨a,b,p,hp,?_,ha,hb,d⟩
  rintro rfl
  exact d.elim (good_den ⟨x.lim (dvd_refl 2),ha⟩) (good_den ⟨y.lim (dvd_refl 2),hb⟩)

def constant (q : ℕ) (u : ℤ) : Digits q where
  val _ := u
  step _ := 0
  bound := 0
  short _ := by simp
  next _ := by simp

theorem constant_accurate (q : ℕ) {a b c : ℤ} (e : a^3+b^3+c^3=n) :
    Accurate (constant q a) (constant q b) (constant q c) n :=
  fun _ => ⟨0,fun _ _ => by simp [constant,e]⟩

theorem separated_criterion (n : ℤ) :
    Represented n ↔ ∃ x y z : Digits 2, Accurate x y z n ∧
      ∀ p : ℕ, p.Prime → p≠2 → Mark n p x ∧ Mark n p y := by
  constructor
  · rintro ⟨a,b,c,e⟩
    have one (p : ℕ) (hp : p.Prime) (A B C : ℤ) (E : A^3+B^3+C^3=n) :
        Mark n p (constant 2 A) := by
      exact ⟨2*p,mul_pos (by decide) hp.pos,dvd_mul_right _ _,dvd_mul_left _ _,
        constant _ A,constant _ B,constant _ C,constant_accurate _ E,
        fun r => ⟨r,r,le_rfl,le_rfl,by simp [constant]⟩⟩
    exact ⟨_,_,_,constant_accurate 2 e,fun p hp _ =>
      ⟨one p hp a b c e,one p hp b c a (by linear_combination e)⟩⟩
  rintro ⟨x,y,z,acc,hs⟩
  by_contra hn
  obtain ⟨a,b,p,hp,ne,ha,hb,d⟩ := pair_obstruction hn acc
  exact d.elim ((hs p hp ne).1.regular hp hn ha) ((hs p hp ne).2.regular hp hn hb)

#print axioms pair_obstruction
#print axioms separated_criterion

end ThreeCubesResearch.Radix
