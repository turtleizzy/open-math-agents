import Dec30QCSplGap

/-! A single reflected companion at a level divisible by six has a prescribed shift modulo six. -/
namespace ThreeCubesResearch.QC

namespace Spl

variable {a b c d r u v l q : ℤ}

variable {x y z n : ℤ}

theorem need_two (h : Pair l x y z) (v : x^3+y^3+z^3=n)
    (a : 2 ∣ n) (b : ¬8 ∣ n) : 2 ∣ l := by
  have p : (x:ZMod 2)^3+y^3+z^3=0 := by
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr a
    rw [←v] at e
    push_cast at e
    exact e
  rcases pair_iff.mp h with s|⟨u,e⟩
  · rw [show y= -z by omega] at v
    have f : x^3=n := by linear_combination v
    have d : (2:ℤ) ∣ x := Int.prime_two.dvd_of_dvd_pow (by rwa [f])
    rw [←f] at b
    exact False.elim (b (pow_dvd_pow_of_dvd d 3))
  have m := congrArg (fun i : ℤ => (i:ZMod 2)) e
  push_cast at m
  have t : ∀ x y z l u : ZMod 2, x^3+y^3+z^3=0 →
      (l^3-2)*(y+z)^2+3*y*z=3*(x+l*(y+z))*u →
      l=0 ∨ (x=0 ∧ y=0 ∧ z=0) := by decide
  rcases t _ _ _ _ _ p m with e|⟨c,d,g⟩
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp e
  rw [←v] at b
  have part {x : ℤ} (h : (x:ZMod 2)=0) : 8 ∣ x^3 :=
    pow_dvd_pow_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h) 3
  exact False.elim (b (dvd_add (dvd_add (part c) (part d)) (part g)))

theorem need_three (h : Pair l x y z) (v : x^3+y^3+z^3=n)
    (a : 3 ∣ n) (b : ¬9 ∣ n) : 3 ∣ l+1 := by
  have p : (x:ZMod 3)^3+y^3+z^3=0 := by
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr a
    rw [←v] at e
    push_cast at e
    exact e
  have s : ¬3 ∣ y+z := by
    rintro ⟨u,e⟩
    have t : (y:ZMod 3)+z=0 := by
      rw [← Int.cast_add]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr ⟨u,e⟩
    have q := (by decide : ∀ x y z : ZMod 3, x^3+y^3+z^3=0 → y+z=0 → x=0) _ _ _ p t
    obtain ⟨w,f⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp q
    apply b
    rw [←v,f,show y=3*u-z by omega]
    exact ⟨3*w^3+3*u^3-3*u^2*z+u*z^2,by ring⟩
  obtain ⟨u,e⟩ := (pair_iff.mp h).resolve_left fun q => s (by rw [q]; simp)
  have m := congrArg (fun i : ℤ => (i:ZMod 3)) e
  push_cast at m
  rw [show (3:ZMod 3)=0 by decide,zero_mul,zero_mul,zero_mul,zero_mul,add_zero] at m
  have t : ∀ l y z : ZMod 3, (l^3-2)*(y+z)^2=0 → y+z=0 ∨ l+1=0 := by decide
  rcases t _ _ _ m with u|u
  · rw [←Int.cast_add] at u
    exact False.elim (s ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp u))
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
  push_cast
  exact u

theorem need_six (h : Pair l x y z) (v : x^3+y^3+z^3=n)
    (a : 6 ∣ n) (b : ¬8 ∣ n) (c : ¬9 ∣ n) : (l+1)%6=3 := by
  have d := need_two h v (by omega) b
  have e := need_three h v (by omega) c
  omega

#print axioms need_two
#print axioms need_three
#print axioms need_six

end Spl

end ThreeCubesResearch.QC
