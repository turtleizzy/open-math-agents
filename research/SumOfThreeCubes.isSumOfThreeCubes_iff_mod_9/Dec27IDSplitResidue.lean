import Dec27IDSplitThree

/-! A square times a cube cannot equal a unit square modulo nine
times a cube unless its square root is a cube modulo nine,
assuming the square root is not divisible by 27. -/
namespace ThreeCubesResearch.ID.SplitForm

private theorem classes : ∀ a : ZMod 9, a^4=1 → a=1 ∨ a= -1 := by decide +kernel

private theorem cast_three (x : ℤ) (h : ¬(3:ℤ)∣x) : ¬(3:ℤ)∣x^2 :=
  fun d => h (Int.prime_three.dvd_of_dvd_pow d)

private theorem unit {n k s q m : ℤ} (hn : ¬(27:ℤ)∣n) (hs : ¬(3:ℤ)∣s)
    (hk : ¬(3:ℤ)∣k) (hm : ¬(3:ℤ)∣m) (h : n^2*k^3*s^2=q^3*m) : ¬ (3:ℤ)∣q := by
  have rule : ∀ a : ℤ, 3∣a^2*k^3*s^2 → 3∣a := by
    intro a hd
    have e := (Int.prime_three.dvd_mul.mp hd).resolve_right (cast_three _ hs)
    exact Int.prime_three.dvd_of_dvd_pow ((Int.prime_three.dvd_mul.mp e).resolve_right
      (fun c => hk (Int.prime_three.dvd_of_dvd_pow c)))
  rintro ⟨u,rfl⟩
  obtain ⟨b,rfl⟩ := rule n ⟨9*u^3*m,by linear_combination h⟩
  have he : b^2*k^3*s^2=3*u^3*m := by
    apply mul_left_cancel₀ (by decide : (9:ℤ)≠0)
    linear_combination h
  obtain ⟨c,rfl⟩ := rule b ⟨u^3*m,by linear_combination he⟩
  have he' : 3*c^2*k^3*s^2=u^3*m := by
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    linear_combination he
  have hu : 3∣u := Int.prime_three.dvd_of_dvd_pow
    ((Int.prime_three.dvd_mul.mp (show 3∣u^3*m from ⟨c^2*k^3*s^2,by linear_combination -he'⟩)).resolve_right hm)
  obtain ⟨u,rfl⟩ := hu
  have hc := rule c ⟨3*u^3*m,mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    (by linear_combination he')⟩
  omega

theorem cube_cancel {n k s q m : ℤ} (hn : ¬(27:ℤ)∣n) (hs : ¬(3:ℤ)∣s)
    (hm : (9:ℤ)∣m-s^2) (hq : q≠0) (h : n^2*k^3*s^2=q^3*m) :
    (9:ℤ)∣n-1 ∨ (9:ℤ)∣n+1 := by
  have hu : ¬(3:ℤ)∣m := by
    have hz := cast_three _ hs
    omega
  by_cases hk : (3:ℤ)∣k
  · have hq' : (3:ℤ)∣q := Int.prime_three.dvd_of_dvd_pow
      ((Int.prime_three.dvd_mul.mp (show 3∣q^3*m by
        rw [←h]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hk (by decide : 3≠0)) _) _)).resolve_right hu)
    obtain ⟨p,rfl⟩ := hk
    obtain ⟨r,rfl⟩ := hq'
    exact cube_cancel (q:=r) (k:=p) hn hs hm (by omega) (mul_left_cancel₀
      (by decide : (27:ℤ)≠0) (by linear_combination h))
  have ht := unit hn hs hk hu h
  obtain ⟨a,ha⟩ := sixth hk
  obtain ⟨b,hb⟩ := sixth ht
  obtain ⟨c,hc⟩ := hm
  have co : IsCoprime (9:ℤ) (s^2) := by
    rw [show (9:ℤ)=3^2 by decide]
    exact (Int.prime_three.coprime_iff_not_dvd.mpr hs).pow_left.pow_right
  have he : (9:ℤ)∣n^2*k^3-q^3 := co.dvd_of_dvd_mul_left
    ⟨q^3*c, by linear_combination h+q^3*hc⟩
  obtain ⟨l,hl⟩ := he
  have hh : (9:ℤ)∣n^4-1 := by
    refine ⟨(n^2*k^3+q^3)*l+b-n^4*a,?_⟩
    linear_combination (n^2*k^3+q^3)*hl+hb-n^4*ha
  have h9 := (ZMod.intCast_zmod_eq_zero_iff_dvd (n^4-1) 9).mpr hh
  push_cast at h9
  rcases classes _ (sub_eq_zero.mp h9) with e|e
  · left
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp
    push_cast
    rw [e,sub_self]
  · right
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp
    push_cast
    rw [e,neg_add_cancel]
termination_by q.natAbs
decreasing_by omega

#print axioms cube_cancel

end ThreeCubesResearch.ID.SplitForm
