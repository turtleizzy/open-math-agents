import Dec27ReciprocalColor

/-! A finite-field representation for any coefficient which is not a cube. -/
namespace ThreeCubesResearch.ReciprocalPlane
variable {p m : ℕ} [Fact p.Prime]

private theorem cyclo {x : ZMod p} (hx : x^3=1) (hne : x≠1) : x^2+x+1=0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination hx

private theorem two {x y z : ZMod p} (hx : x^3=1) (hy : y^3=1) (hz : z^3=1)
    (ux : x≠1) (uy : y≠1) (uz : z≠1) (hxy : x≠y) : z=x ∨ z=y := by
  by_cases h : z=x
  · exact Or.inl h
  have q : z+x+1=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    linear_combination cyclo hz uz - cyclo hx ux
  have r : x+y+1=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hxy)
    linear_combination cyclo hx ux - cyclo hy uy
  exact Or.inr (by linear_combination q-r)

theorem same_power {x y : ZMod p} (hm : 3*m=p-1) (hy : y≠0) (h : x^m=y^m) :
    ∃ v, y*v^3=x := by
  obtain ⟨v,hv⟩ := unit_cube (r:=x/y) hm (by rw [div_pow,h,div_self (pow_ne_zero _ hy)])
  exact ⟨v,by rw [hv,mul_div_cancel₀ _ hy]⟩

theorem represent_split {d : ZMod p} (hm : 3*m=p-1) (hd : ¬ ∃ v, v^3=d)
    (t : ZMod p) : ∃ u v : ZMod p, u^3+d*v^3=t := by
  have nd : d≠0 := fun h => hd ⟨0,by simp [h]⟩
  have ed : d^m≠1 := fun h => hd (unit_cube hm h)
  by_cases nt : t=0
  · exact ⟨0,0,by simp [nt]⟩
  by_cases et : t^m=1
  · obtain ⟨v,hv⟩ := unit_cube hm et
    exact ⟨v,0,by simp [hv]⟩
  by_cases h : t^m=d^m
  · obtain ⟨v,hv⟩ := same_power hm nd h
    exact ⟨0,v,by simp [hv]⟩
  obtain ⟨x,hx,hy,hxy⟩ := successive hm
  have nx : x≠0 := by
    intro he
    apply hy
    simp [he]
  have ny : x+1≠0 := by
    intro he
    have hn : x= -1 := eq_neg_of_add_eq_zero_left he
    apply hx
    rw [hn]
    calc
      (-1:ZMod p)^m = ((-1:ZMod p)^3)^m := by norm_num
      _ = 1 := by rw [←pow_mul,hm,ZMod.pow_card_sub_one_eq_one (neg_ne_zero.mpr one_ne_zero)]
  have root (a : ZMod p) (ha : a≠0) : (a^m)^3=1 := by
    rw [←pow_mul,mul_comm,hm,ZMod.pow_card_sub_one_eq_one ha]
  have f (z : ZMod p) (nz : z≠0) (ez : z^m≠1) :=
    two (root t nt) (root d nd) (root z nz) et ed ez h
  rcases f x nx hx with hx'|hx' <;> rcases f (x+1) ny hy with hy'|hy'
  · exact (hxy (hy'.trans hx'.symm)).elim
  · obtain ⟨v,hv⟩ := same_power hm nd hy'
    obtain ⟨w,hw⟩ := same_power hm nx hx'.symm
    refine ⟨-w,v*w,?_⟩
    linear_combination w^3*hv+hw
  · obtain ⟨v,hv⟩ := same_power hm nd hx'
    obtain ⟨w,hw⟩ := same_power hm ny hy'.symm
    refine ⟨w,v*w,?_⟩
    linear_combination w^3*hv+hw
  · exact (hxy (hy'.trans hx'.symm)).elim

theorem represent {d : ZMod p} (hd : ¬ ∃ v, v^3=d)
    (t : ZMod p) : ∃ u v : ZMod p, u^3+d*v^3=t := by
  have hp : p.Prime := Fact.out
  have hn := hp.two_le
  rcases (show p=3 ∨ p%3=1 ∨ p%3=2 by
    by_cases h : 3 ∣ p
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h).symm
    · rw [Nat.dvd_iff_mod_eq_zero] at h
      omega) with h|h|h
  · subst p
    exact (hd ⟨d,ZMod.pow_card d⟩).elim
  · exact represent_split (m:=p/3) (by omega) hd t
  · have nd : d≠0 := fun e => hd ⟨0,by simp [e]⟩
    apply False.elim
    apply hd
    refine ⟨d^(2*(p/3)+1),?_⟩
    rw [←pow_mul,show (2*(p/3)+1)*3=(p-1)*2+1 by omega,
      pow_add,pow_mul,ZMod.pow_card_sub_one_eq_one nd,one_pow,one_mul,pow_one]

#print axioms represent_split
#print axioms represent
end ThreeCubesResearch.ReciprocalPlane
