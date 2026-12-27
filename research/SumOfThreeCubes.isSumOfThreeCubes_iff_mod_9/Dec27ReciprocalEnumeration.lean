import Dec27ReciprocalDivisors

/-! Removing the common content of a certificate. -/
namespace ThreeCubesResearch.ReciprocalPlane.Compression
variable {d r s t p q f w : ℤ}

theorem test.reduce (h : test d r s t p q f w) :
    ∃ i j a b : ℤ, IsCoprime i j ∧ test d r s t i j a b := by
  obtain ⟨hq,hw,hk,he,⟨X,hX⟩,⟨Z,hZ⟩⟩ := h
  obtain ⟨i,j,g,hij,hj,hi⟩ := primitive_factor (.inl hq : q≠0 ∨ p≠0)
  have hg : g≠0 := by intro e;rw [e,zero_mul] at hj;exact hq hj
  subst p q
  let a := j*X-i*t*U d r 1 t s
  have hf : f=g*a := by
    unfold left at hX
    unfold a
    linear_combination hX
  rw [hf] at hk he hX hZ
  have hdv : g^3∣w^3 :=
    ⟨d*(s*j)^3-a^3,by linear_combination he⟩
  obtain ⟨b,hb⟩ := (Int.pow_dvd_pow_iff (by decide : 3≠0)).mp hdv
  subst w
  refine ⟨i,j,a,b,hij,right_ne_zero_of_mul hq,right_ne_zero_of_mul hw,?_,?_,
    ⟨X,?_⟩,⟨Z,?_⟩⟩
  · apply mul_left_cancel₀ (pow_ne_zero 3 hg)
    unfold K J at hk ⊢
    linear_combination hk
  · apply mul_left_cancel₀ (pow_ne_zero 3 hg)
    linear_combination he
  · apply mul_left_cancel₀ hg
    unfold left at hX ⊢
    linear_combination hX
  · apply mul_left_cancel₀ hg
    unfold right at hZ ⊢
    linear_combination hZ

open Set

private theorem divisors_finite (hn : d≠0) : {i : ℤ | i∣d}.Finite := by
  apply (finite_Icc (-(d.natAbs:ℤ)) (d.natAbs:ℤ)).subset
  intro i hi
  have := Int.natAbs_le_of_dvd_ne_zero hi hn
  exact ⟨by omega,by omega⟩

private theorem roots (hd : d≠0) (h : test d r s t p q f w) {a b : ℤ}
    (h' : test d r s t p q a b) : a=f ∨ a= -p*H t s d-f := by
  have hk := h.2.2.1
  have hk' := h'.2.2.1
  have hp : p≠0 := by
    intro e
    apply mul_ne_zero hd (pow_ne_zero 3 h.1)
    rw [←hk,e]
    simp [K]
  have e : (a-f)*(a+p*H t s d+f)=0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by decide : (3:ℤ)≠0) hp)
    unfold K J at hk hk'
    linear_combination hk'-hk
  rcases mul_eq_zero.mp e with ha|ha
  · exact Or.inl (sub_eq_zero.mp ha)
  · right;linarith

private theorem fiber (hd : d≠0) (p q : ℤ) :
    {a : ℤ × ℤ | test d r s t p q a.1 a.2}.Finite := by
  let F := {a : ℤ × ℤ | test d r s t p q a.1 a.2}
  rcases F.eq_empty_or_nonempty with e|⟨⟨f,w⟩,hw⟩
  · change F.Finite
    rw [e]
    exact finite_empty
  refine Finite.of_finite_fibers Prod.fst ?_ ?_
  · apply (finite_singleton f |>.insert (-p*H t s d-f)).subset
    rintro _ ⟨a,ha,rfl⟩
    exact (roots hd hw ha).symm
  · rintro _ ⟨⟨a,b⟩,h,rfl⟩
    apply (finite_singleton (a,b)).subset
    rintro ⟨x,y⟩ ⟨h',hx⟩
    change x=a at hx
    subst x
    have he : y=b := by
      apply (Odd.pow_inj (by decide : Odd 3)).mp
      exact add_right_cancel (h'.2.2.2.1.trans h.2.2.2.1.symm)
    subst y
    exact rfl

theorem finite (hd : d≠0) (hh : H t s d≠0) :
    {v : ℤ × ℤ × ℤ × ℤ | IsCoprime v.1 v.2.1 ∧
      test d r s t v.1 v.2.1 v.2.2.1 v.2.2.2}.Finite := by
  let pack := fun z : (ℤ × ℤ) × ℤ × ℤ => (z.1.1,z.1.2,z.2)
  have hθ : theta d r s t≠0 := (theta_pos (r:=r) hh).ne'
  have hf := (divisors_finite hd).prod (divisors_finite hθ)
  have he := hf.biUnion
    (t:=fun i => {i} ×ˢ {a : ℤ × ℤ | test d r s t i.1 i.2 a.1 a.2})
    (fun i _ => (finite_singleton i).prod (fiber hd i.1 i.2))
  apply (he.image pack).subset
  rintro ⟨p,q,f,w⟩ ⟨hp,h⟩
  exact ⟨((p,q),f,w),mem_iUnion₂.mpr ⟨(p,q),test.divisors h hp,rfl,h⟩,rfl⟩

#print axioms test.reduce
#print axioms finite
end ThreeCubesResearch.ReciprocalPlane.Compression
