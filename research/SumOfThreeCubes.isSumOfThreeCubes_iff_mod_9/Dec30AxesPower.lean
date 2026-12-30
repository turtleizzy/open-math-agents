import Dec30AxesPair

/-! The reduced denominator of any centered row below seven fifths at a noncube level is one or a prime power. -/
namespace ThreeCubesResearch.Axes

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

variable {a : ℕ}

theorem only_power {n : ℕ} (v : 0< n)
    (h : ∀ q : ℕ, q.Prime → q∣n → p=q) : ∃ k : ℕ, n=p^k := by
  by_cases a : n=1
  · exact ⟨0,by rw [a,pow_zero]⟩
  obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd a
  have pq := h q hq d
  subst q
  obtain ⟨u,rfl⟩ := d
  have t : 0< u := Nat.pos_of_mul_pos_left v
  obtain ⟨k,s⟩ := only_power t
    (fun q y g => h q y (dvd_mul_of_dvd_right g _))
  exact ⟨k+1,by rw [s,pow_succ']⟩
termination_by n
decreasing_by
  have := hq.one_lt
  nlinarith

theorem denominator (f : Fixed n D A E T) (s : Slow a b T) (rate : 5*a<2*b)
    (nd : D≠0) (hn : ∀ y : ℤ, y^3≠n) (u : Reduced D A) :
    D.natAbs=1 ∨ IsPrimePow D.natAbs := by
  by_cases v : D.natAbs=1
  · exact Or.inl v
  obtain ⟨p,hp,k⟩ := Nat.exists_prime_and_dvd v
  have one (q : ℕ) (z : q.Prime) (j : q∣D.natAbs) :=
    unique_prime f s rate nd hn u hp z k j
  obtain ⟨e,i⟩ := only_power (Int.natAbs_pos.mpr nd) one
  refine Or.inr ((isPrimePow_nat_iff _).mpr ⟨p,e,hp,?_,i.symm⟩)
  exact Nat.pos_of_ne_zero (fun h => v (by rw [i,h,pow_zero]))

theorem reduce_center {D : ℤ} {A : Vec} {E : ℕ} (f : Fixed n D A E T) (nd : D≠0) :
    ∃ (d : ℤ) (C : Vec) (J : ℕ), d≠0 ∧ Fixed n d C J T ∧ Reduced d C ∧
      ∃ r : ℤ, D=r*d ∧ ∀ i, A i=r*C i := by
  by_cases a : Reduced D A
  · exact ⟨D,A,E,nd,f,a,1,by simp,by simp⟩
  unfold Reduced UnitAt at a
  push Not at a
  obtain ⟨p,hp,⟨e,he⟩,w⟩ := a
  have he' : e≠0 := fun z => nd (by rw [he,z,mul_zero])
  have k : ∀ i, ∃ u, A i=(p:ℤ)*u := w
  choose U i using k
  obtain ⟨d,C,J,g,t,m,r,b,c⟩ := reduce_center (f.divide hp.pos he i) he'
  exact ⟨d,C,J,g,t,m,p*r,by rw [he,b,mul_assoc],fun z => by rw [i,c,mul_assoc]⟩
termination_by D.natAbs
decreasing_by
  rw [he,Int.natAbs_mul,Int.natAbs_natCast]
  have := hp.one_lt
  have : 0< e.natAbs := Int.natAbs_pos.mpr he'
  nlinarith

#print axioms denominator
#print axioms reduce_center

end ThreeCubesResearch.Axes
