import Dec29ICNPeriod

/-! Lifting the terminal second divisibility at a finite set of primes simultaneously. -/
namespace ThreeCubesResearch.ICN
variable {p y : ℤ} {s : Finset ℕ} {f : ℕ → ℤ}

def Allowed (p : ℤ) (s : Finset ℕ) : Prop :=
  ∀ r ∈ s, r.Prime ∧ 3 < r ∧ ¬(r:ℤ)∣p

theorem common_period (hp : 2≤p) (hs : Allowed p s) :
    ∃ D : ℕ, 0 < D ∧ ∀ L : ℕ, 0 < L → D∣L →
      ∀ r ∈ s, ∃ A, Rise r A (highCoef p L) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by decide,by simp⟩
  | @insert r s _ ih =>
    obtain ⟨hr,br,cp⟩ := hs r (by simp)
    obtain ⟨d,i,g⟩ := has_rise hr br hp cp
    obtain ⟨D,j,h⟩ := ih (fun a b => hs a (Finset.mem_insert_of_mem b))
    refine ⟨d*D,mul_pos i j,?_⟩
    intro L l e u hu
    rcases Finset.mem_insert.mp hu with rfl|q
    · exact g L l (dvd_trans (dvd_mul_right _ _) e)
    exact h L l (dvd_trans (dvd_mul_left _ _) e) u q

def Liftable (f : ℕ → ℤ) (s : Finset ℕ) (y : ℤ) : Prop :=
  ∀ r ∈ s, ∃ A, Rise r A f ∧ (r:ℤ)^A∣f 0+y

theorem Rise.retain {r A t C d K : ℕ} (v : Rise r A f)
    (h : (r:ℤ)^K∣f t+y) (c : r^K∣C) : (r:ℤ)^K∣f (t+C*d)+y := by
  obtain ⟨u,hu⟩ := c
  have a := v.shift K t (u*d)
  have g := dvd_trans (pow_dvd_pow (r:ℤ) (show K≤A+K by omega)) a
  rw [hu,mul_assoc,show f (t+r^K*(u*d))+y=f (t+r^K*(u*d))-f t+(f t+y) by ring]
  exact dvd_add g h

theorem Liftable.joint (v : Liftable f s y) (K B : ℕ) :
    ∃ t : ℕ, B≤t ∧ ∀ r ∈ s, (r:ℤ)^K∣f t+y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨B,le_rfl,by simp⟩
  | @insert r s nr ih =>
    obtain ⟨A,hr,hh⟩ := v r (by simp)
    have h : Liftable f s y := fun u hu => v u (Finset.mem_insert_of_mem hu)
    obtain ⟨t,e,ht⟩ := ih h
    let C := ∏ q ∈ s, q^K
    have c : IsCoprime (r:ℤ) (C:ℤ) := by
      unfold C
      push_cast
      apply IsCoprime.prod_right
      intro q hq
      obtain ⟨_,w,_⟩ := h q hq
      have neq := (ne_of_mem_of_not_mem hq nr).symm
      apply IsCoprime.pow_right
      exact ((Nat.coprime_primes hr.prime w.prime).mpr neq).isCoprime
    have c' : ¬r∣C := hr.prime.coprime_iff_not_dvd.mp
      (by simpa [Int.isCoprime_iff_nat_coprime] using c)
    obtain ⟨d,hd⟩ := hr.lift hh K t C c'
    refine ⟨t+C*d,by omega,?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|g
    · exact dvd_trans (pow_dvd_pow _ (by omega : K≤A+K)) hd
    obtain ⟨_,w,_⟩ := h q g
    exact w.retain (ht q g) (show q^K∣C from Finset.dvd_prod_of_mem (fun l => l^K) g)

theorem Liftable.product (v : Liftable f s y) (K B : ℕ) :
    ∃ t : ℕ, B≤t ∧ (∏ r ∈ s, (r:ℤ)^K)∣f t+y := by
  obtain ⟨t,b,h⟩ := v.joint K B
  refine ⟨t,b,Finset.prod_dvd_of_coprime ?_ h⟩
  intro i hi j hj e
  obtain ⟨_,u,_⟩ := v i hi
  obtain ⟨_,w,_⟩ := v j hj
  exact ((Nat.coprime_primes u.prime w.prime).mpr e).isCoprime.pow_left.pow_right

#print axioms common_period
#print axioms Liftable.product
end ThreeCubesResearch.ICN
