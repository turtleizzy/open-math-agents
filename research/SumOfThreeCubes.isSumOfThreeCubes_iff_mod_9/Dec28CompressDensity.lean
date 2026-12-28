import Dec28CompressPrimitive
import Dec27TransferVary

/-! An entire progression of primitive three-cube outputs from the four-cube transformation. -/
namespace ThreeCubesResearch.Compress

open GUCone.Approx ResidualTransfer SumOfThreeCubes

variable {n m a b j c : ℤ}

theorem Row.large (h : Row n m a b j) (hm : 0 < m) (H : ℤ) :
    ∃ s t : ℤ, H<s ∧ H<t ∧ Clean (m^2) s t ∧ Row n m s t j := by
  have hm2 := pow_pos hm 2
  obtain ⟨s,e,hs⟩ := large_lift a (m^2) (|H|) hm2
  have sp := lt_of_le_of_lt (abs_nonneg _) hs
  obtain ⟨u,f,cl⟩ := avoid sp.ne' b (m^2)
  obtain ⟨t,g,ht⟩ := large_lift u (m^2*s) H (mul_pos hm2 sp)
  refine ⟨s,t,lt_of_le_of_lt (le_abs_self _) hs,ht,?_,
    h.move e.symm (f.symm.trans (g.symm.of_dvd (dvd_mul_right _ _))) (Int.ModEq.refl _)⟩
  intro d cp ds dt
  apply cl d cp ds
  have v := g.of_dvd (dvd_mul_of_dvd_right ds (m^2))
  simpa using dvd_add dt v.dvd

def Family (n M : ℤ) (a b j : ℤ) : Prop :=
  ∃ c, 6*c=A a b j ∧ value a b j c ≡ n [ZMOD M] ∧
    Primitive (D a b j-c) (-D a b j-c) (z a b j)

theorem family (ha : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (M : ℕ) (hm : 0<M) (H : ℤ) :
    ∃ a b j : ℤ, H<a ∧ H<b ∧ ∀ k : ℤ, Family n M a b (j+(108*M)^4*k) := by
  let m : ℤ := 108*M
  have hp : 0 < m := by unfold m;positivity
  obtain ⟨s,t,j,g⟩ := row ha ((108*M)^2) (by positivity)
  push_cast at g
  obtain ⟨a,b,sa,tb,cl,h⟩ := g.large (pow_pos hp 2) H
  refine ⟨a,b,j,sa,tb,?_⟩
  intro k
  have e : j ≡ j+(108*M)^4*k [ZMOD (m^2)^2] :=
    Int.modEq_iff_dvd.mpr ⟨k,by unfold m;ring⟩
  have r := h.move (Int.ModEq.refl _) (Int.ModEq.refl _) e
  have d : 108∣m^2 :=
    dvd_trans (dvd_mul_right _ (M:ℤ)) (dvd_pow_self _ (by decide : 2≠0))
  have u : (M:ℤ)∣m^2 :=
    dvd_trans (dvd_mul_left _ 108) (dvd_pow_self _ (by decide : 2≠0))
  obtain ⟨c,hc,f⟩ := r.cancel d
  refine ⟨c,hc,f.of_dvd u,r.primitive (dvd_trans (by decide : (2:ℤ)∣108) d) ?_ cl hc f⟩
  intro p hp dv
  exact pow_dvd_pow_of_dvd ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow dv) 2

theorem Family.represented (h : Family n m a b j) :
    ∃ u : ℤ, u ≡ n [ZMOD m] ∧ IsSumOfThreeCubes u := by
  obtain ⟨c,e,f,_⟩ := h
  exact ⟨_,f,solve e⟩

#print axioms family

end ThreeCubesResearch.Compress
