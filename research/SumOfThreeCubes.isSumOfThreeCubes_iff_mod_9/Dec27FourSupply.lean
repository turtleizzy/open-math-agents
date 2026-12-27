import Dec27FourEvery

/-! Unbounded primitive directions at all admissible levels prime to 3. -/
namespace ThreeCubesResearch.RaySufficiency.HesseLine

variable {n : ℤ}

private theorem cubic_ge {x : ℤ} (h : 1≤x) : x≤x^3 := by
  have ht : 0≤x*(x-1)*(x+1) := by
    have : 0≤x := by omega
    have : 0≤x-1 := by omega
    positivity
  linarith

theorem unbounded (hn : (n:ZMod 9)= -1 ∨ (n:ZMod 9)=2) (T : ℤ) :
    ∃ j, T < |dir n j| := by
  have h0 : n≠0 := by intro e;rw [e,Int.cast_zero] at hn;revert hn;decide
  have h1 : aux n≠0 := by
    intro e
    unfold aux at e
    have : n= -2 := by omega
    rw [this] at hn
    push_cast at hn
    revert hn
    decide
  let b := 21*aux n*n
  let c := |T|+|aux n^3*n|+1
  have hb : b≠0 := mul_ne_zero (mul_ne_zero (by decide) h1) h0
  have hb1 : 1≤b^2 := by have := sq_pos_of_ne_zero hb;omega
  have hc : 0≤c := by unfold c;positivity
  have hbc : c≤b^2*c := le_mul_of_one_le_left hc hb1
  have hge : 1≤1+b*(b*c) := by rw [←mul_assoc,←sq];omega
  have hs : |T|<scale n (b*c) := by
    change |T| < (1+b*(b*c))^3-aux n^3*n
    have hl := cubic_ge hge
    rw [←mul_assoc,←sq] at hl ⊢
    unfold c at *
    have := le_abs_self (aux n^3*n)
    omega

  refine ⟨b*c,?_⟩
  unfold dir
  rw [abs_mul,abs_pow]
  have hi : 1 ≤ |n| := by have := abs_pos.mpr h0;omega
  have hx : 1 ≤ scale n (b*c) := by have := abs_nonneg T;omega
  calc
    T < scale n (b*c) := (le_abs_self T).trans_lt hs
    _ ≤ |scale n (b*c)|^3 := by rw [abs_of_pos (by omega)];exact cubic_ge hx
    _ ≤ _ := le_mul_of_one_le_left (by positivity) hi

def Rich (n : ℤ) := ∀ T : ℤ, ∃ u v : ℤ, T < |u| ∧ 3*v=1+u ∧
  IsCoprime u v ∧ Everywhere n u v

theorem signed (hn : (n:ZMod 9)= -1 ∨ (n:ZMod 9)=2) : Rich n := by
  intro T
  obtain ⟨j,hj⟩ := unbounded hn T
  obtain ⟨v,hv⟩ := mate hn j
  exact ⟨_,v,hj,hv,primitive hv,all_primes hn hv⟩

theorem supply (hn : (n:ZMod 9)=1 ∨ (n:ZMod 9)= -1 ∨ (n:ZMod 9)=2 ∨
    (n:ZMod 9)= -2) : Rich n := by
  by_cases h : (n:ZMod 9)= -1 ∨ (n:ZMod 9)=2
  · exact signed h
  have he : ((-n:ℤ):ZMod 9)= -1 ∨ ((-n:ℤ):ZMod 9)=2 := by
    rw [Int.cast_neg]
    rcases hn with e|e|e|e
    · exact Or.inl (by rw [e])
    · exact (h (Or.inl e)).elim
    · exact (h (Or.inr e)).elim
    · exact Or.inr (by rw [e,neg_neg])
  intro T
  obtain ⟨u,v,hu,hv,hc,hp⟩ := signed he T
  exact ⟨u,v,hu,hv,hc,fun p inst => reflect (hp p)⟩

#print axioms supply
end ThreeCubesResearch.RaySufficiency.HesseLine
