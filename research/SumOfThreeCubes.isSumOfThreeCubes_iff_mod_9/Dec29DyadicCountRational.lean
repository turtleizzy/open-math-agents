import Dec29DyadicCountPath

/-! A dyadic limit shared by all the mixed modulus tests. -/
namespace ThreeCubesResearch.DyadicCount

open Stride XS

variable {n : ℤ} {T : ℕ → Vec} {s : Path} {I : ℕ}

theorem dyadic_ready (r : Rate s n 2 1 I) (b : ∀ j ≥ I, Width (4*j) (s.T j)) (hn : ¬Represented n) : ∃ J, Ready s n J := by
  obtain ⟨t,nt⟩ := height n
  let J := I+1000000000000*(t+1)
  have iJ : I≤ J := by unfold J;omega
  refine ⟨J,by unfold J;omega,fun h => hn ⟨0,0,0,by simp [h]⟩,
    fun j hj => nt.mono (by unfold J at *;omega),
    fun j _ e => hn ⟨s.T j 0,s.T j 1,s.T j 2,sub_eq_zero.mp e⟩,
    fun j hj => b j (iJ.trans hj),?_,?_,?_⟩
  · intro j hj
    simpa using r.width j (iJ.trans hj)
  · intro j hj
    have u := r.power j (iJ.trans hj)
    have v := r.surplus j (iJ.trans hj)
    simp only [Nat.cast_ofNat,Nat.div_one] at u v
    unfold Deep
    rw [two_mul,pow_add]
    exact (mul_dvd_mul u (dvd_refl _)).trans v
  · intro j hj k hk
    apply Deep.third_unit
    simpa [Deep] using r.contact (iJ.trans hj) hk

theorem Row.rational (f : Row n T) (v : Light T) (hn : ¬Represented n) :
    ∃ D A, Limit n D A T := by
  obtain ⟨s,L,t,r,b⟩ := f.path v
  obtain ⟨J,x⟩ := dyadic_ready r b hn
  obtain ⟨K,w⟩ := x.persist
  obtain ⟨D,A,h⟩ := Block.center r w hn
  refine ⟨D,A,h.nz,h.level,?_⟩
  intro j i
  let m := L+K+j
  have e : (2:ℤ)^j∣A i-D*T (2^m) i := by
    simpa only [Deep,Block.residual,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,t,m] using
      h.close j m (by unfold m;omega) i
  have q : (2:ℤ)^j∣T (2^m) i-T (2^j) i := by
    simpa using f.compatible _ _ (by positivity : 0<2^j) (by positivity : 0<2^m)
      (pow_dvd_pow _ (by unfold m;omega)) i
  rw [show A i-D*T (2^j) i=A i-D*T (2^m) i+D*(T (2^m) i-T (2^j) i) by ring]
  exact dvd_add e (dvd_mul_of_dvd_right q _)

#print axioms dyadic_ready
#print axioms Row.rational

end ThreeCubesResearch.DyadicCount
