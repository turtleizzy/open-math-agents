import Dec27IDGeneralSelect
import Dec27IDGeneralIntegral

/-! Primitive outputs from rational inputs of every even denominator prime to three. -/
namespace ThreeCubesResearch.ID.Translate

/-- The scaled source is (ka,kb,kc)/δ, with second coordinate of exact denominator δ.
The output is its affine image with coordinates 3k(u,v,w)+h(a,b,c). -/
def Transfer (δ N : ℤ) : Prop :=
  ∃ n G k h a b c u v w : ℤ, k≠0 ∧ Jet n G δ a b c u v w ∧
    n*(k-δ*h)=27*k*G ∧ N=n*k^3 ∧ IsCoprime δ (k*b) ∧
    (k*a)^3+(k*b)^3+(k*c)^3=δ^3*N ∧
    (3*k*u+h*a)^3+(3*k*v+h*b)^3+(3*k*w+h*c)^3=N ∧
    Affine.Primitive (3*k*u+h*a) (3*k*v+h*b) (3*k*w+h*c)

theorem Transfer.flip {δ N : ℤ} (H : Transfer δ N) : Transfer (-δ) N := by
  obtain ⟨n,G,k,h,a,b,c,u,v,w,hk,j,e,e',hc,es,eo,ep⟩ := H
  have j' : Jet n G (-δ) (-a) (-b) (-c) u v w := by
    refine ⟨?_,j.base,?_,?_⟩
    · linear_combination -j.source
    · linear_combination -j.first
    · linear_combination j.second
  refine ⟨n,G,k,-h,-a,-b,-c,u,v,w,hk,j',?_,e',?_,?_,?_,?_⟩
  · simpa only [neg_mul_neg] using e
  · rw [mul_neg];exact hc.neg_left.neg_right
  · linear_combination -es
  · simpa only [neg_mul_neg] using eo
  · simpa only [neg_mul_neg] using ep

theorem Seed.transfer {c a G B D r v K J s : ℤ}
    (f : Seed c a G B D r v K J s) (hk : K≠0) :
    Transfer (2*c) (G*K^4) := by
  obtain ⟨h,hh⟩ := f.shift
  have j := f.toFrame.jet
  have e : G*K*(K-2*c*h)=27*K*(G*B^3) := by rw [hh];ring
  refine ⟨G*K,G*B^3,K,h,_,_,_,_,_,_,hk,j,e,by ring,
    f.reduced.mul_right f.coordinate,?_,?_,?_⟩
  · rw [j.scaled]
    ring
  · rw [j.transfer e]
    ring
  · have h₁ : 3*K*B+h*(2*c*X a B D)=first a B D K := by
      unfold first
      linear_combination -(X a B D)*hh
    rw [h₁,sub_eq_add_neg (Y a B D)]
    exact f.primitive hh

theorem oriented {c : ℤ} (hc : c%3=1) (N : ℕ) :
    ∃ k : ℤ, (N:ℤ)<k ∧ ((1+128*c^6)*k^4)%9=3 ∧
      Transfer (2*c) ((1+128*c^6)*k^4) := by
  obtain ⟨a,G,B,D,r,v,K,J,s,f,hk⟩ := select hc N
  have hn : K≠0 := by
    intro e
    simp [e] at hk
    omega
  have hg : G=1+128*c^6 := by rw [f.level,f.cube,←pow_mul]
  refine ⟨|K|,hk,?_⟩
  rw [←hg,show |K|^4=K^4 by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,pow_mul]]
  exact ⟨f.hard,f.transfer hn⟩

/-- The denominator is positive and exactly as prescribed for every positive m prime to three. -/
theorem prescribed {m : ℤ} (hm : ¬3∣m) (N : ℕ) :
    ∃ k : ℤ, (N:ℤ)<k ∧ ((1+128*m^6)*k^4)%9=3 ∧
      Transfer (2*m) ((1+128*m^6)*k^4) := by
  by_cases h : m%3=1
  · exact oriented h N
  obtain ⟨k,hk,hn,ht⟩ := oriented (by omega : (-m)%3=1) N
  rw [show (-m)^6=m^6 by ring] at hn ht
  exact ⟨k,hk,hn,by simpa using ht.flip⟩

#print axioms Transfer.flip
#print axioms Seed.transfer
#print axioms oriented
#print axioms prescribed

end ThreeCubesResearch.ID.Translate
