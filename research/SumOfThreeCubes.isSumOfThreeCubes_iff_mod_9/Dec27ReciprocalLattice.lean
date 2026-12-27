import Dec27ReciprocalPlane

/-! The complete lattice test for a reciprocal plane at any integer level. -/
namespace ThreeCubesResearch.ReciprocalPlane

private theorem lattice {p q r i j k L M N g X Y Z : ℤ}
    (hx : q*k-r*j=L) (hy : r*i-p*k=M) (hz : p*j-q*i=N)
    (h : L*X+M*Y+N*Z=0) (m l w : ℤ) (hg : m*L+l*M+w*N=g) :
    ∃ u v : ℤ, p*u+i*v=g*X ∧ q*u+j*v=g*Y ∧ r*u+k*v=g*Z := by
  refine ⟨m*(Y*k-Z*j)+l*(Z*i-X*k)+w*(X*j-Y*i),
    m*(q*Z-r*Y)+l*(r*X-p*Z)+w*(p*Y-q*X),?_,?_,?_⟩
  · linear_combination (l*X-m*Y)*hy+(w*X-m*Z)*hz+X*hg-m*h
  · linear_combination (m*Y-l*X)*hx+(w*Y-l*Z)*hz+Y*hg-l*h
  · linear_combination (m*Z-w*X)*hx+(l*Z-w*Y)*hy+Z*hg-w*h

variable {a b c e d m l w g X Y Z n u v : ℤ}

theorem saturated (ha : a^3+b^3=d) (hb : c^3+e^3=d^2)
    (h : plane a b c e d X Y Z=0) (hg : m*(a*c)+l*(b*e)+w*d=g) :
    ∃ u v : ℤ, x a b c e u v=H a c d*g*X ∧ y a b c e u v=H a c d*g*Y ∧
      z a b c e d u v=H a c d*g*Z := by
  have hx : b^2*c*(-a*b*d)-(-c*e)*(a*e^2)=H a c d*(a*c) := by
    unfold H
    linear_combination a*c*hb-a*c*d*ha
  have hy : (-c*e)*(b*c^2)-a^2*e*(-a*b*d)=H a c d*(b*e) := by unfold H;ring
  have hz : a^2*e*(a*e^2)-b^2*c*(b*c^2)=H a c d*d := by
    linear_combination minor ha hb
  have hp : H a c d*(a*c)*X+H a c d*(b*e)*Y+H a c d*d*Z=0 := by
    unfold plane at h
    linear_combination H a c d*h
  obtain ⟨u,v,s,t,f⟩ := lattice hx hy hz hp m l w
    (g:=H a c d*g) (by linear_combination H a c d*hg)
  exact ⟨u,v,s,t,by unfold z; linear_combination f⟩

def represented (a b c e d n : ℤ) : Prop :=
  ∃ X Y Z : ℤ, plane a b c e d X Y Z=0 ∧ X^3+Y^3+Z^3=n

def test (a b c e d g n : ℤ) : Prop :=
  ∃ u v : ℤ, u^3+d*v^3=n*H a c d*g^3 ∧
    H a c d*g ∣ x a b c e u v ∧ H a c d*g ∣ y a b c e u v ∧
    H a c d*g ∣ z a b c e d u v

theorem exact_test (ha : a^3+b^3=d) (hb : c^3+e^3=d^2)
    (hg : m*(a*c)+l*(b*e)+w*d=g) (hh : H a c d≠0) (hgn : g≠0) :
    represented a b c e d n ↔ test a b c e d g n := by
  constructor
  · rintro ⟨X,Y,Z,h,hn⟩
    obtain ⟨u,v,hx,hy,hz⟩ := saturated ha hb h hg
    refine ⟨u,v,?_,⟨X,hx⟩,⟨Y,hy⟩,⟨Z,hz⟩⟩
    have hd := diagonal ha hb u v
    rw [hx,hy,hz] at hd
    apply mul_left_cancel₀ (pow_ne_zero 2 hh)
    linear_combination (H a c d*g)^3*hn-hd
  · rintro ⟨u,v,he,⟨X,hx⟩,⟨Y,hy⟩,⟨Z,hz⟩⟩
    have h := member ha hb u v
    have hd := diagonal ha hb u v
    rw [hx,hy,hz] at h hd
    refine ⟨X,Y,Z,?_,?_⟩
    · apply mul_left_cancel₀ (mul_ne_zero hh hgn)
      unfold plane at h ⊢
      linear_combination h
    · apply mul_left_cancel₀ (pow_ne_zero 3 (mul_ne_zero hh hgn))
      linear_combination hd+(H a c d)^2*he

theorem test.sufficient (ha : a^3+b^3=d) (hb : c^3+e^3=d^2)
    (hg : m*(a*c)+l*(b*e)+w*d=g) (hh : H a c d≠0) (hgn : g≠0)
    (ht : test a b c e d g n) : SumOfThreeCubes.IsSumOfThreeCubes n := by
  obtain ⟨X,Y,Z,_,he⟩ := (exact_test ha hb hg hh hgn).mpr ht
  exact ⟨X,Y,Z,he.symm⟩

#print axioms saturated
#print axioms exact_test
#print axioms test.sufficient
end ThreeCubesResearch.ReciprocalPlane
