import Dec27IDRadialChain

/-! In a plane r(x−y)=s z, mixed vanishing on the boundary
kills the spatial coordinates of a second vector with pivot zero. -/
namespace ThreeCubesResearch.ID.Radial.Plane
open CubicPath

variable {R : Type} [CommRing R]
def C (X : Point R) := X 0^3+X 1^3+X 2^3
def M (X Y : Point R) := X 0^2*Y 0+X 1^2*Y 1+X 2^2*Y 2
def In (r s : R) (X : Point R) := r*(X 0-X 1)=s*X 2

variable {K : Type} [Field K] {r s a b c x y z : K}

private theorem disjoint (ha : a≠0) (h : a^3+b^3+c^3=0)
    (h1 : b^2*y+c^2*z=0) (h2 : b*y^2+c*z^2=0) :
    b*y=0 ∧ c*z=0 := by
  have hy : b*y=0 := by
    by_contra hn
    have e : b*z-c*y=0 := by
      apply (mul_eq_zero.mp (show (b*y)*(b*z-c*y)=0 from ?_)).resolve_left hn
      linear_combination z*h1-c*h2
    have h0 : y≠0 := fun hh => hn (by simp [hh])
    apply ha
    apply eq_zero_of_pow_eq_zero (n:=3)
    apply (mul_eq_zero.mp (show y*a^3=0 from ?_)).resolve_left h0
    linear_combination y*h-b*h1+c^2*e
  refine ⟨hy,?_⟩
  apply eq_zero_of_pow_eq_zero (n:=2)
  linear_combination z*h1-z*b*hy

private theorem horizontal (hrs : r≠0 ∨ s≠0)
    (hx : a≠0 ∨ b≠0 ∨ c≠0) (hc : a^3+b^3+c^3=0)
    (hi : r*(a-b)=s*c) (hj : r*(x-y)=s*z)
    (e0 : a*x=0) (e1 : b*y=0) (e2 : c*z=0) : x=0 := by
  by_contra hn
  have ha := (mul_eq_zero.mp e0).resolve_right hn
  rw [ha] at hc
  simp only [zero_pow (by decide : 3≠0),zero_add] at hc
  have hb : b≠0 := by
    intro e
    have hz : c=0 := eq_zero_of_pow_eq_zero (by simpa [e] using hc : c^3=0)
    simp [ha,e,hz] at hx
  have hc' : c≠0 := by
    intro e
    exact hb (eq_zero_of_pow_eq_zero (by simpa [e] using hc : b^3=0))
  have hy := (mul_eq_zero.mp e1).resolve_left hb
  have hz := (mul_eq_zero.mp e2).resolve_left hc'
  have hr : r=0 := (mul_eq_zero.mp (by simpa [hy,hz] using hj : r*x=0)).resolve_right hn
  have hs := hrs.resolve_left (not_not.mpr hr)
  exact (mul_ne_zero hs hc') (by simpa [hr] using hi.symm)

theorem clear (h2 : (2:K)≠0) (hrs : r≠0 ∨ s≠0)
    {X W : Point K} (hc : C X=0) (hi : In r s X) (hj : In r s W)
    (hxy : M X W=0) (hyx : M W X=0) {i : Fin 4} (hp : X i≠0)
    (hw : W i=0) (hd : X 3=0) : W 0=0 ∧ W 1=0 ∧ W 2=0 := by
  unfold C at hc
  unfold M at hxy hyx
  unfold In at hi hj
  have hn : X 0≠0 ∨ X 1≠0 ∨ X 2≠0 := by
    fin_cases i
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact .inr (.inr hp)
    · exact (hp hd).elim
  have d : X 0*W 0=0 ∧ X 1*W 1=0 ∧ X 2*W 2=0 := by
    fin_cases i
    · change X 0≠0 at hp
      change W 0=0 at hw
      simp [hw] at hxy hyx
      refine ⟨by simp [hw],disjoint hp hc hxy ?_⟩
      linear_combination hyx
    · change X 1≠0 at hp
      change W 1=0 at hw
      simp [hw] at hxy hyx
      obtain ⟨u,v⟩ := disjoint (b:=X 0) (c:=X 2) hp (by linear_combination hc) hxy
        (by linear_combination hyx)
      exact ⟨u,by simp [hw],v⟩
    · change X 2≠0 at hp
      change W 2=0 at hw
      simp [hw] at hxy hyx
      obtain ⟨u,v⟩ := disjoint (b:=X 0) (c:=X 1) hp (by linear_combination hc) hxy
        (by linear_combination hyx)
      exact ⟨u,v,by simp [hw]⟩
    · exact (hp hd).elim
  have h0 := horizontal hrs hn hc hi hj d.1 d.2.1 d.2.2
  have hrs' : r≠0 ∨ -s≠0 := by simpa using hrs
  have hn' : X 1≠0 ∨ X 0≠0 ∨ X 2≠0 := by tauto
  have h1 := horizontal hrs' hn' (by linear_combination hc) (by linear_combination -hi)
    (x:=W 1) (y:=W 0) (z:=W 2) (by linear_combination -hj) d.2.1 d.1 d.2.2
  refine ⟨h0,h1,?_⟩
  by_contra hw2
  have hz := (mul_eq_zero.mp d.2.2).resolve_right hw2
  have hs : s=0 := (mul_eq_zero.mp (by simpa [h0,h1] using hj.symm : s*W 2=0)).resolve_right hw2
  have hr := hrs.resolve_right (not_not.mpr hs)
  have he : X 0=X 1 := sub_eq_zero.mp
    ((mul_eq_zero.mp (by simpa [hs] using hi : r*(X 0-X 1)=0)).resolve_left hr)
  rw [he,hz] at hc
  have h11 : X 1=0 := eq_zero_of_pow_eq_zero
    ((mul_eq_zero.mp (show 2*X 1^3=0 by linear_combination hc)).resolve_left h2)
  simp [he,h11,hz] at hn

#print axioms clear

end ThreeCubesResearch.ID.Radial.Plane
