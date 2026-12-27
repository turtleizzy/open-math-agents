import Dec27ReciprocalLocal

/-! Primitive global binary representations from elements of the pure cubic order. -/
namespace ThreeCubesResearch.ReciprocalPlane

section
variable {K : Type*} [CommRing K]

def U (d r g a c : K) := d*g*a^2-c*r
def V (r g a c : K) := a*r-g*c^2
def adj (d r g a c : K) := r^2-d*g^2*c*a

theorem cancel_quadratic (d r g a c : K) :
    U d r g a c ^ 3+d*V r g a c ^ 3 = norm d r (g*c) (g*a) * H a c d := by
  unfold U V norm H
  ring

theorem align (d r g a c : K) :
    a * U d r g a c+c * V r g a c=g*H a c d := by
  unfold U V H
  ring

theorem undoLeft (d r g a c : K) :
    U d r g a c * adj d r g a c-d*g*V r g a c ^ 2 = -c * norm d r (g*c) (g*a) := by
  unfold adj U V norm
  ring

theorem undoRight (d r g a c : K) :
    g*U d r g a c ^ 2+V r g a c*adj d r g a c = a * norm d r (g*c) (g*a) := by
  unfold adj U V norm
  ring

end

variable {d n r g a c m s t : ℤ}

theorem primitive (hac : IsCoprime a c) (hn : norm d r (g*c) (g*a)=n)
    (hv : IsCoprime (V r g a c) n) : IsCoprime (U d r g a c) (V r g a c) := by
  obtain ⟨i,j,hij⟩ := hac
  obtain ⟨k,l,hkl⟩ := hv
  refine ⟨l*(i*g*U d r g a c-j*adj d r g a c),
    k+l*(i*adj d r g a c+j*d*g*V r g a c),?_⟩
  rw [←hn] at hkl
  linear_combination l*i*undoRight d r g a c - l*j*undoLeft d r g a c +
    l*norm d r (g*c) (g*a)*hij + hkl

theorem oriented_seed (hs : m∣g*c-1) (ht : m∣g*a) (r : ℤ) :
    m∣a ∧ IsCoprime (V r g a c) m := by
  obtain ⟨k,hk⟩ := hs
  obtain ⟨l,hl⟩ := ht
  constructor
  · exact ⟨l*c-k*a,by linear_combination c*hl-a*hk⟩
  · refine ⟨-g,l*r-k*(g*c+1),?_⟩
    unfold V
    linear_combination (g*c+1)*hk-r*hl

theorem primitive_factor (h : s≠0 ∨ t≠0) :
    ∃ a c g : ℤ, IsCoprime a c ∧ s=g*c ∧ t=g*a := by
  let g : ℤ := Int.gcd t s
  obtain ⟨a,ha⟩ : g∣t := Int.gcd_dvd_left _ _
  obtain ⟨c,hc⟩ : g∣s := Int.gcd_dvd_right _ _
  have hg : g≠0 := by
    intro bad
    rw [bad,zero_mul] at ha hc
    exact h.elim (fun q => q hc) (fun q => q ha)
  refine ⟨a,c,g,⟨t.gcdA s,t.gcdB s,?_⟩,hc,ha⟩
  apply mul_left_cancel₀ hg
  have hbe : g=t*t.gcdA s+s*t.gcdB s := Int.gcd_eq_gcd_ab _ _
  linear_combination -hbe-t.gcdA s*ha-t.gcdB s*hc

theorem global_binary (hn : norm d r s t=n) (h : s≠0 ∨ t≠0)
    (hs : n*m∣s-1) (ht : n*m∣t) :
    ∃ a c g u v : ℤ, IsCoprime a c ∧ s=g*c ∧ t=g*a ∧ n*m∣a ∧
      IsCoprime u v ∧ IsCoprime v (n*m) ∧ u^3+d*v^3=n*H a c d ∧
      a*u+c*v=g*H a c d := by
  obtain ⟨a,c,g,hac,hc,ha⟩ := primitive_factor h
  subst s t
  obtain ⟨hdiv,hv⟩ := oriented_seed hs ht r
  exact ⟨a,c,g,U d r g a c,V r g a c,hac,rfl,rfl,hdiv,
    primitive hac hn hv.of_mul_right_left,hv,by rw [cancel_quadratic,hn],align ..⟩

#print axioms global_binary
#print axioms cancel_quadratic
end ThreeCubesResearch.ReciprocalPlane
