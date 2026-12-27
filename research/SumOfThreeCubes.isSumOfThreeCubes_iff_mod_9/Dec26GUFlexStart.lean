import Dec26GUFlexParam

/-! Start the moving direction in any prescribed three classes
with the first entry a unit modulo twice the modulus. -/
namespace ThreeCubesResearch.GUFlex.Moving

structure Start (a A M x y z s X W : ℤ) : Prop where
  line : P a*A^2*s+B a*X+b a*W=0
  first : 2*M∣X-x
  sum : 2*M∣s-(y+z)
  diff : 2*M∣A*W-(y-z)

variable {a A M x y z s X W : ℤ}

theorem parameters (M : ℤ) :
    ∃ p r t : ℤ, P (-108*M)=27*(2*M*p) ∧ B (-108*M)=27*(2*M*r-1) ∧
      b (-108*M)=27*(2*M*t+1) := by
  let a := -108*M
  refine ⟨-24*a*(a-3)*(a+1),-2*(a^5-6*a^4+27*a^3-36*a^2-81*a-54),
    -2*(a^5-6*a^4+9*a^3+27*a+54),?_,?_,?_⟩
  · unfold P a;ring
  · unfold B P a;ring
  · unfold b c a;ring

theorem start (hm : 0<M) (cp : IsCoprime x (2*M)) (y z : ℤ) :
    ∃ A s X W : ℤ, A≠0 ∧ Start (-108*M) A M x y z s X W := by
  obtain ⟨i,j,h⟩ := cp
  have ex : ∃ A k : ℤ, A≠0 ∧ A*x-(y-z)=2*M*k := by
    by_cases e : i*(y-z)=0
    · exact ⟨i*(y-z)+2*M,x-j*(y-z),by omega,by linear_combination (y-z)*h⟩
    exact ⟨i*(y-z),-j*(y-z),e,by linear_combination (y-z)*h⟩
  obtain ⟨A,k,na,hk⟩ := ex
  obtain ⟨p,r,t,hp,hr,ht⟩ := parameters M
  refine ⟨A,(2*M*t+1)*(y+z),(2*M*t+1)*x,-(2*M*r-1)*x-2*M*p*A^2*(y+z),na,?_,
    ⟨t*x,by ring⟩,⟨t*(y+z),by ring⟩,⟨k-A*r*x-p*A^3*(y+z),by linear_combination hk⟩⟩
  rw [hp,hr,ht]
  ring

def period (a A M : ℤ) := 2*M*P a*A^2

theorem Start.move (p : Start a A M x y z s X W) {X' W' : ℤ}
    (hx : period a A M∣X'-X) (hw : period a A M∣W'-W) :
    ∃ s' : ℤ, Start a A M x y z s' X' W' := by
  obtain ⟨r,hr⟩ := hx
  obtain ⟨t,ht⟩ := hw
  unfold period at hr ht
  obtain ⟨i,hi⟩ := p.first
  obtain ⟨j,hj⟩ := p.sum
  obtain ⟨l,hl⟩ := p.diff
  exact ⟨s-2*M*(B a*r+b a*t),by linear_combination p.line+B a*hr+b a*ht,
    ⟨i+P a*A^2*r,by linear_combination hi+hr⟩,
    ⟨j-(B a*r+b a*t),by linear_combination hj⟩,
    ⟨l+P a*A^3*t,by linear_combination hl+A*ht⟩⟩

theorem Start.extract (p : Start a A M x y z s X W) :
    ∃ Y Z : ℤ, X ≡ x [ZMOD M] ∧ Y ≡ y [ZMOD M] ∧ Z ≡ z [ZMOD M] ∧
      Y+Z=s ∧ Y-Z=A*W ∧ P a*(4*(X^3+Y^3+Z^3)-s^3)=3*K a X W*V a X W := by
  obtain ⟨i,hi⟩ := p.first
  obtain ⟨j,hj⟩ := p.sum
  obtain ⟨l,hl⟩ := p.diff
  let Y := y+M*(j+l)
  let Z := z+M*(j-l)
  have es : Y+Z=s := by unfold Y Z;linear_combination -hj
  have ed : Y-Z=A*W := by unfold Y Z;linear_combination -hl
  refine ⟨Y,Z,Int.modEq_iff_dvd.mpr ⟨-2*i,by linear_combination -hi⟩,
    Int.modEq_iff_dvd.mpr ⟨-(j+l),by unfold Y;ring⟩,
    Int.modEq_iff_dvd.mpr ⟨-(j-l),by unfold Z;ring⟩,es,ed,?_⟩
  rw [show 4*(X^3+Y^3+Z^3)=4*X^3+(Y+Z)^3+3*(Y+Z)*(Y-Z)^2 by ring,es,ed]
  linear_combination cubic a X W+3*W^2*p.line

#print axioms start
#print axioms Start.move
#print axioms Start.extract
end ThreeCubesResearch.GUFlex.Moving
