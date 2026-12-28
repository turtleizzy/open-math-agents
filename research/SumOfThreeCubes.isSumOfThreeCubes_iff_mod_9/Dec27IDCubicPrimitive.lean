import Dec27IDCubicDivisor

/-! On a primitive row, the two moving coefficients must already be coprime. -/
namespace ThreeCubesResearch.IDCubic

def M (r g h : ℤ) := g^2-r*h
def L (n r g h : ℤ) := g*r-n*h^2
def relation (n r g h s x : ℤ) :=
  r*x*(W n g h*s+K n r g h)+E n r g h*(M r g h*s+L n r g h)

private def reducedQ (n r g h s q : ℤ) :=
  let c := r^2*h+q*r*g^2+q^2*n*g*h^2
  let u := A n r (q*g) (q*h)*c-3*q*(r^2*g+q*n*r*h^2+q^2*n*g^2*h)^2
  let z := q^2*W n g h*s+q*g^2*r+n*q^2*g*h^2-2*h*r^2
  quad (I n r (q*g)) (J n r (q*h)) r h (E n r (q*g) (q*h)) c (D n r (q*g) (q*h)) u z

private def reducedP (n r g h s x q : ℤ) :=
  r*x*(q^2*W n g h*s+q*g^2*r+n*q^2*g*h^2-2*h*r^2)+
  E n r (q*g) (q*h)*((q*g^2-r*h)*s+g*r-n*q*h^2)

set_option maxHeartbeats 1500000 in
private theorem content (n r g h s x q : ℤ) :
    q^2*reducedQ n r g h s q=constraint n r (q*g) (q*h) s ∧
    q*reducedP n r g h s x q=relation n r (q*g) (q*h) s x := by
  unfold constraint relation reducedQ reducedP quad U B C K M L W
  constructor <;> ring

theorem unit_content {r g h x y q : ℤ}
    (cr : IsCoprime q r) (cg : IsCoprime g h)
    (a : q∣r^10*h^2) (b : q∣r^3*(g-h*(x+y))) : IsUnit q := by
  have ha : q∣h^2 := cr.pow_right.dvd_of_dvd_mul_left a
  have hb : q∣g-h*(x+y) := cr.pow_right.dvd_of_dvd_mul_left b
  have hc : IsCoprime (g-h*(x+y)) h := by
    obtain ⟨u,v,e⟩ := cg
    exact ⟨u,v+u*(x+y),by linear_combination e⟩
  exact hc.pow_right.isUnit_of_dvd' hb ha

variable {n r g h s x q : ℤ}

theorem primitive {G H : ℤ}
    (eg : g=q*G) (eh : h=q*H) (nq : q≠0)
    (cr : IsCoprime q r) (cg : IsCoprime G H)
    (a : constraint n r g h s=0) (b : relation n r g h s x=0) :
    IsUnit q := by
  rw [eg,eh] at a b
  obtain ⟨e,f⟩ := content n r G H s x q
  have u := (mul_eq_zero.mp (e.trans a)).resolve_left (pow_ne_zero 2 nq)
  have v := (mul_eq_zero.mp (f.trans b)).resolve_left nq
  let m := Ideal.Quotient.mk (Ideal.span ({q} : Set ℤ))
  have mz : m q=0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr (dvd_refl _))
  have h1 := congrArg m u
  have h2 := congrArg m v
  simp only [reducedQ,reducedP,quad,A,D,E,I,J,map_add,map_mul,map_pow,map_ofNat,
    map_sub,map_zero,mz,mul_zero,zero_mul,add_zero,sub_zero] at h1 h2
  apply unit_content (x:=x) (y:=s+x) cr cg
  · apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change m (r^10*H^2)=0
    rw [map_mul,map_pow,map_pow]
    linear_combination h1
  · apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change m (r^3*(G-H*(x+(s+x))))=0
    rw [map_mul,map_pow,map_sub,map_mul,map_add,map_add]
    linear_combination h2

#print axioms unit_content
#print axioms primitive
end ThreeCubesResearch.IDCubic
