import TangentAtInfinity

/-! Exact integral-point search on one tangent plane at 114. A primitive
direction gives a cubic and a quadratic binary form. Two homogeneous
Bézout identities bound every cubic value that can produce an integer
point, including points reached through common denominator cancellation. -/

namespace ThreeCubesResearch.TangentPlane114

open CubicPath TangentAtInfinity BinaryTangent

def F (u v : ℤ) := cubic (-752753727) 29300822687 (-176134009249) (-2296196330559) u v

def Q (u v : ℤ) := 17048003*u^2-766492342*u*v+8615529422*v^2

def bound : ℤ := 1799215452890756921456415503663281250

private def res : ℤ := 9469555015214510112928502650859375

def L (u v : ℤ) := 1700*u+3209*v
def M (u v : ℤ) := -336*u-19253*v
def N (u v : ℤ) := -1925*u+5991*v

def onPlane (x y z : ℤ) : Prop :=
  x^3+y^3+z^3=114 ∧ 39075001*x+16362025*y+31651876*z=2850

private theorem bezout_v (u v : ℤ) :
    res*v^4=(720612690763566626690447475*u-23049434460401550442731412825*v)*F u v+
      (31818617623176934803099929775*u^2-825690002059676264903444710350*u*v-
        6143095190961926831867314940900*v^2)*Q u v := by
  unfold res F Q cubic; ring

private theorem bezout_u (u v : ℤ) :
    res*u^4=(1110878078158244101326612174627300*v-127234774097368914483562152337900*u)*F u v+
      (296069346620982859711342932182966850*v^2+15140366747955451076747237793625650*u*v-
        5618044584825712199659724219897975*u^2)*Q u v := by
  unfold res F Q cubic; ring

theorem divisor_bound {u v : ℤ} (hp : IsCoprime u v) (hd : F u v ∣ 190*Q u v) :
    F u v ∣ bound := by
  have h {s a b : ℤ} (hs : res*s=a*F u v+b*Q u v) : F u v ∣ bound*s := by
    have e : bound*s=(190*a)*F u v+b*(190*Q u v) := by
      rw [show bound=190*res by decide]; linear_combination 190*hs
    exact e ▸ dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hd _)
  have hu := h (bezout_u u v)
  have hv := h (bezout_v u v)
  obtain ⟨x,y,he⟩ := (hp.pow_left.pow_right : IsCoprime (u^4) (v^4))
  have e : bound=x*(bound*u^4)+y*(bound*v^4) := by linear_combination -bound*he
  exact e ▸ dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _)

private theorem primitive_part {a b : ℤ} (h : a≠0 ∨ b≠0) :
    ∃ g u v : ℤ, 0<g ∧ a=g*u ∧ b=g*v ∧ IsCoprime u v := by
  let g : ℤ := Int.gcd a b
  have hg : g≠0 := by
    intro z
    change ((Int.gcd a b : ℕ):ℤ)=0 at z
    have e : Int.gcd a b=0 := by exact_mod_cast z
    have hh := Int.gcd_eq_zero_iff.mp e
    tauto
  have pos : 0<g := lt_of_le_of_ne (Int.natCast_nonneg _) hg.symm
  obtain ⟨u,hu⟩ := Int.gcd_dvd_left a b
  obtain ⟨v,hv⟩ := Int.gcd_dvd_right a b
  refine ⟨g,u,v,pos,hu,hv,Int.gcdA a b,Int.gcdB a b,?_⟩
  have e := Int.gcd_eq_gcd_ab a b
  apply mul_left_cancel₀ hg
  dsimp [g]
  linear_combination -e-(Int.gcdA a b)*hu-(Int.gcdB a b)*hv

private theorem tangent_identity (u v t : ℤ) :
    (-6251+t*L u v)^3+(4045+t*M u v)^3+(5626+t*N u v)^3 =
      114*5^3+3*t^2*(t*F u v+190*Q u v) := by
  unfold L M N F Q cubic; ring

private theorem parametrize {x y z : ℤ} (h : onPlane x y z) :
    ∃ t u v : ℤ, 0<t ∧ IsCoprime u v ∧ t*F u v+190*Q u v=0 ∧
      5*x= -6251+t*L u v ∧ 5*y=4045+t*M u v ∧ 5*z=5626+t*N u v := by
  let A := 5*x+6251
  let B := 5*y-4045
  let C := 5*z-5626
  let s := 106013303157*A+44391356934*B+85873828279*C
  let r := 34063696975*A+14263622450*B+27592575436*C
  obtain ⟨cube,plane⟩ := h
  have normal : 39075001*A+16362025*B+31651876*C=0 := by dsimp [A,B,C]; linear_combination 5*plane
  have ha : A=L s r := by dsimp [s,r,L]; linear_combination -7409674*normal
  have hb : B=M s r := by dsimp [s,r,M]; linear_combination 17695427*normal
  have hc : C=N s r := by dsimp [s,r,N]; ring
  have pn : s≠0 ∨ r≠0 := by
    by_contra! e
    simp [e.1,e.2,L,A] at ha
    omega
  obtain ⟨t,u,v,ht,hs,hr,hp⟩ := primitive_part pn
  rw [hs,hr] at ha hb hc
  have ex : 5*x= -6251+t*L u v := by dsimp [L,A] at ha ⊢; linear_combination ha
  have ey : 5*y=4045+t*M u v := by dsimp [M,B] at hb ⊢; linear_combination hb
  have ez : 5*z=5626+t*N u v := by dsimp [N,C] at hc ⊢; linear_combination hc
  refine ⟨t,u,v,ht,hp,?_,ex,ey,ez⟩
  have e := tangent_identity u v t
  rw [← ex,← ey,← ez] at e
  have hz : 3*t^2*(t*F u v+190*Q u v)=0 := by linear_combination 125*cube-e
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by decide) (pow_ne_zero 2 ht.ne'))

/-- This equivalence accounts for every integral point on the chosen
plane. Each allowed F(u,v) divides the explicit nonzero bound. -/
theorem criterion (x y z : ℤ) : onPlane x y z ↔
    ∃ t u v : ℤ, 0<t ∧ IsCoprime u v ∧ F u v ∣ bound ∧ t*F u v+190*Q u v=0 ∧
      5*x= -6251+t*L u v ∧ 5*y=4045+t*M u v ∧ 5*z=5626+t*N u v := by
  constructor
  · intro h
    obtain ⟨t,u,v,ht,hp,he,hx,hy,hz⟩ := parametrize h
    exact ⟨t,u,v,ht,hp,divisor_bound hp ⟨-t,by linear_combination he⟩,he,hx,hy,hz⟩
  rintro ⟨t,u,v,_,_,_,he,hx,hy,hz⟩
  have e := tangent_identity u v t
  rw [← hx,← hy,← hz,he] at e
  refine ⟨by linarith only [show 125*(x^3+y^3+z^3-114)=0 by linear_combination e],?_⟩
  simp only [L,M,N] at hx hy hz
  linarith only [show 5*(39075001*x+16362025*y+31651876*z-2850)=0 by
    linear_combination 39075001*hx+16362025*hy+31651876*hz]

end ThreeCubesResearch.TangentPlane114
