import Dec29FXLogSupport

/-! Polynomial expansion for the moving phase over any commutative
ring with N⁴ = 0, in particular modulo N⁴. The Taylor remainder E in
the input expansion can depend arbitrarily on the shift. -/

namespace ThreeCubesResearch.FX.Log.Shift
variable {R : Type*} [CommRing R]

def geom (k : ℕ) (r : R) : R := ∑ i ∈ Finset.range k, r^i
def geom2 (k : ℕ) (r : R) : R := ∑ i ∈ Finset.range k, ((i:R)+1)*r^i

theorem telescope (k : ℕ) (r : R) : (1-r)*geom k r=1-r^k := by
  unfold geom
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,pow_succ]
    linear_combination ih

theorem telescope2 (k : ℕ) (r : R) :
    (1-r)^2*geom2 k r=1-((k:R)+1-(k:R)*r)*r^k := by
  unfold geom2
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,pow_succ,Nat.cast_succ]
    linear_combination ih

variable {m b v y z r N : R}

theorem quotient (hm : m*b=1) (hz : (m+v*y)*z=1) (τ N u d : R) :
    ((τ*m+N*u)+(τ*v+N*d)*y)*z-(τ*m+N*u)*b =
      N*((d*m-v*u)*b)*y*z := by
  linear_combination -((τ*m+N*u)+(τ*v+N*d)*y)*z*hm+(τ*m+N*u)*b*hz

theorem truncate (hz : (1-r)*z=b) {k : ℕ} {X : R} (hX : X*r^k=0) :
    X*z=X*b*geom k r := by
  linear_combination X*geom k r*hz-X*z*telescope k r+z*hX

theorem truncate2 (hz : (1-r)*z=b) {k : ℕ} {X : R} (hX : X*r^k=0) :
    X*z^2=X*b^2*geom2 k r := by
  have h : (1-r)^2*z^2=b^2 := by rw [← mul_pow,hz]
  linear_combination X*geom2 k r*h-X*z^2*telescope2 k r+z^2*((k:R)+1-(k:R)*r)*hX

def taylor (A B C D E x : R) : R := A+B*x+C*x^2+D*x^3+E*x^4

theorem flatten (hz : (m+v*y)*z=1) (hN : N^4=0) (A B C D E a : R) :
    (m+v*y)*taylor A B C D E (N*a*y*z) =
      (m+v*y)*A+B*N*a*y+C*N^2*a^2*y^2*z+D*N^3*a^3*y^3*z^2 := by
  unfold taylor
  linear_combination (B*N*a*y+C*N^2*a^2*y^2*z+D*N^3*a^3*y^3*z^2)*hz+
    (m+v*y)*E*a^4*y^4*z^4*hN

def series (k : ℕ) (m b v N a A B C D y : R) : R :=
  (m+v*y)*A+B*N*a*y+C*N^2*a^2*y^2*b*geom (k+1) (-v*b*y)+
    D*N^3*a^3*y^3*b^2*geom2 k (-v*b*y)

theorem expansion {k : ℕ} (hm : m*b=1) (hz : (m+v*y)*z=1)
    (hN : N^4=0) (ht : N^2*y^(k+3)=0) (A B C D E a : R) :
    (m+v*y)*taylor A B C D E (N*a*y*z) =
      series k m b v N a A B C D y := by
  have hu : (1-(-v*b*y))*z=b := by linear_combination b*hz-z*hm
  have hc : (C*N^2*a^2*y^2)*(-v*b*y)^(k+1)=0 := by
    rw [mul_pow (-v*b) y]
    linear_combination C*a^2*(-v*b)^(k+1)*ht
  have hd : (D*N^3*a^3*y^3)*(-v*b*y)^k=0 := by
    rw [mul_pow (-v*b) y]
    linear_combination D*N*a^3*(-v*b)^k*ht
  rw [flatten hz hN,truncate hu hc,truncate2 hu hd]
  rfl

def leading (k : ℕ) (b v N a C D : R) : R :=
  C*N^2*a^2*b*(-v*b)^(k+1)+D*N^3*a^3*b^2*((k:R)+1)*(-v*b)^k

theorem split (k : ℕ) (m b v N a A B C D y : R) :
    series (k+1) m b v N a A B C D y =
      series k m b v N a A B C D y+leading k b v N a C D*y^(k+3) := by
  unfold series leading geom geom2
  rw [Finset.sum_range_succ _ (k+1),Finset.sum_range_succ
    (fun i => ((i:R)+1)*(-v*b*y)^i) k]
  rw [mul_pow (-v*b) y (k+1),mul_pow (-v*b) y k]
  ring

theorem exact_order {p N a b v C w u : ℤ} {i j : ℕ} (hp : Prime p)
    (hn : N=p^i*w) (hw : ¬p ∣ w) (hc : C=p^j*u) (hu : ¬p ∣ u)
    (ha : ¬p ∣ a) (hb : ¬p ∣ b) (hv : ¬p ∣ v) (small : j < i)
    (k : ℕ) (D : ℤ) :
    p^(2*i+j) ∣ leading k b v N a C D ∧ ¬p^(2*i+j+1) ∣ leading k b v N a C D := by
  have hm : C*N^2*a^2*b*(-v*b)^(k+1)=p^(2*i+j)*(u*w^2*a^2*b*(-v*b)^(k+1)) := by
    rw [hc,hn,pow_add p (2*i) j,mul_comm 2 i,pow_mul p i 2]
    ring
  have hx : p^(2*i+j+1) ∣ N^3 := by
    rw [hn,mul_pow,← pow_mul]
    exact (pow_dvd_pow p (by omega : 2*i+j+1 ≤ i*3)).trans (dvd_mul_right ..)
  have hd : p^(2*i+j+1) ∣ D*N^3*a^3*b^2*((k:ℤ)+1)*(-v*b)^k := by
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hx _) _) _) _) _
  unfold leading
  rw [hm]
  constructor
  · exact dvd_add (dvd_mul_right ..) ((pow_dvd_pow p (Nat.le_succ _)).trans hd)
  · rw [dvd_add_left hd,pow_succ p (2*i+j),mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)]
    simp only [hp.dvd_mul,hp.dvd_pow_iff_dvd (show 2≠0 by decide),
      hp.dvd_pow_iff_dvd (Nat.succ_ne_zero k),dvd_neg,hw,hu,ha,hb,hv,
      or_self,not_false_eq_true]

theorem exponent {a : ℕ} (ha : 11000 ≤ a) :
    2*a ≤ 101*(199*a/10000) ∧ 100*(199*a/10000)<2*a ∧
      a/100 ≤ 2*a-100*(199*a/10000) ∧ 2*a-100*(199*a/10000) ≤ a/100+100 := by
  omega

#print axioms quotient
#print axioms expansion
#print axioms split
#print axioms exact_order
#print axioms exponent

end ThreeCubesResearch.FX.Log.Shift
