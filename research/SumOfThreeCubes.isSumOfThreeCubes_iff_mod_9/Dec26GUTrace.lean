import Dec26GUEisenstein
import Mathlib.Data.Int.GCD

/-! Equivalence between integer triples and primitive square-discriminant
traces at arbitrary signed levels. -/

namespace ThreeCubesResearch.Dec26GU

theorem disc (a b : ℤ) : (discRoot a b)^2 = 4*(shape a b)^3-27*(prod a b)^2 := by
  unfold discRoot shape prod
  ring

theorem ramification {a b : ℤ} (h : 3 ∣ shape a b) : 27 ∣ discRoot a b := by
  obtain ⟨w, hw⟩ := h
  unfold shape at hw
  have div : (3:ℤ) ∣ a-b := by
    apply Int.prime_three.dvd_of_dvd_pow (n := 2)
    exact ⟨w-a*b,by linear_combination hw⟩
  obtain ⟨u, hu⟩ := div
  refine ⟨u*(b+2*u)*(b+u), ?_⟩
  rw [show a=b+3*u by omega]
  unfold discRoot
  ring

private theorem shift_coprime {a b c : ℤ} (h : IsCoprime a b) : IsCoprime (a+c*b) b := by
  obtain ⟨u,v,uv⟩ := h
  exact ⟨u,v-u*c,by linear_combination uv⟩

theorem primitive {a b : ℤ} (h : IsCoprime a b) : IsCoprime (shape a b) (prod a b) := by
  have left : IsCoprime (shape a b) a := by
    rw [show shape a b = b^2+(a+b)*a by unfold shape; ring]
    exact shift_coprime h.symm.pow_left
  have right : IsCoprime (shape a b) b := by
    rw [show shape a b = a^2+(a+b)*b by unfold shape; ring]
    exact shift_coprime h.pow_left
  have edge : IsCoprime (shape a b) (a+b) := by
    have cop : IsCoprime a (a+b) := by
      obtain ⟨u,v,uv⟩ := h
      exact ⟨u-v,v,by linear_combination uv⟩
    rw [show shape a b = a^2+b*(a+b) by unfold shape; ring]
    exact shift_coprime cop.pow_left
  exact (left.neg_right.mul_right right).mul_right edge

/-- Primitive depressions split exactly when their discriminant is square
and satisfies the extra divisibility at three. -/
theorem split_iff {s b : ℤ} (cp : IsCoprime s b) :
    (∃ x y : ℤ, s = shape x y ∧ b = prod x y) ↔
    ∃ d : ℤ, d^2 = 4*s^3-27*b^2 ∧ (3 ∣ s → 27 ∣ d) := by
  constructor
  · rintro ⟨x,y,rfl,rfl⟩
    exact ⟨_,disc x y,ramification⟩
  · rintro ⟨_,h₁,h₂⟩
    exact primitive_split cp h₁ h₂

/-- Extract a common content, allowing the zero pair by using zero
content and an arbitrary primitive direction. -/
theorem normalize (x y : ℤ) :
    ∃ g a b : ℤ, IsCoprime a b ∧ x=g*a ∧ y=g*b := by
  obtain ⟨a,ha⟩ := Int.gcd_dvd_left x y
  obtain ⟨b,hb⟩ := Int.gcd_dvd_right x y
  by_cases e : (Int.gcd x y : ℤ)=0
  · rw [e,zero_mul] at ha hb
    exact ⟨0,1,0,isCoprime_one_left,by omega,by omega⟩
  refine ⟨_,a,b,?_,ha,hb⟩
  refine ⟨Int.gcdA x y,Int.gcdB x y,?_⟩
  apply mul_left_cancel₀ e
  calc
    _ = x*Int.gcdA x y + y*Int.gcdB x y := by
      linear_combination -Int.gcdA x y*ha - Int.gcdB x y*hb
    _ = _ := by rw [←Int.gcd_eq_gcd_ab,mul_one]

def Trace (n : ℤ) : Prop :=
  ∃ S g s b d : ℤ, 9*n = S^3+2*S*g^2*s+g^3*b ∧
    d^2 = 4*s^3-27*b^2 ∧ IsCoprime s b ∧ 3 ∣ g*s ∧ (3 ∣ s → 27 ∣ d)

theorem sum_expansion (S g a b : ℤ) :
    (S+g*a)^3+(S+g*b)^3+(S+g*(-a-b))^3 =
      3*(S^3+2*S*g^2*shape a b+g^3*prod a b) := by
  unfold shape prod
  ring

theorem trace_of_sum {n x y z : ℤ} (level : x^3+y^3+z^3=n) : Trace n := by
  let S := x+y+z
  obtain ⟨g,a,b,cp,ha,hb⟩ := normalize (3*x-S) (3*y-S)
  refine ⟨S,g,_,_,_,?_,disc a b,primitive cp,?_,ramification⟩
  · have eq := sum_expansion S g a b
    have hx : S+g*a=3*x := by omega
    have hy : S+g*b=3*y := by omega
    have hz : S+g*(-a-b)=3*z := by
      dsimp [S] at *
      linear_combination ha+hb
    rw [hx,hy,hz] at eq
    linarith
  · refine ⟨(x-y)*(a-b)+g*a*b, ?_⟩
    unfold shape
    linear_combination -(a-b)*ha + (a-b)*hb

theorem coord_integral {n S g s b x : ℤ}
    (eq : 9*n = S^3+2*S*g^2*s+g^3*b) (con : 3 ∣ g*s)
    (root : x^3 = x*s+b) : 3 ∣ S+g*x := by
  obtain ⟨w,hw⟩ := con
  apply Int.prime_three.dvd_of_dvd_pow (n := 3)
  refine ⟨3*n+(g^2*x-2*S*g)*w + S*g*x*(S+g*x),?_⟩
  linear_combination -eq + g^3*root + (g^2*x-2*S*g)*hw

theorem sum_of_split {n S g u v : ℤ}
    (eq : 9*n = S^3+2*S*g^2*shape u v+g^3*prod u v)
    (con : 3 ∣ g*shape u v) : ∃ x y z : ℤ, x^3+y^3+z^3=n := by
  obtain ⟨x,hx⟩ := coord_integral (x:=u) eq con (by unfold shape prod; ring)
  obtain ⟨y,hy⟩ := coord_integral (x:=v) eq con (by unfold shape prod; ring)
  obtain ⟨z,hz⟩ := coord_integral (x:=-u-v) eq con (by unfold shape prod; ring)
  refine ⟨x,y,z,?_⟩
  have e := sum_expansion S g u v
  rw [hx,hy,hz,←eq] at e
  linarith

theorem sum_of_trace {n : ℤ} (ht : Trace n) : ∃ x y z : ℤ, x^3+y^3+z^3=n := by
  obtain ⟨S,g,s,b,d,eq,hd,cp,con,ram⟩ := ht
  obtain ⟨u,v,rfl,rfl⟩ := primitive_split cp hd ram
  exact sum_of_split eq con

theorem sum_iff_trace (n : ℤ) :
    (∃ x y z : ℤ, x^3+y^3+z^3=n) ↔ Trace n := by
  exact ⟨by rintro ⟨_,_,_,h⟩; exact trace_of_sum h, sum_of_trace⟩

#print axioms split_iff
#print axioms sum_iff_trace

end ThreeCubesResearch.Dec26GU
