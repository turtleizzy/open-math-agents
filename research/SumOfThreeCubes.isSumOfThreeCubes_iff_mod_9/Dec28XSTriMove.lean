import Dec28XSTriSize

/-! Short tangent shifts and the linear variation of the normalized quotient. -/
namespace ThreeCubesResearch.XS.Tri

structure Curve where
  x : ℤ
  y : ℤ
  l : ℤ
  p : ℤ
  v : ℤ
  Q : ℤ
  L : ℤ
  ux : ¬3∣x
  up : ¬3∣p
  scale : Q=3*L
  deriv : 2*x^2-l*y^2=Q*p

namespace Curve

variable (f : Curve)

def X (h : ℤ) := f.x+f.Q^2*h

def Y (h : ℤ) := f.y-f.l*f.Q^2*h

def V (h : ℤ) :=
  f.v-f.p*h-f.Q*(2*f.x+f.l^2*f.y)*h^2-f.Q^2*f.L*(2-f.l^3)*h^3

theorem shift (h : ℤ) :
    2*f.x^3+f.y^3+3*f.Q^3*f.v=2*(f.X h)^3+(f.Y h)^3+3*f.Q^3*f.V h := by
  unfold X Y V
  linear_combination -3*f.Q^2*h*f.deriv - f.Q^5*(2-f.l^3)*h^3*f.scale

theorem diff (u a : ℤ) : f.Q*a ∣ f.V (u+a)-f.V u+f.p*a := by
  refine ⟨-(2*f.x+f.l^2*f.y)*(2*u+a)-f.Q*f.L*(2-f.l^3)*(3*u^2+3*u*a+a^2),?_⟩
  unfold V
  ring

theorem initial : ∃ k : ℤ, 0≤k ∧ k≤2 ∧ 3∣f.v-f.p*k-2*f.x := by
  let k := f.p*(f.v-2*f.x)%3
  have p : 0≤k := Int.emod_nonneg _ (by decide)
  have q : k<3 := Int.emod_lt_of_pos _ (by decide)
  have t : 3∣f.p*(f.v-2*f.x)-k := by
    unfold k
    omega
  obtain ⟨a,ha⟩ := t
  obtain ⟨b,hb⟩ := unit_sq f.up
  exact ⟨k,p,by omega,f.p*a-b*(f.v-2*f.x),by
    linear_combination f.p*ha-(f.v-2*f.x)*hb⟩

theorem unit (h : ℤ) : ¬3∣f.X h := by
  have d : (3:ℤ)∣f.Q := ⟨f.L,f.scale⟩
  have u := dvd_mul_of_dvd_left (d.trans (dvd_pow_self f.Q (by decide : (2:ℕ)≠0))) h
  have := f.ux
  unfold X
  omega

theorem square_mod {k a : ℤ} (initial : 3∣f.v-f.p*k-2*f.x) (sa : 3∣a) :
    3∣f.V (k+a)-2*f.X (k+a) := by
  have d : (3:ℤ)∣f.Q := ⟨f.L,f.scale⟩
  have u := dvd_mul_of_dvd_left (d.trans (dvd_pow_self f.Q (by decide : (2:ℕ)≠0))) (k+a)
  have g : (3:ℤ)∣f.V k-(f.v-f.p*k) := by
    refine ⟨-f.L*(2*f.x+f.l^2*f.y)*k^2-f.Q*f.L^2*(2-f.l^3)*k^3,?_⟩
    unfold V
    rw [f.scale]
    ring
  have e := (dvd_mul_of_dvd_left d a).trans (f.diff k a)
  have t := dvd_mul_of_dvd_right sa f.p
  unfold X
  omega

theorem root_diff {u a q w z : ℤ} (qQ : q∣f.Q^2) (qA : q∣f.Q*a)
    (w0 : q∣2*f.X u*w^2-f.V u) (z1 : q∣2*f.X (u+a)*z^2-f.V (u+a)) :
    q∣2*f.x*(z^2-w^2)+a*f.p := by
  obtain ⟨b,hb⟩ := qQ
  obtain ⟨c,hc⟩ := qA.trans (f.diff u a)
  obtain ⟨d,hd⟩ := w0
  obtain ⟨e,he⟩ := z1
  refine ⟨e-d+c-2*b*((u+a)*z^2-u*w^2),?_⟩
  unfold X at hd he
  linear_combination he-hd+hc-2*((u+a)*z^2-u*w^2)*hb

theorem size {K A h : ℤ} (q : 0≤A) (p : 1≤A)
    (b : |f.x|≤K*f.Q^2) (d : |f.y|≤K*f.Q^2) (k : 0≤K) (small : |h|≤4*A) :
    |f.X h|≤(K+4+4*|f.l|) * f.Q^2*A ∧ |f.Y h|≤(K+4+4*|f.l|) * f.Q^2*A := by
  have q2 := sq_nonneg f.Q
  have kq : 0≤K*f.Q^2 := mul_nonneg k q2
  have ub : K*f.Q^2≤K*f.Q^2*A := le_mul_of_one_le_right kq p
  have lq : 0≤|f.l| * f.Q^2 := mul_nonneg (abs_nonneg _) q2
  constructor
  · unfold X
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg q2]
    nlinarith only [b,ub,mul_le_mul_of_nonneg_left small q2,mul_nonneg lq q]
  · unfold Y
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg q2]
    nlinarith only [d,ub,mul_le_mul_of_nonneg_left small lq,mul_nonneg q2 q]

#print axioms shift
#print axioms root_diff
#print axioms size
end Curve
end ThreeCubesResearch.XS.Tri
