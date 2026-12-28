import Dec27GEQuintic
import Mathlib.Tactic.FieldSimp

/-! A rational inverse to the quintic chart, allowing the two last
coordinates to be interchanged. -/

namespace ThreeCubesResearch.Dec27GE.Quintic

def J (k : ℚ) : ℚ := 8*k*(k+3)^2+(k-1)^3
def T (k u : ℚ) : ℚ := 4*k-(k-1)^2*u^2

def Conic (k u v : ℚ) : Prop := J k*u^2-8*v^2=4*k*(k-1)

private theorem solve {k u v : ℚ} (h : Conic k u v) (ht : T k u≠0) :
    ∃ a b r : ℚ, P a 1=k*P b 1 ∧ r=2*(k+3)-(k-1)*b ∧
      a=u*r/2 ∧ v= -k*b-(k-1)*u^2*r/4 ∧ T k u*r=8*k*(k+3)+4*(k-1)*v := by
  let b := (-4*v-2*u^2*(k-1)*(k+3))/T k u
  let r := 2*(k+3)-(k-1)*b
  let a := u*r/2
  have eb : b*T k u= -4*v-2*u^2*(k-1)*(k+3) := div_mul_cancel₀ _ ht
  have hv : v= -k*b-(k-1)*u^2*r/4 := by
    unfold r
    unfold T at eb
    linear_combination eb/4
  refine ⟨a,b,r,?_,rfl,rfl,hv,?_⟩
  · apply mul_left_cancel₀ ht
    rw [hv] at h
    unfold Conic J at h
    unfold P T a
    unfold r at *
    linear_combination h
  · rw [hv]
    unfold T r
    ring

theorem norm {k u v : ℚ}
    (h : (8*k*(k+3)^2+(k-1)^3)*u^2-8*v^2=4*k*(k-1))
    (ht : 4*k-(k-1)^2*u^2≠0) :
    ∃ a b : ℚ, 2*a^2+1=k*(2*b^2+1) := by
  obtain ⟨a,b,r,e,_⟩ := solve (k:=k) (u:=u) (v:=v) h ht
  exact ⟨a,b,by simpa [P] using e⟩

def Matches (k u v a b : ℚ) : Prop :=
  D a b 1≠0 ∧ X a b 1=D a b 1*u*(3*k+5) ∧
    Y a b 1+Z a b 1= -8*D a b 1*u ∧ Y a b 1-Z a b 1=2*D a b 1*v

private theorem matches_of_sign {k u v : ℚ} (h : Conic k u v) (ht : T k u≠0)
    (good : 8*k*(k+3)+4*(k-1)*v≠0) : ∃ a b : ℚ, Matches k u v a b := by
  obtain ⟨a,b,r,e,hr,ha,hv,er⟩ := solve h ht
  have nr : r≠0 := fun hz => good (by rw [←er,hz,mul_zero])
  have nq : P b 1≠0 := by unfold P; nlinarith [sq_nonneg b]
  have hl : L a b 1=r*P b 1/2 := by
    rw [hr]
    unfold L P at *
    linear_combination (2-b)*e/2
  have hh : 2*(a^2-b^2)=(k-1)*P b 1 := by
    unfold P at *
    linear_combination e
  refine ⟨a,b,?_,?_,?_,?_⟩
  · unfold D
    rw [hl]
    exact mul_ne_zero nq (div_ne_zero (mul_ne_zero nr nq) (by norm_num))
  · unfold X D
    rw [hl,e,ha]
    ring
  · unfold Y Z D
    rw [hl,ha]
    ring
  · have hH := cancel a b 1
    rw [one_mul,e,hl] at hH
    unfold Y Z D
    rw [hH,hl,hv]
    linear_combination -a^2*P b 1*hh-(a+u*r/2)*(k-1)*P b 1^2*ha

theorem either_sign {k u v : ℚ} (h : Conic k u v) (ht : T k u≠0) :
    ∃ a b : ℚ, Matches k u v a b ∨ Matches k u (-v) a b := by
  by_cases good : 8*k*(k+3)+4*(k-1)*v≠0
  · obtain ⟨a,b,e⟩ := matches_of_sign h ht good
    exact ⟨a,b,Or.inl e⟩
  push Not at good
  obtain ⟨a,b,r,e,_⟩ := solve h ht
  have hp : 0<k := by
    unfold P at e
    by_contra! hn
    have hq : 0≤2*b^2+1^2 := by nlinarith [sq_nonneg b]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hn hq,sq_nonneg a]
  have new : 8*k*(k+3)+4*(k-1)*(-v)≠0 := by
    intro bad
    nlinarith [sq_nonneg k]
  have h' : Conic k u (-v) := by unfold Conic; rw [neg_sq]; exact h
  obtain ⟨a',b',e'⟩ := matches_of_sign h' ht new
  exact ⟨a',b',Or.inr e'⟩

private theorem normalize {x y z n h k : ℚ}
    (lev : x^3+y^3+z^3=n) (hp : y+z≠0) (nh : h≠0)
    (hk : 3*(y+z)*k= -(8*x+5*(y+z))) (he : n*h^2=k*(x+y+z))
    (hw : 9*n-(x+y+z)^3≠0) :
    ∃ u : ℚ, Conic k u (h*(y-z)) ∧ T k u≠0 ∧
      h*x=u*(3*k+5)/2 ∧ h*(y+z)= -4*u := by
  let u := -h*(y+z)/4
  have hu : u≠0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr nh) hp) (by norm_num)
  have hx : h*x=u*(3*k+5)/2 := by
    unfold u
    linear_combination h*hk/8
  have hy : h*y= -2*u+h*(y-z)/2 := by unfold u; ring
  have hz : h*z= -2*u-h*(y-z)/2 := by unfold u; ring
  have hs : h*(x+y+z)=3*u*(k-1)/2 := by linear_combination hx+hy+hz
  have hn : n*h^3=k*(3*u*(k-1)/2) := by linear_combination h*he+k*hs
  refine ⟨u,?_,?_,hx,by unfold u;ring⟩
  · have hc : 3*u*(J k*u^2-8*(h*(y-z))^2)=8*(n*h^3) := by
      calc
        _ = 8*((h*x)^3+(h*y)^3+(h*z)^3) := by rw [hx,hy,hz];unfold J;ring
        _ = _ := by linear_combination 8*h^3*lev
    unfold Conic
    apply mul_left_cancel₀ (mul_ne_zero (show (3:ℚ)≠0 by norm_num) hu)
    linear_combination hc+8*hn
  · intro h0
    apply mul_ne_zero (pow_ne_zero 3 nh) hw
    calc
      _ = 9*(n*h^3)-(h*(x+y+z))^3 := by ring
      _ = 0 := by
        rw [hn,hs]
        unfold T at h0
        linear_combination 27*u*(k-1)*h0/8

theorem reverse {x y z n t : ℚ} (lev : x^3+y^3+z^3=n)
    (ht : t^2= -3*n*(x+y+z)*(y+z)*(8*x+5*(y+z))) (nt : t≠0)
    (hw : 9*n-(x+y+z)^3≠0) :
    ∃ a b c : ℚ, c≠0 ∧ D a b 1≠0 ∧ c*x=X a b 1 ∧
      ((c*y=Y a b 1 ∧ c*z=Z a b 1) ∨ (c*y=Z a b 1 ∧ c*z=Y a b 1)) := by
  have nn : n≠0 := by intro e; apply pow_ne_zero 2 nt;rw [ht,e];ring
  have hp : y+z≠0 := by intro e; apply pow_ne_zero 2 nt;rw [ht,e];ring
  let k := -(8*x+5*(y+z))/(3*(y+z))
  let h := t/(3*n*(y+z))
  have nh : h≠0 := div_ne_zero nt (mul_ne_zero (mul_ne_zero (by norm_num) nn) hp)
  have hk : 3*(y+z)*k= -(8*x+5*(y+z)) := by unfold k;field_simp
  have he : n*h^2=k*(x+y+z) := by
    unfold h k
    field_simp
    linear_combination ht
  obtain ⟨u,co,tu,hx,hm⟩ := normalize lev hp nh hk he hw
  obtain ⟨a,b,m|m⟩ := either_sign co tu
  · obtain ⟨d,ex,ep,em⟩ := m
    refine ⟨a,b,2*D a b 1*h,mul_ne_zero (mul_ne_zero (by norm_num) d) nh,d,?_,Or.inl ⟨?_,?_⟩⟩
    · linear_combination 2*D a b 1*hx-ex
    · linear_combination D a b 1*hm-(ep+em)/2
    · linear_combination D a b 1*hm-(ep-em)/2
  · obtain ⟨d,ex,ep,em⟩ := m
    refine ⟨a,b,2*D a b 1*h,mul_ne_zero (mul_ne_zero (by norm_num) d) nh,d,?_,Or.inr ⟨?_,?_⟩⟩
    · linear_combination 2*D a b 1*hx-ex
    · linear_combination D a b 1*hm-(ep-em)/2
    · linear_combination D a b 1*hm-(ep+em)/2

#print axioms reverse

#print axioms norm
#print axioms either_sign

end ThreeCubesResearch.Dec27GE.Quintic
