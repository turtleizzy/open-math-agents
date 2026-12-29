import Dec29OrbitScalar
import Dec29OrbitShort

/-! Eliminate the linear parameter and both coordinates of the second factor. -/
namespace ThreeCubesResearch.FOrbit

open EisensteinResidual QuadraticAlgebra
namespace Line

variable {a b c : Eis} {m L : ℤ}

structure Reduced (n m : ℤ) (a c : Eis) (s D : ℤ) : Prop where
  pos : 0<a.norm
  ne : m≠0
  factor : d a c=m*D
  plane : s*(a.norm^2+c.norm*H a c-3*m*g a c)=3*(D*h a c-P a)
  level : a.norm^3*n=D^3+(m*s)^3+3*s*(a.norm^2+D*f a c-m*D^2)-3*m*f a c*s^2

private theorem extract {n s z : ℤ} (data : Data n a b c L) (q : a*b=direct m c.norm)
    (hm : step (a*b)=m) (hs : sum a c L=m^2*s)
    (hz : last L (a*b).re (mixed a b c)=m^2*z) :
    ∃ D, Reduced n m a c s D := by
  have ha : 0<a.norm := by
    apply EisensteinResidual.norm_pos
    intro u
    apply data.ne
    rw [u,zero_mul];rfl
  have nz : m≠0 := hm ▸ data.ne
  let D := a.norm*z-(m-c.norm)*s
  have e := last_eq L q
  rw [hs,hz] at e
  have hd : d a c=m*D := by
    apply mul_left_cancel₀ nz
    unfold D
    linear_combination -e
  refine ⟨D,ha,nz,hd,?_,?_⟩
  · have t := short q data.bal
    rw [hs,hd] at t
    apply mul_left_cancel₀ (pow_ne_zero 2 nz)
    linear_combination t
  have t := level_eq L q
  rw [hs,hd,data.base,hm] at t
  apply mul_left_cancel₀ (pow_ne_zero 3 nz)
  linear_combination t

private theorem sum_read (x y : ℤ) (m : ℤ) (iso : tr (a*b)+c.norm=0)
    (bal : (a.norm+tr (b*c))*L=step (offset a b c)-(a^2*c).im)
    (ex : (coord a b c L).re=m^2*x) (ey : (coord a b c L).im=m^2*y) :
    sum a c L=m^2*(x+y) := by
  rw [(linear a b c L).mpr bal,ramified a b c L iso]
  simp [step,ex,ey]
  ring

theorem reduce {n : ℤ} (data : Data n a b c L) (nc : ∀ z : ℤ, n≠z^3) :
    ∃ s D : ℤ, s≠0 ∧ Reduced n (step (a*b)) a c s D := by
  obtain ⟨x,y,z,ex,ey,ez,rep⟩ := data.read
  have ss : x+y≠0 := by
    intro bad
    apply nc z
    rw [rep,show x= -y by omega]
    ring
  have es := sum_read x y _ data.iso data.bal ex ey
  obtain ⟨D,v⟩ := extract data (coord_q data.iso) rfl es ez
  exact ⟨x+y,D,ss,v⟩

#print axioms reduce

end Line

end ThreeCubesResearch.FOrbit
