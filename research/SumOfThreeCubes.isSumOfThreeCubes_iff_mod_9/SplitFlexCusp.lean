import SplitLatticeHeight

/-! Cubic and quadratic expansions about a rational Fermat flex. The
integer-square gap bounds how small the remaining cubic value can become. -/

namespace ThreeCubesResearch.SplitFlexCusp

open IntegralSecant SplitLatticeQuadratic

theorem square_gap {u v c : ℤ} (h : u^2-v^2=c) (cn : c≠0) : 2*|u|-1≤|c| := by
  have hu := abs_nonneg u
  have hv := abs_nonneg v
  have eq : |u|^2-|v|^2=c := by simpa only [sq_abs] using h
  rcases lt_trichotomy |u| |v| with sm|same|bg
  · have le : |u|+1≤|v| := by omega
    have sq := pow_le_pow_left₀ (show 0≤|u|+1 by omega) le 2
    nlinarith [neg_le_abs c]
  · rw [same,sub_self] at eq;exact (cn eq.symm).elim
  · have le : |v|≤|u|-1 := by omega
    have sq := pow_le_pow_left₀ hv le 2
    nlinarith [le_abs_self c]

theorem lower_bound {X V : Vector} {k : ℤ}
    (raw : 9*(polar V X)^2-12*total V*polar X V=k^2)
    (nn : total V≠0) (an : polar X V≠0) :
    6*|polar V X|-1 ≤ 12*|total V| * |polar X V| := by
  have h := square_gap (u:=3*polar V X) (v:=k) (c:=12*total V*polar X V)
    (by linear_combination raw) (mul_ne_zero (mul_ne_zero (by decide) nn) an)
  norm_num [abs_mul] at h
  linarith

def axis (e b t : ℤ) := 3*t^3-3*e*t+b
def cusp (e b t : ℤ) : Vector := ![axis e b t,1-axis e b t,-3*t^2+2*e]

theorem cubic_value (e b t : ℤ) : total (cusp e b t)=
    9*(2*b-1)*t^3-9*e^2*t^2-9*e*(2*b-1)*t+3*b^2-3*b+8*e^3+1 := by
  simp [total,cusp,axis];ring

def quadratic (d c t : ℤ) : Vector :=
  ![d+48*d*t^3-3*c*t,d-48*d*t^3+3*c*t,c-24*d*t^2]

theorem quadratic_value (d c t : ℤ) : total (quadratic d c t)=2*d^3+c^3-18*d*c^2*t^2 := by
  simp [total,quadratic];ring

/-- On the projective Fermat curve a cyclic permutation multiplies the
Kummer class of the Cardano radical by the fixed cube class of r. -/
theorem cyclic {F : Type*} [CommRing F] {x y z r : F} (fermat : x^3+y^3+z^3=0)
    (root : r^2+r+1=0) :
    (y+r*z)*(x+y)*(x+r*y+r*z)^3 = r*(y+z)*(x+r*y)*(x+y+r*z)^3 := by
  linear_combination -y*(r*x-r*y-2*r*z-x-2*y-z)*fermat+
    (-y*(y+z)*(x^3+x*y^2-x*y*z+x*z^2+2*y^3-y^2*z+y*z^2+z^3)+
    r*y*(y+z)*(x*y^2-2*x*y*z+2*x*z^2+y^3-2*y^2*z+2*y*z^2-z^3)+
    r^2*y*z*(y+z)*(x*y-x*z+y^2-y*z+2*z^2)-r^3*y*z^3*(y+z))*root

/-- The two highest remaining coefficients after matching the leading
square correction cannot simultaneously vanish at any ordinary input. -/
theorem incompatible {x y z n p k e : ℤ} (hp : Prime p) (ox : ¬p∣x) (oy : ¬p∣y) (oz : ¬p∣z)
    (pt : x^3+y^3+z^3=n*p^3) (kn : k≠0)
    (five : (x-y)*(x+y)*e^2+k*z^2=0) (four : -(x-y)*k+e^2*z=0) : False := by
  have eq : (x-y)^2*(x+y)+z^3=0 := (mul_eq_zero.mp
    (show k*((x-y)^2*(x+y)+z^3)=0 by linear_combination z*five-(x-y)*(x+y)*four)).resolve_left kn
  have d : p∣x*y*(x+y) := ⟨n*p^2,by linear_combination pt-eq⟩
  have ds := (hp.dvd_or_dvd d).resolve_left (fun q => (hp.dvd_or_dvd q).elim ox oy)
  obtain ⟨j,hj⟩ := ds
  apply oz
  apply hp.dvd_of_dvd_pow (n:=3)
  exact ⟨-(x-y)^2*j,by linear_combination eq-(x-y)^2*hj⟩

def residual (X : Vector) (e b h t : ℤ) :=
  let V := cusp e b t
  6*h*polar V X+h^2+12*total V*polar X V

/-- The square difference on a fixed cubic cusp has no identically
constant signed correction, already witnessed among seven integer values. -/
theorem no_constant {x y z p n : ℤ} (hp : Prime p) (ox : ¬p∣x) (oy : ¬p∣y) (oz : ¬p∣z)
    (pt : x^3+y^3+z^3=n*p^3) (e b h : ℤ) :
    ¬∀ t : ℤ, -3≤t → t≤3 → residual ![x,y,z] e b h t=0 := by
  intro all
  have val (t : ℤ) (lo : -3≤t) (hi : t≤3) := all t lo hi
  have a := val (-3) (by decide) (by decide)
  have d := val (-2) (by decide) (by decide)
  have f := val (-1) (by decide) (by decide)
  have g := val 0 (by decide) (by decide)
  have l := val 1 (by decide) (by decide)
  have m := val 2 (by decide) (by decide)
  have s := val 3 (by decide) (by decide)
  simp only [residual,cubic_value] at a d f g l m s
  simp [cusp,axis,polar] at a d f g l m s
  have sz : x+y≠0 := by
    intro eq;apply oz;apply hp.dvd_of_dvd_pow (n:=3)
    refine ⟨n*p^2,?_⟩
    linear_combination pt-(x^2-x*y+y^2)*eq
  have hn : h+6*(2*b-1)*(x-y)=0 := (mul_eq_zero.mp
    (show (x+y)*(h+6*(2*b-1)*(x-y))=0 by
      apply mul_left_cancel₀ (show (38880:ℤ)≠0 by decide)
      linear_combination a-6*d+15*f-20*g+15*l-6*m+s)).resolve_left sz
  have fix : h= -6*(2*b-1)*(x-y) := by linarith
  subst h
  apply incompatible hp ox oy oz pt (k:=2*b-1) (e:=e) (by omega)
  · apply mul_left_cancel₀ (show (-77760:ℤ)≠0 by decide)
    linear_combination -a+4*d-5*f+5*l-4*m+s
  · have zn : z≠0 := fun zero => oz (zero ▸ dvd_zero _)
    apply mul_left_cancel₀ (mul_ne_zero (show (46656:ℤ)≠0 by decide) zn)
    linear_combination -a+12*d-39*f+56*g-39*l+12*m-s

end ThreeCubesResearch.SplitFlexCusp
