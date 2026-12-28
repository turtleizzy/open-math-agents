import FormalConjectures.Wikipedia.SumOfThreeCubes

/-!
The congruence N ∣ g²−1 at a Pell point can enforce g=1 after reduction,
even for units of unrestricted size. Here the sign of M is unrestricted.
-/

namespace ThreeCubesResearch.GRReduce
open SumOfThreeCubes

variable {M a R Y u v N g d : ℤ}

structure Window (M a R u v N : ℤ) : Prop where
  ha : 0<a
  hr : 0<R
  hu : 1<u
  hv : 0<v
  hn : 1<N
  unit : u^2-a*R*v^2=1
  div : N∣a*v
  size : 2*|M| *(u+1)≤R*N
  parity : 2∣a^3-R

structure Point (M a R N g d : ℤ) : Prop where
  norm : R*g^2-a*d^2=4*M
  parity : 2∣d-a*g
  mark : N∣g^2-1

theorem Point.abs_pair (h : Point M a R N g d) : Point M a R N |g| |d| := by
  refine ⟨by rw [sq_abs,sq_abs];exact h.norm,?_,by rw [sq_abs];exact h.mark⟩
  have hp := h.parity
  rcases abs_choice g with he|he <;> rcases abs_choice d with hf|hf <;>
    rw [he,hf] <;> first | omega | rw [mul_neg];omega

theorem Point.move (h : Point M a R N g d) (hu : u^2-a*R*v^2=1)
    (hv : N∣a*v) (hr : 2∣a^3-R) :
    Point M a R N (u*g-a*v*d) (u*d-R*v*g) := by
  constructor
  · linear_combination (R*g^2-a*d^2)*hu+h.norm
  · rw [show u*d-R*v*g-a*(u*g-a*v*d)=(u+a^2*v)*(d-a*g)+(a^3-R)*(v*g) by ring]
    exact dvd_add (dvd_mul_of_dvd_right h.parity _) (dvd_mul_of_dvd_left hr _)
  · rw [show (u*g-a*v*d)^2-1=(g^2-1)+(a*v)*(R*v*g^2-2*u*g*d+a*v*d^2) by
        linear_combination g^2*hu]
    exact dvd_add h.mark (dvd_mul_of_dvd_left hv _)

private theorem Point.smaller (h : Point M a R N g d) (w : Window M a R u v N)
    (hg : 1<g) (hd : 0≤d) : |u*g-a*v*d|<g := by
  have ha := w.ha
  have hr := w.hr
  have hu := w.hu
  have hv := w.hv
  have hpos : 0<g^2-1 := by nlinarith
  have hmin : N≤g^2-1 := Int.le_of_dvd hpos h.mark
  have hbig : 2*|M| *(u+1)<R*g^2 :=
    w.size.trans_lt (mul_lt_mul_of_pos_left (by omega : N<g^2) hr)
  have hsmall : 2*M*(u+1)<R*g^2 := by
    apply lt_of_le_of_lt _ hbig
    exact mul_le_mul_of_nonneg_right (by linarith only [le_abs_self M]) (by omega)
  have hsmall' : 0<R*g^2+2*M*(u-1) := by
    have p := mul_le_mul_of_nonneg_right (neg_le_abs M) (by omega : 0≤u-1)
    nlinarith only [p,hbig,abs_nonneg M]
  have hl : 0<(a*v*d)^2-((u-1)*g)^2 := by
    apply pos_of_mul_pos_right _ hr.le
    rw [show R*((a*v*d)^2-((u-1)*g)^2)=2*(u-1)*(R*g^2-2*M*(u+1)) by
      linear_combination -a*d^2*w.unit-(u^2-1)*h.norm]
    exact mul_pos (by omega) (sub_pos.mpr hsmall)
  have hh : 0<((u+1)*g)^2-(a*v*d)^2 := by
    apply pos_of_mul_pos_right _ hr.le
    rw [show R*(((u+1)*g)^2-(a*v*d)^2)=2*(u+1)*(R*g^2+2*M*(u-1)) by
      linear_combination a*d^2*w.unit+(u^2-1)*h.norm]
    exact mul_pos (by omega) hsmall'
  have hld : (u-1)*g<a*v*d := by
    by_contra! hno
    have hle := pow_le_pow_left₀ (by positivity : 0≤a*v*d) hno 2
    omega
  have hhd : a*v*d<(u+1)*g := by
    by_contra! hno
    have hle := pow_le_pow_left₀ (by positivity : 0≤(u+1)*g) hno 2
    omega
  rw [abs_lt]
  constructor <;> linarith only [hld,hhd]

theorem reduce {g d : ℤ} (h : Point M a R N g d) (w : Window M a R u v N) :
    ∃ d' : ℤ, R-a*d'^2=4*M ∧ 2∣d'-a := by
  have p := h.abs_pair
  have hg : g≠0 := by
    intro he
    have h₀ := h.mark
    rw [he] at h₀
    norm_num at h₀
    have := Int.le_of_dvd (by decide : (0:ℤ)<1) h₀
    have := w.hn
    omega
  by_cases hg' : |g|=1
  · obtain ⟨hn,hp,_⟩ := p
    rw [hg',one_pow,mul_one] at hn
    rw [hg',mul_one] at hp
    exact ⟨_,hn,hp⟩
  have small := p.smaller w (by have := abs_pos.mpr hg;omega) (abs_nonneg d)
  exact reduce (p.move w.unit w.div w.parity) w
termination_by g.natAbs
decreasing_by
  rw [←Int.ofNat_lt,Int.natCast_natAbs,Int.natCast_natAbs]
  exact small

theorem close (h : 4*Y^3-a^3=3*R) (eq : R-a*d^2=4*M)
    (hd : 2∣d-a) : IsSumOfThreeCubes (3*M) := by
  obtain ⟨x,hx⟩ := hd
  refine ⟨x,-a-x,Y,?_⟩
  have he : d=2*x+a := by omega
  subst d
  apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
  linear_combination -h-3*eq

theorem finish (h : Point M a R N g d) (w : Window M a R u v N)
    (e : 4*Y^3-a^3=3*R) : IsSumOfThreeCubes (3*M) := by
  obtain ⟨_,he,hp⟩ := reduce h w
  exact close e he hp

#print axioms Point.move
#print axioms reduce
#print axioms finish

end ThreeCubesResearch.GRReduce
