import Dec30VTOdd

/-! No eighth power, and no fourth power when the initial x-coordinate is prime to three. -/
namespace ThreeCubesResearch.VT

open Pell.Solution₁
set_option maxHeartbeats 2100000

namespace Eight

variable {d b x r : ℤ}

theorem no_square (u : 1<r) (w : IsCoprime (r^2-r+1) (2*(r+1)))
    (h : r^3+1=2*x^2) : False := by
  have k : (r^2-r+1)*(2*(r+1))=(2*x)^2 := by linear_combination 2*h
  obtain ⟨j,g⟩ := exists_associated_pow_of_mul_eq_pow' w k
  have v := g.symm
  rw [Int.associated_iff_natAbs, Int.natAbs_eq_natAbs_iff] at v
  have a : (r-1)^2< r^2-r+1 := by nlinarith
  have z : r^2-r+1<r^2 := by nlinarith
  rcases v with e|e
  · have t : (r-1)^2 < |j|^2 := by rw [sq_abs,←e];exact a
    have b : |j|^2<r^2 := by rw [sq_abs,←e];exact z
    have l : r-1 < |j| := by nlinarith [abs_nonneg j]
    have m : |j| < r := by nlinarith [abs_nonneg j]
    omega
  nlinarith [sq_nonneg (r-1),sq_nonneg j]

theorem gap (t : 1<x) (a : ¬3∣x) : ¬Cube (2*x^2-1) := by
  rintro ⟨r,v⟩
  have h : r^3+1=2*x^2 := by linear_combination -v
  have u : 1<r := by
    apply (show Odd 3 by decide).strictMono_pow.lt_iff_lt.mp
    nlinarith
  have p : Prime (3:ℤ) := by decide
  have z : ¬3∣r+1 := by
    intro i
    have k : (3:ℤ)∣2*x^2 := by
      rw [←h,show r^3+1=(r+1)*(r^2-r+1) by ring]
      exact dvd_mul_of_dvd_left i _
    exact a (p.dvd_of_dvd_pow ((p.dvd_or_dvd k).resolve_left (by decide)))
  obtain ⟨j,k,e⟩ := p.coprime_iff_not_dvd.mpr z
  have q : IsCoprime (r^2-r+1) (r+1) :=
    ⟨j,k-j*(r-2),by linear_combination e⟩
  have l : IsCoprime (r^2-r+1) 2 := by
    apply Int.isCoprime_two_right.mpr
    rcases Int.even_or_odd r with ⟨u,i⟩|⟨u,i⟩
    · exact ⟨2*u^2-u,by rw [i];ring⟩
    exact ⟨2*u^2+u,by rw [i];ring⟩
  exact no_square u (l.mul_right q) h

theorem x2 (e : Pell.Solution₁ d) : (e^2).x=2*e.x^2-1 := by
  rw [sq,x_mul]
  linear_combination -e.prop

theorem fourth (db : b∣d) (e : Pell.Solution₁ d) (x : 1<e.x) (a : ¬3∣e.x) :
    ¬Cube (b^2*(e^4).y) := by
  rintro ⟨j,w⟩
  let f := e^2
  have h : IsCoprime f.x (d*f.y) :=
    ⟨f.x,-f.y,by linear_combination f.prop⟩
  have g : IsCoprime f.x b := h.of_isCoprime_of_dvd_right (dvd_mul_of_dvd_left db _)
  have u : IsCoprime f.x 2 := ⟨-1,e.x^2,by unfold f;rw [x2];ring⟩
  have z := g.pow_right (n:=2)
  have w' : f.x*(b^2*2*f.y)=j^3 := by
    rw [show 4=2+2 by decide,pow_add,y_mul] at w
    unfold f
    linear_combination w
  have i := Int.eq_pow_of_mul_eq_pow_odd_left
    ((z.mul_right u).mul_right h.of_mul_right_right) (by decide) w'
  change Cube ((e^2).x) at i
  rw [x2] at i
  exact gap x a i

theorem eighth (db : b∣d) (e : Pell.Solution₁ d) (x : 1<e.x) :
    ¬Cube (b^2*(e^8).y) := by
  have q : 1<(e^2).x := by rw [x2];nlinarith
  have w : ¬3∣(e^2).x := by
    rw [x2]
    have : (2:ZMod 3) * (e.x:ZMod 3)^2-1≠0 := by
      generalize (e.x:ZMod 3)=t
      revert t
      decide
    intro u
    exact this (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr u)
  rw [show 8=2*4 by decide,pow_mul]
  exact fourth db (e^2) q w

#print axioms fourth
#print axioms eighth

end Eight

theorem Chart.blocked_eight {n : ℤ} (q : Chart n) (e : q.Unit) (x : 1<e.x)
    (h : q.Ready (q.U (e^8)) (e^8).y) : ¬Cube (q.C (q.U (e^8)) (e^8).y) := by
  have db : q.b∣q.disc := ⟨q.s^2*q.b-q.l*q.a,by unfold disc;ring⟩
  exact fun c => Eight.eighth db e x (h.third.mp c).2

#print axioms Chart.blocked_eight

end ThreeCubesResearch.VT
