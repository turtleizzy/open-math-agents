import Dec30NXGrid
import Dec26GridCriterion

/-! Pass from every noncube solution to a flag with a controlled multiplier. -/

namespace ThreeCubesResearch.NX
open NormGrid EisensteinResidual FX.Unitary

set_option maxHeartbeats 2000000

def spin (v : Vec Eis) : Vec Eis := ⟨v.r,star W*v.s,W*v.t⟩

theorem spin_eval (x : ℤ) (v : Vec Eis) : ev (W*x) (spin v)=ev (x:Eis) v := by
  have sq := omega_cube Wtrace Wnorm
  unfold ev spin
  simp only
  linear_combination v.s*x*Wnorm+v.t*(x:Eis)^2*sq

theorem spin_norm (n : ℤ) (v : Vec Eis) : N (n:Eis) (spin v)=N (n:Eis) v := by
  have c := omega_cube Wtrace Wnorm
  have d := omega_cube (w:=star W) (z:=W) (by rw [add_comm]; exact Wtrace)
    (by rw [_root_.mul_comm]; exact Wnorm)
  simp only [N,spin]
  linear_combination (n:Eis)*v.s^3*d+(n:Eis)^2*v.t^3*c-
    3*(n:Eis)*v.r*v.s*v.t*Wnorm

theorem forward {n x : ℤ} {b q : Eis} {v : Vec Eis}
    (hb : b ∣ ev (x:Eis) v) (hN : N (n:Eis) v=q*b) :
    let h := NormGrid.conj (spin v)
    star b ∣ ev (star W*x) h ∧ N (n:Eis) h=star q*star b := by
  refine ⟨?_,?_⟩
  · rw [←spin_eval] at hb
    obtain ⟨t,ht⟩ := hb
    refine ⟨star t,?_⟩
    have u := congrArg star ht
    simp only [ev,star_add,star_mul,star_intCast,star_pow] at u
    simp only [ev,NormGrid.conj]
    linear_combination u
  · rw [norm_conj,spin_norm,hN,star_mul,_root_.mul_comm]

def phase (n : ℤ) (q : Eis) (u : SmallGrid) := q*star (N (n:Eis) (seed u))

theorem flagged {n x y z : ℤ} (hn : ¬∃ c : ℤ, c^3=n) (eq : x^3+y^3+z^3=n) :
    ∃ (q : Eis) (u : SmallGrid) (v : Vec Eis),
      q.norm ≤ twistBound n ∧ modulus v ≠ 0 ∧
      v.r*star v.r+v.s*star v.t+v.t*star v.s=0 ∧
      Edge W (star W) v.r v.s v.t (star v.r) (star v.s) (star v.t)
        x y z (phase n q u) := by
  let b : Eis := pair y z
  have eq' : b.re^3+b.im^3+x^3=n := by
    simp only [b,pair]
    linear_combination eq
  have bn : b≠0 := by
    intro k
    rw [k] at eq'
    exact hn ⟨x,by simpa using eq'⟩
  obtain ⟨q,A,B,_,_,h,hq,_,_,_,_,_,_,_,hb⟩ := short_lift hn eq'
  let g := NormGrid.conj (spin B)
  obtain ⟨hg,ng⟩ := forward hb h.col
  have gn : N (n:Eis) g≠0 := by
    rw [ng]
    exact mul_ne_zero (star_ne_zero.mpr h.nonzero) (star_ne_zero.mpr bn)
  obtain ⟨u,hu⟩ := choose_visible n x bn gn
  have level : (x:Eis)^3+(y+z:Eis)*b*star b=n := by
    rw [_root_.mul_assoc,←norm_eis,←Int.cast_pow,←Int.cast_add,←Int.cast_mul,
      ←Int.cast_add]
    have zc : b.re+b.im=y+z := rfl
    rw [←zc,←pair_cube,←eq',add_comm (x^3)]
  have bh : (y:Eis)+W*z=b := by
    apply QuadraticAlgebra.ext <;> simp [W,b,pair]
  refine ⟨q,u,?_⟩
  have iv : star b ∣ ev (star W*x) (mul (n:Eis) g (seed u)) := by
    rw [eval_mul]
    refine dvd_add (dvd_mul_of_dvd_left hg _) (dvd_mul_of_dvd_left ?_ _)
    rw [mul_pow,omega_cube (w:=star W) (z:=W)
      (by rw [add_comm]; exact Wtrace) (by rw [_root_.mul_comm]; exact Wnorm),one_mul,←level]
    exact ⟨(y+z:Eis)*b,by ring⟩
  have evn : N (n:Eis) (mul n g (seed u)) = star (phase n q u)*star b := by
    rw [NormGrid.norm_mul,ng,phase,star_mul,star_star]
    ring
  obtain ⟨v,hv⟩ := lift_flag level bh iv evn bn hu
  exact ⟨v,hq,hv⟩

#print axioms spin_eval
#print axioms spin_norm
#print axioms forward
#print axioms flagged

end ThreeCubesResearch.NX
