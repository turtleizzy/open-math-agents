import Dec30VTSpur

/-! A family whose level has any prescribed positive 13-adic valuation. -/
namespace ThreeCubesResearch.VT.Fork.Spur

open NX.Toric

set_option maxHeartbeats 2100000

private def M (z : ℤ) :=
  4096*z^6+11264*z^5+11520*z^4+5376*z^3+1120*z^2+84*z+1

private def L (z : ℤ) :=
  4096*z^6+13312*z^5+16640*z^4+9984*z^3+2912*z^2+364*z+13

private theorem norm (z : ℤ) : (1+z)*M z^2-z*L z^2=1 := by
  unfold M L
  ring

private theorem rise {y : ℤ} (j : 13∣y) :
    ∃ b : ℤ, L (11*y^2)=13*b ∧ ¬13∣b := by
  obtain ⟨r,rfl⟩ := j
  have u : (169:ℤ) ∣ L (11*(13*r)^2)-13 := by
    let z := 11*(13*r)^2
    refine ⟨11*r^2*(4096*z^5+13312*z^4+16640*z^3+9984*z^2+2912*z+364),?_⟩
    unfold L z
    ring
  obtain ⟨i,e⟩ := u
  exact ⟨13*i+1,by omega,by omega⟩

namespace Point

def jump (p : Point) : Point where
  x := p.x*M (11*p.y^2)
  y := p.y*L (11*p.y^2)
  sol := by
    linear_combination M (11*p.y^2)^2*p.sol + norm (11*p.y^2)
  xp := by
    apply mul_pos p.xp
    unfold M
    positivity
  yp := by
    apply mul_pos p.yp
    unfold L
    positivity
  dx := dvd_mul_of_dvd_left p.dx _
  dy := by
    have e := p.dy
    have u : (p.y:ZMod 9)=(2:ℤ) :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr (show p.y≡2 [ZMOD 9] from e)
    change p.y*L (11*p.y^2) ≡ 2 [ZMOD 9]
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    unfold L
    push_cast
    rw [u]
    decide

theorem larger (p : Point) : p.n<p.jump.n := by
  have r : 0<11*p.y^2 := by have := p.yp;positivity
  have k : 1<L (11*p.y^2) := by
    unfold L
    linarith only [pow_pos r 6,pow_pos r 5,pow_pos r 4,pow_pos r 3,pow_pos r 2,r]
  have j := mul_lt_mul_of_pos_left k p.yp
  unfold n w jump
  dsimp
  omega

end Point

def Exact (j : ℕ) (a : ℤ) := 13^j ∣ a ∧ ¬13^(j+1)∣a

private theorem next {j : ℕ} {p : Point} (r : Exact (j+1) p.n) : Exact (j+2) p.jump.n := by
  obtain ⟨x,y⟩ := r
  have l : (13:ℤ) ∣ p.n := (dvd_pow_self _ (by omega : j+1≠0)).trans x
  have g : (13:ℤ) ∣ p.y := by unfold Point.n Point.w at l; omega
  obtain ⟨b,e,f⟩ := rise g
  rw [show p.jump.n=p.n*13*b by unfold Point.n Point.w Point.jump;dsimp;rw [e];ring]
  unfold Exact
  obtain ⟨a,q⟩ := x
  have z : ¬13∣a := by
    intro h
    apply y
    rw [q,pow_succ]
    exact mul_dvd_mul_left _ h
  rw [q,show 13^(j+1)*a*13*b=13^(j+2)*(a*b) by rw [pow_succ (13:ℤ) (j+1)];ring]
  refine ⟨dvd_mul_right _ _,?_⟩
  rw [pow_succ (13:ℤ) (j+2)]
  intro h
  have i : Prime (13:ℤ) := by norm_num
  have t := (mul_dvd_mul_iff_left (by positivity : (13:ℤ)^(j+2)≠0)).mp h
  exact (i.dvd_or_dvd t).elim z f

private def first : Point :=
  ⟨3386735908994317644627703752275403886703435307210945,
    3537330290272322463631120857646151162747102050338047,
    by decide,by decide,by decide,by decide,by decide⟩

def family : ℕ → Point
  | 0 => first
  | j+1 => (family j).jump

theorem precise (j : ℕ) : Exact (j+1) (family j).n := by
  induction j with
  | zero => unfold Exact;decide
  | succ j e => exact next e

theorem growth : StrictMono (fun j => (family j).n) :=
  strictMono_nat_of_lt_succ (fun j => (family j).larger)

theorem powers (j : ℕ) :
    ∃ n a x c d : ℤ, 0<n ∧ n%27=12 ∧ Exact (j+1) n ∧
      Mixed n a (x^3) c d ∧ Full (3*n) a (x^3) c d ∧ ¬Trivial a (x^3) ∧
      ∀ m : ℤ, m=n ∨ m= -n → ∀ bad : Finset ℚ,
        Grid m (fun a b c d => Full (3*m) a b c d ∧ Free bad a c) := by
  let p := family j
  refine ⟨p.n,p.left,-2*p.w,p.right,p.bottom,
    mul_pos (by decide) p.wp,p.level,precise j,?_⟩
  rw [←p.exact_middle]
  exact ⟨p.mixed,p.full,p.obstruction,fun _ h => (p.grid h).2⟩

#print axioms precise
#print axioms growth
#print axioms powers

end ThreeCubesResearch.VT.Fork.Spur
