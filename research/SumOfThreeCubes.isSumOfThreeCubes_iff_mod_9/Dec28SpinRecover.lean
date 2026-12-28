import Dec28SpinTotal
import Dec28SpinMark
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! Every representation lifts at bounded scale, and the two outer coefficients suffice for recovery. -/
namespace ThreeCubesResearch.Spin
open Matrix Dec26GCMatrix NormGrid

open EisensteinResidual QuadraticAlgebra SumOfThreeCubes

theorem recover {n s : ℤ} {l : Eis}
    (hs : s^3+6*l.norm*s+traceCube l=9*n) :
    ∃ x y z : ℤ, n=x^3+y^3+z^3 ∧ s=x+y+z ∧ l=ell x y z := by
  obtain ⟨a,b⟩ := l
  simp only [norm_formula,traceCube] at hs
  have h : 3 ∣ (s-a-b)^3 := by
    refine ⟨3*n-2*(a^2-a*b+b^2)*s-a^3-b^3+a*b*(a+b)-(a+b)*(s-a)*(s-b),?_⟩
    linear_combination hs
  obtain ⟨y,hy⟩ := Int.prime_three.dvd_of_dvd_pow h
  have he : s=(y+a)+y+(y+b) := by omega
  refine ⟨y+a,y,y+b,?_,he,?_⟩
  · rw [he] at hs
    apply mul_left_cancel₀ (by decide : (9:ℤ)≠0)
    linear_combination -hs
  · simp [ell]

theorem Equations.sound {n d : ℤ} {l : Eis} {B : Vec Eis}
    (he : Equations n d l B) (hn : n ≠ 0) (hd : d ≠ 0) :
    IsSumOfThreeCubes n := by
  obtain ⟨_,_,hs⟩ := he.total hn hd
  obtain ⟨x,y,z,h,_⟩ := recover hs
  exact ⟨x,y,z,h⟩

theorem rotate_norm (l : Eis) : (w*l).norm=l.norm := by
  rw [_root_.map_mul, show w.norm=1 by norm_num [w,norm_formula], one_mul]

theorem from_frame {x y z n : ℤ} {T : Mat} (h : x^3+y^3+z^3=n)
    (he : M x y z * T = T * shift n) (hd : T.det ≠ 0) :
    ∃ B : Vec Eis, Equations n T.det (w*ell x y z) B ∧
      (n:Eis) ∣ B.r+T.det*(w*ell x y z) ∧
      (R n B).s = T.det^2*(x+y+z) := by
  have ht : (embed T).det ≠ 0 := by rw [embed_det]; exact_mod_cast hd
  have hu : embed (M x y z) * embed T = embed T * embed (shift n) := by
    rw [← _root_.map_mul,he,_root_.map_mul]
  obtain ⟨B,hb⟩ := read (move_twisted hu ht (twisted x y z))
  have hv := move_eval (bar_embed T) hu (W_bar x y z)
  rw [hb,embed_det] at hv
  have hm := read_eval hv
  have hp := read_mark hu hb
  rw [embed_det] at hp
  refine ⟨B,⟨?_,?_,?_⟩,hp,congrArg Vec.s hm⟩
  · rw [rotate_norm,hm]
  · rw [hm]
    dsimp only
    ring
  · rw [← layout_det,← hb,move_det,W_det,embed_det,h,mul_pow w,w_three,one_mul]

theorem lift_triple {x y z n : ℤ} (hn : ¬∃ a : ℤ, a^3=n) (h : x^3+y^3+z^3=n) :
    ∃ (d : ℤ) (B : Vec Eis), d ≠ 0 ∧ |d| ≤ 4*|n| ∧ Equations n d (w*ell x y z) B ∧
      (n:Eis) ∣ B.r+d*(w*ell x y z) ∧ (R n B).s=d^2*(x+y+z) := by
  obtain ⟨T,ht,hd,hl⟩ := small_frame hn h
  obtain ⟨B,hb⟩ := from_frame h ht hd
  exact ⟨T.det,B,hd,hl,hb⟩

#print axioms lift_triple
#print axioms Equations.sound

end ThreeCubesResearch.Spin
