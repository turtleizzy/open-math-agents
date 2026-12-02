import InteriorPrimeDirectionKernel

/-! Actual prime directions in an intermediate height range for each hard
denominator-three source, with real and 3-adic splitting. -/
namespace ThreeCubesResearch.InteriorDirectionKernel
open HighPrimeDirectionKernel (Hard9 hard residueTest disc)

def Form.eval (f : Form) (x y z : ℤ) :=
  f.A*x^2+2*f.B*x*y+2*f.C*x*z+f.D*y^2+2*f.E*y*z+f.F*z^2

theorem sylvester {f : Form} (hf : f.positive) {x y z : ℤ} (nonzero : x≠0 ∨ y≠0 ∨ z≠0) :
    0 < f.eval x y z := by
  let d := f.A*f.D-f.B^2
  let a := f.A*x+f.B*y+f.C*z
  let b := d*y+(f.A*f.E-f.B*f.C)*z
  obtain ⟨hA,hD,hF⟩ := hf
  change 0<d at hD
  have eq : f.A*d*f.eval x y z=d*a^2+b^2+f.A*f.det*z^2 := by
    dsimp [a,b,d,Form.eval,Form.det];ring
  by_contra! bad
  have up := mul_nonpos_of_nonneg_of_nonpos (mul_pos hA hD).le bad
  have s0 := mul_nonneg hD.le (sq_nonneg a)
  have s1 := sq_nonneg b
  have hAD := mul_pos hA hF
  have s2 := mul_nonneg hAD.le (sq_nonneg z)
  have zz : z=0 := by
    by_contra hn
    have hp := mul_pos hAD (sq_pos_of_ne_zero hn)
    linarith only [eq,s0,s1,hp,up]
  have bb : b=0 := by nlinarith only [eq,s0,s2,up,sq_nonneg b]
  have aa : a=0 := by
    by_contra hn
    have hp := mul_pos hD (sq_pos_of_ne_zero hn)
    linarith only [eq,s1,s2,hp,up]
  have yy : y=0 := by
    have hh : d*y=0 := by simpa [b,zz] using bb
    exact (mul_eq_zero.mp hh).resolve_left hD.ne'
  have xx : x=0 := by
    have hh : f.A*x=0 := by simpa [a,zz,yy] using aa
    exact (mul_eq_zero.mp hh).resolve_left hA.ne'
  exact nonzero.elim (fun h => h xx) (fun h => h.elim (fun i => i yy) (fun i => i zz))

private theorem row_eval (r : Row) (a b c : ℤ) :
    (form r).eval (9*b) (2*a-9*b) (6*c)=36*disc (r.q:ℤ) a b c r.u r.h := by
  rw [HighPrimeDirectionKernel.disc_eq]
  dsimp [Form.eval,form];ring

private theorem merge_eval (T : Triple) (x y z : ℤ) :
    (merged T.a T.b T.c).eval x y z =
      ((height T.b.u T.b.h)^2*(height T.c.u T.c.h)^2)*(form T.a).eval x y z +
      ((height T.c.u T.c.h)^2*(height T.a.u T.a.h)^2)*(form T.b).eval x y z +
      ((height T.a.u T.a.h)^2*(height T.b.u T.b.h)^2)*(form T.c).eval x y z := by
  dsimp only [merged,Form.eval,Form.scale,Form.add];ring

theorem real_member (T : Triple) (a b c : ℤ) (an : a≠0) :
    0<disc (T.a.q:ℤ) a b c T.a.u T.a.h ∨ 0<disc (T.b.q:ℤ) a b c T.b.u T.b.h ∨
      0<disc (T.c.q:ℤ) a b c T.c.u T.c.h := by
  have nz : 9*b≠0 ∨ 2*a-9*b≠0 ∨ 6*c≠0 := by omega
  have pos := sylvester T.sylvester nz
  rw [merge_eval,row_eval,row_eval,row_eval] at pos
  by_contra! h
  have one (x y D : ℤ) (neg : D≤0) : x^2*y^2*(36*D)≤0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonpos_of_nonneg_of_nonpos (by decide) neg)
  have ha := one (height T.b.u T.b.h) (height T.c.u T.c.h) _ h.1
  have hb := one (height T.c.u T.c.h) (height T.a.u T.a.h) _ h.2.1
  have hc := one (height T.a.u T.a.h) (height T.b.u T.b.h) _ h.2.2
  linarith only [ha,hb,hc,pos]

theorem for_source {n a b c : ℤ} (src : a^3+(-a+9*b)^3+(3*c)^3=27*n)
    (unit : ¬(3:ℤ)∣a) (hn : Hard9 (n:ZMod 9)) :
    ∃ (q : ℕ) (u h : ℤ), q.Prime ∧ 1000000<q ∧ u%3≠0 ∧
      u^3+(3-u)^3+(3*h)^3=9*(q:ℤ) ∧
      (height u h)^3≤(q:ℤ)^2 ∧ (q:ℤ)^2≤4*(height u h)^3 ∧
      0<disc (q:ℤ) a b c u h ∧ ∃ z : ℤ_[3], z^2=(disc (q:ℤ) a b c u h : ℤ) := by
  obtain ⟨B,C,hh,s,t,hb,hc⟩ := HighPrimeDirectionKernel.normalize src unit hn
  obtain ⟨T,ht⟩ := uniform B C hh
  have tests : residueTest T.a.q T.a.u T.a.h B.val C.val=true ∧
      residueTest T.b.q T.b.u T.b.h B.val C.val=true ∧ residueTest T.c.q T.c.u T.c.h B.val C.val=true := by
    simpa only [covers,Bool.and_eq_true,and_assoc] using ht
  have an : a≠0 := fun h => unit (h ▸ dvd_zero _)
  have choose : ∃ v : Row, residueTest v.q v.u v.h B.val C.val=true ∧ 0<disc (v.q:ℤ) a b c v.u v.h := by
    rcases real_member T a b c an with hr|hr|hr
    · exact ⟨T.a,tests.1,hr⟩
    · exact ⟨T.b,tests.2.1,hr⟩
    · exact ⟨T.c,tests.2.2,hr⟩
  obtain ⟨v,test,pos⟩ := choose
  refine ⟨v.q,v.u,v.h,v.primality,v.large,v.primitive,v.level,v.shape.1,v.shape.2,pos,?_⟩
  rw [hb,hc]
  exact HighPrimeDirectionKernel.square_test_data v.q v.u v.h a B.val C.val s t unit test

#print axioms sylvester
#print axioms for_source
end ThreeCubesResearch.InteriorDirectionKernel
